/* SPDX-License-Identifier: ISC */
/* gemidee.c - minimal static Gemini handler for s6-tlsserver.
 *
 * stdin/stdout are the already-decrypted connection. Read one request,
 * write one response, exit.
 *
 * env: GEMINI_ROOT       document root
 *      GEMINI_AUTHORITY  host (optionally :port) this server answers for
 *      TCPREMOTEIP       set by s6-tcpserver; used for the log only
 *
 * Log: one line per request on stderr: "<ip> <url> <status>"
 */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#ifndef NAME_MAX
#define NAME_MAX 255
#endif

#define URL_MAX    1024
#define TIMEOUT_MS 15000   /* whole request line, and each stalled write */
#define CHUNK      4096    /* <= PIPE_BUF, so a writable poll means no blocking */

static char url[URL_MAX + 2];
static const char *rip = "-";
static int cut;                 /* body not fully sent */

/* Write everything, giving up if the peer stalls for TIMEOUT_MS. */
static int
write_all(const char *p, size_t len)
{
    while (len) {
        struct pollfd pfd = { .fd = 1, .events = POLLOUT };
        int r = poll(&pfd, 1, TIMEOUT_MS);
        if (r < 0 && errno == EINTR)
            continue;
        if (r <= 0)
            return -1;

        ssize_t w = write(1, p, len > CHUNK ? CHUNK : len);
        if (w < 0 && (errno == EINTR || errno == EAGAIN))
            continue;
        if (w <= 0)
            return -1;
        p += w;
        len -= (size_t)w;
    }
    return 0;
}

static int
hdr(int code, const char *meta)
{
    char line[URL_MAX + 8];
    int n = snprintf(line, sizeof line, "%d %s\r\n", code, meta);

    if (n > 0 && (size_t)n < sizeof line)
        write_all(line, (size_t)n);
    return code;
}

/* 0 = ok (in url[]), 1 = malformed, -1 = EOF/timeout (drop silently) */
static int
read_request(void)
{
    struct timespec t0, t;
    size_t n = 0;

    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (;;) {
        clock_gettime(CLOCK_MONOTONIC, &t);
        long left = TIMEOUT_MS - ((t.tv_sec - t0.tv_sec) * 1000L +
                                  (t.tv_nsec - t0.tv_nsec) / 1000000L);
        if (left <= 0)
            return -1;

        struct pollfd pfd = { .fd = 0, .events = POLLIN };
        int r = poll(&pfd, 1, (int)left);
        if (r < 0 && errno == EINTR)
            continue;
        if (r <= 0)
            return -1;

        char c;
        ssize_t k = read(0, &c, 1);
        if (k < 0 && (errno == EINTR || errno == EAGAIN))
            continue;
        if (k <= 0)
            return -1;

        if (c == '\n')
            break;
        if (n > URL_MAX)        /* already holds 1024 URL bytes + CR */
            goto bad;
        url[n++] = c;
    }

    if (n < 2 || url[n - 1] != '\r')
        goto bad;
    url[--n] = '\0';

    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)url[i];
        if (c <= 0x20 || c >= 0x7f)    /* printable ASCII only */
            goto bad;
    }
    return 0;

bad:
    url[0] = '\0';              /* never log attacker-controlled garbage */
    return 1;
}

/* Case-insensitive; an explicit ":1965" equals no port. */
static int
auth_ok(const char *a, size_t alen, const char *want)
{
    size_t wlen = strlen(want);

    if (alen > 5 && !memcmp(a + alen - 5, ":1965", 5))
        alen -= 5;
    if (wlen > 5 && !strcmp(want + wlen - 5, ":1965"))
        wlen -= 5;
    return alen == wlen && !strncasecmp(a, want, alen);
}

static int
hexval(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* Percent-decode, collapse slashes, reject "." ".." and any dotfile.
 * rel must hold URL_MAX+1 bytes. */
static int
decode_path(const char *raw, size_t len, char *rel, int *slash)
{
    char d[URL_MAX + 1];
    size_t dl = 0, out = 0, i;

    for (i = 0; i < len; i++) {
        unsigned char c = (unsigned char)raw[i];
        if (c == '%') {
            int hi, lo;
            if (i + 2 >= len ||
                (hi = hexval(raw[i + 1])) < 0 ||
                (lo = hexval(raw[i + 2])) < 0)
                return 0;
            c = (unsigned char)(hi << 4 | lo);
            i += 2;
            if (c == '/')               /* %2F: no such file; no aliasing */
                return 0;
        }
        if (c < 0x20 || c == 0x7f || c == '\\')
            return 0;
        d[dl++] = (char)c;
    }

    *slash = (dl == 0 || d[dl - 1] == '/');

    for (i = 0; i < dl; ) {
        if (d[i] == '/') {
            i++;
            continue;
        }
        size_t s = i;
        while (i < dl && d[i] != '/')
            i++;
        if (d[s] == '.' || i - s > NAME_MAX)
            return 0;
        if (out)
            rel[out++] = '/';
        memcpy(rel + out, d + s, i - s);
        out += i - s;
    }
    rel[out] = '\0';
    return 1;
}

/* Open rel under root one component at a time; O_NOFOLLOW refuses symlinks. */
static int
open_beneath(int root, const char *rel)
{
    int dir = dup(root);

    while (dir >= 0 && *rel) {
        const char *slash = strchr(rel, '/');
        size_t n = slash ? (size_t)(slash - rel) : strlen(rel);
        char name[NAME_MAX + 1];

        memcpy(name, rel, n);
        name[n] = '\0';

        int next = openat(dir, name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW |
                          O_NONBLOCK | (slash ? O_DIRECTORY : 0));
        int e = errno;
        close(dir);
        errno = e;
        dir = next;
        rel = slash ? slash + 1 : rel + n;
    }
    return dir;
}

static const char *
mime(const char *name)
{
    static const struct { const char *ext, *type; } t[] = {
        { ".gmi",    "text/gemini; charset=utf-8" },
        { ".gemini", "text/gemini; charset=utf-8" },
        { ".txt",    "text/plain; charset=utf-8" },
        { ".md",     "text/markdown; charset=utf-8" },
        { ".html",   "text/html; charset=utf-8" },
        { ".css",    "text/css; charset=utf-8" },
        { ".json",   "application/json" },
        { ".xml",    "application/xml" },
        { ".pdf",    "application/pdf" },
        { ".png",    "image/png" },
        { ".jpg",    "image/jpeg" },
        { ".jpeg",   "image/jpeg" },
        { ".gif",    "image/gif" },
        { ".webp",   "image/webp" },
        { ".svg",    "image/svg+xml" },
        { ".mp3",    "audio/mpeg" },
        { ".ogg",    "audio/ogg" },
    };
    const char *base = strrchr(name, '/');
    const char *dot = strrchr(base ? base : name, '.');

    if (dot)
        for (size_t i = 0; i < sizeof t / sizeof *t; i++)
            if (!strcasecmp(dot, t[i].ext))
                return t[i].type;
    return "application/octet-stream";
}

static int
fail(int e)
{
    if (e == ENOENT || e == ENOTDIR || e == ELOOP || e == EACCES ||
        e == EISDIR || e == ENAMETOOLONG)
        return hdr(51, "Not found");
    return hdr(40, "Temporary failure");
}

/* Returns the status code sent, or 0 if the connection was just dropped. */
static int
serve(void)
{
    int rr = read_request();
    if (rr < 0)
        return 0;
    if (rr > 0)
        return hdr(59, "Bad request");

    const char *want = getenv("GEMINI_AUTHORITY");
    const char *root = getenv("GEMINI_ROOT");
    if (!want || !root) {
        fprintf(stderr, "gemidee: GEMINI_AUTHORITY and GEMINI_ROOT must be set\n");
        return hdr(41, "Server unavailable");
    }

    if (strncasecmp(url, "gemini://", 9))
        return strstr(url, "://") ? hdr(53, "Proxy request refused")
                                  : hdr(59, "Bad request");
    if (strchr(url, '#'))
        return hdr(59, "Bad request");

    const char *a = url + 9;
    size_t alen = strcspn(a, "/?");
    if (!alen || memchr(a, '@', alen))
        return hdr(59, "Bad request");

    const char *p = a + alen;           /* path starts here (or is empty) */
    size_t plen = strcspn(p, "?");

    if (!auth_ok(a, alen, want))
        return hdr(53, "Proxy request refused");

    char rel[URL_MAX + 1];
    int slash;
    if (!decode_path(p, plen, rel, &slash))
        return hdr(59, "Bad request");

    int rootfd = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (rootfd < 0) {
        fprintf(stderr, "gemidee: cannot open %s: %s\n", root, strerror(errno));
        return hdr(41, "Server unavailable");
    }
    int fd = open_beneath(rootfd, rel);
    int e = errno;
    close(rootfd);
    if (fd < 0)
        return fail(e);

    struct stat st;
    const char *name = rel;

    if (fstat(fd, &st) < 0) {
        close(fd);
        return hdr(40, "Temporary failure");
    }

    if (S_ISDIR(st.st_mode)) {
        if (*rel && !slash) {           /* /dir -> /dir/ (query preserved) */
            close(fd);
            if (strlen(url) + 1 > URL_MAX)
                return hdr(59, "Bad request");
            char loc[URL_MAX + 2];
            snprintf(loc, sizeof loc, "%.*s/%s",
                     (int)(p + plen - url), url, p + plen);
            return hdr(30, loc);
        }
        int ifd = openat(fd, "index.gmi",
                         O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
        e = errno;
        close(fd);
        if (ifd < 0)
            return fail(e);
        fd = ifd;
        name = "index.gmi";
        if (fstat(fd, &st) < 0) {
            close(fd);
            return hdr(40, "Temporary failure");
        }
    } else if (slash) {                 /* "/file.gmi/" */
        close(fd);
        return hdr(51, "Not found");
    }

    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return hdr(51, "Not found");
    }

    hdr(20, mime(name));
    char buf[CHUNK];
    for (;;) {
        ssize_t r = read(fd, buf, sizeof buf);
        if (r < 0 && errno == EINTR)
            continue;
        if (r == 0)
            break;
        if (r < 0 || write_all(buf, (size_t)r) < 0) {
            cut = 1;
            break;
        }
    }
    close(fd);
    return 20;
}

int
main(void)
{
    signal(SIGPIPE, SIG_IGN);
    if (getenv("TCPREMOTEIP"))
        rip = getenv("TCPREMOTEIP");

    int code = serve();
    if (code)
        fprintf(stderr, "%s %s %d%s\n", rip, *url ? url : "-", code,
                cut ? " truncated" : "");
    return 0;
}
