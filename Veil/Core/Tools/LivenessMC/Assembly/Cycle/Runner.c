/* Linux host for one linked property. The caller supplies the linked
 * provider's key bound and initial keys. The assembly owns the search. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <wchar.h>

typedef struct { uint64_t code, bad; } Result;

Result lace(uint64_t fuel, uint64_t *boundary, uint64_t *marks,
            const uint64_t *roots, uint64_t count);

enum { INDEX_BITS = 24 };
_Static_assert(sizeof(size_t) == 8, "lace requires a 64-bit host");

static void fail(const char *message) {
    fprintf(stderr, "lace: %s\n", message);
    exit(EXIT_FAILURE);
}

static uint64_t offset(const char *s) {
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(s, &end, 10);
    if (*s < '0' || *s > '9' || *end || errno || value >= (UINT64_C(1) << 40) || value % 8)
        fail("expected an aligned decimal byte offset below 2^40");
    return value;
}

static void validate_name(const char *name) {
    if (!setlocale(LC_CTYPE, "C.UTF-8"))
        fail("C.UTF-8 locale unavailable");
    mbstate_t state = {0};
    while (*name) {
        wchar_t ch;
        size_t n = mbrtowc(&ch, name, MB_CUR_MAX, &state);
        if (n == (size_t)-1 || n == (size_t)-2 || (uint32_t)ch > 0x10ffff)
            fail("property name is not valid UTF-8");
        name += n;
    }
}

static void print_name(const char *name) {
    putchar('"');
    for (const unsigned char *p = (const unsigned char *)name; *p; ++p) {
        if (*p < 0x20)
            printf("\\u%04x", (unsigned)*p);
        else {
            if (*p == '"' || *p == '\\')
                putchar('\\');
            putchar(*p);
        }
    }
    putchar('"');
}

/* Reuse the queue for the path in reverse order. Clearing consumed markers
 * rejects cycles. A root marker counts from the end of the original input. */
static size_t retrace(uint64_t key, uint64_t max, uint64_t *marks,
                      const uint64_t *roots, size_t count, uint64_t *path) {
    size_t length = 0;
    for (;;) {
        if (!key || key > max || key % 8)
            fail("invalid key in predecessor chain");
        uint64_t word = marks[key / 8];
        if (!word)
            fail("missing or cyclic predecessor");
        marks[key / 8] = 0;
        path[length++] = key;
        uint64_t parent = word >> INDEX_BITS;
        if (!parent) {
            if (word > count || roots[count - word] != key)
                fail("predecessor chain ends at an invalid root");
            return length;
        }
        key = parent;
    }
}

int main(int argc, char **argv) {
    if (argc < 3)
        fail("usage: runner PROPERTY MAX_BYTE_OFFSET [ROOT ...]");
    validate_name(argv[1]);
    uint64_t max = offset(argv[2]);
    size_t count = (size_t)argc - 3;
    if (count >= (1u << INDEX_BITS))
        fail("too many initial keys");

    /* Keys are positive byte offsets. Reserve one marker at offset zero
     * and room for max/8 queue entries after the boundary. Seeding writes
     * up to count entries before it. The two bounds keep bytes below 2^42. */
    size_t slots = max / 8;
    size_t bytes = (slots + 1 + slots + count + count) * sizeof(uint64_t);
    uint64_t *marks = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                           MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
    if (marks == MAP_FAILED) {
        perror("lace: mmap");
        return EXIT_FAILURE;
    }
    uint64_t *queue = marks + slots + 1;
    uint64_t *boundary = queue + count;
    uint64_t *roots = boundary + slots;
    for (size_t i = 0; i < count; ++i) {
        roots[i] = offset(argv[i + 3]);
        if (!roots[i] || roots[i] > max)
            fail("root must be a positive offset within the key bound");
    }

    Result result = lace(UINT64_MAX, boundary, marks, count ? roots : NULL, count);
    size_t length = 0;
    if (!result.code)
        fail("search exhausted its fuel");
    if (result.code == 1)
        length = retrace(result.bad, max, marks, roots, count, queue);
    else if (result.bad || result.code - 2 > slots)
        fail("invalid completed search result");

    printf("{\"property\":");
    print_name(argv[1]);
    if (result.code == 1) {
        printf(",\"verdict\":\"fails\",\"bad\":%" PRIu64 ",\"path\":[", result.bad);
        while (length) {
            printf("%" PRIu64, queue[--length]);
            if (length)
                putchar(',');
        }
        puts("]}");
    } else {
        printf(",\"verdict\":\"holds\",\"explored_keys\":%" PRIu64 "}\n", result.code - 2);
    }
    munmap(marks, bytes);
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
