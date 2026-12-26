#include "startup.h"

typedef struct { Word status, witness; } Result;
extern Result lace(Word fuel, Word *boundary, Word *marks, const Word *roots, Word n);

enum { KEYS = 16, ROOTS = 2 };
typedef struct {
    Word guard1, queue[ROOTS + KEYS], guard2, marks[32], guard3, roots[ROOTS], guard4;
} Arena;

/* Traverse the unpacked Rotor states. The FIFO starts with the first
   occurrence of each distinct root, in reverse order. */
static Result reference(Arena *a, Word fuel, Word n) {
    Word unique[ROOTS], count = 0;
    for (Word i = 0; i < n; ++i) {
        Word key = a->roots[i];
        if (!a->marks[key / 8]) {
            a->marks[key / 8] = n - i;
            unique[count++] = key;
        }
    }
    Word start = ROOTS - count, head = start, tail = start;
    while (count)
        a->queue[tail++] = unique[--count];
    while (fuel--) {
        if (head == tail)
            return (Result){tail - start + 2, 0};
        Word key = a->queue[head++];
        Word state = (key - 8) / 16;
        Word phase = state % 2, gate = state / 2 % 2, tracked = state / 4 % 2;
        if (state >= 8)  /* closed */
            return (Result){1, key};
        if (phase && gate)
            continue;
        Word flipped = 8 + 16 * (1 - phase + 2 * gate);
        for (Word i = 0; i < (tracked ? 1 : 2); ++i) {
            Word child = flipped + (tracked ? 64 + 128 : 64 * i);
            if (!a->marks[child / 8]) {
                a->marks[child / 8] = (key << 24) + i;
                a->queue[tail++] = child;
            }
        }
    }
    return (Result){0, 0};
}

static void check(Word fuel, Word n, Word code) {
    Arena actual, expected;
    unsigned char *a = (unsigned char *)&actual, *b = (unsigned char *)&expected;
    for (Word i = 0; i < sizeof(Arena); ++i)
        a[i] = b[i] = 0xa5;
    for (Word i = 0; i < 32; ++i)
        actual.marks[i] = expected.marks[i] = 0;
    for (Word i = 0; i < n; ++i, code /= KEYS)
        actual.roots[i] = expected.roots[i] = 8 + 16 * (code % KEYS);
    Result got = lace(fuel, actual.queue + ROOTS, actual.marks, n ? actual.roots : 0, n);
    Result want = reference(&expected, fuel, n);
    CHECK(got.status == want.status && got.witness == want.witness);
    for (Word i = 0; i < sizeof(Arena); ++i)
        CHECK(a[i] == b[i]);
}

void _start(void) {
    /* All ordered root lists of length 0 through 2, including duplicates. */
    for (Word n = 0, limit = 1; n <= ROOTS; ++n, limit *= KEYS)
        for (Word code = 0; code < limit; ++code)
            for (Word fuel = 0; fuel <= 20; ++fuel)
                check(fuel == 20 ? ~0UL : fuel, n, code);
    FINISH(0, "ok\n");
}
