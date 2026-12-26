#pragma once
#include <stddef.h>
#include <stdint.h>

/* A first discovery writes both a nonzero marker and a nonzero key.
 * Seeding writes downwards, successors upwards. Popping never overwrites
 * the queue. The host reserves one zero sentinel at each extreme, outside
 * the storage supplied to lace. Early exits leave pending work to clear. */
static size_t clear_used(uint64_t *boundary, uint64_t *marks) {
    uint64_t *lo = boundary, *hi = boundary;
    while (lo[-1]) {
        --lo;
        marks[*lo / 8] = 0;
        *lo = 0;
    }
    while (*hi) {
        marks[*hi / 8] = 0;
        *hi++ = 0;
    }
    return (size_t) (hi - lo);
}
