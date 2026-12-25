// Benchmark-only adapters. Lean owns the array and the result list.
#include <lean/lean.h>
#include "mask.c"

extern unsigned long long mark_mask_asm(unsigned long long);

static uint64_t load_word(b_lean_obj_arg marks, size_t i) {
    size_t n = lean_sarray_size(marks);
    if (i > n || n - i < 8) return 0;
    uint64_t word;
    __builtin_memcpy(&word, lean_sarray_cptr(marks) + i, sizeof word);
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    word = __builtin_bswap64(word);
#endif
    return word;
}

uint64_t marks_c(b_lean_obj_arg marks, size_t i) {
    return mark_mask(load_word(marks, i));
}

uint64_t marks_asm(b_lean_obj_arg marks, size_t i) {
    return mark_mask_asm(load_word(marks, i));
}

size_t first_lane(uint64_t mask) {
    return mask ? __builtin_ctzll(mask) / 8 : 8;
}
