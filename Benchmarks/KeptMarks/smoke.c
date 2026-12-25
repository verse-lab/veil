// Freestanding Linux test so the same driver runs under qemu-aarch64 without a sysroot.
typedef unsigned long long Word;
extern Word mark_mask(Word);
extern Word mark_mask_asm(Word);

static int check(Word x) {
    Word expected = 0;
    for (unsigned i = 0; i < 64; i += 8)
        if (((x >> i) & 255) == 1) expected |= 128ULL << i;
    if (mark_mask(x) != expected) return 1;
    if (mark_mask_asm(x) != expected) return 2;
    return 0;
}

int main(void) {
    for (unsigned i = 0; i < 256; ++i) {
        Word x = 0;
        for (unsigned j = 0; j < 8; ++j)
            x |= (Word)((i >> j) & 1) << (8 * j);
        int rc = check(x);
        if (rc) return rc;
    }
    Word x = 1;
    for (unsigned i = 0; i < 1000000; ++i) {
        x = x * 6364136223846793005ULL + 1;
        int rc = check(x);
        if (rc) return rc;
    }
    return 0;
}
