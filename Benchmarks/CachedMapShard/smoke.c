// Freestanding Linux test for both calling conventions.
typedef unsigned long long Word;
extern Word cache_slot(Word);
#if defined(__aarch64__)
// A caller can keep the multiplier in a register across probes.
extern Word cache_slot_asm(Word, Word);
#else
extern Word cache_slot_asm(Word);
#endif

static int check(Word h) {
    Word expected = cache_slot(h);
    if (expected >= 65536) return 1;
#if defined(__aarch64__)
    Word actual = cache_slot_asm(h, 0x9e3779b97f4a7c15ULL);
#else
    Word actual = cache_slot_asm(h);
#endif
    return expected == actual ? 0 : 2;
}

int main(void) {
    if (check(0) || check(~0ULL)) return 3;
    for (unsigned i = 0; i < 64; ++i)
        if (check(1ULL << i) || check(~(1ULL << i))) return 4;
    Word x = 1;
    for (unsigned i = 0; i < 1000000; ++i) {
        x = x * 6364136223846793005ULL + 1;
        int rc = check(x);
        if (rc) return rc;
    }
    return 0;
}
