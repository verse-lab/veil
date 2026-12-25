// The scalar function represented by the Clight AST in Clight.lean.
unsigned long long mark_mask(unsigned long long x) {
    unsigned long long y = x ^ 0xfefefefefefefefeULL;
    return ((y & 0x7f7f7f7f7f7f7f7fULL) + 0x0101010101010101ULL)
        & y & 0x8080808080808080ULL;
}
