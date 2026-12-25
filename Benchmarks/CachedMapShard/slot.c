// The function represented by the Clight AST in Clight.lean.
unsigned long long cache_slot(unsigned long long h) {
    return (h * 0x9e3779b97f4a7c15ULL) >> 48;
}
