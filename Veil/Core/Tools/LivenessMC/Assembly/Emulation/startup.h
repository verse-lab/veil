/* AArch64 Linux write and exit. The tests need no target libc or sysroot. */
typedef unsigned long Word;
_Static_assert(sizeof(Word) == 8, "expected 64-bit long");

__attribute__((noreturn)) static void finish(Word code, const char *text, Word size) {
    register Word x0 __asm__("x0") = code ? 2 : 1;
    register const char *x1 __asm__("x1") = text;
    register Word x2 __asm__("x2") = size;
    register Word x8 __asm__("x8") = 64;
    __asm__ volatile ("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory");
    x0 = code;
    x8 = 93;
    __asm__ volatile ("svc #0" : : "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}

#define FINISH(code, text) finish(code, text, sizeof(text) - 1)
#define CHECK(expr) do { if (!(expr)) FINISH(1, "failed: " #expr "\n"); } while (0)
