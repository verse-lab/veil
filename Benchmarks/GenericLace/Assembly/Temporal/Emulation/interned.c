#include "startup.h"

typedef struct {
    Word expected, pattern, calls, seen;
    int deep;
} Context;

extern Word lasso_next(Word key, Word cursor);
extern Word lasso_label(Word key, Word query);
extern Word lasso_mix(Word acc, Word bits, Word mask);
extern Word lasso_dfs(Context *ctx, Word request);

static Context *active;
static Word requests, exits;

/* Called through the generated DFS assembly bridge. Each pair of bits
   scripts one answer. A zero tail ensures every script terminates. */
Word veil_lasso_handler(Context *ctx, Word request) {
    Word sp;
    __asm__ volatile ("mov %0, sp" : "=r"(sp));
    CHECK(sp % 16 == 0);
    CHECK(ctx == active && request == ctx->expected);
    CHECK(request != 5 && request != 6);
    CHECK(++ctx->calls <= 100001);
    if (request < 5)
        ctx->seen |= 1UL << request;
    Word answer = ctx->pattern & 3;
    ctx->pattern >>= 2;
    if (answer == 3)
        answer = ~0UL;
    if (ctx->deep)
        answer = ctx->calls <= 100000 && request == 0;

    switch (request) {
        case 0: ctx->expected = !answer ? 5 : answer == 1 ? 1 : 4; break;
        case 1: ctx->expected = !answer ? 0 : answer == 1 ? 2 : 3; break;
        case 3: ctx->expected = 0; break;
        default: ctx->expected = answer ? 6 : 0; break;
    }
    /* The bridge must restore the request even if the callee overwrites X1. */
    __asm__ volatile ("mov x1,#77\nmov x2,#88\nmov x3,#99" : : : "x1", "x2", "x3");
    return answer;
}

static void check_dfs(Word initial, Word pattern, int deep) {
    Context ctx = {.expected = initial, .pattern = pattern, .deep = deep};
    active = &ctx;
    Word result = lasso_dfs(&ctx, initial);
    CHECK(ctx.expected == 5 || ctx.expected == 6);
    CHECK(result == ctx.expected - 5);
    CHECK(!deep || ctx.calls == 100001);
    requests |= ctx.seen;
    exits |= 1UL << result;
}

static void check_callbacks(Word key, Word index) {
#if ROTOR
    Word next = index == 0 ? key ^ 1 : 0;
    Word label = index == 0 ? key % 2 : index == 2 && key % 4 == 3;
#else
    Word next = index == 0 ? key ^ 1 : index == 1 ? key + 2 : 0;
    Word label = index == 0 ? 1 + 4 * (key % 2) : index == 1 ? key : key % 2;
#endif
    CHECK(lasso_next(key, index) == next);
    CHECK(lasso_label(key, index) == label);
}

static void check_mix(Word x, Word y, Word mask) {
    Word expected = (x & y & mask) | ((x | y) & ~mask);
    CHECK(lasso_mix(x, y, mask) == expected);
}

static Word sample(void) {
    static Word seed = 0x9e3779b97f4a7c15UL;
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

void _start(void) {
    for (Word key = 0; key < 8; ++key) {
        for (Word i = 0; i < 8; ++i)
            check_callbacks(key, i);
        check_callbacks(key, ~0UL);
        check_callbacks(key, 1UL << 63);
    }
    for (Word n = 0; n < 128; ++n) {
        Word key = sample();
        for (Word i = 0; i < 3; ++i)
            check_callbacks(key, i);
        check_callbacks(key, sample());
    }
    check_mix(10, 5, 3);
    check_mix(~0UL, 0, 1UL << 63);
    for (Word width = 0; width <= 64; ++width) {
        Word mask = width == 64 ? ~0UL : (1UL << width) - 1;
        for (Word n = 0; n < 128; ++n) {
            Word x = sample(), y = sample();
            check_mix(x, y, mask);
            check_mix(x, y, sample());
        }
    }
    for (Word req = 0; req <= 8; ++req)
        for (Word script = 0; script < 256; ++script)
            check_dfs(req == 8 ? ~0UL : req, script, 0);
    check_dfs(0, 0, 1);
    CHECK(requests == 31 && exits == 3);
    FINISH(0, "ok\n");
}
