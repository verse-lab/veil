#ifndef VEIL_LASSO_API
#define VEIL_LASSO_API

/* leanc ships a minimal sysroot on Linux. */
#if __has_include(<stdlib.h>)
#include <stdlib.h>
#else
extern void *malloc(size_t);
extern void *calloc(size_t, size_t);
extern void *realloc(void *, size_t);
extern void free(void *);
#endif
#if __has_include(<string.h>)
#include <string.h>
#else
extern void *memcpy(void *, const void *, size_t);
#endif

typedef struct VeilProducts VeilProducts;

/* A paired pruning job uses (dense system ID, property state) as its key.
   Other jobs supply dense IDs. Only the adapter creates native pointers.
   One callback result lives until the next request.
   The callback returns 1 for success, 0 to propagate an IO error. */
typedef struct {
    Word mode, markCount, cycleMask, optionCount, groupCount, allOptions;
    const Word *spec;
    size_t specWords;
    Word *roots; /* key followed by the scrambled product hash */
    size_t numRoots;
    void *ctx;
    int (*query)(void *, const Word *, size_t, const Word **, size_t *);

    Word count;
    int found;
    Word *stem, *loop, *scc;
    size_t stemLen, loopLen, sccLen;
    Word committed, selected;
    size_t vertices;
    Word first;
    VeilProducts *products; /* optional, initially empty, owned by caller */
} VeilJob;
#endif
