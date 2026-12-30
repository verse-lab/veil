/* From Compiled: clang -std=c11 -O2 RecordsTest.c -o /tmp/records && /tmp/records */
#include <assert.h>
#include "Search.c"

/* Start the overflow list with a gap or a second property, then include
   IDs that would match the next path ID if the prefix could resume. */
static Word system_id(size_t i, size_t prefix, int gap) {
    if (i < prefix) return i;
    if (i == prefix) return gap ? prefix + 100 * VEIL_PAGE : prefix - 1;
    if (i == prefix + 1) return i;
    return i % 13;
}

static void check(size_t prefix, int gap) {
    VeilProducts p = {0};
    size_t count = prefix + VEIL_PAGE + 3;
    Word **saved = calloc(count, sizeof(*saved));
    assert(saved);
    for (size_t i = 0; i < count; ++i) {
        Word key[] = {system_id(i, prefix, gap), UINT64_MAX - i, i % 5};
        if (i == prefix) assert(!p.heads.pages && !p.extra.pages);
        assert(!veil_pair_cell(&p, key, &saved[i]));
        VeilCell *cell = (VeilCell *)saved[i];
        assert(!cell->status && !cell->generation && !cell->link);
        assert(cell->id == i && cell->hash == key[2]);
        cell->status = i + 1;
        Word *again;
        assert(!veil_pair_cell(&p, key, &again) && again == saved[i]);
        assert(p.count == i + 1 && p.prefix == (i < prefix ? i + 1 : prefix));
    }
    /* Every pointer, including the first one, survives both page-directory
       growth and the change in representation. Witness lookup uses both directions. */
    for (size_t i = 0; i < count; ++i) {
        Word key[] = {system_id(i, prefix, gap), UINT64_MAX - i, i % 5};
        const VeilPairCell *v = veil_pair_by_id(&p, i);
        assert(v && &v->cell.status == saved[i] && *saved[i] == i + 1);
        assert(veil_find_pair(&p, key[0], key[1]) == v);
        assert(veil_pair_system(&p, v) == key[0] && v->property == key[1]);
        Word *again;
        assert(!veil_pair_cell(&p, key, &again) && again == saved[i]);
        key[2]++;
        assert(veil_pair_cell(&p, key, &again));
    }
    assert(!veil_pair_by_id(&p, count) && !veil_find_pair(&p, 0, 0));
    assert(p.count == count && p.prefix == prefix);
    veil_free_search(&(VeilJob){.products = &p});
    free(saved);
}

int main(void) {
    (void)veil_run_search;
    check(0, 1);
    for (int gap = 0; gap < 2; ++gap) {
        check(VEIL_PAGE - 1, gap);
        check(VEIL_PAGE, gap);
        check(VEIL_PAGE + 1, gap);
        check(64 * VEIL_PAGE + 1, gap);
    }
}
