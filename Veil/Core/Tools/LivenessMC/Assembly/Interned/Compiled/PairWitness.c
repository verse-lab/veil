/* Only reached on a hit. Witness.c indexes its BFS slots by the search's
   private cell numbers. Translate just the requested vertices using the
   cells retained by the search, without building another product table. */
static VeilPairCell *veil_pair_by_id(const VeilProducts *p, Word id) {
    if (id >= p->count) return NULL;
    VeilPairCell *page = p->cells.pages[id / VEIL_PAGE];
    return &page[id % VEIL_PAGE];
}

typedef struct {
    const VeilJob *source;
    Word *words;
    size_t capacity;
} VeilPairPath;

static int veil_pair_reserve(VeilPairPath *p, size_t n) {
    if (n <= p->capacity) return 1;
    if (n > PTRDIFF_MAX / sizeof(Word)) return 0;
    Word *words = realloc(p->words, n * sizeof(Word));
    if (!words) return 0;
    p->words = words;
    p->capacity = n;
    return 1;
}

static int veil_pair_query(void *ctx, const Word *req, size_t n,
                           const Word **data, size_t *len) {
    VeilPairPath *p = ctx;
    const VeilJob *job = p->source;
    if (!n || !req) return 0;
    Word kind = req[0];
    /* Each request consists of a header, cell numbers and, only for
       validation, a trailing flag distinguishing loop from stem edges. */
    size_t header = 1, keys;
    switch (kind) {
    case 1:
        if (n < 5 || n - 4 != job->sccLen) return 0;
        header = 3;
        keys = n - header;
        break;
    case 2:
    case 3:
        if (n != 2) return 0;
        keys = 1;
        break;
    case 4:
        if (n != 4 || req[3] > 1) return 0;
        keys = 2;
        break;
    default:
        return 0;
    }
    if (n > SIZE_MAX - keys || !veil_pair_reserve(p, n + keys)) return 0;
    memcpy(p->words, req, header * sizeof(Word));
    for (size_t i = 0; i < keys; ++i) {
        const VeilPairCell *v = veil_pair_by_id(job->products, req[header + i]);
        if (!v) return 0;
        p->words[header + 2*i] = v->system;
        p->words[header + 2*i + 1] = v->property;
    }
    if (kind == 4) p->words[5] = req[3];
    const Word *row;
    size_t size;
    if (!job->query(job->ctx, p->words, n + keys, &row, &size) ||
        (size && !row) || size > PTRDIFF_MAX / sizeof(Word)) return 0;
    if (kind == 4) {
        *data = row;
        *len = size;
        return size == 5;
    }

    /* Component order starts with the mark count. Cycle edges carry
       two mark words. An ambient edge can lead outside the searched
       product, in which case there is no corresponding BFS slot. */
    size_t start = kind == 1 ? 1 : 0;
    size_t stride = kind == 2 ? 4 : 2;
    if (size < start || (size - start) % stride) return 0;
    size_t count = (size - start) / stride;
    if (kind == 1 && count != job->sccLen) return 0;
    if (!veil_pair_reserve(p, size - count)) return 0;
    if (kind == 1) p->words[0] = row[0];
    size_t out = start;
    for (size_t i = start; i < size; i += stride) {
        const VeilPairCell *v = veil_find_pair(job->products, row[i], row[i + 1]);
        if (!v) {
            if (kind == 3) continue;
            return 0;
        }
        p->words[out++] = v->cell.id;
        if (kind == 2) {
            p->words[out++] = row[i + 2];
            p->words[out++] = row[i + 3];
        }
    }
    *data = p->words;
    *len = out;
    return 1;
}

static const char *veil_pair_witness(VeilJob *job) {
    if (!job->products || !job->query || !job->roots || !job->numRoots ||
        job->numRoots > PTRDIFF_MAX / (3 * sizeof(Word))) return veil_path_bad_id;
    VeilPairPath path = {.source = job};
    VeilJob dense = *job;
    dense.products = NULL;
    dense.ctx = &path;
    dense.query = veil_pair_query;
    dense.roots = malloc(2 * job->numRoots * sizeof(Word));
    if (!dense.roots) return veil_path_space;
    for (size_t i = 0; i < job->numRoots; ++i) {
        const Word *r = job->roots + 3*i;
        const VeilPairCell *v = veil_find_pair(job->products, r[0], r[1]);
        if (!v) { free(dense.roots); return veil_path_bad_id; }
        dense.roots[2*i] = v->cell.id;
        dense.roots[2*i + 1] = r[2];
    }
    const char *err = veil_witness(&dense);
    /* A recheck can replace and free the original stem even if a later
       query fails. Always transfer ownership back to the caller. */
    job->stem = dense.stem;
    job->stemLen = dense.stemLen;
    job->loop = dense.loop;
    job->loopLen = dense.loopLen;
    free(dense.roots);
    free(path.words);
    return err;
}
