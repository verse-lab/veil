#include "Dispatch.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint64_t W;
extern void raft_init(W *dst, W n);

static void fail(const char *error) {
    fprintf(stderr,"%s\n",error);
    exit(2);
}

static W number(const char *text, W bound) {
    char *end;
    errno = 0;
    W value = strtoull(text, &end, 10);
    if (errno || !*text || *text == '-' || *end || value >= bound)
        fail("numeric parameter outside machine range");
    return value;
}

static void *allocate(W bytes) {
    void *p = calloc(1,bytes);
    if (!p) fail("allocation failed");
    return p;
}

// No state parsing, search, or protocol callbacks run in the harness.
int raft_run(int argc, char **argv) {
    if (argc != 6 && argc != 7)
        fail("usage: raft servers maxClientRequests capacity arenaMiB scratchMiB [testFuel]");
    W servers = number(argv[1],1ULL<<37);
    W max = number(argv[2],1ULL<<63);
    W cap = number(argv[3],1ULL<<37);
    W bytes = number(argv[4],1ULL<<26)<<20;
    W scratch_bytes = number(argv[5],1ULL<<26)<<20;
    W initial = (servers+1)*64 + 24;
    if (!servers || !cap || bytes < initial || !scratch_bytes)
        fail("empty server domain or insufficient storage");
    W buckets = 1;
    while (buckets < cap) buckets *= 2;
    W *queue = allocate(8*(cap+1));
    W *markers = allocate(8*(cap+1));
    LaceTable table = {allocate(8*buckets),8*(buckets-1),allocate(8*(cap+1)),8,8*(cap+1)};
    uint8_t *arena = allocate(bytes);
    uint8_t *scratch = allocate(scratch_bytes);
    W model[256] = {servers,max,(uintptr_t)scratch,(uintptr_t)(scratch+scratch_bytes)};
    LaceRuntime runtime = {.table=&table,.candidate=(LaceSnapshot *)(arena+initial),
                           .remaining=bytes-initial,.model=model};
    markers[0] = (uintptr_t)&runtime;
    LaceSnapshot *root = (LaceSnapshot *)arena;
    struct timespec begin,end;
    clock_gettime(CLOCK_MONOTONIC, &begin);
    root->bytes = initial-24;
    raft_init(root->data,servers);
    W key = lace_intern(&table,root);
    if (key != 8) fail("initial state insertion failed");
    W fuel = argc == 7 ? number(argv[6],UINT64_MAX) : UINT64_MAX;
    LaceResult result = lace(fuel,queue+1,markers,&key,1);
    clock_gettime(CLOCK_MONOTONIC, &end);
    double seconds = end.tv_sec-begin.tv_sec+(end.tv_nsec-begin.tv_nsec)*1e-9;
    W count = table.next_key/8-1;
    if (runtime.overflow || (argc == 6 && !result.code)) {
        fprintf(stderr,"after %" PRIu64 " states and %" PRIu64 " bytes, ",count,bytes-runtime.remaining);
        fail("storage or index limit exhausted");
    }
    if (result.code == 1 || result.bad) fail("Raft invariant or assertion failed");
    if (result.code && result.code != count+2) fail("Lace and interner counts disagree");
    if (argc == 7) {
        printf("run %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",servers,max,fuel,count);
        for (W i=1;i<=count;++i) {
            const LaceSnapshot *item = table.by_key[i];
            for (W j=0;j<item->bytes/8;++j)
                printf("%s%" PRIu64,j ? " " : "",item->data[j]);
            putchar('\n');
        }
    } else printf("Raft %" PRIu64 " servers, MaxClientRequests %" PRIu64 ": %" PRIu64
           " states, %" PRIu64 " bytes, %.6f s\n",servers,max,count,bytes-runtime.remaining,seconds);
    free(scratch);
    free(arena);
    free(table.by_key);
    free(table.heads);
    free(markers);
    free(queue);
    return 0;
}
