#define _POSIX_C_SOURCE 200809L
#include "engine.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void usage(void) {
    fprintf(stderr, "usage: lace MODEL [--fuel N] [--workers N]\nmodels:");
    for (size_t i = 0; i < model_count; i++) fprintf(stderr, " %s", models[i].name);
    fputc('\n', stderr);
    exit(2);
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) {
        perror("clock_gettime");
        exit(1);
    }
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void print_trace(const LaceResult *r) {
    printf(",\"initial_index\":%" PRIu64 ",\"states\":[", r->trace[0].index);
    for (size_t i = 0; i < r->trace_len; i++)
        printf("%s%" PRIu32, i ? "," : "", r->trace[i].state);
    printf("],\"labels\":[");
    for (size_t i = 1; i < r->trace_len; i++)
        printf("%s%" PRIu32, i > 1 ? "," : "", r->trace[i].label);
    printf("],\"indices\":[");
    for (size_t i = 1; i < r->trace_len; i++)
        printf("%s%" PRIu64, i > 1 ? "," : "", r->trace[i].index);
    printf("]");
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 6 || (argc & 1)) usage();
    uint64_t fuel = UINT64_MAX;
    unsigned workers = 1;
    bool seen_fuel = false, seen_workers = false;
    for (int i = 2; i < argc; i += 2) {
        const char *arg = argv[i+1];
        if (*arg < '0' || *arg > '9') usage();
        char *end;
        errno = 0;
        uint64_t n = strtoull(arg, &end, 10);
        if (errno || *end) usage();
        if (!strcmp(argv[i], "--fuel") && !seen_fuel) {
            seen_fuel = true;
            fuel = n;
        } else if (!strcmp(argv[i], "--workers") && !seen_workers && n && n <= 255) {
            seen_workers = true;
            workers = n;
        } else usage();
    }
    const Model *model = NULL;
    for (size_t i = 0; i < model_count; i++)
        if (!strcmp(argv[1], models[i].name)) model = &models[i];
    if (!model) usage();

    LaceResult r;
    uint64_t start = now();
    const char *error = lace_search(model, fuel, workers, &r);
    uint64_t elapsed = now() - start;
    if (error) {
        fprintf(stderr, "%s: %s\n", model->name, error);
        return 1;
    }
    printf("{\"verdict\":%" PRIu32 ",\"visited\":%" PRIu64 ",\"steps\":%" PRIu64
           ",\"edges\":%" PRIu64 ",\"duplicates\":%" PRIu64 ",\"self_loops\":%" PRIu64
           ",\"ns\":%" PRIu64, r.verdict, r.visited, r.steps, r.edges, r.duplicates,
           r.self_loops, elapsed);
    if (r.failed) printf(",\"failed\":%" PRIu32, r.failed);
    if (r.verdict == 6) printf(",\"error\":%" PRId64, r.error);
    if (r.trace_len) print_trace(&r);
    puts("}");
    free(r.trace);
    return 0;
}
