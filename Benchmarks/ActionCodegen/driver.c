#if defined(VALIDATE)
#ifndef TEST_LEAVES
#define TEST_LEAVES
#endif
#else
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#endif
#include "model.h"

typedef unsigned long long Word;
#define DISABLED (~0ULL)

#ifdef VALIDATE
/* The assembly wrapper embeds the Lean oracle's little-endian records. */
/* graph_end may be unaligned if the record stream was truncated. */
extern const Word graph[], graph_end[] __attribute__((aligned(1)));
extern void expand_c(Word x, Word *out);

int main(void) {
  Word begin = (__UINTPTR_TYPE__)graph, end = (__UINTPTR_TYPE__)graph_end;
  if (end < begin || (end - begin) % sizeof(Word)) return 1;
  Word bytes = end - begin;
  Word words = bytes / sizeof(Word), pos = 0;
  Word out[RULES], c[RULES];
  for (Word i = 0; i < STATES; ++i) {
    Word x = pack(i);
    if (words - pos < 2 || graph[pos++] != x) return 2;
    Word left = graph[pos++];
    /* A valid state uses at most 63 bits. Neither poison is DISABLED. */
    for (unsigned j = 0; j < RULES; ++j) {
      out[j] = 1ULL << 63;
      c[j] = (1ULL << 63) + 1;
    }
    expand(x, out);
    expand_c(x, c);
    for (unsigned j = 0; j < RULES; ++j) {
      Word y = out[j];
      if (y != c[j] || y != leaves[j](x)) return 3;
      if (y == DISABLED) continue;
      if (!left || words - pos < 2) return 4;
      if (graph[pos++] != rule_label[j] || graph[pos++] != y) return 5;
      --left;
    }
    if (left) return 6;
  }
  return pos == words ? 0 : 7;
}

#else
static Word now_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(1);
  return (Word)t.tv_sec * 1000000000ULL + t.tv_nsec;
}

static Word sweep(const Word *inputs) {
  Word edges = 0, out[RULES];
  for (Word i = 0; i < STATES; ++i) {
    expand(inputs[i], out);
    for (unsigned j = 0; j < RULES; ++j) edges += out[j] != DISABLED;
  }
  return edges;
}

int main(int argc, char **argv) {
  if (argc != 2 || argv[1][0] < '0' || argv[1][0] > '9') return 1;
  char *end;
  errno = 0;
  Word reps = strtoull(argv[1], &end, 10);
  if (errno || *end || !reps || STATES > SIZE_MAX / sizeof(Word)) return 1;
  Word *inputs = malloc(STATES * sizeof(Word));
  if (!inputs) return 1;
  for (Word i = 0; i < STATES; ++i) inputs[i] = pack(i);
  Word expected = sweep(inputs);
  if (expected > ULLONG_MAX / reps) {
    free(inputs);
    return 1;
  }
  Word edges = 0, start = now_ns();
  for (Word r = 0; r < reps; ++r) edges += sweep(inputs);
  Word elapsed = now_ns() - start;
  free(inputs);
  if (edges != reps * expected) return 1;
  printf("%llu %llu\n", elapsed, edges);
  return 0;
}
#endif
