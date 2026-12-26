#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t role, term, first, second; } Candidate;

extern uint64_t raft_elect(Candidate *candidate, uint64_t servers);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n < INT64_MAX);
    size_t checks = 0;
    for (uint64_t role = 0; role < 3; ++role)
    for (uint64_t votes = 0; votes <= n; ++votes)
    for (uint64_t term = 0; term < 3; ++term) {
        uint64_t len = term == 2 ? UINT64_MAX - 1 : votes;
        Candidate data = {role, term, votes, len};
        uint64_t enabled = role == 1 && votes*2 > n;
        Candidate expected = enabled ? (Candidate){2, term, len+1, 0} : data;
        uint64_t result = raft_elect(&data, n);
        assert(result == enabled);
        assert(memcmp(&expected, &data, sizeof(data)) == 0);
        ++checks;
    }
    printf("%zu servers, %zu elections\n", n, checks);
}
