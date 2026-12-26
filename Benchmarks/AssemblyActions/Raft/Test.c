#include <assert.h>
#include <stdlib.h>

extern void test_raft_local(size_t);
extern void test_raft_packets(size_t);
extern void test_raft_append(size_t);
extern void test_raft_elect(size_t);
extern void test_raft_vote(size_t);
extern void test_raft_replicate(size_t);
extern void test_raft_commit(size_t);
extern void test_raft_receive(size_t);
extern void test_raft_validate(size_t);
extern void test_raft_init(size_t);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    test_raft_local(n);
    test_raft_packets(n);
    test_raft_append(n);
    test_raft_elect(n);
    test_raft_vote(n);
    test_raft_replicate(n);
    test_raft_commit(n);
    test_raft_receive(n);
    test_raft_validate(n);
    test_raft_init(n);
}
