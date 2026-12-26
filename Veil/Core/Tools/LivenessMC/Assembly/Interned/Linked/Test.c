/* One ELF, five independently callable test suites. */
#include <string.h>

int test_pass(int, char **);
int test_search(int, char **);
int test_path(int, char **);
int test_branches(void);
int test_cross(int, char **);

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (!strcmp(argv[1], "pass")) return test_pass(argc - 1, argv + 1);
    if (!strcmp(argv[1], "search")) return test_search(argc - 1, argv + 1);
    if (!strcmp(argv[1], "path")) return test_path(argc - 1, argv + 1);
    if (!strcmp(argv[1], "branches")) return test_branches();
    if (!strcmp(argv[1], "cross")) return test_cross(argc - 1, argv + 1);
    return 2;
}
