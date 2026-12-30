#ifndef VEIL_ASSEMBLY_PAXOS_EXPAND_H
#define VEIL_ASSEMBLY_PAXOS_EXPAND_H
#include <stdint.h>

typedef uint64_t Word;
typedef struct { Word tag, ballot, acc, prior, value; } Msg;
typedef struct { Word acc, maximum, prior, value; } Slot;
typedef struct { Word key, member; } MemberBit;
typedef struct Choice { const struct Choice *next; Word item; } Choice;
typedef struct Membership { const struct Membership *next; const MemberBit *bits; } Membership;
typedef struct Label {
  const struct Label *next;
  union { Word ballot; const Slot *acceptor; };
  Word kind;  // 1a = 1, 2a = 2, 1b = 3, 2b = 4
} Label;
typedef struct {
  const Msg *messages, *end;
  Word count, acceptors;
  const Label *labels;
  const Choice *values;
  // Each array has 'acceptors' entries. All selections list the same
  // acceptor keys in the same order. Quorum membership uses those positions.
  const Membership *quorums, *selections;
} Model;

extern Msg *paxos_expand(const Model *, Msg *);
#endif
