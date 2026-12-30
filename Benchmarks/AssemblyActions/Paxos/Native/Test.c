#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

typedef uint64_t Word;
typedef struct { Word tag, ballot, acc, prior, value; } Msg;
typedef struct { Word acc, maximum, prior, value; } Slot;
extern Msg *paxos_responses(const Msg *, Word, const Slot *, Msg *, Word);

extern Msg *paxos_request(const Msg *, Word, Word, Word, Word, Msg *);

typedef struct { Word acc, selected, required; } Member;
typedef struct { const Msg *in, *end; const Member *members; Word count, ballot, value; } Query;
extern Word paxos_allowed(const Query *);

// Reference checks quorum coverage and the original existential ballot condition.
static Word reference(const Query *q) {
  Word high = 0;
  for (Word i = 0; i < q->count; ++i) {
    Member a = q->members[i];
    int found = 0;
    for (const Msg *m = q->in; m < q->end; ++m)
      if (a.selected && m->acc == a.acc && m->tag == 3 && m->ballot == q->ballot) {
        found = 1;
        if (high < m->prior) high = m->prior;
      }
    if (!found && a.required) return 0;
  }
  if (!high) return 1;
  if (q->ballot <= high) return 0;
  for (const Msg *m = q->in; m < q->end; ++m)
    for (Word i = 0; i < q->count; ++i)
      if (q->members[i].selected && m->acc == q->members[i].acc && m->tag == 3 &&
          m->ballot == q->ballot && m->prior == high && m->value == q->value) return 1;
  return 0;
}

static void proposals(void) {
  Msg msgs[] = {{3, 5, 0, 3, 42}, {3, 5, 1, 4, 17}, {3, 5, 2, 4, 42}, {3, 5, 2, 2, 13},
                {3, 5, 2, 0, 0}, {3, 5, 1, 5, 42}, {2, 5, 0, 0, 42}, {3, 7, 0, 4, 13}};
  for (Word selected = 0; selected < 8; ++selected)
    for (Word required = 0; required < 8; ++required) {
      Member a[3];
      for (Word i = 0; i < 3; ++i) a[i] = (Member){i, (selected >> i) & 1, (required >> i) & 1};
      for (Word n = 0; n <= sizeof(msgs) / sizeof(*msgs); ++n)
        for (Word v = 13; v <= 42; ++v) {
          Query q = {msgs, msgs+n, a, 3, 5, v};
          assert(paxos_allowed(&q) == reference(&q));
        }
    }
  Member many[131];
  for (Word i = 0; i < 131; ++i) many[i] = (Member){i, i % 2, i == 1};
  Query q = {msgs, msgs+3, many, 131, 5, 17};
  assert(paxos_allowed(&q) == 1);
  many[130].required = 1;
  assert(paxos_allowed(&q) == 0);
}

static void requests(const Msg *in, Word n) {
  for (Word tag = 1; tag <= 2; ++tag) {
    const Word ballots[] = {0, 1, 2, n / 2, n / 3, n + 1, INT64_MAX};
    for (size_t j = 0; j < sizeof(ballots) / sizeof(*ballots); ++j) {
      Word b = ballots[j], v = tag == 1 ? 0 : 77;
      int fresh = b != 0;
      for (Word i = 0; i < n; ++i)
        if (in[i].tag == tag && in[i].ballot == b) fresh = 0;
      Msg out = {9, 8, 7, 6, 5};
      Msg expected = fresh ? (Msg){tag, b, 0, 0, v} : out;
      assert(paxos_request(in, n, tag, b, v, &out) == &out + fresh);
      assert(!memcmp(&out, &expected, sizeof(Msg)));
    }
  }
}

static void responses(Word n) {
  Msg *in = calloc(n + 1, sizeof(Msg));
  Msg *out = malloc((n + 1) * sizeof(Msg));
  assert(in && out);
  for (Word i = 0; i < n; ++i)
    in[i] = (Msg){(i % 4) + 1, i / 2, i, 0, i * 31 + 1};
  for (Word t = 0; t < 2; ++t) {
    for (Word phase = 1; phase <= 2; ++phase) {
      Slot slot = {n + 1, t ? n / 4 : 0, 7, UINT64_MAX};
      memset(out, 0xa5, (n + 1) * sizeof(Msg));
      Msg *end = paxos_responses(in, n, &slot, out, phase);
      Msg *p = out;
      for (Word i = 0; i < n; ++i) {
        Msg m = in[i];
        if (m.tag != phase || m.ballot < slot.maximum + (phase == 1)) continue;
        Msg expected = {phase + 2, m.ballot, slot.acc, phase == 1 ? slot.prior : 0,
                        phase == 1 ? slot.value : m.value};
        assert(!memcmp(p++, &expected, sizeof(Msg)));
      }
      assert(p == end);
      while (p <= out + n) assert((p++)->tag == UINT64_C(0xa5a5a5a5a5a5a5a5));
    }
  }
  requests(in, n);
  free(out);
  free(in);
}

int main(void) {
  proposals();
  const size_t sizes[] = {0, 1, 2, 15, 16, 33, 99, 1024, 65539};
  for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) responses(sizes[i]);
  puts("Paxos action tests passed");
  return 0;
}
