raft_vote:
  eor x5, x0, #1
  cbnz x5, vote_disabled
  str x2, [x1]
