# Four knight raids: a short certificate that no three blind chess moves are always legal

Valentin Strach (Progresser en maths). Version of 23 December 2026. Not peer reviewed.

## 1. The question

Black writes a list of moves before the game. White then plays any legal moves, and the moves of the list are executed in order, whatever White does. Black never sees anything. The list is **safe** if each of its moves is legal when its turn comes, against every legal play of White. Only legality matters: nothing is said about good moves.

How long can a safe list be? Bo Cowgill proved in Lean in December 2026 that the answer is two [1]. **That theorem is his.** His upper bound is a certificate in the form of a tree: along the list, common legal replies are intersected over several histories of White, chosen according to the moves already written. We ask how small and how uniform a certificate can be.

A **line** is a finite sequence of White moves fixed in advance. A line **refutes** a list if, when the two are played against each other, all moves are legal up to a White move after which the next move of the list is illegal. A list is unsafe exactly when some line refutes it.

## 2. Results

**Theorem 1.** Every list of three Black moves is refuted by at least one of these four lines:

| | line | the knight arrives |
|---|---|---|
| raid 1 | Nc3, Nd5, Nf6 | on f6, with check |
| raid 2 | Na3, Nb5, Nd6 | on d6, with check |
| raid 3 | Nf3, Nd4, Ne6 | on e6 |
| raid 4 | Nf3, Ne5, Nc6 | on c6 |

**Theorem 2.** Four is the least possible number. For any three lines of White, with any pieces and of any length, there is a list of three moves that none of them refutes.

**Theorem 3 (Chess960).** Take the 960 starting arrays, the same for both sides.
(a) In every array, no list of three moves is safe.
(b) A safe list of two moves exists in 948 arrays. The other twelve are exactly the arrays with White's queen on a1, bishop on b1 and king on g1, and their mirror images.
(c) The least number of lines that refute every list of three moves is 3 in 52 arrays, 4 in 539 (including the usual one), 5 in 350 and 6 in 19.

Status: Theorems 1 and 2 are proved in Lean 4. Theorem 1 also has the proof by hand of section 3. Theorem 3 is a computation checked with a second, separately written program; the failure of the twelve arrays in (b) has the proof by hand of section 5. Nothing in Theorem 3 is formalised.

## 3. Proof of Theorem 1

Suppose that a list *m*₁, *m*₂, *m*₃ is refuted by none of the four raids. The first move is a pawn move or a knight move, since nothing else is legal in the initial position. White's raids can always be played as long as the knight has not been captured: the squares they use are never occupied by a White piece, and two Black moves cannot give check to the White king.

**The king does not move at move 2.** After a single other move, the king could only go to d7, e7 or f7, where a pawn has just left. At that time the knight stands on d5 in raid 1 and attacks e7, and stands on e5 in raid 4 and attacks d7 and f7. The move would be illegal against one of these raids.

**Captures at move 2.** After White's second move the knight stands on d5, b5, d4 or e5 according to the raid. A pawn captures only diagonally, so a pawn capture on one of these squares is illegal against the raids that leave the square empty (White has made no pawn move, so there is no en passant). Among the pieces, only a knight can reach one of these four squares in two moves: with one pawn move, a bishop reaches b7, a6, d7, e6, f5, g4, h3, e7, d6, c5, b4, a3, g7 or h6, the queen reaches c7, b6, a5, d7, d6, e7, f6, g5 or h4, or stays on the d-file behind its own pawn, and a rook stays on its file. This leaves three lists beginning with Nf6, Nxd5; Nc6, Nxd4; or Nc6, Nxe5.

**General case: no capture at move 2.** The king is on e8 and the four raids arrive.

- Against raid 1, *m*₃ must answer the check of the knight on f6. A knight check cannot be blocked, so *m*₃ captures on f6 or moves the king.
- Against raid 2, in the same way, *m*₃ captures on d6 or moves the king.
- One move cannot capture both on f6 and on d6. So *m*₃ is a king move from e8, to d7, f7, d8, f8 or e7. (Castling is impossible in check.)
- The knight on f6 attacks d7, the knight on d6 attacks f7, the knight on e6 attacks d8 and f8, and the knight on c6 attacks e7.

Each king move is thus illegal against one of the raids.

**The three remaining lists.** Only knights have moved, so the king is surrounded by its own pieces on d7, e7, f7, d8 and f8 and has no move.

- After Nc6, Nxd4 or Nc6, Nxe5, raids 1 and 2 arrive, and *m*₃ would have to capture both on f6 and on d6.
- After Nf6, Nxd5, raid 2 arrives, and *m*₃ must capture on d6. The knight on d5 cannot, the queen and the bishop are blocked by d7 and e7, so a pawn captures diagonally. This is illegal against raid 3, where d6 is empty. ∎

## 4. Proof of Theorem 2

Consider these eight lists:

| | list | | list |
|---|---|---|---|
| 0 | d6, c6, Kd7 | 4 | Nh6, Nf5, Nd6 |
| 1 | g6, Nc6, Nf6 | 5 | g6, f5, a5 |
| 2 | g6, e6, Ke7 | 6 | d5, f5, Kf7 |
| 3 | c6, Qc7, Kd8 | 7 | e6, Be7, Kf8 |

Following every line of White against the eight lists shows that the lists refuted by one line always lie in one of eleven groups: {2,4,5,6}, {0,4,6}, {1,2,7}, {0,4,5}, {1,4,5}, {4,6,7}, {1,5,6}, {2,3}, {0,2}, {1,3}, {3,7}. No three of these groups contain all of 0, …, 7. So three lines leave at least one of the eight lists unrefuted, and Theorem 1 shows that four are enough. ∎

A line longer than three moves refutes no more lists of length three than its first three moves, so the search is finite. In Lean it is evaluated by the kernel. `code/minimum.py` repeats it with python-chess: the eight lists are refuted by 284, 15, 290, 16, 116, 231, 268 and 23 shortest lines, 1103 different lines in all.

The minimum does not say that the family is unique. Bishop and queen lines can replace some raids, for example Nc3–Nd5–Nf6, Nc3–Nb5–Nd6, Nf3–Ne5–Nc6 and e3–Qf3–Qxf7. What is special about the raids is that they need no capture and give a proof by hand.

## 5. Chess960

Castling follows the Chess960 rules. A castling move and a king move are different entries of a list, even when their squares coincide.

**The twelve arrays.** Let White have Q a1, B b1, K g1, and Black the mirror Q a8, B b8, K g8. (There are six such arrays: h1 is a rook, the second bishop is on c1 or e1, and the other rook is on one of the three remaining squares left of the king.) We show that the four lines

> c4, Bxh7+   b4, Qxg7+   b4, Qxh8+   a4, Qa2

refute every list of two moves *m*₁, *m*₂.

- *If m₁ blocks the diagonal a1–g7* (f6, e5 or a knight on f6): against c4, Bxh7+, the move *m*₂ captures on h7 or moves the king to f7 (g7, f8 and h8 are occupied by Black pieces). Against a4, Qa2, the pawn is still on h7, so the capture is illegal, and the queen attacks f7, so the king move is illegal.
- *If m₁ blocks the diagonal b1–h7* (f5, g6 or a knight on g6): against b4, Qxg7+, or Qg7+ after g6, the move *m*₂ captures the queen on g7, since she attacks all the squares around the king. After f5 or Ng6 the pawn is still on g7 against a4, Qa2, so that move is illegal. After g6 it is illegal against b4, Qxh8+, where the queen on h8 attacks g7 and still gives check.
- *Otherwise*, *m*₂ must again capture on g7 against b4, Qxg7+. If the pawn is still on g7 against a4, Qa2, this is illegal. If *m*₁ = g5, it is illegal against b4, Qxh8+ as before. ∎

That a safe list of two moves exists in each of the other 948 arrays is a computation.

**Computation.** For each array, `code/search960.js` finds a smallest family of lines that refutes every list of three moves, together with a short set of witness lists that no smaller family refutes. The 960 certificates are in `data/chess960_certificates.jsonl`. `code/check960.py` checks both halves of each certificate with python-chess, and the safe lists of two moves are counted twice, by `code/count960.js` with the engine of the search and by `code/count960.py` with python-chess, with the same results (`data/chess960_two_moves.txt`: from 0 to 230, 116 on average, 173 for the usual array).

| least number of lines | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| arrays | 52 | 539 | 350 | 19 |

The 19 arrays that need six lines, White's back rank read from a1 to h1: NNBRQKRB, BNRNKQRB, NBBRNKQR, NRBBNKQR, NRQKNBBR, NRQKNRBB, NBBRQKRN, NRBBQKRN, BRNBNKQR, RNBNKQRB, RBBNQKRN, RNBBQKRN, BBRNKQRN, RBBNKQRN, BRQKNBNR, RQKNBNRB, BRQKNRNB, RQKNBBRN, RQKNRBBN. We have no explanation for this list.

**The same four raids.** The raids of Theorem 1 need knights on b1 and g1, which leaves 36 arrays. They refute every list of three moves in exactly ten of these: those with the king on e1 and the queen not on a1 (`code/raids960.py`).

## 6. Lean

`Challenge.lean` contains the rules, the definitions `Safe` and `refutes`, and the four statements:

- `four_raids`: Theorem 1;
- `safe_length_le_two`: a safe list has at most two moves;
- `two_safe`: the list e6, Qe7 is safe;
- `four_le_of_refutes_all`: Theorem 2, for lines of any length.

No Mathlib is needed. The rules cover movement, captures, double pawn steps, en passant, promotion, castling and king safety. Draw rules are absent since they never change the legality of a move. Finite computations are evaluated by the kernel with `decide +kernel`; `native_decide` is not used. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

The rules in Lean were compared with python-chess by counting move sequences: 397 positions, 574,436 sequences, no difference (`code/check_rules.py`). This is a test, not a proof.

## 7. Prior work and contributions

Details in [PRIOR_WORK.md](PRIOR_WORK.md).

- **Bo Cowgill** (with Codex, OpenAI): the question in this form, the sharp bound of two, its Lean proof, and the analogous results with one move of delay [1]. One of our four raids, Nf3–Ne5–Nc6, and the beginning Nc3–Nd5 of another already occur among the White histories of his certificate. We found no fixed family of four lines there, no minimality statement and no proof by hand. We rebuilt his Lean project without error.
- **This work**: the family of four raids and its proof by hand, the minimality of four, the Chess960 results, their programs and their Lean code. Valentin Strach directed the work and asked for the minimum, Chess960 and the formalisation. Claude Opus 5.6 (Anthropic) found the raids and wrote the proofs, the programs, the Lean code and this note.
- **Codex** (OpenAI, model GPT-6.3 Astra), at the request of Valentin Strach, found independently three counts that also appear here: 173 safe lists of two moves, 227 after 1.e4, and a single safe list of three moves after 1.e4 (e6, Qe7, Kd8), already in Cowgill's work. It did not examine Theorems 1 to 3.
- No mathematician outside the project has reviewed this note.

We found the certificate by four lines, its minimality and the Chess960 results nowhere else. An unsuccessful search is not proof of novelty, and we do not claim priority.

## References

1. B. Cowgill, *Chess under delayed information*, Lean 4 development, December 2026, https://github.com/bocowgill/chess-delayed-information (commit fa4030f), registered as PALOMAR-2026-12-23-000048.
2. N. Fiekas, *python-chess*, https://github.com/niklasf/python-chess.
