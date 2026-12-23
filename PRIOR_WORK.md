# Prior work and what was searched (23 December 2026)

- **Bo Cowgill, `bocowgill/chess-delayed-information`** (commit fa4030f, 22 December 2026, Lean 4 with Mathlib, registered as PALOMAR-2026-12-23-000048). Defines lists fixed in advance and play with one move of delay, and proves the sharp bounds 2 and 3 for Black, with several refinements. We read `research-note.md`, `novelty-audit.md` and the file of certificates `DelayFixedRoot.lean`, and rebuilt the project: the build of `Solution` and his audit script succeed, with the three standard axioms only.
  - His upper bound for fixed lists intersects the legal replies along several White histories, chosen according to the prefix of the list. For the initial position we count 18 maximal White lines, most of them after 1.e4.
  - One of our raids, Nf3–Ne5–Nc6, is one of these lines, and the prefix Nc3–Nd5 occurs too.
  - We found there no family of lines valid for all lists at once with a count, no statement about the least number of lines, and nothing on Chess960.
- The question of moves fixed in advance is older. Cowgill cites discussions on Chess Stack Exchange (questions 15241, 41581 and 47257), a 2015 chess.com thread on "premove chess" and the literature on games with delayed information. We did not read all of these ourselves. Question [15241](https://chess.stackexchange.com/questions/15241) (2016), on premoves in the ending of queen against king, already separates a list fixed at once from moves chosen one at a time.
- An undated [Lichess thread](https://lichess.org/forum/general-chess-discussion/challenge-longest-survival-sequence) asks how long a list of White moves announced to Black can survive. A participant states, without proof, that more than three moves are impossible.
- Web searches on 23 December 2026 for the four raids, for a least number of White lines, and for lists of blind moves in Chess960: nothing found.

An unsuccessful search is not proof of novelty, and forum discussions are hard to search. We do not claim priority.
