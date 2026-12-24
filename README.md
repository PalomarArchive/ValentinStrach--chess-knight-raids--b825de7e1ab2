# Four knight raids against three blind chess moves

Black writes a list of moves before the game, White plays anything, and the list is executed blindly. How many moves can be guaranteed **legal**? Bo Cowgill proved in Lean in December 2026 that the answer is two ([chess-delayed-information](https://github.com/bocowgill/chess-delayed-information)). That theorem is his. This repository gives a short certificate for the upper bound and studies its size.

1. **Four lines suffice** (proof by hand and in Lean 4). Every list of three Black moves becomes illegal against at least one of these raids:
   Nc3–Nd5–Nf6, Na3–Nb5–Nd6, Nf3–Nd4–Ne6, Nf3–Ne5–Nc6.
2. **Three lines never suffice** (Lean 4), whatever the pieces used and however long the lines.
3. **Chess960** (computation, checked with a second program): three moves are never safe; two are in 948 arrays, and the other twelve are exactly those with queen a1, bishop b1, king g1, and their mirror images; the least number of lines refuting all lists of three moves is 3, 4, 5 or 6 (52, 539, 350 and 19 arrays).

The full text, with proofs, limits and contributions, is in **[NOTE.md](NOTE.md)**. Earlier work: [PRIOR_WORK.md](PRIOR_WORK.md). Preprint: [alphaXiv 2612.four-knight-raids](https://www.alphaxiv.org/abs/2612.four-knight-raids). Archived version 1.0.0: [10.5281/zenodo.25575197](https://doi.org/10.5281/zenodo.25575197). Not peer reviewed.

## Lean

```
lake build
```

Lean 4.36.0, no Mathlib. `Challenge.lean` holds the definitions and statements, `Solution.lean` imports the proofs. The build takes 20 to 60 minutes, almost all of it for the computations of `Part1.lean` to `Part4.lean`, and up to 10 GB of memory (two parts at a time). Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`.

| file | content |
|---|---|
| `KnightRaids/Rules.lean` | rules of chess, up to the legality of a move |
| `KnightRaids/Statements.lean` | `Safe`, `refutes`, the four raids |
| `KnightRaids/Moves.lean` | a complete list of the legal moves |
| `KnightRaids/Raids.lean` | `four_raids`, `safe_length_le_two`, `two_safe` |
| `KnightRaids/Walk.lean`, `Witnesses.lean`, `Part1.lean` to `Part4.lean` | which lists one line can refute together |
| `KnightRaids/Minimum.lean` | `four_le_of_refutes_all` |

## Programs and data

Python 3 with `pip install chess==1.11.2`, and Node.js for the searches.

| command | result |
|---|---|
| `python3 code/counts.py` | the four raids checked on all lists; 173 safe lists of two moves; 227 and 1 after 1.e4 |
| `python3 code/minimum.py` | the minimum of four, by a second method |
| `lake build perft && python3 code/check_rules.py` | rules in Lean against python-chess |
| `node code/search960.js out` | least number of lines for each Chess960 array (about 2 hours of computing) |
| `python3 code/check960.py data/chess960_certificates.jsonl` | independent check of the 960 certificates (about 1 hour) |
| `python3 code/count960.py` | safe lists of two moves in each array |
| `node code/count960.js` | the same counts with the other engine (about 3 minutes) |
| `python3 code/raids960.py` | arrays where the same four raids suffice |
| `python3 code/twelve.py` | the twelve arrays without a safe list of two moves |

`code/rules.js` and `code/chess960.js` are a separate rules engine (comments partly in French), used for the search and for one of the two counts of safe lists.

## Contributions

Directed by Valentin Strach. The searches, programs, proofs, Lean code and text were produced by Claude Opus 5.6 (Anthropic) under his direction. Codex (OpenAI, model GPT-6.3 Astra), at the request of Valentin Strach, found independently three of the counts (173 safe lists of two moves, 227 after 1.e4, one safe list of three moves after 1.e4); it did not examine the theorems. Article in French, with an interactive board: https://progresser-en-maths.com/echecs-coups-a-l-aveugle/
