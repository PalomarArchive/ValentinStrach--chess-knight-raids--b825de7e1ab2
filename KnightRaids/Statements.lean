/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Rules

/-!
# Lists of moves fixed before the game, and lines of White that refute them
-/

@[expose] public section

namespace KnightRaids

/-- `ms` is a list of replies fixed in advance, and `p` a position where the opponent is to move.
The list is *safe* if each reply is legal at its turn, whatever legal moves the opponent plays. -/
def Safe : Position → List Move → Prop
  | _, [] => True
  | p, m :: ms => ∀ w, legal p w = true →
      legal (play p w) m = true ∧ Safe (play (play p w) m) ms

/-- The line `ws`, itself fixed in advance, refutes the list `ms`: played against it, all moves
are legal on both sides up to a move of `ws` after which the next move of `ms` is illegal. -/
def refutes : Position → List Move → List Move → Bool
  | p, w :: ws, m :: ms =>
      legal p w && (!legal (play p w) m || refutes (play (play p w) m) ws ms)
  | _, _, _ => false

/-- A move given by its two squares, as in `mv 1 18` for b1–c3. -/
def mv (a b : Nat) : Move := ⟨a, b, 0⟩

/-- The four raids: Nc3–Nd5–Nf6, Na3–Nb5–Nd6, Nf3–Nd4–Ne6 and Nf3–Ne5–Nc6. -/
def raids : List (List Move) :=
  [[mv 1 18, mv 18 35, mv 35 45],
   [mv 1 16, mv 16 33, mv 33 43],
   [mv 6 21, mv 21 27, mv 27 44],
   [mv 6 21, mv 21 36, mv 36 42]]

end KnightRaids
