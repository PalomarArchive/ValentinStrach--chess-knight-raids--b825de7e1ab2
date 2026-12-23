/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Walk

/-!
# Eight lists of three replies, and the groups that one line of White can refute
-/

@[expose] public section

namespace KnightRaids

/-- The eight lists: `0` d6, c6, Kd7; `1` g6, Nc6, Nf6; `2` g6, e6, Ke7; `3` c6, Qc7, Kd8; `4` Nh6, Nf5, Nd6; `5` g6, f5, a5; `6` d5, f5, Kf7; `7` e6, Be7, Kf8. -/
def witnesses : List (List Move) :=
  [[mv 51 43, mv 50 42, mv 60 51],
   [mv 54 46, mv 57 42, mv 62 45],
   [mv 54 46, mv 52 44, mv 60 52],
   [mv 50 42, mv 59 50, mv 60 59],
   [mv 62 47, mv 47 37, mv 37 43],
   [mv 54 46, mv 53 37, mv 48 32],
   [mv 51 35, mv 53 37, mv 60 53],
   [mv 52 44, mv 61 52, mv 60 61]]

/-- A single line of White refutes at most the lists of one of these groups. -/
def groups : List (List Nat) :=
  [[2, 4, 5, 6],
   [0, 4, 6],
   [1, 2, 7],
   [0, 4, 5],
   [1, 4, 5],
   [4, 6, 7],
   [1, 5, 6],
   [2, 3],
   [0, 2],
   [1, 3],
   [3, 7]]

def start : List State := witnesses.zipIdx.map fun x => ⟨x.2, initial, x.1⟩

/-- What remains to check after a first move of White. -/
def after (w : Move) : Bool := walk groups 2 (goOn w start) (struck w start)

/-- The first moves of White, part 1 of 4. -/
def first1 : List Move :=
  [mv 6 23, mv 15 23, mv 11 19, mv 15 31, mv 11 27]

/-- The first moves of White, part 2 of 4. -/
def first2 : List Move :=
  [mv 6 21, mv 14 22, mv 10 18, mv 14 30, mv 10 26]

/-- The first moves of White, part 3 of 4. -/
def first3 : List Move :=
  [mv 1 18, mv 13 21, mv 9 17, mv 13 29, mv 9 25]

/-- The first moves of White, part 4 of 4. -/
def first4 : List Move :=
  [mv 1 16, mv 12 20, mv 8 16, mv 12 28, mv 8 24]

/-- The second moves of White, numbered from `10 * k`, ten of them. The computation is cut into
such pieces to limit the memory used by the kernel. -/
def chunk (w : Move) (k : Nat) : Bool :=
  let ss := goOn w start
  (((options ss).drop (10 * k)).take 10).all fun v =>
    walk groups 1 (goOn v ss) (struck v ss ++ struck w start)

/-- There are at most 40 second moves, and the first one alone refutes the lists of one group. -/
def small (w : Move) : Bool :=
  Nat.ble (options (goOn w start)).length 40 && fits groups (struck w start)

theorem after_of_chunks {w : Move} (s : small w = true) (a : chunk w 0 = true)
    (b : chunk w 1 = true) (c : chunk w 2 = true) (d : chunk w 3 = true) : after w = true := by
  rw [small, Bool.and_eq_true] at s
  have len : (options (goOn w start)).length ≤ 40 := Nat.le_of_ble_eq_true s.1
  rw [after, walk, Bool.or_eq_true, Bool.and_eq_true]
  refine .inr ⟨s.2, List.all_eq_true.mpr fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have go : ∀ k, i / 10 = k → chunk w k = true → walk groups 1
      (goOn (options (goOn w start))[i] (goOn w start))
      (struck (options (goOn w start))[i] (goOn w start) ++ struck w start) = true := by
    intro k hk p
    refine List.all_eq_true.mp p _ (List.mem_iff_getElem.mpr ⟨i - 10 * k, ?_, ?_⟩)
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
  have : i / 10 = 0 ∨ i / 10 = 1 ∨ i / 10 = 2 ∨ i / 10 = 3 := by omega
  rcases this with h | h | h | h
  · exact go 0 h a
  · exact go 1 h b
  · exact go 2 h c
  · exact go 3 h d

end KnightRaids
