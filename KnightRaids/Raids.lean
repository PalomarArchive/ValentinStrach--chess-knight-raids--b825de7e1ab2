/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Moves

/-!
# Four raids refute every list of three replies

The computation follows the four lines at the same time. A list which none of them refutes must
start with a reply legal after the first move of every line, and so on.
-/

@[expose] public section

namespace KnightRaids

/-- Play the next move of each line, when it is legal. -/
def advance (ss : List (Position × List Move)) : List (Position × List Move) :=
  ss.filterMap fun s => match s.2 with
    | [] => none
    | w :: ws => cond (legal s.1 w) (some (play s.1 w, ws)) none

/-- Every list of `n` replies is refuted by one of the lines, each taken from its position. -/
def allRefuted : Nat → List (Position × List Move) → Bool
  | 0, _ => false
  | n + 1, ss =>
    match advance ss with
    | [] => false
    | s :: rest => (moves s.1).all fun m =>
        !(rest.all fun t => legal t.1 m) ||
          allRefuted n ((s :: rest).map fun t => (play t.1 m, t.2))

theorem allRefuted_sound : ∀ {n : Nat} {ss : List (Position × List Move)} {ms : List Move},
    allRefuted n ss = true → ms.length = n → ∃ s ∈ ss, refutes s.1 s.2 ms = true
  | 0, _, _, h, _ => by simp [allRefuted] at h
  | n + 1, ss, [], _, len => by simp at len
  | n + 1, ss, m :: ms, h, len => by
    have len : ms.length = n := by simpa using len
    -- A state reached by its line comes from one of the given states.
    have back : ∀ t ∈ advance ss, (legal t.1 m = false ∨ refutes (play t.1 m) t.2 ms = true) →
        ∃ s ∈ ss, refutes s.1 s.2 (m :: ms) = true := by
      intro t ht hyp
      rw [advance, List.mem_filterMap] at ht
      obtain ⟨⟨p, ws⟩, hs, e⟩ := ht
      refine ⟨_, hs, ?_⟩
      cases ws with
      | nil => simp at e
      | cons w ws =>
        cases l : legal p w with
        | false => simp [l] at e
        | true =>
          simp only [l, Bool.cond_true, Option.some.injEq] at e
          subst e
          rcases hyp with a | a <;> simp [refutes, l, a]
    rw [allRefuted] at h
    split at h
    · contradiction
    · next s rest eq =>
      rw [eq] at back
      by_cases all : ∀ t ∈ s :: rest, legal t.1 m = true
      · have := List.all_eq_true.mp h m (mem_moves (all s List.mem_cons_self))
        have r : (rest.all fun t => legal t.1 m) = true :=
          List.all_eq_true.mpr fun t ht => all t (List.mem_cons_of_mem _ ht)
        rw [r, Bool.not_true, Bool.false_or] at this
        obtain ⟨t, ht, ref⟩ := allRefuted_sound this len
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact back u hu (.inr ref)
      · simp only [Classical.not_forall] at all
        obtain ⟨t, ht, no⟩ := all
        exact back t ht (.inl (by simpa using no))

theorem raids_check : allRefuted 3 (raids.map fun r => (initial, r)) = true := by
  decide +kernel

/-- **Four raids.** Every list of three replies is refuted by one of the four raids. -/
theorem four_raids (ms : List Move) (len : ms.length = 3) :
    ∃ r ∈ raids, refutes initial r ms = true := by
  obtain ⟨s, hs, h⟩ := allRefuted_sound raids_check len
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact ⟨r, hr, h⟩

theorem not_safe_of_refutes : ∀ {p : Position} {ws ms : List Move},
    refutes p ws ms = true → ¬ Safe p ms
  | _, [], _, h => by simp [refutes] at h
  | _, _ :: _, [], h => by simp [refutes] at h
  | p, w :: ws, m :: ms, h => by
    simp only [refutes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    intro safe
    have := safe w h.1
    rcases h.2 with no | next
    · rw [this.1] at no; contradiction
    · exact not_safe_of_refutes next this.2

theorem safe_take : ∀ {p : Position} {ms : List Move} (n : Nat), Safe p ms → Safe p (ms.take n)
  | _, [], n, _ => by simp [Safe]
  | _, _ :: _, 0, _ => by simp [Safe]
  | _, _ :: _, n + 1, h => fun w l => ⟨(h w l).1, safe_take n (h w l).2⟩

/-- No safe list has more than two replies. -/
theorem safe_length_le_two (ms : List Move) (h : Safe initial ms) : ms.length ≤ 2 := by
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨r, _, ref⟩ := four_raids (ms.take 3) (by simp; omega)
  exact not_safe_of_refutes ref (safe_take 3 h)

/-- Check that a list is safe by trying all moves of the opponent. -/
def isSafe : Position → List Move → Bool
  | _, [] => true
  | p, m :: ms => (moves p).all fun w =>
      legal (play p w) m && isSafe (play (play p w) m) ms

theorem isSafe_sound : ∀ {p : Position} {ms : List Move}, isSafe p ms = true → Safe p ms
  | _, [], _ => trivial
  | p, m :: ms, h => fun w l => by
    have := List.all_eq_true.mp h w (mem_moves l)
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, isSafe_sound this.2⟩

/-- The list e7–e6, Qd8–e7 is safe. -/
theorem two_safe : Safe initial [mv 52 44, mv 59 52] := isSafe_sound (by decide +kernel)

end KnightRaids
