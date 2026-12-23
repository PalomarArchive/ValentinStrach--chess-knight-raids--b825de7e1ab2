/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Raids
public import KnightRaids.Part1
public import KnightRaids.Part2
public import KnightRaids.Part3
public import KnightRaids.Part4

/-!
# Three lines of White never suffice
-/

@[expose] public section

namespace KnightRaids

/-- The opening moves examined are all the legal ones. -/
theorem options_start : (options start).all
    ((first1 ++ first2 ++ first3 ++ first4).contains ·) = true := by decide +kernel

theorem walk_start : walk groups 3 start [] = true := by
  rw [walk, Bool.or_eq_true, Bool.and_eq_true]
  refine .inr ⟨by decide, List.all_eq_true.mpr fun w hw => ?_⟩
  rw [List.append_nil]
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp options_start w hw)
  have all : ∀ v ∈ first1 ++ first2 ++ first3 ++ first4, after v = true := by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with ((hv | hv) | hv) | hv
    · exact part1 v hv
    · exact part2 v hv
    · exact part3 v hv
    · exact part4 v hv
  exact all w mem

/-- A single line of White, of any length, refutes at most the lists of one group. -/
theorem one_line (ws : List Move) : ∃ g ∈ groups, ∀ i, ∀ ms, witnesses[i]? = some ms →
    refutes initial ws ms = true → i ∈ g := by
  obtain ⟨g, hg, -, h⟩ := walk_sound walk_start ws
  refine ⟨g, hg, fun i ms e r => h ⟨i, initial, ms⟩ ?_ r⟩
  rw [start, List.mem_map]
  refine ⟨(ms, i), ?_, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?]
  exact e

/-- No three groups contain all the numbers from 0 to 7. -/
theorem three_groups : ∀ a ∈ groups, ∀ b ∈ groups, ∀ c ∈ groups,
    ∃ i, i < 8 ∧ i ∉ a ∧ i ∉ b ∧ i ∉ c := by
  have : groups.all (fun a => groups.all fun b => groups.all fun c =>
      (List.range 8).any fun i => !a.contains i && !b.contains i && !c.contains i) = true := by
    decide +kernel
  intro a ha b hb c hc
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp this a ha) b hb) c hc
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨i, List.mem_range.mp hi, h.1.1, h.1.2, h.2⟩

/-- For any three lines of White there is a list of three replies that none of them refutes. -/
theorem three_lines (a b c : List Move) : ∃ ms : List Move, ms.length = 3 ∧
    refutes initial a ms = false ∧ refutes initial b ms = false ∧ refutes initial c ms = false := by
  obtain ⟨ga, ma, ha⟩ := one_line a
  obtain ⟨gb, mb, hb⟩ := one_line b
  obtain ⟨gc, mc, hc⟩ := one_line c
  obtain ⟨i, lt, na, nb, nc⟩ := three_groups ga ma gb mb gc mc
  have len : ∀ i, i < 8 → ∃ ms, witnesses[i]? = some ms ∧ ms.length = 3 := by
    have : (List.range 8).all (fun i => (witnesses[i]?.map List.length) == some 3) = true := by
      decide +kernel
    intro i hi
    have := List.all_eq_true.mp this i (List.mem_range.mpr hi)
    cases e : witnesses[i]? with
    | none => rw [e] at this; contradiction
    | some ms => rw [e] at this; exact ⟨ms, rfl, by simpa using this⟩
  obtain ⟨ms, e, l⟩ := len i lt
  refine ⟨ms, l, ?_, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr fun r => na (ha i ms e r)
  · exact Bool.eq_false_iff.mpr fun r => nb (hb i ms e r)
  · exact Bool.eq_false_iff.mpr fun r => nc (hc i ms e r)

/-- **Four is the minimum.** If every list of three replies is refuted by one of the lines of a
family, the family has at least four lines. The lines are arbitrary: any pieces, any length. -/
theorem four_le_of_refutes_all (lines : List (List Move))
    (h : ∀ ms : List Move, ms.length = 3 → ∃ r ∈ lines, refutes initial r ms = true) :
    4 ≤ lines.length := by
  refine Nat.le_of_not_lt fun lt => ?_
  -- Complete the family with empty lines, which refute nothing.
  obtain ⟨a, b, c, sub⟩ : ∃ a b c : List Move, ∀ r ∈ lines, r = a ∨ r = b ∨ r = c := by
    match lines, lt with
    | [], _ => exact ⟨[], [], [], by simp⟩
    | [a], _ => exact ⟨a, a, a, by simp⟩
    | [a, b], _ => exact ⟨a, b, b, by simp⟩
    | [a, b, c], _ => exact ⟨a, b, c, by simp⟩
  obtain ⟨ms, len, na, nb, nc⟩ := three_lines a b c
  obtain ⟨r, hr, ref⟩ := h ms len
  rcases sub r hr with rfl | rfl | rfl
  · rw [na] at ref; contradiction
  · rw [nb] at ref; contradiction
  · rw [nc] at ref; contradiction

end KnightRaids
