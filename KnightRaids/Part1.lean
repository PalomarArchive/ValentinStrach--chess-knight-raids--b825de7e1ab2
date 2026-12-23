/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Witnesses

/-! Computation, first moves of White, part 1 of 4. Several minutes. -/

@[expose] public section

set_option Elab.async false

namespace KnightRaids

theorem c6_23_0 : chunk (mv 6 23) 0 = true := by decide +kernel
theorem c6_23_1 : chunk (mv 6 23) 1 = true := by decide +kernel
theorem c6_23_2 : chunk (mv 6 23) 2 = true := by decide +kernel
theorem c6_23_3 : chunk (mv 6 23) 3 = true := by decide +kernel
theorem a6_23 : after (mv 6 23) = true :=
  after_of_chunks (by decide +kernel) c6_23_0 c6_23_1 c6_23_2 c6_23_3

theorem c15_23_0 : chunk (mv 15 23) 0 = true := by decide +kernel
theorem c15_23_1 : chunk (mv 15 23) 1 = true := by decide +kernel
theorem c15_23_2 : chunk (mv 15 23) 2 = true := by decide +kernel
theorem c15_23_3 : chunk (mv 15 23) 3 = true := by decide +kernel
theorem a15_23 : after (mv 15 23) = true :=
  after_of_chunks (by decide +kernel) c15_23_0 c15_23_1 c15_23_2 c15_23_3

theorem c11_19_0 : chunk (mv 11 19) 0 = true := by decide +kernel
theorem c11_19_1 : chunk (mv 11 19) 1 = true := by decide +kernel
theorem c11_19_2 : chunk (mv 11 19) 2 = true := by decide +kernel
theorem c11_19_3 : chunk (mv 11 19) 3 = true := by decide +kernel
theorem a11_19 : after (mv 11 19) = true :=
  after_of_chunks (by decide +kernel) c11_19_0 c11_19_1 c11_19_2 c11_19_3

theorem c15_31_0 : chunk (mv 15 31) 0 = true := by decide +kernel
theorem c15_31_1 : chunk (mv 15 31) 1 = true := by decide +kernel
theorem c15_31_2 : chunk (mv 15 31) 2 = true := by decide +kernel
theorem c15_31_3 : chunk (mv 15 31) 3 = true := by decide +kernel
theorem a15_31 : after (mv 15 31) = true :=
  after_of_chunks (by decide +kernel) c15_31_0 c15_31_1 c15_31_2 c15_31_3

theorem c11_27_0 : chunk (mv 11 27) 0 = true := by decide +kernel
theorem c11_27_1 : chunk (mv 11 27) 1 = true := by decide +kernel
theorem c11_27_2 : chunk (mv 11 27) 2 = true := by decide +kernel
theorem c11_27_3 : chunk (mv 11 27) 3 = true := by decide +kernel
theorem a11_27 : after (mv 11 27) = true :=
  after_of_chunks (by decide +kernel) c11_27_0 c11_27_1 c11_27_2 c11_27_3

theorem part1 : ∀ w ∈ first1, after w = true := by
  simp only [first1, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact a6_23
  · exact a15_23
  · exact a11_19
  · exact a15_31
  · exact a11_27

end KnightRaids
