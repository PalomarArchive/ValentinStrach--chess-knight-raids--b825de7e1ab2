/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Witnesses

/-! Computation, first moves of White, part 3 of 4. Several minutes. -/

@[expose] public section

set_option Elab.async false

namespace KnightRaids

theorem c1_18_0 : chunk (mv 1 18) 0 = true := by decide +kernel
theorem c1_18_1 : chunk (mv 1 18) 1 = true := by decide +kernel
theorem c1_18_2 : chunk (mv 1 18) 2 = true := by decide +kernel
theorem c1_18_3 : chunk (mv 1 18) 3 = true := by decide +kernel
theorem a1_18 : after (mv 1 18) = true :=
  after_of_chunks (by decide +kernel) c1_18_0 c1_18_1 c1_18_2 c1_18_3

theorem c13_21_0 : chunk (mv 13 21) 0 = true := by decide +kernel
theorem c13_21_1 : chunk (mv 13 21) 1 = true := by decide +kernel
theorem c13_21_2 : chunk (mv 13 21) 2 = true := by decide +kernel
theorem c13_21_3 : chunk (mv 13 21) 3 = true := by decide +kernel
theorem a13_21 : after (mv 13 21) = true :=
  after_of_chunks (by decide +kernel) c13_21_0 c13_21_1 c13_21_2 c13_21_3

theorem c9_17_0 : chunk (mv 9 17) 0 = true := by decide +kernel
theorem c9_17_1 : chunk (mv 9 17) 1 = true := by decide +kernel
theorem c9_17_2 : chunk (mv 9 17) 2 = true := by decide +kernel
theorem c9_17_3 : chunk (mv 9 17) 3 = true := by decide +kernel
theorem a9_17 : after (mv 9 17) = true :=
  after_of_chunks (by decide +kernel) c9_17_0 c9_17_1 c9_17_2 c9_17_3

theorem c13_29_0 : chunk (mv 13 29) 0 = true := by decide +kernel
theorem c13_29_1 : chunk (mv 13 29) 1 = true := by decide +kernel
theorem c13_29_2 : chunk (mv 13 29) 2 = true := by decide +kernel
theorem c13_29_3 : chunk (mv 13 29) 3 = true := by decide +kernel
theorem a13_29 : after (mv 13 29) = true :=
  after_of_chunks (by decide +kernel) c13_29_0 c13_29_1 c13_29_2 c13_29_3

theorem c9_25_0 : chunk (mv 9 25) 0 = true := by decide +kernel
theorem c9_25_1 : chunk (mv 9 25) 1 = true := by decide +kernel
theorem c9_25_2 : chunk (mv 9 25) 2 = true := by decide +kernel
theorem c9_25_3 : chunk (mv 9 25) 3 = true := by decide +kernel
theorem a9_25 : after (mv 9 25) = true :=
  after_of_chunks (by decide +kernel) c9_25_0 c9_25_1 c9_25_2 c9_25_3

theorem part3 : ∀ w ∈ first3, after w = true := by
  simp only [first3, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact a1_18
  · exact a13_21
  · exact a9_17
  · exact a13_29
  · exact a9_25

end KnightRaids
