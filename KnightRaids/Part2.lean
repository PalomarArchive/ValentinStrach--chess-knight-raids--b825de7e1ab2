/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Part1

/-! Computation, first moves of White, part 2 of 4. Several minutes.
Part 1 is imported only to avoid computing the four parts at once, which would take too much memory. -/

@[expose] public section

set_option Elab.async false

namespace KnightRaids

theorem c6_21_0 : chunk (mv 6 21) 0 = true := by decide +kernel
theorem c6_21_1 : chunk (mv 6 21) 1 = true := by decide +kernel
theorem c6_21_2 : chunk (mv 6 21) 2 = true := by decide +kernel
theorem c6_21_3 : chunk (mv 6 21) 3 = true := by decide +kernel
theorem a6_21 : after (mv 6 21) = true :=
  after_of_chunks (by decide +kernel) c6_21_0 c6_21_1 c6_21_2 c6_21_3

theorem c14_22_0 : chunk (mv 14 22) 0 = true := by decide +kernel
theorem c14_22_1 : chunk (mv 14 22) 1 = true := by decide +kernel
theorem c14_22_2 : chunk (mv 14 22) 2 = true := by decide +kernel
theorem c14_22_3 : chunk (mv 14 22) 3 = true := by decide +kernel
theorem a14_22 : after (mv 14 22) = true :=
  after_of_chunks (by decide +kernel) c14_22_0 c14_22_1 c14_22_2 c14_22_3

theorem c10_18_0 : chunk (mv 10 18) 0 = true := by decide +kernel
theorem c10_18_1 : chunk (mv 10 18) 1 = true := by decide +kernel
theorem c10_18_2 : chunk (mv 10 18) 2 = true := by decide +kernel
theorem c10_18_3 : chunk (mv 10 18) 3 = true := by decide +kernel
theorem a10_18 : after (mv 10 18) = true :=
  after_of_chunks (by decide +kernel) c10_18_0 c10_18_1 c10_18_2 c10_18_3

theorem c14_30_0 : chunk (mv 14 30) 0 = true := by decide +kernel
theorem c14_30_1 : chunk (mv 14 30) 1 = true := by decide +kernel
theorem c14_30_2 : chunk (mv 14 30) 2 = true := by decide +kernel
theorem c14_30_3 : chunk (mv 14 30) 3 = true := by decide +kernel
theorem a14_30 : after (mv 14 30) = true :=
  after_of_chunks (by decide +kernel) c14_30_0 c14_30_1 c14_30_2 c14_30_3

theorem c10_26_0 : chunk (mv 10 26) 0 = true := by decide +kernel
theorem c10_26_1 : chunk (mv 10 26) 1 = true := by decide +kernel
theorem c10_26_2 : chunk (mv 10 26) 2 = true := by decide +kernel
theorem c10_26_3 : chunk (mv 10 26) 3 = true := by decide +kernel
theorem a10_26 : after (mv 10 26) = true :=
  after_of_chunks (by decide +kernel) c10_26_0 c10_26_1 c10_26_2 c10_26_3

theorem part2 : ∀ w ∈ first2, after w = true := by
  simp only [first2, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact a6_21
  · exact a14_22
  · exact a10_18
  · exact a14_30
  · exact a10_26

end KnightRaids
