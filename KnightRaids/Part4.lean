/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Part3

/-! Computation, first moves of White, part 4 of 4. Several minutes.
Part 3 is imported only to avoid computing the four parts at once, which would take too much memory. -/

@[expose] public section

set_option Elab.async false

namespace KnightRaids

theorem c1_16_0 : chunk (mv 1 16) 0 = true := by decide +kernel
theorem c1_16_1 : chunk (mv 1 16) 1 = true := by decide +kernel
theorem c1_16_2 : chunk (mv 1 16) 2 = true := by decide +kernel
theorem c1_16_3 : chunk (mv 1 16) 3 = true := by decide +kernel
theorem a1_16 : after (mv 1 16) = true :=
  after_of_chunks (by decide +kernel) c1_16_0 c1_16_1 c1_16_2 c1_16_3

theorem c12_20_0 : chunk (mv 12 20) 0 = true := by decide +kernel
theorem c12_20_1 : chunk (mv 12 20) 1 = true := by decide +kernel
theorem c12_20_2 : chunk (mv 12 20) 2 = true := by decide +kernel
theorem c12_20_3 : chunk (mv 12 20) 3 = true := by decide +kernel
theorem a12_20 : after (mv 12 20) = true :=
  after_of_chunks (by decide +kernel) c12_20_0 c12_20_1 c12_20_2 c12_20_3

theorem c8_16_0 : chunk (mv 8 16) 0 = true := by decide +kernel
theorem c8_16_1 : chunk (mv 8 16) 1 = true := by decide +kernel
theorem c8_16_2 : chunk (mv 8 16) 2 = true := by decide +kernel
theorem c8_16_3 : chunk (mv 8 16) 3 = true := by decide +kernel
theorem a8_16 : after (mv 8 16) = true :=
  after_of_chunks (by decide +kernel) c8_16_0 c8_16_1 c8_16_2 c8_16_3

theorem c12_28_0 : chunk (mv 12 28) 0 = true := by decide +kernel
theorem c12_28_1 : chunk (mv 12 28) 1 = true := by decide +kernel
theorem c12_28_2 : chunk (mv 12 28) 2 = true := by decide +kernel
theorem c12_28_3 : chunk (mv 12 28) 3 = true := by decide +kernel
theorem a12_28 : after (mv 12 28) = true :=
  after_of_chunks (by decide +kernel) c12_28_0 c12_28_1 c12_28_2 c12_28_3

theorem c8_24_0 : chunk (mv 8 24) 0 = true := by decide +kernel
theorem c8_24_1 : chunk (mv 8 24) 1 = true := by decide +kernel
theorem c8_24_2 : chunk (mv 8 24) 2 = true := by decide +kernel
theorem c8_24_3 : chunk (mv 8 24) 3 = true := by decide +kernel
theorem a8_24 : after (mv 8 24) = true :=
  after_of_chunks (by decide +kernel) c8_24_0 c8_24_1 c8_24_2 c8_24_3

theorem part4 : ∀ w ∈ first4, after w = true := by
  simp only [first4, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact a1_16
  · exact a12_20
  · exact a8_16
  · exact a12_28
  · exact a8_24

end KnightRaids
