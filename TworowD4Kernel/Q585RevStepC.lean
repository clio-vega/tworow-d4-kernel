/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RevStepC5

/-!
# Q585 (INV): Lemma rev (c), assembled

Paper: `projects/proofs/2026-12-03-Q585-INV.tex`, Lemma `lem:rev`(c). The 24 per-configuration pieces are in
`Q585RevStepC0`–`C4`. `rev_all` packages (a)–(d).
-/

namespace Q585RevStep

open Q597G1 Q597Cells Q597Hex

theorem tableAt_sane : good.all selfIn = true := by
  apply all_of_singletons
  intro i hi
  rw [good_count.1] at hi
  interval_cases i
  exacts [ts_0, ts_1, ts_2, ts_3, ts_4, ts_5, ts_6, ts_7, ts_8, ts_9, ts_10, ts_11, ts_12, ts_13, ts_14, ts_15, ts_16, ts_17, ts_18, ts_19, ts_20, ts_21, ts_22, ts_23]

/-- **Lemma rev (c)**, 24/24. -/
theorem rev_c : good.all (partC star) = true := by
  apply all_of_singletons
  intro i hi
  rw [good_count.1] at hi
  interval_cases i
  exacts [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23]

/-! ### Lesion for (c): the opposite quarter turn fails (c) on every configuration (paper: 24/24) -/

theorem lesion_c_all : good.all (!partC lesion ·) = true := by
  apply all_of_singletons
  intro i hi
  rw [good_count.1] at hi
  interval_cases i
  exacts [lc_0, lc_1, lc_2, lc_3, lc_4, lc_5, lc_6, lc_7, lc_8, lc_9, lc_10, lc_11, lc_12, lc_13, lc_14, lc_15, lc_16, lc_17, lc_18, lc_19, lc_20, lc_21, lc_22, lc_23]


/-- **Lemma rev (a)–(d)** over the generated list. -/
theorem rev_all : ∀ g ∈ good, partA star g = true ∧ partB g = true ∧ partC star g = true ∧
    (classA g = true → partD g = true) := by
  intro g hg
  obtain ⟨ha, hb, hd⟩ := rev_abd g hg
  exact ⟨ha, hb, List.all_eq_true.1 rev_c g hg, hd⟩

/-! ### Lesion for (c): drop the (S2) across-edge cut

`Q585RevStepC5` (`nc_i`): a compatible x-rule competitor survives in the 12 configurations
0,4,5,7,9,11,12,14,15,19,20,22, which are the load-bearing ones of the paper. Without the cut, (c) fails. -/

theorem lesion_cut_fails : ¬ (good.all (partCnoCut star) = true) := by
  intro h
  have h0 := nc_0
  have hl := good_count.1
  revert h h0 hl
  generalize good = L
  intro h h0 hl
  cases L with
  | nil => simp at hl
  | cons g t =>
    simp only [List.all_cons, Bool.and_eq_true, partCnoCut, List.isEmpty_iff] at h
    simp [partCnoCut, h.1] at h0

end Q585RevStep

#print axioms Q585RevStep.rev_all
#print axioms Q585RevStep.rev_c
#print axioms Q585RevStep.lesion_c_all
#print axioms Q585RevStep.lesion_cut_fails
