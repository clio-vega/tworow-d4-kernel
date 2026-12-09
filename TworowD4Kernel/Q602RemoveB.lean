/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602Corner

/-!
# `lem:remove`: one slide removes one corner from every `λ^{(j)}`

Formalisation of Lemma `lem:remove` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`, statement
l.296-301, proof l.303-318.  Context: Katayama-Kakei / Iwao Theorem 2.1,
`arXiv:1803.06251` §2.1 l.200-204 (the `udKP` equation), l.207-218 (the
statistic `F`).  No English source proves that theorem; the proof formalised
here is in-house.

This file closes **items 1 and 2** of the residue list at
`TworowD4Kernel/Q602Remove.lean` l.421-443.  Item 3 of that list (`lem:corner`)
is `TworowD4Kernel.Corner.corner`, closed 2026-12-09 and used here.

## What `eq:B` actually says, and why `B` is local

`eq:B` defines the output tableau of the slide by

* `B(x) = A(x)` for `x` off the hole path;
* `B(p_s) = A(p_{s+1})` for a path cell `p_s`;
* the shape drops the last path cell: `ν' = ν ∖ {p_L}`.

The middle clause looks non-local -- it refers to the *successor along the
path* -- but `p_{s+1} = (stepCell w A p_s).getD p_s` is `pathIter`'s own
defining equation.  So `B(x) = A((stepCell w A x).getD x)` on path cells, a
rule that reads only `x`, and `outTab` below is that rule.  The only global
input left is the predicate "`x` is a path cell", which is `IsPathCell`: a
`decide` over the budgeted prefix `Finset.range (L+1)`, hence `Bool`-valued and
kernel-reducible (`Finset.range`, not `Finset.sort` -- the standing constraint).

`ν'` is `outWidth`: one cell shorter in the row of `p_L`.  That this is a Young
diagram at all is `pathLen_col_succ` -- `p_L` is the last cell of its row,
because the slide stops only when `(r,c+1) ∉ ν`.

## The honest hypothesis list

`remove_mem` needs `Semistandard` for the derived slide, and nothing else that
`lem:corner` did not already need.  `Semistandard` enters through
`PrefixLemma.SlideData.mem_iff_le_sIdx`, i.e. through the *prefix* claim of
`lem:prefix` -- which is where the paper uses it too (l.303-318 cites
`lem:prefix` for exactly this step).
-/

namespace TworowD4Kernel.RemoveB

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove
open TworowD4Kernel.Corner

/-! ### `IsPathCell`, `B` and `ν'`: the constructions of item 1

Explicit `(w, A)` binders, as in `Q602Remove.stepCell`, because these are
*definitions* on a tableau rather than theorems about a fixed one. -/

/-- `[x ∈ {p_0, …, p_L}]`, the predicate "`x` is a cell of the hole path".
`Bool`-valued: a `def : Prop` blocks `decide`.  A `List.range` scan of the
budgeted prefix, so it is structurally recursive and kernel-reducible --
`Finset.sort`/`Nat.find` would not be. -/
def IsPathCell (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ) (x : ℕ × ℕ) : Bool :=
  (List.range (pathLen w A p₀ N + 1)).any fun s => pathIter w A p₀ s == x

/-- **`B` of `eq:B`, as a construction on arbitrary `(w, A, p₀)`** -- item 1 of
the `Q602Remove` l.421 list.  On a path cell the entry slides back from the
successor cell `p_{s+1} = (stepCell w A p_s).getD p_s`, which is `pathIter`'s own
defining equation; off the path nothing moves. -/
def outTab (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ) : ℕ → ℕ → ℕ := fun r c =>
  if IsPathCell w A p₀ N (r, c) then
    A ((stepCell w A (r, c)).getD (r, c)).1 ((stepCell w A (r, c)).getD (r, c)).2
  else A r c

/-- **`ν' = ν ∖ {p_L}`.**  Legitimate as a shape because `p_L` is the last cell
of its row (`pathLen_col_succ`). -/
def outWidth (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ) : ℕ → ℕ := fun r =>
  if r = (pathIter w A p₀ (pathLen w A p₀ N)).1 then w r - 1 else w r

/-! ### The path is injective, by the coordinate sum -/

section Path
variable {p : ℕ → ℕ × ℕ} {L : ℕ}

/-- Each step of a down-or-right path increases `r + c` by exactly one, so the
coordinate sum measures the index.  This is the one fact that makes the hole
path injective, which `lem:remove` needs in order to know that `p_s = p_{s(j)}`
forces `s = s(j)`. -/
theorem path_sum_eq (h : IsPath p L) {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) :
    (p t).1 + (p t).2 = (p s).1 + (p s).2 + (t - s) := by
  induction t with
  | zero =>
      obtain rfl : s = 0 := by omega
      simp
  | succ n ih =>
      rcases Nat.lt_or_ge s (n + 1) with hlt | hge
      · have hn := ih (by omega) (by omega)
        rcases h n (by omega) with h' | h' <;> rw [h'] <;> omega
      · obtain rfl : s = n + 1 := by omega
        simp

/-- **The hole path visits each cell at most once.** -/
theorem path_inj (h : IsPath p L) {s t : ℕ} (hsL : s ≤ L) (htL : t ≤ L)
    (hst : p s = p t) : s = t := by
  rcases Nat.le_total s t with hle | hle
  · have h2 := path_sum_eq h hle htL
    rw [hst] at h2
    omega
  · have h2 := path_sum_eq h hle hsL
    rw [hst] at h2
    omega

end Path

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}
variable (p₀ : ℕ × ℕ) (N : ℕ)

/-! ### `IsPathCell` is what it says -/

theorem isPathCell_pathIter {s : ℕ} (hs : s ≤ pathLen w A p₀ N) :
    IsPathCell w A p₀ N (pathIter w A p₀ s) = true := by
  simp only [IsPathCell, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨s, by omega, rfl⟩

theorem exists_of_isPathCell {x : ℕ × ℕ} (h : IsPathCell w A p₀ N x = true) :
    ∃ s, s ≤ pathLen w A p₀ N ∧ pathIter w A p₀ s = x := by
  simp only [IsPathCell, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, by omega, hx⟩

/-! ### `eq:B`'s two clauses -/

/-- `outTab` read on a cell rather than on a split pair. -/
theorem outTab_eq (x : ℕ × ℕ) :
    outTab w A p₀ N x.1 x.2 =
      if IsPathCell w A p₀ N x then
        A ((stepCell w A x).getD x).1 ((stepCell w A x).getD x).2
      else A x.1 x.2 := by
  unfold outTab
  simp only [Prod.mk.eta]

/-- **`B(p_s) = A(p_{s+1})`**, the middle clause of `eq:B` (l.303-310).  The
proof is that `pathIter`'s defining equation *is* the successor rule. -/
theorem outTab_pathIter {s : ℕ} (hs : s ≤ pathLen w A p₀ N) :
    outTab w A p₀ N (pathIter w A p₀ s).1 (pathIter w A p₀ s).2
      = A (pathIter w A p₀ (s + 1)).1 (pathIter w A p₀ (s + 1)).2 := by
  rw [outTab_eq]
  split_ifs with hc
  · rw [pathIter]
  · exact absurd (isPathCell_pathIter p₀ N hs) (by simp [hc])

/-- **`B(x) = A(x)` off the path**, the first clause of `eq:B`. -/
theorem outTab_off {x : ℕ × ℕ} (h : IsPathCell w A p₀ N x = false) :
    outTab w A p₀ N x.1 x.2 = A x.1 x.2 := by
  rw [outTab_eq]
  split_ifs with hc
  · simp [hc] at h
  · rfl

/-- **`p_L` is the last cell of its row**: "the slide stops only when
`(r,c+1) ∉ ν`" (`Q602Remove.lean` l.425-427), here read off `Complete`.  This is
what makes `ν' = ν ∖ {p_L}` a Young diagram. -/
theorem pathLen_col_succ (hp0 : p₀.2 < w p₀.1) (hC : Complete w A p₀ N) :
    (pathIter w A p₀ (pathLen w A p₀ N)).2 + 1
      = w (pathIter w A p₀ (pathLen w A p₀ N)).1 := by
  have hmem := pathIter_mem (A := A) p₀ hp0 (pathLen w A p₀ N)
  unfold Complete stepCell at hC
  split_ifs at hC <;> first | omega | (exact absurd hC (by simp))

/-! ### Item 2: the index shift `p_s ∈ λ^{(j)}(B) ⟺ s + 1 ≤ s(j)`

This is the displayed chain of equivalences in the proof of `lem:remove`
(l.310-314).  Its three links are: `B(p_s) = A(p_{s+1})` (`outTab_pathIter`,
above); `A(p_{s+1}) ≤ j ⟺ p_{s+1} ∈ λ^{(j)}(A)` (definitional, `def:tab`); and
`p_{s+1} ∈ λ^{(j)}(A) ⟺ s + 1 ≤ s(j)`, which is
`PrefixLemma.SlideData.mem_iff_le_sIdx` applied at `s + 1` -- the already-proved
theorem the `Q602Remove` l.433-435 note names. -/

/-- Membership of a path cell in `λ^{(j)}(A)` is the `SlideData` predicate.  The
bridge between the cell-indexed `cellMem` and the path-indexed `mem`. -/
theorem cellMem_pathIter (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (j s : ℕ) :
    cellMem w A j (pathIter w A p₀ s) = (slideOf w A p₀ N h0 hk).mem j s := by
  have hmem := pathIter_mem (A := A) p₀ hp0 s
  simp [cellMem, SlideData.mem, hmem]

/-- A cell of `ν` other than `p_L` is a cell of `ν' = ν ∖ {p_L}`.  Uses that
`p_L` is last in its row, so deleting it only shortens that one row. -/
theorem lt_outWidth {x : ℕ × ℕ} (hp0 : p₀.2 < w p₀.1) (hC : Complete w A p₀ N)
    (hmem : x.2 < w x.1) (hne : x ≠ pathIter w A p₀ (pathLen w A p₀ N)) :
    x.2 < outWidth w A p₀ N x.1 := by
  unfold outWidth
  split_ifs with h
  · have hL := pathLen_col_succ p₀ N hp0 hC
    have hcol : x.2 ≠ (pathIter w A p₀ (pathLen w A p₀ N)).2 := fun hc =>
      hne (Prod.ext_iff.mpr ⟨h, hc⟩)
    rw [h] at hmem ⊢
    omega
  · exact hmem

/-- **Item 2: `p_s ∈ λ^{(j)}(B) ⟺ s + 1 ≤ s(j)`** for `s < L`. -/
theorem cellMem_outTab_pathIter (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (hss : (slideOf w A p₀ N h0 hk).Semistandard) (j : ℕ)
    {s : ℕ} (hs : s < pathLen w A p₀ N) :
    cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j (pathIter w A p₀ s)
      = decide (s + 1 ≤ (slideOf w A p₀ N h0 hk).sIdx j) := by
  have hne : pathIter w A p₀ s ≠ pathIter w A p₀ (pathLen w A p₀ N) := fun hc =>
    absurd (path_inj (isPath_pathIter (A := A) p₀ N) (le_of_lt hs) (le_refl _) hc) (by omega)
  have hw := lt_outWidth p₀ N hp0 hC (pathIter_mem (A := A) p₀ hp0 s) hne
  have hB := outTab_pathIter p₀ N (le_of_lt hs)
  have hshift := (slideOf w A p₀ N h0 hk).mem_iff_le_sIdx hss j (s := s + 1) (by simpa using hs)
  simp only [cellMem, hw, hB, true_and, decide_eq_decide]
  rw [← decide_eq_true_eq (p := (slideOf w A p₀ N h0 hk).mem j (s + 1) = true)] at hshift
  simp only [SlideData.mem, slideOf_entry, decide_eq_true_eq] at hshift
  exact hshift

/-- `ν'` is one shorter in the row of `p_L`. -/
theorem outWidth_at_pathLen :
    outWidth w A p₀ N (pathIter w A p₀ (pathLen w A p₀ N)).1
      = w (pathIter w A p₀ (pathLen w A p₀ N)).1 - 1 := by
  simp [outWidth]

/-- `p_L ∉ λ^{(j)}(B)`: it is not even a cell of `ν'`.  The parenthesis of
l.316-317 ("`p_L ∉ ν'`, so `p_L ∉ λ^{(j)}(B)` directly"). -/
theorem cellMem_outTab_pathLen (hp0 : p₀.2 < w p₀.1) (hC : Complete w A p₀ N) (j : ℕ) :
    cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j
      (pathIter w A p₀ (pathLen w A p₀ N)) = false := by
  have hL := pathLen_col_succ p₀ N hp0 hC
  simp only [cellMem, decide_eq_false_iff_not, not_and]
  intro hcon
  exfalso
  rw [outWidth_at_pathLen] at hcon
  omega

/-- **`λ^{(j)}(B) = λ^{(j)}(A)` off the hole path**, the first sentence of the
proof of `lem:remove` (l.303-305). -/
theorem cellMem_outTab_off (hp0 : p₀.2 < w p₀.1) (hC : Complete w A p₀ N) (j : ℕ)
    {x : ℕ × ℕ} (h : IsPathCell w A p₀ N x = false) :
    cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j x = cellMem w A j x := by
  have hne : x ≠ pathIter w A p₀ (pathLen w A p₀ N) := by
    intro hc
    subst hc
    simp [isPathCell_pathIter (A := A) p₀ N (le_refl (pathLen w A p₀ N))] at h
  simp only [cellMem, outTab_off p₀ N h, decide_eq_decide]
  by_cases hin : x.2 < w x.1
  · simp [lt_outWidth p₀ N hp0 hC hin hne, hin]
  · have h2 : ¬ x.2 < outWidth w A p₀ N x.1 := by
      unfold outWidth
      split_ifs <;> omega
    simp [hin, h2]

end TworowD4Kernel.RemoveB
