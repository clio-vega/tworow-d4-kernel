/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# LR2, case `y_{p-1} < w_{q-1}`: the conjugate-index forcing step

This module formalises the **partition/conjugate index skeleton** of the second case of
`\lem{LR2}` in `projects/proofs/2026-12-06-Q585-betaQ-switching.tex` (statement l.189,
the relevant paragraph of the proof l.204-210), with `\lem{conf}` (l.156, *route
confinement*) supplying its route bound as a hypothesis.

## What the paper argues

`T` is a tableau of shape `α`; the cell added by the row insertion `T ← a` and the cell
added by the column insertion `z → T` are the same cell `h = (p, q)`, so `α_p = q`. The
column-bumping route of `z` is `(r_0,0), …, (r_{q-1},q-1)` followed by `(p,q)`, and
`\lem{conf}` gives `r_{q-1} ≥ p`. In the case `y_{p-1} < w_{q-1}` the paper needs
`α_{p+1} = q`, and argues it by contradiction:

> Suppose `α_{p+1} < q` (so `q ≥ 1`). Then `(p+1,q−1) ∉ α` while `(p,q−1) ∈ α`, i.e.
> `α'_{q−1} = p+1`, so `r_{q−1} ≤ α'_{q−1} − 1 = p`; with `\lem{conf}` this forces
> `r_{q−1} = p` and hence `w_{q−1} = T(p,q−1) ≤ y_{p−1}`, contradicting `y_{p−1} < w_{q−1}`.

Three index shifts (`q−1`, `p+1`, `−1`) and one conjugate transposition, in four lines of
prose. That is what is checked here.

## Scope — what is **not** formalised

Everything about *entries*. The tableau content of LR2 —

* "column insertion only lowers entries along its route",
* "`y_{p-1}` is `≥` every entry of row `p` of `T`",
* the identification `w_{q−1} = T(p, q−1)`, and hence
* the step from `r_{q-1} = p` to the contradiction with `y_{p-1} < w_{q-1}`

— is **hypothesis here, not theorem**. The entries enter the formal statements only
through `hne : r ≠ p`, which is the *conclusion* of that excluded-by-entries argument.
So a green build of this file is evidence about the index arithmetic of LR2 and about
nothing else; in particular it is not evidence about the insertion lemmas, nor about the
parent claim `betaQ-equals-switch-of-betaCM`.

## Dictionary

`α'_j`, the `j`-th part of the conjugate partition, is `α.colLen j`: Mathlib's
`YoungDiagram.mem_iff_lt_colLen` says `(i,j) ∈ α ↔ i < α.colLen j`, which is exactly
`α'_j = #{i : (i,j) ∈ α}` for a lower set. Partitions are **not** re-encoded as sorted
lists; the antitonicity of `rowLen`/`colLen` comes free from `YoungDiagram.isLowerSet`.

## A finding: the paper's side condition `q ≥ 1` is redundant

The paper's "(so `q ≥ 1`)" is a genuine consequence of `α_{p+1} < q`, not an extra
assumption, and the `q = 0` parenthetical of the paper
("if `q = 0` then `α_{p+1} ≤ α_p = q = 0` already") is subsumed: `lr2_route_row_eq` and
`lr2_alpha_succ` below are proved with **no** hypothesis `1 ≤ q`. See
`hq_is_redundant_route` / `hq_is_redundant_succ`.
-/

namespace TworowD4Kernel

namespace LR2

open YoungDiagram

/-! ### Two small `colLen` / `ofRowLens` utilities -/

/-- Pin a column length by one membership and one non-membership. For a lower set that is
all that is needed: `(n,j) ∉ α` bounds `α'_j` above and `(n-1,j) ∈ α` bounds it below. -/
theorem colLen_eq_of {α : YoungDiagram} {j n : ℕ}
    (hin : n = 0 ∨ (n - 1, j) ∈ α) (hout : (n, j) ∉ α) : α.colLen j = n := by
  have hle : α.colLen j ≤ n := by
    by_contra h
    exact hout (mem_iff_lt_colLen.mpr (by omega))
  rcases hin with rfl | hin
  · omega
  · have := mem_iff_lt_colLen.mp hin
    omega

/-- `rowLen_ofRowLens` with the index as a bare `ℕ` plus a bound, which is how the
witnesses below want it. -/
theorem rowLen_ofRowLens' {w : List ℕ} {hw : w.SortedGE} {i : ℕ} (h : i < w.length) :
    (ofRowLens w hw).rowLen i = w[i] :=
  rowLen_ofRowLens ⟨i, h⟩

/-- Rows past the end of the list are empty. Mathlib has `rowLens_length_ofRowLens` but
not this. -/
theorem rowLen_ofRowLens_of_length_le {w : List ℕ} {hw : w.SortedGE} {i : ℕ}
    (h : w.length ≤ i) : (ofRowLens w hw).rowLen i = 0 := by
  by_contra hne
  have hmem : ((i, 0) : ℕ × ℕ) ∈ ofRowLens w hw := mem_iff_lt_rowLen.mpr (by omega)
  rw [mem_ofRowLens] at hmem
  obtain ⟨h1, -⟩ := hmem
  omega

/-! ### The forcing step -/

/-- **The conjugate-index computation of `\lem{LR2}`, case 2.**

If row `p` of `α` has exactly `q` cells and row `p+1` has fewer, then the `(q-1)`-st
column of `α` has exactly `p+1` cells: `α'_{q-1} = p+1`.

This is the paper's "`(p+1,q−1) ∉ α` while `(p,q−1) ∈ α`, i.e. `α'_{q−1} = p+1`"
(`2026-12-06-Q585-betaQ-switching.tex` l.205). No hypothesis `1 ≤ q` is needed: it
follows from `hlt`, since `α.rowLen (p+1) < q` is unsatisfiable at `q = 0`. -/
theorem colLen_pred_eq_of_rowLen_lt {α : YoungDiagram} {p q : ℕ}
    (hrow : α.rowLen p = q) (hlt : α.rowLen (p + 1) < q) :
    α.colLen (q - 1) = p + 1 := by
  have hq : 1 ≤ q := by omega
  refine colLen_eq_of (Or.inr ?_) ?_
  · -- `(p+1-1, q-1) = (p, q-1) ∈ α`, because `q-1 < q = α.rowLen p`
    simpa using mem_iff_lt_rowLen.mpr (show q - 1 < α.rowLen p by omega)
  · -- `(p+1, q-1) ∉ α`, because `α.rowLen (p+1) < q` means `α.rowLen (p+1) ≤ q-1`
    rw [mem_iff_lt_rowLen]
    omega

/-- **`\lem{LR2}` case 2, the forcing step.**

In the situation of `\lem{conf}` (`2026-12-06-Q585-betaQ-switching.tex` l.156), `r` stands
for `r_{q-1}`, the row of the last cell of the column-bumping route of `z`:

* `hrow` is `α_p = q` — the common added cell `h = (p,q)` sits at the end of row `p`;
* `hconf` is `\lem{conf}`'s bound `r_{q-1} ≥ p`;
* `hr` is `(r, q-1) ∈ α`, i.e. the route cell really lies in `α`, written as
  `r < α'_{q-1}`;
* `hlt` is the case assumption `α_{p+1} < q` being refuted.

Then `r_{q-1} = p`, which is what the paper then contradicts using the entries. -/
theorem lr2_route_row_eq {α : YoungDiagram} {p q r : ℕ}
    (hrow : α.rowLen p = q) (hconf : p ≤ r) (hr : r < α.colLen (q - 1))
    (hlt : α.rowLen (p + 1) < q) : r = p := by
  rw [colLen_pred_eq_of_rowLen_lt hrow hlt] at hr
  omega

/-- **`\lem{LR2}` case 2's claim `α_{p+1} = q`.**

`hne : r ≠ p` is where the tableau content enters: the paper derives `r_{q-1} ≠ p` from
`w_{q-1} = T(p,q-1) ≤ y_{p-1}` contradicting the case assumption `y_{p-1} < w_{q-1}`.
That derivation is *not* formalised here (see the module docstring); it is assumed.

Note there is no `1 ≤ q` hypothesis: at `q = 0`, `α.rowLen (p+1) ≤ α.rowLen p = 0` by
antitonicity, which is the paper's own parenthetical at l.207. -/
theorem lr2_alpha_succ {α : YoungDiagram} {p q r : ℕ}
    (hrow : α.rowLen p = q) (hconf : p ≤ r) (hr : r < α.colLen (q - 1))
    (hne : r ≠ p) : α.rowLen (p + 1) = q := by
  have hmono : α.rowLen (p + 1) ≤ q := hrow ▸ α.rowLen_anti p (p + 1) (Nat.le_succ p)
  rcases eq_or_lt_of_le hmono with h | h
  · exact h
  · exact absurd (lr2_route_row_eq hrow hconf hr h) hne

/-! ### Non-vacuity and lesions

A theorem whose hypotheses force its conclusion vacuously certifies nothing, so every
hypothesis above is either exhibited as load-bearing (a counterexample to the statement
with it removed) or reported as redundant. Note that `rowLen`/`colLen` are `Nat.find`, so
they are *not* kernel-reducible: `decide` and `#guard` are unavailable here and every
witness below is a proof term, not an evaluation.
-/

/-- Pin a column length from two row lengths. -/
theorem colLen_eq_of_rowLen {α : YoungDiagram} {j n : ℕ}
    (hin : n = 0 ∨ j < α.rowLen (n - 1)) (hout : α.rowLen n ≤ j) : α.colLen j = n :=
  colLen_eq_of (hin.imp id mem_iff_lt_rowLen.mpr)
    (fun h => absurd (mem_iff_lt_rowLen.mp h) (by omega))

section Witnesses

/-- The `2 × 2` square diagram `(2,2)`. -/
def sq22 : YoungDiagram := ofRowLens [2, 2] (by decide)

/-- The `3 × 2` rectangle `(2,2,2)`. -/
def sq222 : YoungDiagram := ofRowLens [2, 2, 2] (by decide)

theorem rowLen_sq22_zero : sq22.rowLen 0 = 2 := by
  unfold sq22; rw [rowLen_ofRowLens' (by decide)]; rfl

theorem rowLen_sq22_one : sq22.rowLen 1 = 2 := by
  unfold sq22; rw [rowLen_ofRowLens' (by decide)]; rfl

theorem rowLen_sq22_two : sq22.rowLen 2 = 0 := by
  unfold sq22; exact rowLen_ofRowLens_of_length_le (by decide)

/-- `(2,2)' = (2,2)`: the first column, and the second, have two cells each. -/
theorem colLen_sq22_one : sq22.colLen 1 = 2 :=
  colLen_eq_of_rowLen (Or.inr (by rw [rowLen_sq22_one]; omega))
    (by rw [rowLen_sq22_two]; omega)

theorem rowLen_sq222_zero : sq222.rowLen 0 = 2 := by
  unfold sq222; rw [rowLen_ofRowLens' (by decide)]; rfl

theorem rowLen_sq222_one : sq222.rowLen 1 = 2 := by
  unfold sq222; rw [rowLen_ofRowLens' (by decide)]; rfl

theorem rowLen_sq222_two : sq222.rowLen 2 = 2 := by
  unfold sq222; rw [rowLen_ofRowLens' (by decide)]; rfl

theorem rowLen_sq222_three : sq222.rowLen 3 = 0 := by
  unfold sq222; exact rowLen_ofRowLens_of_length_le (by decide)

theorem colLen_sq222_one : sq222.colLen 1 = 3 :=
  colLen_eq_of_rowLen (Or.inr (by rw [rowLen_sq222_two]; omega))
    (by rw [rowLen_sq222_three]; omega)

end Witnesses

/-! ### A sharpening: the paper proves an equality where an inequality is consumed

The paper's chain is `(p+1,q−1) ∉ α` and `(p,q−1) ∈ α`, hence `α'_{q−1} = p+1`, hence
`r_{q−1} ≤ p`. Only the *upper* bound `α'_{q−1} ≤ p+1` is ever used, and that half needs
just `(p+1,q−1) ∉ α`, i.e. only `hlt`. So `hrow : α_p = q` — which is what supplies
`(p,q−1) ∈ α` and therefore the lower bound — is **not** load-bearing in the forcing
step. It *is* load-bearing in `lr2_alpha_succ` (see `lesion_drop_hrow_succ`), where the
conclusion names `q`. -/

/-- The `≤` half of `colLen_pred_eq_of_rowLen_lt`, from `hlt` alone. -/
theorem colLen_pred_le_of_rowLen_lt {α : YoungDiagram} {p q : ℕ}
    (hlt : α.rowLen (p + 1) < q) : α.colLen (q - 1) ≤ p + 1 := by
  by_contra h
  have hmem : ((p + 1, q - 1) : ℕ × ℕ) ∈ α := mem_iff_lt_colLen.mpr (by omega)
  rw [mem_iff_lt_rowLen] at hmem
  omega

/-- `lr2_route_row_eq` with `hrow` deleted as well as `1 ≤ q`: the three hypotheses
`hconf`, `hr`, `hlt` already force `r = p`. -/
theorem lr2_route_row_eq_sharp {α : YoungDiagram} {p q r : ℕ}
    (hconf : p ≤ r) (hr : r < α.colLen (q - 1)) (hlt : α.rowLen (p + 1) < q) : r = p := by
  have := colLen_pred_le_of_rowLen_lt hlt
  omega

/-! ### Lesions -/

/-- **Lesion 1a (`1 ≤ q`, forcing step): redundant, no counterexample exists.**
The brief asked for a counterexample at `q = 0`; there is none, because `hlt` is
unsatisfiable at `q = 0`. This is the briefed statement with `hq` deleted, proved. -/
theorem hq_is_redundant_route :
    ∀ (α : YoungDiagram) (p q r : ℕ), α.rowLen p = q → p ≤ r →
      r < α.colLen (q - 1) → α.rowLen (p + 1) < q → r = p :=
  fun _ _ _ _ hrow hconf hr hlt => lr2_route_row_eq hrow hconf hr hlt

/-- **Lesion 1b (`1 ≤ q`, packaged form): redundant, no counterexample exists.**
At `q = 0`, `α.rowLen (p+1) ≤ α.rowLen p = 0` by antitonicity — the paper's own
parenthetical. This is the briefed statement with `hq` deleted, proved. -/
theorem hq_is_redundant_succ :
    ∀ (α : YoungDiagram) (p q r : ℕ), α.rowLen p = q → p ≤ r →
      r < α.colLen (q - 1) → r ≠ p → α.rowLen (p + 1) = q :=
  fun _ _ _ _ hrow hconf hr hne => lr2_alpha_succ hrow hconf hr hne

/-- **Lesion 2 (`\lem{conf}`'s `p ≤ r`, forcing step): load-bearing.**
Witness `α = (2,2)`, `p = 1`, `q = 2`, `r = 0`: then `α'_1 = 2 = p+1`, so `r = 0 < 2`
satisfies `hr`, but `r ≠ p`. Without the route bound of `\lem{conf}` the column route
could end *above* row `p` and the forcing fails. -/
theorem lesion_drop_hconf_route :
    ¬ ∀ (α : YoungDiagram) (p q r : ℕ), 1 ≤ q → α.rowLen p = q →
        r < α.colLen (q - 1) → α.rowLen (p + 1) < q → r = p := by
  intro h
  have := h sq22 1 2 0 (by omega) rowLen_sq22_one (by simp [colLen_sq22_one])
    (by simp [rowLen_sq22_two])
  omega

/-- **Lesion 3 (the case assumption `α_{p+1} < q`, forcing step): load-bearing.**
Witness `α = (2,2,2)`, `p = 0`, `q = 2`, `r = 1`: `α'_1 = 3`, so `hr` holds with `r = 1`,
`hconf` holds, yet `r ≠ p`. Here `α_{p+1} = 2 = q`, the other case of LR2. -/
theorem lesion_drop_hlt_route :
    ¬ ∀ (α : YoungDiagram) (p q r : ℕ), 1 ≤ q → α.rowLen p = q → p ≤ r →
        r < α.colLen (q - 1) → r = p := by
  intro h
  have := h sq222 0 2 1 (by omega) rowLen_sq222_zero (by omega) (by simp [colLen_sq222_one])
  omega

/-- **Lesion 4 (`\lem{conf}`'s `p ≤ r`, packaged form): load-bearing.**
Same witness as Lesion 2; `r = 0 ≠ 1 = p` satisfies `hne`, but `α_{p+1} = 0 ≠ 2 = q`. -/
theorem lesion_drop_hconf_succ :
    ¬ ∀ (α : YoungDiagram) (p q r : ℕ), 1 ≤ q → α.rowLen p = q →
        r < α.colLen (q - 1) → r ≠ p → α.rowLen (p + 1) = q := by
  intro h
  have := h sq22 1 2 0 (by omega) rowLen_sq22_one (by simp [colLen_sq22_one]) (by omega)
  simp [rowLen_sq22_two] at this

/-- **Lesion 5 (`r ≠ p`, packaged form): load-bearing.**
This is the hypothesis carrying all the tableau content. Witness `α = (2,2)`, `p = 1`,
`q = 2`, `r = 1`: every other hypothesis holds and `α_{p+1} = 0 ≠ 2 = q`. -/
theorem lesion_drop_hne_succ :
    ¬ ∀ (α : YoungDiagram) (p q r : ℕ), 1 ≤ q → α.rowLen p = q → p ≤ r →
        r < α.colLen (q - 1) → α.rowLen (p + 1) = q := by
  intro h
  have := h sq22 1 2 1 (by omega) rowLen_sq22_one (by omega) (by simp [colLen_sq22_one])
  simp [rowLen_sq22_two] at this

theorem colLen_sq22_zero : sq22.colLen 0 = 2 :=
  colLen_eq_of_rowLen (Or.inr (by rw [rowLen_sq22_one]; omega)) (by simp [rowLen_sq22_two])

/-- **Lesion 6 (`α_p = q`, packaged form): load-bearing** — unlike in the forcing step.
Witness `α = (2,2)`, `p = 0`, `q = 1`, `r = 1`: `α'_0 = 2 > 1`, `hconf` and `hne` hold,
but `α_1 = 2 ≠ 1 = q`. -/
theorem lesion_drop_hrow_succ :
    ¬ ∀ (α : YoungDiagram) (p q r : ℕ), 1 ≤ q → p ≤ r →
        r < α.colLen (q - 1) → r ≠ p → α.rowLen (p + 1) = q := by
  intro h
  have := h sq22 0 1 1 (by omega) (by omega) (by simp [colLen_sq22_zero]) (by omega)
  simp [rowLen_sq22_one] at this

/-- **Lesion 7 (the case assumption, conjugate computation): load-bearing.**
`α = (2,2,2)`, `p = 0`, `q = 2`: `α_0 = 2 = q` but `α'_1 = 3 ≠ 1 = p+1`. -/
theorem lesion_drop_hlt_colLen :
    ¬ ∀ (α : YoungDiagram) (p q : ℕ), α.rowLen p = q → α.colLen (q - 1) = p + 1 := by
  intro h
  have := h sq222 0 2 rowLen_sq222_zero
  simp [colLen_sq222_one] at this

/-! ### The hypotheses are jointly satisfiable

`a-lesion-can-be-void-on-the-lattice`: the lesions above are only informative if the
un-lesioned hypothesis sets are themselves non-empty. Both are. -/

/-- All of `lr2_route_row_eq`'s hypotheses hold at `α = (2,2)`, `p = q = ... = 1, 2, 1`,
and its conclusion is not forced by `hr` alone (`r ∈ {0,1}` before `hconf`). -/
theorem route_hyps_satisfiable :
    1 ≤ 2 ∧ sq22.rowLen 1 = 2 ∧ 1 ≤ 1 ∧ (1 : ℕ) < sq22.colLen (2 - 1) ∧
      sq22.rowLen (1 + 1) < 2 :=
  ⟨by omega, rowLen_sq22_one, by omega, by simp [colLen_sq22_one], by simp [rowLen_sq22_two]⟩

/-- All of `lr2_alpha_succ`'s hypotheses hold at `α = (2,2,2)`, `p = 0`, `q = 2`, `r = 1`,
and there the conclusion `α_{p+1} = q` is true and non-trivial. -/
theorem succ_hyps_satisfiable :
    1 ≤ 2 ∧ sq222.rowLen 0 = 2 ∧ 0 ≤ 1 ∧ (1 : ℕ) < sq222.colLen (2 - 1) ∧ (1 : ℕ) ≠ 0 ∧
      sq222.rowLen (0 + 1) = 2 :=
  ⟨by omega, rowLen_sq222_zero, by omega, by simp [colLen_sq222_one], by omega,
    by simpa using rowLen_sq222_one⟩

end LR2

end TworowD4Kernel
