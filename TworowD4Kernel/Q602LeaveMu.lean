/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602RowLen

/-!
# `lem:leavemu`: the hole path leaves `μ` at once

Formalisation of Lemma `lem:leavemu` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex` (statement
l.232-236, proof l.238-243).  Context: Katayama-Kakei / Iwao Theorem 2.1,
`arXiv:1803.06251` §2.1 l.170 (the definition of `W`), l.200-204 (the `udKP`
equation), `= J. Integrable Syst.` **3** (2018) xyy011.  No English source proves
that theorem; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-slide-leaves-mu`.

## Why this lemma exists at all

`PrefixLemma.Semistandard` is a **hypothesis** on `SlideData`, and its own
docstring names the missing ingredient:

> "a down step `(r,c) ↦ (r+1,c)` *strictly* increases it because columns of `A`
> strictly increase among positive values, and **`lem:leavemu` guarantees that
> every comparison along the path is between positive entries**."

Column strictness in `def:tab` is conditional on positivity (`remTabHyps.2.2.2`:
`0 < A r c → 0 < A (r+1) c → A r c < A (r+1) c`), because a `0` sits on `μ` and
carries no order information.  So the strict increase along a down step is only
available once one knows the path has left `μ`.  That is this file.

## Where the statement has to live, and the two hypotheses it forces

`SlideData` **deliberately omits the ambient tableau** — "the three fields are
exactly the facts immediate from the definition of the slide; in particular
semistandardness of `A` is not among them".  So `lem:leavemu` cannot be a
statement about `SlideData`; it is a statement about `(w, A, p₀)`, which is the
setting of `Q602Remove`/`Q602RowLen`.  Here `μ = λ^{(0)}(A) = {(r,c) : A r c = 0}`
— `def:tab`'s own convention, `S = 0` exactly on `μ` — so `μ_r` is
`Interleave.rowLen w A r 0` and no new convention is introduced.

The paper proof reads

> "If `r = k` then `c > m = μ_k`, so `(r,c) ∉ μ`.  If `r > k` then
> `μ_r ≤ μ_{k+1} < m ≤ c`, so `(r,c) ∉ μ`."

and both displayed inequalities are about `μ`'s **row lengths**, not about
`p₀ ∈ μ`.  `Q602Remove.slideOf` assumes only `h0 : A p₀ = 0` and `hk : 1 ≤ p₀.1`,
and its docstring says so in terms: "`p₀` need not be an inside *corner*
(`m = μ_k` and `μ_{k+1} < m`)".  Hence two hypotheses are genuinely new here:

* `hcorner : rowLen w A p₀.1 0 = p₀.2 + 1` — `m = μ_k`, i.e. `p₀` is the **last**
  cell of its row of `μ`.  (Columns are `0`-indexed in this development, so
  `μ_k = m + 1`.)  `h0` and `hp0` give only `≥`; `hcorner` adds `≤`.
* `hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0` — `μ_{k+1} < μ_k`.

Together they are exactly "`p₀` is an inside corner", which the `entry_zero`
docstring asserts in prose without any field expressing it.

### What is *not* a new hypothesis, against the brief's prediction

`state/LEAN.md` §1 item 2 predicted that "`μ`'s row lengths are weakly
decreasing (`μ` is a partition)" would also have to be added.  It does **not**:
`mu_antitone` below derives it from `def:tab`'s width monotonicity `hw` and
conditional column condition `hcol0`, both already in the fixture's
`Remove.remTabHyps`.  The mechanism is the contrapositive of `hcol0` — if
`A (r+1) c = 0` and `(r+1,c) ∈ ν` then `A r c = 0` — which is precisely "`μ` is
down-closed in the row direction".  Only the two corner hypotheses are new.

### `hstrict` is load-bearing, and the lesion is immediate

Drop `hstrict` and `lem:leavemu` is **false**, not merely unproved: take
`μ = ν = (1,1)` with `A ≡ 0`, `p₀ = (1,0)`.  Then `μ_1 = μ_2 = 1`, `hcorner`
holds (`μ_1 = 0 + 1`), the slide steps down to `p₁ = (2,0)`, and
`A 2 0 = 0`, so `p₁ ∈ μ`.  `lesion_hstrict_false` below exhibits this.
-/

namespace TworowD4Kernel.LeaveMu

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove
open TworowD4Kernel.Corner TworowD4Kernel.RemoveB

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

/-! ### Columns of a down-or-right path are weakly increasing

`PrefixLemma` proves `IsPath.row_mono` but not the column analogue; the proof of
`lem:leavemu` uses both ("every `p_s = (r,c)` has `r ≥ k` **and** `c ≥ m`"). -/

variable {p : ℕ → ℕ × ℕ} {L : ℕ}

/-- One step does not decrease the column index. -/
theorem IsPath.col_le_succ (h : IsPath p L) {s : ℕ} (hs : s < L) :
    (p s).2 ≤ (p (s + 1)).2 := by
  rcases h s hs with h' | h'
  · rw [h']
  · rw [h']; exact Nat.le_succ _

/-- The column index is weakly increasing along the path. -/
theorem IsPath.col_mono (h : IsPath p L) {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) :
    (p s).2 ≤ (p t).2 := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            exact le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge s (n + 1) with hlt | hge
      · exact le_trans (ih (by omega) (by omega)) (IsPath.col_le_succ h (by omega))
      · obtain rfl : s = n + 1 := by omega
        exact le_refl _

/-! ### `μ` is a partition, derived rather than assumed -/

/-- **`μ` is down-closed in the row direction**: the contrapositive of `def:tab`'s
conditional column condition.  A `0` entry at `(r+1,c)` forces a `0` at `(r,c)`,
because a *positive* entry at `(r,c)` would force a positive entry below it. -/
theorem mem_mu_of_mem_mu_succ (hw : ∀ r, w (r + 1) ≤ w r)
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    {r c : ℕ} (h : cellMem w A 0 (r + 1, c) = true) : cellMem w A 0 (r, c) = true := by
  simp only [cellMem, decide_eq_true_eq] at h ⊢
  obtain ⟨hcw, hce⟩ := h
  refine ⟨by have := hw r; omega, ?_⟩
  by_contra hcon
  exact absurd (hcol0 r c hcw (by omega)) (by omega)

/-- **`μ_{r+1} ≤ μ_r`.**  This is the hypothesis `state/LEAN.md` §1 predicted
would have to be added; it is a theorem. -/
theorem mu_le_succ (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c) (r : ℕ) :
    rowLen w A (r + 1) 0 ≤ rowLen w A r 0 := by
  by_contra hcon
  have h1 : rowLen w A r 0 < rowLen w A (r + 1) 0 := by omega
  have h2 : cellMem w A 0 (r + 1, rowLen w A r 0) = true := by
    simp only [cellMem, decide_eq_true_eq]
    exact (lt_rowLen_iff hrow (r + 1) 0 (rowLen w A r 0)).mp h1
  have h3 := mem_mu_of_mem_mu_succ hw hcol0 h2
  simp only [cellMem, decide_eq_true_eq] at h3
  exact absurd ((lt_rowLen_iff hrow r 0 (rowLen w A r 0)).mpr h3) (by omega)

/-- `μ_r ≤ μ_{r'}` for `r' ≤ r`: `μ`'s row lengths are weakly decreasing. -/
theorem mu_antitone (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c) {r' r : ℕ}
    (h : r' ≤ r) : rowLen w A r 0 ≤ rowLen w A r' 0 := by
  induction r with
  | zero => obtain rfl : r' = 0 := by omega
            exact le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge r' (n + 1) with hlt | hge
      · exact le_trans (mu_le_succ hw hrow hcol0 n) (ih (by omega))
      · obtain rfl : r' = n + 1 := by omega
        exact le_refl _

/-! ### The core of `lem:leavemu`: the quadrant strictly beyond `p₀` misses `μ` -/

variable (p₀ : ℕ × ℕ)

/-- **The two displayed inequalities of the paper proof, as one statement.**

> "If `r = k` then `c > m = μ_k`, so `(r,c) ∉ μ`.  If `r > k` then
> `μ_r ≤ μ_{k+1} < m ≤ c`, so `(r,c) ∉ μ`."

Any cell weakly south-east of `p₀` and distinct from it has `μ_r ≤ c`, hence lies
outside `μ`.  Both hypotheses `hcorner` and `hstrict` are consumed here and
nowhere else: `hcorner` in the `r = k` branch, `hstrict` in the `r > k` branch. -/
theorem notMem_mu_of_ge (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    {r c : ℕ} (hr : p₀.1 ≤ r) (hc : p₀.2 ≤ c) (hne : p₀.1 < r ∨ p₀.2 < c) :
    cellMem w A 0 (r, c) = false := by
  -- Step 1: `μ_r ≤ c`, by the paper's two branches.
  have hkey : rowLen w A r 0 ≤ c := by
    rcases Nat.lt_or_ge p₀.1 r with hlt | hge
    · -- `r > k`: `μ_r ≤ μ_{k+1} < m + 1 ≤ c + 1`.
      have h1 : rowLen w A r 0 ≤ rowLen w A (p₀.1 + 1) 0 :=
        mu_antitone hw hrow hcol0 (by omega)
      omega
    · -- `r = k`: `μ_k = m + 1 ≤ c`.
      obtain rfl : r = p₀.1 := by omega
      have : p₀.2 < c := by rcases hne with h | h; · omega
                            · exact h
      omega
  -- Step 2: a cell at or beyond the row length is not in the row.
  rcases Bool.eq_false_or_eq_true (cellMem w A 0 (r, c)) with hb | hb
  · simp only [cellMem, decide_eq_true_eq] at hb
    exact absurd ((lt_rowLen_iff hrow r 0 c).mpr hb) (by omega)
  · exact hb

/-! ### `lem:leavemu` on the actual hole path of the actual slide -/

variable (N : ℕ)

/-- Every path cell is weakly south-east of `p₀` ("every `p_s = (r,c)` has
`r ≥ k` and `c ≥ m`"). -/
theorem pathIter_ge (s : ℕ) (hsL : s ≤ pathLen w A p₀ N) :
    p₀.1 ≤ (pathIter w A p₀ s).1 ∧ p₀.2 ≤ (pathIter w A p₀ s).2 :=
  ⟨(isPath_pathIter p₀ N).row_mono (Nat.zero_le _) hsL,
   IsPath.col_mono (isPath_pathIter p₀ N) (Nat.zero_le _) hsL⟩

/-- "and `(r,c) ≠ p_0` for `s ≥ 1`", sharpened to the disjunction the core lemma
consumes.  The coordinate sum `r + c = k + m + s` of `RemoveB.path_sum_eq` is
what makes this immediate. -/
theorem pathIter_ne (s : ℕ) (hs1 : 1 ≤ s) (hsL : s ≤ pathLen w A p₀ N) :
    p₀.1 < (pathIter w A p₀ s).1 ∨ p₀.2 < (pathIter w A p₀ s).2 := by
  have hsum := path_sum_eq (isPath_pathIter p₀ N) (Nat.zero_le s) hsL
  have hge := pathIter_ge p₀ N s hsL
  have h0 : pathIter w A p₀ 0 = p₀ := rfl
  rw [h0] at hsum
  omega

/-- **`lem:leavemu`, first claim: `p_s ∉ μ` for `1 ≤ s ≤ L`.** -/
theorem leavemu (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (s : ℕ) (hs1 : 1 ≤ s) (hsL : s ≤ pathLen w A p₀ N) :
    cellMem w A 0 (pathIter w A p₀ s) = false := by
  obtain ⟨hr, hc⟩ := pathIter_ge p₀ N s hsL
  exact notMem_mu_of_ge p₀ hw hrow hcol0 hcorner hstrict hr hc
    (pathIter_ne p₀ N s hs1 hsL)

/-- **`lem:leavemu`, second claim: no neighbour of any `p_s` lies in `μ`.**

"The same two inequalities applied to `(r+1,c)` (where `r+1 > k`) and to
`(r,c+1)` (where `c+1 > m`)".  Note that this half holds for **every** `s`,
including `s = 0`: the neighbour is strictly beyond `p₀` whatever `p_s` is. -/
theorem leavemu_neighbours (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (s : ℕ) (hsL : s ≤ pathLen w A p₀ N) :
    cellMem w A 0 ((pathIter w A p₀ s).1 + 1, (pathIter w A p₀ s).2) = false ∧
    cellMem w A 0 ((pathIter w A p₀ s).1, (pathIter w A p₀ s).2 + 1) = false := by
  obtain ⟨hr, hc⟩ := pathIter_ge p₀ N s hsL
  exact ⟨notMem_mu_of_ge p₀ hw hrow hcol0 hcorner hstrict (by omega) hc (Or.inl (by omega)),
         notMem_mu_of_ge p₀ hw hrow hcol0 hcorner hstrict hr (by omega) (Or.inr (by omega))⟩

/-- **The conclusion `Semistandard` actually consumes: every path entry beyond
`p_0` is positive.**  "In particular every comparison in the slide is between
positive entries or `+∞`."  `cellMem w A 0 x = false` is `x ∉ ν ∨ A x > 0`, and
path cells are in `ν`, so the disjunction collapses.

Note that `hp0 : p₀.2 < w p₀.1` is *not* needed: for `s ≥ 1` the cell `p_s` is the
**target** of a slide step, and `Remove.stepCell_mem` already says a step lands
inside `ν`. -/
theorem entry_pos (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (s : ℕ) (hs1 : 1 ≤ s) (hsL : s ≤ pathLen w A p₀ N) :
    0 < A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2 := by
  have hout := leavemu p₀ N hw hrow hcol0 hcorner hstrict s hs1 hsL
  have hmem : (pathIter w A p₀ s).2 < w (pathIter w A p₀ s).1 := by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      (isSome_of_lt_pathLen (w := w) (A := A) p₀ N (s - 1) (by omega))
    have hstep : pathIter w A p₀ (s - 1 + 1) = q := by rw [pathIter, hq]; rfl
    have : s - 1 + 1 = s := by omega
    rw [this] at hstep
    rw [hstep]
    exact stepCell_mem _ _ hq
  simp only [cellMem, decide_eq_false_iff_not, not_and] at hout
  have := hout hmem
  omega

/-! ### Non-vacuity: the two new hypotheses hold at the fixture

This is the check `state/LEAN.md` §1 calls mandatory, and the failure mode it
guards against is a theorem true about the wrong tableau.  The fixture is
`Remove.remW`/`remA`/`remP`: `ν = (3,3,2)`, rows `0 0 1 / 0 1 2 / 2 3`, so
`μ = λ^{(0)} = (2,1)` and `p₀ = (1,1)` is its inside corner. -/

section Fixture

/-- `m = μ_k`: `p₀ = (1,1)` is the **last** cell of row `1` of `μ`, since
`μ_1 = 2 = 1 + 1`.  (Columns are `0`-indexed.) -/
theorem remP_corner : rowLen remW remA remP.1 0 = remP.2 + 1 := by decide

/-- `μ_{k+1} < μ_k`: `μ_2 = 1 < 2 = μ_1`.  So `p₀` is an inside corner. -/
theorem remP_strict : rowLen remW remA (remP.1 + 1) 0 < rowLen remW remA remP.1 0 := by decide

/-- The derived `μ` of the fixture really is the partition `(2,1)` — recorded so
that `remP_corner` and `remP_strict` are read against a shape, not two numbers.
Row `0` is the virtual row, three wide and all `0`s. -/
theorem remMu : (rowLen remW remA 0 0, rowLen remW remA 1 0, rowLen remW remA 2 0,
    rowLen remW remA 3 0) = (3, 2, 1, 0) := by decide

/-- **`lem:leavemu` on the fixture.**  The hole path is
`p₀ = (1,1), p₁ = (2,1), p₂ = (2,2)` with entries `0, 1, 2`
(`Remove.remSlide_rows`), and the two cells beyond `p₀` are outside `μ`.
Every hypothesis is discharged by a theorem or by `decide`; nothing is assumed,
so the statement is not vacuous. -/
theorem leavemu_on_fixture (s : ℕ) (hs1 : 1 ≤ s) (hsL : s ≤ pathLen remW remA remP 5) :
    cellMem remW remA 0 (pathIter remW remA remP s) = false :=
  leavemu remP 5 remTabHyps.1 remTabHyps.2.1 remTabHyps.2.2.1
    remP_corner remP_strict s hs1 hsL

/-- The same, read off at the two actual path cells. -/
theorem leavemu_on_fixture_cells :
    cellMem remW remA 0 (pathIter remW remA remP 1) = false ∧
    cellMem remW remA 0 (pathIter remW remA remP 2) = false :=
  ⟨leavemu_on_fixture 1 (by norm_num) (by decide),
   leavemu_on_fixture 2 (by norm_num) (by decide)⟩

/-- Positivity of the path entries beyond `p₀`, the form `Semistandard` consumes. -/
theorem entry_pos_on_fixture (s : ℕ) (hs1 : 1 ≤ s) (hsL : s ≤ pathLen remW remA remP 5) :
    0 < remA (pathIter remW remA remP s).1 (pathIter remW remA remP s).2 :=
  entry_pos remP 5 remTabHyps.1 remTabHyps.2.1 remTabHyps.2.2.1
    remP_corner remP_strict s hs1 hsL

end Fixture

/-! ### The lesion: drop `hstrict` and `lem:leavemu` is **false**

The 2026-12-09 lesson is *prove the lesioned statement, don't census it*; the
strongest available form is to show the lesioned statement is false, which is
what this section does.  `ν = μ = (1,1)` with `A ≡ 0` and `p₀ = (1,0)`: the
starting cell is the last of its row of `μ` (`hcorner` holds), but `μ_2 = μ_1`,
so `p₀` is **not** an inside corner.  The slide steps down into `μ`.

Contrast `hcorner`: it is consumed in the `r = k` branch of `notMem_mu_of_ge`
only, so dropping it leaves a statement false for the mirror-image reason. -/

section Lesion

/-- `ν = (1,1)`; row `0` is the virtual row, one wide. -/
def lesW : ℕ → ℕ := fun r => if r ≤ 2 then 1 else 0

/-- `A ≡ 0`, i.e. `μ = ν = (1,1)`: the skew shape `ν/μ` is empty. -/
def lesA : ℕ → ℕ → ℕ := fun _ _ => 0

/-- `p₀ = (1,0)`: a cell of `μ`, last in its row, but **not** an inside corner. -/
def lesP : ℕ × ℕ := (1, 0)

/-- `hw`, `hrow` and `hcol0` of `def:tab` all hold: the lesion is not a
degenerate tableau.  (`hcol0` is vacuous because no entry is positive.) -/
theorem lesTabHyps :
    (∀ r, lesW (r + 1) ≤ lesW r) ∧
    (∀ r c, c + 1 < lesW r → lesA r c ≤ lesA r (c + 1)) ∧
    (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; simp only [lesW]; split_ifs <;> omega
  · intro r c _; simp [lesA]
  · intro r c _ h; simp only [lesA] at h; omega

/-- `hcorner` holds: `μ_1 = 1 = 0 + 1`. -/
theorem lesP_corner : rowLen lesW lesA lesP.1 0 = lesP.2 + 1 := by decide

/-- `hstrict` **fails**: `μ_2 = 1 = μ_1`.  This is the lesion. -/
theorem lesP_not_strict : ¬ rowLen lesW lesA (lesP.1 + 1) 0 < rowLen lesW lesA lesP.1 0 := by
  decide

/-- The slide really does take a step, so `1 ≤ L` and the conclusion of
`lem:leavemu` has something to say at `s = 1`. -/
theorem lesP_pathLen : pathLen lesW lesA lesP 1 = 1 := by decide

/-- **The lesioned statement is false.**  `p₁ = (2,0) ∈ μ`, so with `hstrict`
dropped the conclusion of `leavemu` fails at `s = 1` — `hstrict` is load-bearing,
not decorative. -/
theorem lesion_hstrict_false :
    pathIter lesW lesA lesP 1 = (2, 0) ∧
    cellMem lesW lesA 0 (pathIter lesW lesA lesP 1) = true := by
  refine ⟨?_, ?_⟩ <;> decide

end Lesion

/-! ### Axiom audit

`#print axioms` is an **allowlist**, not a detector: reading "no `sorryAx`" off a
run is evidence only if a failing run *in the same invocation* does report one.
The audit, with its negative control, is `scratch/AxQ602LeaveMu.lean` — kept out
of the library so that nothing inside `defaultTargets` carries a `sorry`. -/

end TworowD4Kernel.LeaveMu
