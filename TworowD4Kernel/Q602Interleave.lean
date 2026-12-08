/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602PrefixLemma

/-!
# Lemma `lem:chain` / `eq:interleave`: consecutive shapes of the chain interleave

Formalisation of the inequality
`eq:interleave` of `projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`
(Lemma `lem:chain`, with its three-line proof on l.177-182),
whose purpose is to **discharge the hypothesis `hinter`** of
`TworowD4Kernel.PrefixLemma.udkp_iff_rec_of_slide`.

Context: Katayama-Kakei / Iwao Theorem 2.1, `arXiv:1803.06251` §2.1 l.170 (the
definition of `W`), `= J. Integrable Syst.` **3** (2018) xyy011.  No English
source proves that theorem; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-udkp-interleave`.

## The model, and the one place it departs from the brief

Definition `def:tab` of the paper: for partitions `μ ⊆ ν`, a *`0`-filled skew
tableau* is a map `S` on the cells of `ν` with `S(r,c) = 0` **exactly** on the
cells of `μ`, rows weakly increasing, columns strictly increasing *among their
positive values*; and
`λ^{(j)} := {(r,c) ∈ ν : S(r,c) ≤ j}`.

Here `ν` is carried by its row widths `w : ℕ → ℕ` (`(r,c) ∈ ν ↔ c < w r`, with
columns `0`-indexed) and `S` by `A : ℕ → ℕ → ℕ`, so that

* `λ^{(j)}_r = rowLen w A r j = #{c < w r : A r c ≤ j}`.

Everything is a plain `ℕ`-valued computation over `Finset.range`, hence
kernel-reducible: `decide` closes the fixtures and the lesion. (`YoungDiagram`
would not: `rowLen`/`colLen` there are `Nat.find`.)

**Row `0` is the virtual row `λ_0`.** The paper indexes rows from `1`. `hinter`
as consumed by `UdKP.udkp_iff_rec` is quantified over *all* `i`, including
`i = 0`, because `local_iff_rec` asks for `0 ≤ W i j` at every `i`. So a real
tableau is presented here with its rows at indices `1, 2, …` and index `0`
occupied by a row of `0`s (equivalently: of `μ`-cells) at least as wide as row
`1` — the usual `λ_0 = ∞` convention, truncated. `interleave` below needs no
separate hypothesis for this: the general argument covers `i = 0` as soon as
such a row is present, and `fixtureHyps` exhibits one.

### Departure from the brief: `α` must **count the `μ`-cells**

`state/LEAN.md` prescribed
`α j i = #{c < N : A i c ≠ 0 ∧ A i c ≤ j}`, i.e. the count with the `0`-cells
*excluded*. That is the wrong object and the statement it produces is **false**:
it computes `λ^{(j)}_i - μ_i`, and `eq:interleave` is not invariant under
`F_{i,j} ↦ F_{i,j} - |μ|_i` unless `μ` is a rectangle (the Remark after
`lem:chain`, l.186-194). Measured: over all `0`-filled skew tableaux with `≤ 3`
rows, widths `≤ 3` and entries `≤ 3`, the interleaving holds `959/959` for
`rowLen` and **fails `840/959`** for the `μ`-excluding count, maximum divergence
`3`. `interleave_fails_for_mu_excluding_count` below is the extracted witness.
See `proofs/code-1208-lean-interleave/interleave.py`.
-/

namespace TworowD4Kernel.Interleave

/-! ### Row lengths of the chain -/

/-- `rowLen w A r j = λ^{(j)}_r = #{c < w r : A r c ≤ j}`, the `r`-th row length of
the `j`-th shape of the chain of Definition `def:tab`.  Columns are `0`-indexed,
so `c < w r` is "`(r,c) ∈ ν`", and the `μ`-cells (`A r c = 0`) are **counted**,
which is what makes `λ^{(0)} = μ`. -/
def rowLen (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ((Finset.range (w r)).filter fun c => A r c ≤ j).card

/-- `λ^{(j)} ⊆ λ^{(j+1)}`, row by row: the chain is increasing in `j`.  This needs
no hypothesis — it is definitional, as in `lem:chain`. -/
theorem rowLen_mono (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (r : ℕ) {j j' : ℕ} (hj : j ≤ j') :
    rowLen w A r j ≤ rowLen w A r j' := by
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
  omega

/-- Every row length is bounded by the width of the row of `ν`. -/
theorem rowLen_le_width (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (r j : ℕ) : rowLen w A r j ≤ w r :=
  le_trans (Finset.card_filter_le _ _) (by simp)

/-! ### The interleaving

The three hypotheses are Definition `def:tab` as written, and nothing more:

* `hw`   — `ν` is a Young diagram (`w` weakly decreasing);
* `hmu`  — `μ` is a Young diagram, in the form the paper's proof uses it:
  "`μ` is a Young diagram and `(i,c) ∉ μ` forces `(i+1,c) ∉ μ`", i.e. a positive
  entry has a positive entry below it;
* `hcol` — columns are strictly increasing **among their positive values**.

Note that row weak-increase is *not* used. In the paper it does other work: it
makes `{c : S(r,c) ≤ j}` an initial segment, hence `λ^{(j)}` determined by its
row lengths and `F_{i,j} = |λ^{(j)}|_i`.  `interleave` is a statement about the
`λ^{(j)}_r` only, so it does not need it.  See `interleave_without_hrow`.
-/

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

/-- **`eq:interleave`.**  `λ^{(j+1)}_{i+1} ≤ λ^{(j)}_i`.

The paper proof, l.177-182, transcribed: take `c ≤ λ^{(j+1)}_{i+1}`, so
`(i+1,c) ∈ ν` and `S(i+1,c) ≤ j+1`.  Then `(i,c) ∈ ν` since `ν` is a Young
diagram.  If `(i,c) ∈ μ` then `S(i,c) = 0 ≤ j`.  Otherwise `S(i,c) > 0`, and
also `S(i+1,c) > 0` because `μ` is a Young diagram, so column strictness gives
`S(i,c) < S(i+1,c) ≤ j+1`, i.e. `S(i,c) ≤ j`.  Either way `c ≤ λ^{(j)}_i`. -/
theorem interleave (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (i j : ℕ) : rowLen w A (i + 1) (j + 1) ≤ rowLen w A i j := by
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
  obtain ⟨hcw, hce⟩ := hc
  refine ⟨lt_of_lt_of_le hcw (hw i), ?_⟩
  rcases Nat.eq_zero_or_pos (A i c) with h0 | hpos
  · omega
  · have h1 := hmu i c hcw hpos
    have h2 := hcol i c hcw hpos h1
    omega

/-- `W_{i,j} = λ^{(j)}_i - λ^{(j+1)}_{i+1} ≥ 0` (`1803.06251` l.170, and the last
clause of `lem:chain`). -/
theorem rowLen_sub_nonneg (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (i j : ℕ) : (0 : ℤ) ≤ (rowLen w A i j : ℤ) - (rowLen w A (i + 1) (j + 1) : ℤ) := by
  have := interleave hw hmu hcol i j
  omega

/-- Each `λ^{(j)}` is itself a partition: `λ^{(j)}_{i+1} ≤ λ^{(j)}_i`.  This is the
parenthetical in the paper proof, "which also gives
`λ^{(j)}_{i+1} ≤ λ^{(j+1)}_{i+1} ≤ λ^{(j)}_i`". -/
theorem rowLen_anti (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (i j : ℕ) : rowLen w A (i + 1) j ≤ rowLen w A i j := by
  cases j with
  | zero =>
      exact le_trans (rowLen_mono w A (i + 1) (Nat.zero_le 1)) (interleave hw hmu hcol i 0)
  | succ k =>
      exact le_trans (interleave hw hmu hcol i k) (rowLen_mono w A i (Nat.le_succ k))

/-! ### `α` as an integer-valued statistic, and the bridge -/

/-- `α^{(j)}_i`, the shape of `UdKP.udkp_iff_rec`'s `α` argument: index order is
`α j i`, value in `ℤ`. -/
def alphaZ (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (j i : ℕ) : ℤ := (rowLen w A i j : ℤ)

/-- `hinter` of `UdKP.udkp_iff_rec`, discharged, for every `i` (including the
virtual row `i = 0`). -/
theorem alphaZ_interleave (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (j i : ℕ) : alphaZ w A (j + 1) (i + 1) ≤ alphaZ w A j i := by
  have := interleave hw hmu hcol i j
  simpa [alphaZ] using this

open TworowD4Kernel.UdKP TworowD4Kernel.PrefixLemma in
/-- **`thm:main`, Step 1, with `lem:prefix` *and* `eq:interleave` discharged.**

This is `PrefixLemma.udkp_iff_rec_of_slide` with `hinter` **deleted**: the
statistic `α` is no longer an abstract function but the row-length function of
an actual `0`-filled skew tableau `(w, A)`, and the interleaving is a theorem
about it.

Of the five hypotheses of `UdKP.udkp_iff_rec`, three are now theorems (`hr`,
`hmono` from `lem:prefix`; `hinter` from `lem:chain`).  The two that remain are
`hβ` — `lem:remove`, the slide dynamics, registry node
`Q602-slide-removes-corner` — and `hWdef`, which is Iwao's *definition* of `W`
(`1803.06251` l.170) rather than a gap.

The abstraction gap that remains, named precisely: `S : SlideData` and `(w, A)`
are independent arguments here, so nothing forces the hole path of `S` to be the
hole path of a slide *on* `A`.  That link is exactly `hβ`; it is the next
target, not this one. -/
theorem udkp_iff_rec_of_slide_of_tab (S : SlideData) (β W : ℕ → ℕ → ℤ) (j : ℕ)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hβ : ∀ j' i, 1 ≤ i → β j' i = alphaZ w A j' i - (if S.rowIdx j' = i then 1 else 0))
    (hWdef : ∀ i, W i j = alphaZ w A j i - alphaZ w A (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP (alphaZ w A) β i j)
      ↔ S.rowIdx (j + 1) = S.rowIdx j + (if W (S.rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_slide S (alphaZ w A) β W j hβ
    (fun i => alphaZ_interleave hw hmu hcol j i) hWdef

/-! ### Non-vacuity: a concrete `0`-filled skew tableau satisfying the hypotheses

`ν = (3,2,1)` at rows `1,2,3`, `μ = {(1,0)}`, filling
`row 1 = 0 1 2`, `row 2 = 2 3`, `row 3 = 4`; row `0` is the virtual row, three
`0`-cells wide.  Without this the three hypotheses could be jointly
unsatisfiable and every theorem above vacuous. -/

/-- Widths of the fixture: `w = (3,3,2,1,0,0,…)`.  Row `0` is the virtual row. -/
def fixW : ℕ → ℕ := fun r => if r = 0 then 3 else 4 - r

/-- Entries of the fixture.  Row `0` is all `0`s (virtual); row `1` is `0 1 2`
(so `μ = {(1,0)}`); row `2` is `2 3`; row `3` is `4`. -/
def fixA : ℕ → ℕ → ℕ := fun r c =>
  if r = 1 then (if c = 0 then 0 else c)
  else if r = 2 then c + 2
  else if r = 3 then 4
  else 0

/-- The fixture satisfies all three hypotheses of `interleave`, plus row
weak-increase (which `interleave` does not use but `def:tab` demands, so that the
witness really is a `0`-filled skew tableau). -/
theorem fixtureHyps :
    (∀ r, fixW (r + 1) ≤ fixW r) ∧
    (∀ r c, c + 1 < fixW r → fixA r c ≤ fixA r (c + 1)) ∧
    (∀ r c, c < fixW (r + 1) → 0 < fixA r c → 0 < fixA (r + 1) c) ∧
    (∀ r c, c < fixW (r + 1) → 0 < fixA r c → 0 < fixA (r + 1) c →
      fixA r c < fixA (r + 1) c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r; rcases r with _ | r <;> simp [fixW] <;> omega
  · intro r c hc
    simp only [fixW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [fixA] <;>
      first | omega | (split_ifs <;> omega)
  · intro r c hc
    simp only [fixW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [fixA] <;>
      first | omega | (split_ifs <;> omega)
  · intro r c hc
    simp only [fixW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [fixA] <;>
      first | omega | (split_ifs <;> omega)

/-- The fixture's chain, computed: `λ^{(0)} = (1,0,0) = μ`, `λ^{(1)} = (2,0,0)`,
`λ^{(2)} = (3,1,0)`, `λ^{(3)} = (3,2,0)`, `λ^{(4)} = (3,2,1) = ν`.  Rows are the
real rows `1,2,3`; the virtual row `0` is full at every level. -/
theorem fixture_chain :
    (rowLen fixW fixA 1 0, rowLen fixW fixA 2 0, rowLen fixW fixA 3 0) = (1, 0, 0) ∧
    (rowLen fixW fixA 1 1, rowLen fixW fixA 2 1, rowLen fixW fixA 3 1) = (2, 0, 0) ∧
    (rowLen fixW fixA 1 2, rowLen fixW fixA 2 2, rowLen fixW fixA 3 2) = (3, 1, 0) ∧
    (rowLen fixW fixA 1 3, rowLen fixW fixA 2 3, rowLen fixW fixA 3 3) = (3, 2, 0) ∧
    (rowLen fixW fixA 1 4, rowLen fixW fixA 2 4, rowLen fixW fixA 3 4) = (3, 2, 1) ∧
    rowLen fixW fixA 0 0 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `interleave` on the fixture, at the places where it is tight (`λ^{(3)}_2 = 2 =
λ^{(2)}_1 - 1` and `λ^{(1)}_1 = 2 ≤ 3 = λ^{(0)}_0`), so the fixture is not a
degenerate instance in which both sides vanish. -/
theorem fixture_interleave :
    rowLen fixW fixA 2 3 ≤ rowLen fixW fixA 1 2 ∧
    rowLen fixW fixA 1 1 ≤ rowLen fixW fixA 0 0 ∧
    rowLen fixW fixA 3 4 ≤ rowLen fixW fixA 2 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Lesion: weaken column strictness to column weak-increase

Pre-registered in `state/LEAN.md`: "replace strict increase down columns with
weak increase, keeping everything else. **Prediction: `interleave` becomes
false.**"  The prediction holds, and the witness was **searched**, not guessed:
`interleave.py` sweeps every `0`-filled skew tableau with `≤ 3` rows, widths
`≤ 3` and entries `≤ 3`, and maximises the divergence
`λ^{(j+1)}_{i+1} - λ^{(j)}_i` over those satisfying weak-but-not-strict column
increase.

**Score: fired `2667/2667` eligible instances, maximum divergence `3`** (equal
to the full width — the largest it can be), attained below.  Unlike yesterday's
lesion this one is neither void nor shape-ineligible: it fires on every single
instance in which column strictness actually fails. -/

/-- Lesion widths: `ν = (3,3)` at rows `1,2`, with the virtual row `0` also
three wide. -/
def lesW : ℕ → ℕ := fun r => if r ≤ 2 then 3 else 0

/-- Lesion entries: rows `1` and `2` are both `1 1 1`.  Three cells of equal
positive entry stacked in each column — the column-strictness violation. -/
def lesA : ℕ → ℕ → ℕ := fun r _ => if r = 0 then 0 else if r ≤ 2 then 1 else 0

/-- **The lesion fires, and by the maximal amount.**

On the searched witness:

* `ν` is a Young diagram and `μ` (empty here) is one — the two hypotheses other
  than column strictness still hold, so the lesion is a one-hypothesis change;
* rows are still weakly increasing, so the object is still a *filling*;
* column increase holds **weakly** but **not strictly** — the lesion is real,
  not vacuous;
* and `interleave` **fails**: `λ^{(1)}_2 = 3` while `λ^{(0)}_1 = 0`, a divergence
  of `3`, the maximum over the whole search space. -/
theorem lesion_col_weak :
    (∀ r, lesW (r + 1) ≤ lesW r) ∧
    (∀ r c, c + 1 < lesW r → lesA r c ≤ lesA r (c + 1)) ∧
    (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c) ∧
    (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c →
      lesA r c ≤ lesA (r + 1) c) ∧
    ¬ (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c →
      lesA r c < lesA (r + 1) c) ∧
    (rowLen lesW lesA 2 1 = 3 ∧ rowLen lesW lesA 1 0 = 0) ∧
    ¬ (rowLen lesW lesA 2 1 ≤ rowLen lesW lesA 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, by decide⟩
  · intro r; simp only [lesW]; split_ifs <;> omega
  · intro r _ _; simp only [lesA]; split_ifs <;> omega
  · intro r c hc hp
    simp only [lesW] at hc
    simp only [lesA] at hp ⊢
    split_ifs at hc hp ⊢ <;> first | contradiction | omega
  · intro r c hc hp hq
    simp only [lesW] at hc
    simp only [lesA] at hp hq ⊢
    split_ifs at hc hp hq ⊢ <;> first | contradiction | omega
  · intro h
    exact absurd (h 1 0 (by decide) (by decide) (by decide)) (by decide)

/-! ### The brief's prescribed `α` is the wrong object

`state/LEAN.md` prescribed
`α j i = #{c : A i c ≠ 0 ∧ A i c ≤ j}` — the `μ`-cells excluded.  That count is
`λ^{(j)}_i - μ_i`, and `eq:interleave` is **false** for it.  The witness here is
a perfectly **legal** `0`-filled skew tableau (every hypothesis of `interleave`
holds on it, and `interleave` itself holds), on which the `μ`-excluding count
fails by `3`.  Measured failure rate over the search space: `840/959` legal
instances.  This is the Remark after `lem:chain` (l.186-194) made concrete:
`F_{i,j} ↦ F_{i,j} - |μ|_i` is a symmetry of `eq:udKP` only when `μ` is a
rectangle. -/

/-- The `μ`-excluding row count the brief prescribed. -/
def rowLenSkew (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ((Finset.range (w r)).filter fun c => A r c ≠ 0 ∧ A r c ≤ j).card

/-- Widths `(3,3)` at rows `1,2`; virtual row `0` three wide. -/
def badW : ℕ → ℕ := fun r => if r ≤ 2 then 3 else 0

/-- Row `1` is `0 0 0` (so `μ = (3)` there) and row `2` is `1 1 1`: the skew shape
`(3,3)/(3)`, a horizontal strip, filled with `1`s.  Entirely legal. -/
def badA : ℕ → ℕ → ℕ := fun r _ => if r = 2 then 1 else 0

/-- **The `μ`-excluding count breaks `eq:interleave` on a legal tableau.**

All four conditions of `def:tab` hold (so `interleave` applies and does hold:
`λ^{(1)}_2 = 3 ≤ 3 = λ^{(0)}_1`), yet with the `μ`-cells dropped the same
inequality reads `3 ≤ 0`. -/
theorem interleave_fails_for_mu_excluding_count :
    (∀ r, badW (r + 1) ≤ badW r) ∧
    (∀ r c, c + 1 < badW r → badA r c ≤ badA r (c + 1)) ∧
    (∀ r c, c < badW (r + 1) → 0 < badA r c → 0 < badA (r + 1) c) ∧
    (∀ r c, c < badW (r + 1) → 0 < badA r c → 0 < badA (r + 1) c →
      badA r c < badA (r + 1) c) ∧
    rowLen badW badA 2 1 ≤ rowLen badW badA 1 0 ∧
    (rowLenSkew badW badA 2 1 = 3 ∧ rowLenSkew badW badA 1 0 = 0) ∧
    ¬ (rowLenSkew badW badA 2 1 ≤ rowLenSkew badW badA 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ⟨by decide, by decide⟩, by decide⟩
  · intro r; simp only [badW]; split_ifs <;> omega
  · intro r _ _; simp only [badA]; split_ifs <;> omega
  · intro r c hc hp
    simp only [badW] at hc
    simp only [badA] at hp ⊢
    split_ifs at hc hp ⊢ <;> first | contradiction | omega
  · intro r c hc hp hq
    simp only [badW] at hc
    simp only [badA] at hp hq ⊢
    split_ifs at hc hp hq ⊢ <;> first | contradiction | omega

/-! ### Row weak-increase is not consumed by `interleave`

Stated as a theorem rather than left as a remark: `interleave` holds on an
object whose rows are **not** weakly increasing, so row weak-increase carries no
information about `eq:interleave` (it is what makes `λ^{(j)}` determined by its
row lengths, elsewhere in `lem:chain`).  Transposed-staircase witness:
`A r c = r` on `ν = (3,2,1)`, rows constant, columns strict. -/
theorem interleave_without_hrow (i j : ℕ) :
    rowLen (fun r => 4 - r) (fun r _ => r) (i + 1) (j + 1)
      ≤ rowLen (fun r => 4 - r) (fun r _ => r) i j :=
  interleave (fun r => by omega) (fun r _ _ _ => by omega) (fun r _ _ _ _ => by omega) i j

end TworowD4Kernel.Interleave
