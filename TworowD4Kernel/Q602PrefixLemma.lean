/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.UdKPKernel

/-!
# Lemma `lem:prefix`: the hole path's corner rows start at `≥ 1` and weakly increase

Formalisation of Lemma `lem:prefix` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`, whose purpose
is to **discharge the hypotheses `hr` and `hmono`** of
`TworowD4Kernel.UdKP.udkp_iff_rec` (see `TworowD4Kernel/UdKPKernel.lean`).
Context: Katayama–Kakei / Iwao Theorem 2.1, `arXiv:1803.06251` §2.1 l.200–204
(equation), l.207–218 (statistic), `=` *J. Integrable Syst.* **3** (2018) xyy011.
No English source proves that theorem; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, nodes
`Q602-udkp-arithmetic-core` and `Q602-udkp-prefix-lemma`.

## The model

Following the design note in `state/LEAN.md`: **no `YoungDiagram`** (its `rowLen`
and `colLen` are `Nat.find`, hence not kernel-reducible, so no `decide`) and **no
`Finset.sort`** (`List.mergeSort` goes through `WellFounded.fix`, so `decide`
gets *stuck*).  Everything below is phrased over plain functions `ℕ → ℕ × ℕ` and
`ℕ → ℕ`, so every quantity is a computable `ℕ` and instances are `decide`-able.

A slide is recorded by `SlideData`: the hole path `p 0, …, p L` of
`§One slide`, together with `entry s = A(p s)`.  The chain of
Definition `def:tab` is then *definitional*,
`λ^{(j)} ∩ path = {s : entry s ≤ j}`, so `λ^{(j)} ⊆ λ^{(j+1)}` needs no
hypothesis at all.

## What this buys, precisely

`SlideData` carries **only** facts immediate from the definition of the slide:

* `path`             — each step is *down* or *right* (`§One slide`, the rule);
* `entry_zero`       — `A(p_0) = 0`, as `p_0 ∈ μ` (`p_0` is an inside corner);
* `one_le_row_zero`  — `p_0 = (k, m)` with `k ≥ 1` (rows are 1-indexed).

From these alone, `SlideData.one_le_rowIdx` and `SlideData.rowIdx_mono` give
`hr` and `hmono`.  **Semistandardness is not used.**  That is a finding, not an
omission: the brief pre-registered a lesion "drop column strictness, watch
`hmono` fail", and that lesion is *void* — see `§Lesion` below, where a
`SlideData` violating column strictness is exhibited and `hmono` still holds on
it, while the strictly stronger `r_{j+1} ≤ r_j + 1` (Step 2 of `thm:main`) does
fail.  Column strictness is load-bearing for Step 2, not for `lem:prefix`.
-/

namespace TworowD4Kernel.PrefixLemma

/-! ### Monotone lattice paths -/

/-- `IsPath p L`: the cells `p 0, …, p L` form a lattice path each of whose steps
is *down* (`(r,c) ↦ (r+1,c)`) or *right* (`(r,c) ↦ (r,c+1)`).  This is the slide
rule of `§One slide`: `p_{s+1} = (r+1,c)` if `D ≤ R`, and `(r,c+1)` if `R < D`. -/
def IsPath (p : ℕ → ℕ × ℕ) (L : ℕ) : Prop :=
  ∀ s, s < L → p (s + 1) = ((p s).1 + 1, (p s).2) ∨ p (s + 1) = ((p s).1, (p s).2 + 1)

variable {p : ℕ → ℕ × ℕ} {L : ℕ}

/-- One step does not decrease the row index. -/
theorem IsPath.row_le_succ (h : IsPath p L) {s : ℕ} (hs : s < L) :
    (p s).1 ≤ (p (s + 1)).1 := by
  rcases h s hs with h' | h'
  · rw [h']; exact Nat.le_succ _
  · rw [h']

/-- One step increases the row index by at most one. -/
theorem IsPath.row_succ_le (h : IsPath p L) {s : ℕ} (hs : s < L) :
    (p (s + 1)).1 ≤ (p s).1 + 1 := by
  rcases h s hs with h' | h'
  · rw [h']
  · rw [h']; exact Nat.le_succ _

/-- "a path whose row index is weakly increasing" (`lem:prefix`, last sentence). -/
theorem IsPath.row_mono (h : IsPath p L) {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) :
    (p s).1 ≤ (p t).1 := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            exact le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge s (n + 1) with hlt | hge
      · exact le_trans (ih (by omega) (by omega)) (h.row_le_succ (by omega))
      · obtain rfl : s = n + 1 := by omega
        exact le_refl _

/-- If every step from `a` to `b` is a *right* step, the row is constant on
`[a, b]`.  Used for Step 2 of `thm:main`.  Note this needs neither `IsPath` nor
the bound `L`: a right step is given explicitly at every index in range. -/
theorem row_const_of_right (a b : ℕ) (hab : a ≤ b)
    (hright : ∀ s, a ≤ s → s < b → p (s + 1) = ((p s).1, (p s).2 + 1)) :
    (p b).1 = (p a).1 := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            rfl
  | succ n ih =>
      rcases Nat.lt_or_ge a (n + 1) with hlt | hge
      · have hn : (p (n + 1)).1 = (p n).1 := by rw [hright n (by omega) (by omega)]
        rw [hn]
        exact ih (by omega) fun s h1 h2 => hright s h1 (by omega)
      · obtain rfl : a = n + 1 := by omega
        rfl

/-! ### `s(j) = max {s : p s ∈ λ^{(j)}}`, as a structural recursion

`Nat.find` and `Finset.max` are both unusable here (not kernel-reducible), so the
maximum is taken by a downward scan, which *is*. -/

/-- `lastTrue f n` is the largest `s ≤ n` with `f s = true`, or `0` if there is
none.  With `f 0 = true` — which is `p_0 ∈ λ^{(j)}`, the "this is well defined"
remark before `lem:prefix` — it is exactly `max {s ≤ n : f s}`. -/
def lastTrue (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f (n + 1) then n + 1 else lastTrue f n

theorem lastTrue_le (f : ℕ → Bool) (n : ℕ) : lastTrue f n ≤ n := by
  induction n with
  | zero => exact le_refl _
  | succ m ih =>
      by_cases h : f (m + 1) = true
      · rw [lastTrue, if_pos h]
      · rw [lastTrue, if_neg h]; omega

/-- `lastTrue` lands on a `true` value (given `f 0 = true`). -/
theorem lastTrue_mem (f : ℕ → Bool) (h0 : f 0 = true) (n : ℕ) :
    f (lastTrue f n) = true := by
  induction n with
  | zero => exact h0
  | succ m ih =>
      by_cases h : f (m + 1) = true
      · rw [lastTrue, if_pos h]; exact h
      · rw [lastTrue, if_neg h]; exact ih

/-- `lastTrue` is an upper bound for every `true` value in range: maximality. -/
theorem le_lastTrue (f : ℕ → Bool) {s n : ℕ} (hs : f s = true) (hsn : s ≤ n) :
    s ≤ lastTrue f n := by
  induction n with
  | zero => simpa [lastTrue] using hsn
  | succ m ih =>
      by_cases h : f (m + 1) = true
      · rw [lastTrue, if_pos h]; exact hsn
      · rw [lastTrue, if_neg h]
        have hne : s ≠ m + 1 := fun he => h (he ▸ hs)
        exact ih (by omega)

/-- Contrapositive of maximality: nothing in range beyond `lastTrue` is `true`. -/
theorem not_of_lastTrue_lt (f : ℕ → Bool) {s n : ℕ} (hlt : lastTrue f n < s)
    (hsn : s ≤ n) : f s = false := by
  by_contra hcon
  exact absurd (le_lastTrue f (by simpa using hcon) hsn) (by omega)

/-- "Monotonicity of `s(j)` in `j` is immediate from `λ^{(j)} ⊆ λ^{(j+1)}`"
(`lem:prefix`).  Note that *only* nestedness is used — no Young-diagram
property, no semistandardness. -/
theorem lastTrue_mono {f g : ℕ → Bool} (h0 : f 0 = true)
    (hfg : ∀ s, f s = true → g s = true) (n : ℕ) :
    lastTrue f n ≤ lastTrue g n :=
  le_lastTrue g (hfg _ (lastTrue_mem f h0 n)) (lastTrue_le f n)

/-! ### The data of one slide -/

/-- One jeu-de-taquin slide, recorded along its hole path.

`p s` is the `s`-th cell of the hole path `p_0, …, p_L` of `§One slide`, and
`entry s = A(p s)` is the entry of the ambient `0`-filled skew tableau `A`
(Definition `def:tab`) at that cell.  The chain
`λ^{(j)}(A) = {(r,c) ∈ ν : A(r,c) ≤ j}` restricted to the path is then
`{s : entry s ≤ j}`, which is why `mem` below is a *definition* and
`λ^{(j)} ⊆ λ^{(j+1)}` is a *theorem*.

The three fields are exactly the facts immediate from the definition of the
slide; in particular **semistandardness of `A` is not among them**. -/
structure SlideData where
  /-- `p s` is the `s`-th cell `p_s` of the hole path, 1-indexed in both coordinates. -/
  p : ℕ → ℕ × ℕ
  /-- The hole path is `p 0, …, p L`. -/
  L : ℕ
  /-- `entry s = A(p s)`. -/
  entry : ℕ → ℕ
  /-- Each step is down or right: the slide rule of `§One slide`. -/
  path : IsPath p L
  /-- `A(p_0) = 0`: `p_0` is an inside corner, so it lies in `μ`
  (Definition `def:tab`: `S = 0` exactly on `μ`).  This is the
  "`p_0 ∈ μ = λ^{(0)}(A) ⊆ λ^{(j)}(A)`" of the display before `lem:prefix`. -/
  entry_zero : entry 0 = 0
  /-- `p_0 = (k, m)` with `k ≥ 1`: rows are indexed from `1`. -/
  one_le_row_zero : 1 ≤ (p 0).1

namespace SlideData

variable (S : SlideData)

/-- `[p s ∈ λ^{(j)}(A)]`.  Definitional, by `def:tab`. -/
def mem (j s : ℕ) : Bool := decide (S.entry s ≤ j)

/-- `p_0 ∈ λ^{(j)}(A)` for every `j` — the well-definedness of `s(j)`. -/
@[simp] theorem mem_zero (j : ℕ) : S.mem j 0 = true := by
  simp [mem, S.entry_zero]

/-- `λ^{(j)}(A) ⊆ λ^{(j+1)}(A)` (`lem:chain`), here a one-line consequence of
the definition of the chain rather than a hypothesis. -/
theorem mem_nest (j s : ℕ) (h : S.mem j s = true) : S.mem (j + 1) s = true := by
  simp only [mem, decide_eq_true_eq] at h ⊢; omega

/-- `s(j) := max {s : p_s ∈ λ^{(j)}(A)}`, the display before `lem:prefix`. -/
def sIdx (j : ℕ) : ℕ := lastTrue (S.mem j) S.L

/-- `r_j`, the row of `p_{s(j)}`. -/
def rowIdx (j : ℕ) : ℕ := (S.p (S.sIdx j)).1

/-- `c_j`, the column of `p_{s(j)}`. -/
def colIdx (j : ℕ) : ℕ := (S.p (S.sIdx j)).2

theorem sIdx_le (j : ℕ) : S.sIdx j ≤ S.L := lastTrue_le _ _

/-- `p_{s(j)} ∈ λ^{(j)}(A)`.  This is the second claim of `lem:prefix`,
`c_j ≤ λ^{(j)}(A)_{r_j}`, in membership form: the inequality on row lengths is
this together with "rows of `λ^{(j)}` are initial segments", which is the first
sentence of the proof of `lem:chain` and is not re-proved here. -/
theorem mem_sIdx (j : ℕ) : S.mem j (S.sIdx j) = true :=
  lastTrue_mem _ (S.mem_zero j) _

/-- Maximality of `s(j)`: no later path cell is in `λ^{(j)}(A)`. -/
theorem not_mem_of_sIdx_lt {j s : ℕ} (hlt : S.sIdx j < s) (hsL : s ≤ S.L) :
    S.mem j s = false :=
  not_of_lastTrue_lt _ hlt hsL

/-- **`lem:prefix`: `s(j)` is weakly increasing in `j`.** -/
theorem sIdx_mono (j : ℕ) : S.sIdx j ≤ S.sIdx (j + 1) :=
  lastTrue_mono (S.mem_zero j) (S.mem_nest j) _

/-- **`lem:prefix`: `r_j` is weakly increasing in `j`** — the hypothesis `hmono`
of `TworowD4Kernel.UdKP.udkp_iff_rec`, now a theorem. -/
theorem rowIdx_mono (j : ℕ) : S.rowIdx j ≤ S.rowIdx (j + 1) :=
  S.path.row_mono (S.sIdx_mono j) (S.sIdx_le (j + 1))

/-- Every corner row is at least the starting row `k`. -/
theorem row_zero_le_rowIdx (j : ℕ) : (S.p 0).1 ≤ S.rowIdx j :=
  S.path.row_mono (Nat.zero_le _) (S.sIdx_le j)

/-- **`lem:prefix`: `r_j ≥ 1`** — the hypothesis `hr` of
`TworowD4Kernel.UdKP.udkp_iff_rec`, now a theorem.  (The paper gets this from
`r_0 = k`; the route here is shorter and needs `lem:leavemu` nowhere.) -/
theorem one_le_rowIdx (j : ℕ) : 1 ≤ S.rowIdx j :=
  le_trans S.one_le_row_zero (S.row_zero_le_rowIdx j)

/-! ### The first claim of `lem:prefix`: the path cells in `λ^{(j)}` form a prefix

This is the claim that feeds `lem:remove`, and it is the only part of
`lem:prefix` that uses semistandardness of `A` — in the form "entries weakly
increase along the hole path", which is rows-weakly-increasing at a right step
and columns-strictly-increasing at a down step. -/

/-- Semistandardness of `A`, restricted to the hole path.  A right step
`(r,c) ↦ (r,c+1)` weakly increases the entry because rows of `A` weakly
increase; a down step `(r,c) ↦ (r+1,c)` *strictly* increases it because columns
of `A` strictly increase among positive values, and `lem:leavemu` guarantees
that every comparison along the path is between positive entries. -/
def Semistandard : Prop :=
  ∀ s, s < S.L →
    (S.p (s + 1) = ((S.p s).1 + 1, (S.p s).2) → S.entry s < S.entry (s + 1)) ∧
    (S.p (s + 1) = ((S.p s).1, (S.p s).2 + 1) → S.entry s ≤ S.entry (s + 1))

/-- Entries weakly increase along the hole path.  Equivalently: every `λ^{(j)}`
is closed under moving back along the path, which is the down-closure of a Young
diagram specialised to the path's two step directions. -/
theorem entry_le_succ (hss : S.Semistandard) {s : ℕ} (hs : s < S.L) :
    S.entry s ≤ S.entry (s + 1) := by
  rcases S.path s hs with h' | h'
  · exact le_of_lt ((hss s hs).1 h')
  · exact (hss s hs).2 h'

theorem entry_mono (hss : S.Semistandard) {s t : ℕ} (hst : s ≤ t) (htL : t ≤ S.L) :
    S.entry s ≤ S.entry t := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            exact le_refl _
  | succ n ih =>
      rcases Nat.lt_or_ge s (n + 1) with hlt | hge
      · exact le_trans (ih (by omega) (by omega)) (S.entry_le_succ hss (by omega))
      · obtain rfl : s = n + 1 := by omega
        exact le_refl _

/-- **`lem:prefix`, first claim.**  `{p_0, …, p_L} ∩ λ^{(j)}(A) = {p_0, …, p_{s(j)}}`:
a path cell in range lies in `λ^{(j)}(A)` exactly when its index is at most
`s(j)`. -/
theorem mem_iff_le_sIdx (hss : S.Semistandard) (j : ℕ) {s : ℕ} (hsL : s ≤ S.L) :
    S.mem j s = true ↔ s ≤ S.sIdx j := by
  constructor
  · intro h; exact le_lastTrue _ h hsL
  · intro h
    have h1 : S.entry s ≤ S.entry (S.sIdx j) :=
      S.entry_mono hss h (S.sIdx_le j)
    have h2 := S.mem_sIdx j
    simp only [mem, decide_eq_true_eq] at h2 ⊢
    omega

/-- `r_0 = k`, the last claim of `lem:prefix`.  The hypothesis `h1` is
`p_1 ∉ μ`, i.e. `lem:leavemu`; it is supplied, not proved, here. -/
theorem sIdx_zero_eq (hss : S.Semistandard) (h1 : 1 ≤ S.entry 1) : S.sIdx 0 = 0 := by
  by_contra hcon
  have hpos : 1 ≤ S.sIdx 0 := by omega
  have h1L : (1 : ℕ) ≤ S.L := le_trans hpos (S.sIdx_le 0)
  have hm := (S.mem_iff_le_sIdx hss 0 (s := 1) h1L).mpr hpos
  simp only [mem, decide_eq_true_eq] at hm
  omega

theorem rowIdx_zero_eq (hss : S.Semistandard) (h1 : 1 ≤ S.entry 1) :
    S.rowIdx 0 = (S.p 0).1 := by
  rw [rowIdx, S.sIdx_zero_eq hss h1]

/-! ### Stretch goal: Step 2 of `thm:main`, `r_{j+1} ≤ r_j + 1`

This is where column strictness becomes load-bearing. -/

/-- **Step 2 of `thm:main`: `r_{j+1} ≤ r_j + 1`.**

Proof as in the paper: for `s(j) < s ≤ s(j+1)` the cell `p_s` lies in
`λ^{(j+1)} ∖ λ^{(j)}`, so `entry s = j+1` exactly; a down step between two such
cells would put two equal positive entries in one column, contradicting column
strictness.  So every step strictly inside the window is a right step and the
row can only move on the first one. -/
theorem rowIdx_succ_le (hss : S.Semistandard) (j : ℕ) :
    S.rowIdx (j + 1) ≤ S.rowIdx j + 1 := by
  have hab := S.sIdx_mono j
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · rw [rowIdx, rowIdx, ← heq]; omega
  -- every cell strictly after `s(j)` and at most `s(j+1)` has entry exactly `j+1`
  have hwin : ∀ s, S.sIdx j < s → s ≤ S.sIdx (j + 1) → S.entry s = j + 1 := by
    intro s h1 h2
    have hsL : s ≤ S.L := le_trans h2 (S.sIdx_le (j + 1))
    have hlo : S.mem j s = false := S.not_mem_of_sIdx_lt h1 hsL
    have hhi : S.mem (j + 1) s = true :=
      (S.mem_iff_le_sIdx hss (j + 1) hsL).mpr h2
    simp only [mem, decide_eq_true_eq, decide_eq_false_iff_not] at hlo hhi
    omega
  -- hence every step strictly inside the window is a right step
  have hright : ∀ s, S.sIdx j + 1 ≤ s → s < S.sIdx (j + 1) →
      S.p (s + 1) = ((S.p s).1, (S.p s).2 + 1) := by
    intro s h1 h2
    have hsL : s < S.L := lt_of_lt_of_le h2 (S.sIdx_le (j + 1))
    have e1 : S.entry s = j + 1 := hwin s (by omega) (by omega)
    have e2 : S.entry (s + 1) = j + 1 := hwin (s + 1) (by omega) (by omega)
    rcases S.path s hsL with h' | h'
    · exact absurd ((hss s hsL).1 h') (by omega)
    · exact h'
  have hconst : (S.p (S.sIdx (j + 1))).1 = (S.p (S.sIdx j + 1)).1 :=
    row_const_of_right (p := S.p) _ _ (by omega) hright
  have hstep : (S.p (S.sIdx j + 1)).1 ≤ (S.p (S.sIdx j)).1 + 1 :=
    S.path.row_succ_le (lt_of_lt_of_le hlt (S.sIdx_le (j + 1)))
  rw [rowIdx, rowIdx, hconst]
  exact hstep

/-- Combining `lem:prefix` with Step 2: the increment of `r` is in `{0, 1}`,
which is what `TworowD4Kernel.UdKP.local_iff_rec` consumes. -/
theorem rowIdx_succ_mem (hss : S.Semistandard) (j : ℕ) :
    S.rowIdx (j + 1) = S.rowIdx j ∨ S.rowIdx (j + 1) = S.rowIdx j + 1 := by
  have h1 := S.rowIdx_mono j
  have h2 := S.rowIdx_succ_le hss j
  omega

end SlideData


/-! ### Non-vacuity: a genuine semistandard instance

Externally computed by `projects/proofs/code-1207c2-lean-prefix/slide.py`, which
enumerates the `0`-filled semistandard skew tableaux of shape `ν/μ` for
`ν = (3,3,2)`, `μ = (2,1)` and runs the slide rule of `§One slide`.  The instance
below is the one in that enumeration with the most movement in `r`: the hole path
`(1,2) → (2,2) → (3,2)` of the tableau with skew entries making
`A(1,2) = 0`, `A(2,2) = 1`, `A(3,2) = 2`.  Its corner rows are
`r = (1, 2, 3, 3, …)`, so both theorems below are asserted at a `j` where `r`
genuinely moves — they are not vacuously about a constant. -/

/-- Hole path cells `p_0, p_1, p_2` of the fixture. -/
def genP : ℕ → ℕ × ℕ := fun s => [(1, 2), (2, 2), (3, 2)].getD s (3, 2)

/-- Entries `A(p_s)` of the fixture. -/
def genE : ℕ → ℕ := fun s => [0, 1, 2].getD s 2

/-- The fixture as a `SlideData`.  All three fields are `decide`-checked. -/
def genSlide : SlideData where
  p := genP
  L := 2
  entry := genE
  path := by unfold IsPath; decide
  entry_zero := by decide
  one_le_row_zero := by decide

/-- The fixture really is semistandard along its path, so every theorem in this
file applies to it: the hypothesis set is satisfiable. -/
theorem genSlide_semistandard : genSlide.Semistandard := by
  unfold SlideData.Semistandard; decide

/-- `s(j) = (0, 1, 2, 2)` and `r_j = (1, 2, 3, 3)` on the fixture: `r` moves
twice, so `rowIdx_mono` and `rowIdx_succ_le` are non-trivial here. -/
theorem genSlide_rows :
    (genSlide.sIdx 0, genSlide.sIdx 1, genSlide.sIdx 2, genSlide.sIdx 3) = (0, 1, 2, 2) ∧
    (genSlide.rowIdx 0, genSlide.rowIdx 1, genSlide.rowIdx 2, genSlide.rowIdx 3) =
      (1, 2, 3, 3) := by
  constructor <;> decide

/-- The census behind the fixture, for the record: over `38620` semistandard
instances (shapes `ν ∈ {(3,3,2),(4,3,2),(3,2,2),(4,4,3)}`, `μ` from a list of
five, `3000` random fillings each, every inside corner, `j ≤ 6`),
`r_j` was weakly increasing `38620/38620`, `r_{j+1} ≤ r_j + 1` held
`38620/38620`, and `r` was non-constant in `19993/38620`.  See
`code-1207c2-lean-prefix/slide.py`. -/
theorem genSlide_r_zero_eq : genSlide.rowIdx 0 = (genSlide.p 0).1 :=
  genSlide.rowIdx_zero_eq genSlide_semistandard (by decide)

/-! ### Lesion: drop column strictness

Pre-registered in `state/LEAN.md`: "for `hmono`: drop **column strictness** from
`IsSemistandard` and exhibit an instance where `r_j ≤ r_{j+1}` **fails**".

**That lesion is void, and this section proves it so.**  `rowIdx_mono` and
`one_le_rowIdx` never mention `Semistandard`; their proofs consume only `path`
(steps are down-or-right) and the definitional nestedness `mem_nest`.  So no
instance violating column strictness can break `hmono`, and the lesion carries
no information about `lem:prefix`.

What column strictness *is* load-bearing for is the strictly stronger Step 2 of
`thm:main`, `r_{j+1} ≤ r_j + 1` (`rowIdx_succ_le`).  So the lesion is retargeted
there.  The witness was **searched**, not taken first: `slide.py` sweeps all
down/right step sequences of length `L ≤ 4` and all weakly-increasing entry
vectors with values `< 3`, and maximises `r_{j+1} - r_j` over the
*non*-semistandard ones.  The maximum is `4`, attained below — four times the
bound. -/

/-- Lesion witness path: four down steps, `(1,1) → (2,1) → (3,1) → (4,1) → (5,1)`. -/
def lesP : ℕ → ℕ × ℕ := fun s => [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1)].getD s (5, 1)

/-- Lesion witness entries: `0, 1, 1, 1, 1`.  The four repeated `1`s are the
column-strictness violation — four cells of equal positive entry stacked in
column `1`. -/
def lesE : ℕ → ℕ := fun s => [0, 1, 1, 1, 1].getD s 1

/-- The lesion witness is a **legal** `SlideData`: all three structure fields
hold.  (This is the non-vacuity check the brief demands — a lesioned instance
that failed to be a `SlideData` at all would prove nothing.) -/
def lesionSlide : SlideData where
  p := lesP
  L := 4
  entry := lesE
  path := by unfold IsPath; decide
  entry_zero := by decide
  one_le_row_zero := by decide

/-- **The lesion fires on Step 2, and is void on `lem:prefix`.**

On the searched witness:

* column strictness fails (`¬ Semistandard`) — the lesion is real, not vacuous;
* `r_1 = 5` while `r_0 = 1`, so `r_{j+1} ≤ r_j + 1` fails **by 4** — the maximum
  divergence over the whole search space, so `Semistandard` is genuinely
  load-bearing in `rowIdx_succ_le`;
* **and yet `r_0 ≤ r_1` still holds**, as do `1 ≤ r_0` and `1 ≤ r_1`.  The
  pre-registered lesion on `hmono` therefore cannot fire, on this instance or
  any other. -/
theorem lesion_col_strict :
    ¬ lesionSlide.Semistandard ∧
      (lesionSlide.rowIdx 0 = 1 ∧ lesionSlide.rowIdx 1 = 5) ∧
      ¬ (lesionSlide.rowIdx 1 ≤ lesionSlide.rowIdx 0 + 1) ∧
      lesionSlide.rowIdx 0 ≤ lesionSlide.rowIdx 1 := by
  refine ⟨?_, ⟨by decide, by decide⟩, by decide, by decide⟩
  unfold SlideData.Semistandard
  decide

/-- The void half of the lesion, stated as a theorem rather than an observation:
`hmono` and `hr` hold on **every** `SlideData`, column-strict or not — in
particular on the lesion witness.  This is why the pre-registered lesion was
mis-specified. -/
theorem lesion_void_for_prefix (j : ℕ) :
    lesionSlide.rowIdx j ≤ lesionSlide.rowIdx (j + 1) ∧ 1 ≤ lesionSlide.rowIdx j :=
  ⟨lesionSlide.rowIdx_mono j, lesionSlide.one_le_rowIdx j⟩

/-! ### The payoff: `udkp_iff_rec` with `hr` and `hmono` removed -/

open TworowD4Kernel.UdKP in
/-- **`thm:main`, Step 1, with `lem:prefix` discharged.**

This is `TworowD4Kernel.UdKP.udkp_iff_rec` with the two hypotheses `hr`
(`r_j ≥ 1`) and `hmono` (`r_j ≤ r_{j+1}`) **deleted**: they are now theorems
about the slide, `SlideData.one_le_rowIdx` and `SlideData.rowIdx_mono`.

The three hypotheses that remain are the ones `lem:prefix` was never going to
supply: `hβ` is `lem:remove`, `hinter` is `eq:interleave` (`lem:chain`), and
`hWdef` is Iwao's definition of `W` (`1803.06251` l.170). -/
theorem udkp_iff_rec_of_slide (S : SlideData) (α β W : ℕ → ℕ → ℤ) (j : ℕ)
    (hβ : ∀ j' i, 1 ≤ i → β j' i = α j' i - (if S.rowIdx j' = i then 1 else 0))
    (hinter : ∀ i, α (j + 1) (i + 1) ≤ α j i)
    (hWdef : ∀ i, W i j = α j i - α (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP α β i j)
      ↔ S.rowIdx (j + 1) = S.rowIdx j + (if W (S.rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec α β W S.rowIdx j S.one_le_rowIdx (S.rowIdx_mono j) hβ hinter hWdef

end TworowD4Kernel.PrefixLemma
