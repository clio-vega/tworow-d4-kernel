/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Q585 H2, Lemma L6: the telescoping step in `γ_n(β_CM b) = P̃_b`

This module formalises the *index bookkeeping* of Lemma L6 of
`projects/proofs/2026-12-05c2-Q585-H2-citation-chain.tex` (l.150-166, `lem:tele`):
PV's map `γ` applied to `β_CM(b)` has the same recording matrix as Henriques--Kamnitzer's
`P̃_b`, because the row-partial-sums of PV's `d` telescope.

## The external statements being transcribed

* **Pak--Vallejo**, *Combinatorics and geometry of Littlewood--Richardson cones*,
  arXiv `math/0408171`. For `A ∈ LR(λ_PV/μ_PV, ν_PV)` with recording matrix `C = (c_{i,j})`
  (`c_{i,j}` = the number of `j`'s in row `i`), PV set
  `c_{0,0} = 0`, `c_{i,0} = μ_i` for `1 ≤ i ≤ l = ℓ(λ_PV)`, and `c_{k,j} = 0` for `k > l`
  (source `tab7.tex` l.1555-1557); then `γ(A)` has recording matrix
  `d_{i,j} = ∑_{q=0}^{l-j} c_{l-j+i, q} - ∑_{q=0}^{l-j+1} c_{l-j+1+i, q}`
  (source `tab7.tex` l.1599-1600, verified character for character against the tex's
  transcription at l.120-125 on 2026-12-06).
  In our notation `(λ, μ, ν)_PV = (ν, μ, λ)_ours`, so `l = ℓ(λ_PV) = ℓ(ν)`, and L5
  (`lem:pad`) lets us take `l = n`.
* **Henriques--Kamnitzer**, *The octahedron recurrence and gl(n) crystals*:
  `P̃(i,j) = P(j, n-i, i-j) - P(j-1, n-i, i-j+1)` (l.1735), which the tex's display
  identifies with `F (n-i+j) (n-i)` for `F s p = μ_s + #{letter s in rows 1..p of b}`.

## What is formalised here

Only the abstract algebraic identity: with `c` an arbitrary `ℤ`-valued matrix and
`F c s p = ∑_{q=0}^{p} c s q`, the `j`-partial sums of `d` telescope to
`F c (n-i'+i) (n-i') - F c (n+i) n`, and the boundary term `F c (n+i) n` vanishes
when the rows of `c` beyond `n` vanish and `i ≥ 1`.

This is deliberately *less* than Lemma L6 itself. The tableau-level claims — that
`c_{s,q}` for `A = β_CM(b)` really is `#{s in row q of b}`, hence `∑_{q≤p} c_{s,q} = F(s,p)`,
and that the result is `P̃_b(i', i)` — are not formalised; they remain paper-level.
See the registry node `H2-L6-telescoping`.

## Index conventions

`ℕ`-subtraction is truncated, so every lemma that needs `n - j` to behave carries an
explicit `j ≤ n` hypothesis and discharges the index arithmetic with `omega`.
-/

namespace TworowD4Kernel.Q585Tele

open Finset

/-- `F c s p = ∑_{q=0}^{p} c s q`: the row-`s` prefix sum of the recording matrix,
including the column `q = 0` that carries `μ_s`. On `A = β_CM(b)` this is HK's
`F(s,p) = μ_s + #{letter s in rows 1..p of b}` (tex l.156-157). -/
def F (c : ℕ → ℕ → ℤ) (s p : ℕ) : ℤ := ∑ q ∈ range (p + 1), c s q

/-- PV's `d_{i,j}` with `l = n`, transcribed from `math/0408171`, `tab7.tex` l.1599-1600:
`d_{i,j} = ∑_{q=0}^{n-j} c_{n-j+i, q} - ∑_{q=0}^{n-j+1} c_{n-j+1+i, q}`. -/
def d (c : ℕ → ℕ → ℤ) (n i j : ℕ) : ℤ :=
  (∑ q ∈ range (n - j + 1), c (n - j + i) q) -
    (∑ q ∈ range (n - j + 1 + 1), c (n - j + 1 + i) q)

/-- PV's `d` in terms of `F`: `d_{i,j} = G_i(j) - G_i(j-1)` with `G_i(j) = F (n-j+i) (n-j)`.
This is the first line of the proof of `lem:tele`. -/
theorem d_eq_F (c : ℕ → ℕ → ℤ) (n i j : ℕ) :
    d c n i j = F c (n - j + i) (n - j) - F c (n - j + 1 + i) (n - j + 1) := rfl

/-- **The telescoping identity** (Lemma L6, tex l.163-165). For `i' ≤ n`,
`∑_{j=1}^{i'} d_{i,j} = F (n-i'+i) (n-i') - F (n+i) n`. -/
theorem sum_d (c : ℕ → ℕ → ℤ) (n i : ℕ) :
    ∀ i' : ℕ, i' ≤ n →
      ∑ j ∈ Icc 1 i', d c n i j = F c (n - i' + i) (n - i') - F c (n + i) n := by
  intro i'
  induction i' with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : n - (k + 1) + 1 = n - k := by omega
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih (by omega), d_eq_F, h1]
    ring

/-- The boundary term vanishes: `F (n+i) n = 0` once the rows of `c` beyond `n` vanish
(PV's `c_{k,j} = 0` for `k > l`, `tab7.tex` l.1557) and `i ≥ 1`. In the tex: "no letter
exceeds `n`, `μ` has `≤ n` parts". -/
theorem F_boundary_eq_zero (c : ℕ → ℕ → ℤ) (n i : ℕ) (hi : 1 ≤ i)
    (hvan : ∀ s q, n < s → c s q = 0) : F c (n + i) n = 0 :=
  Finset.sum_eq_zero fun _ _ => hvan _ _ (by omega)

/-- **Lemma L6, index form.** For `i' ≤ n` and `i ≥ 1`, with the rows of `c` beyond `n`
vanishing, `∑_{j=1}^{i'} d_{i,j} = F (n-i'+i) (n-i')`. The right-hand side is HK's
`P̃_b(i', i)` (tex l.156-157); that last identification is paper-level, not formalised. -/
theorem sum_d_eq_F (c : ℕ → ℕ → ℤ) (n i i' : ℕ) (hi' : i' ≤ n) (hi : 1 ≤ i)
    (hvan : ∀ s q, n < s → c s q = 0) :
    ∑ j ∈ Icc 1 i', d c n i j = F c (n - i' + i) (n - i') := by
  rw [sum_d c n i i' hi', F_boundary_eq_zero c n i hi hvan, sub_zero]

/-! ### Fidelity check against PV's `γ` on a concrete instance

`n = 3`, `ν = (4,3,2)`, `μ = (4,2)`, `λ = (2,1)`, and `A ∈ LR(ν/μ; λ)` the LR tableau with
entries `(row 1, col 2) = 1`, `(row 2, col 0) = 1`, `(row 2, col 1) = 2` (0-indexed), i.e.
the instance produced by `proofs/code-1205c2-Q585-H2/rho2.py`'s `gamma_pv`. Its padded
recording matrix, `c_{i,0} = μ_i` included, is

```
row 1: 4 0 0
row 2: 2 1 0
row 3: 0 1 1
```

and `gamma_pv` returns the recording matrix `D` with rows `(2,1,1)` and `(0,1,1)`, which is
what `d` below reproduces. -/

/-- The recording matrix of the concrete instance above. -/
def cEx : ℕ → ℕ → ℤ := fun s q =>
  if s = 1 then (if q = 0 then 4 else 0)
  else if s = 2 then (if q = 0 then 2 else if q = 1 then 1 else 0)
  else if s = 3 then (if q = 1 then 1 else if q = 2 then 1 else 0)
  else 0

/-- `cEx` satisfies PV's vanishing convention `c_{k,j} = 0` for `k > l = n = 3`. -/
theorem cEx_vanishing : ∀ s q, 3 < s → cEx s q = 0 := by
  intro s q hs
  have h1 : s ≠ 1 := by omega
  have h2 : s ≠ 2 := by omega
  have h3 : s ≠ 3 := by omega
  simp [cEx, h1, h2, h3]

/-- Fidelity: `d` on `cEx` equals the recording matrix `D` that `rho2.py`'s `gamma_pv`
returns for this instance — rows `i = 1, 2` are `(2,1,1)` and `(0,1,1)`. Row `i = 3` is
`(0,0,0)` (`μ` has only two parts). -/
theorem dEx_eq_gamma_pv :
    (fun (i j : ℕ) => d cEx 3 i j) 1 1 = 2 ∧ (fun (i j : ℕ) => d cEx 3 i j) 1 2 = 1 ∧
    d cEx 3 1 3 = 1 ∧ d cEx 3 2 1 = 0 ∧ d cEx 3 2 2 = 1 ∧ d cEx 3 2 3 = 1 ∧
    d cEx 3 3 1 = 0 ∧ d cEx 3 3 2 = 0 ∧ d cEx 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The telescoping identity, instantiated and evaluated: `∑_{j=1}^{2} d_{1,j} = 3`,
matching `F (3-2+1) (3-2) = F 2 1 = 2 + 1 = 3`. -/
theorem tele_concrete : ∑ j ∈ Icc 1 2, d cEx 3 1 j = 3 := by decide

/-! ### Lesion

Replace the second upper limit `n - j + 1` by `n - j`. The telescoping identity must then
*fail*, and it does, on the instance above at `i = 1`, `i' = 2`: the lesioned sum is `4`,
the true value `3`. -/

/-- PV's `d` with the second summation's upper limit lesioned from `n-j+1` to `n-j`. -/
def dLesion (c : ℕ → ℕ → ℤ) (n i j : ℕ) : ℤ :=
  F c (n - j + i) (n - j) - F c (n - j + 1 + i) (n - j)

/-- The lesioned `d` does **not** satisfy the telescoping identity. -/
theorem lesion_fails :
    ∑ j ∈ Icc 1 2, dLesion cEx 3 1 j ≠ F cEx (3 - 2 + 1) (3 - 2) - F cEx (3 + 1) 3 := by
  decide

/-- The lesioned sum's actual value, for the record: `4`, not `3`. -/
theorem lesion_value : ∑ j ∈ Icc 1 2, dLesion cEx 3 1 j = 4 := by decide

/-! ### The hypothesis `i' ≤ n` is necessary

Not decorative: truncated `ℕ`-subtraction makes `d c n i j` constant for `j ≥ n`, so the
identity genuinely fails past `i' = n`. At `n = 3`, `i = 1`, `i' = 4` on `cEx` the two sides
are different integers. -/
theorem sum_d_hypothesis_necessary :
    ∑ j ∈ Icc 1 4, d cEx 3 1 j ≠ F cEx (3 - 4 + 1) (3 - 4) - F cEx (3 + 1) 3 := by
  decide

end TworowD4Kernel.Q585Tele
