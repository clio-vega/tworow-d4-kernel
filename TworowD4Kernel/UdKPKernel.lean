/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The algebraic core of udKP for one jeu-de-taquin slide

Formalisation of the arithmetic content of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`
(Lemma `lem:reduce`, Step 1 of `thm:main`, and `cor:Q`), which proves
Katayama–Kakei / Iwao Theorem 2.1 (`arXiv:1803.06251` §2.1 l.200–204 for the
equation, l.207–218 for the statistic; `=` *J. Integrable Syst.* **3** (2018)
xyy011).  PROVE 2026-12-06 c2 verified first-hand that neither Iwao paper
proves Theorem 2.1; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-udkp-jdt-slide`.

## What is and is not here

The tableau combinatorics is *deliberately* absent.  Everything below is stated
for arbitrary integer sequences, with the combinatorial input of the paper proof
appearing as hypotheses:

* `udkp_iff_reduced` — Lemma `lem:reduce`, an iff with **no** hypotheses at all.
* `local_iff_rec` — Step 1 of `thm:main`, an iff needing only `0 ≤ W` and
  monotonicity of `r`.
* `udkp_iff_rec` — the composition: udKP at level `j` for every row `i ≥ 1`
  **iff** `r (j+1) = r j + [W (r j) j = 0]`.

Steps 2–4 of the paper proof (the hole path leaves `μ` at once, `p_{s(j)}` is a
removable corner, `r_{j+1} ≤ r_j + 1`, and `W_{r_j,j} = 0 ↔` the first step is
down) are the genuinely combinatorial half and are **not** formalised: they are
what justifies the hypotheses `hmono`, `hW` and `hslide` supplied here.

Rows are 1-indexed, as in the paper: `a j r` is the `r`-th part of `λ^{(j)}`,
and `psum a i j = |λ^{(j)}|_i = ∑_{r ≤ i} λ^{(j)}_r`.
-/

namespace TworowD4Kernel.UdKP

open Finset

/-- `psum a i j = |λ^{(j)}|_i`, the number of cells of `λ^{(j)}` in rows `1..i`
(Definition `def:tab`: `F_{i,j}(S) = |λ^{(j)}(S)|_i` by Lemma `lem:chain`). -/
def psum (a : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := ∑ r ∈ range i, a j (r + 1)

@[simp] lemma psum_zero (a : ℕ → ℕ → ℤ) (j : ℕ) : psum a 0 j = 0 := by
  simp [psum]

lemma psum_succ (a : ℕ → ℕ → ℤ) (i j : ℕ) :
    psum a (i + 1) j = psum a i j + a j (i + 1) := by
  simp [psum, Finset.sum_range_succ]

/-- The ultradiscrete KP equation at `(i+1, j)` for the pair `(A, B) = (α, β)`:
`F^t_{i,j} + F^{t+1}_{i,j+1} = max (F^t_{i+1,j+1} + F^{t+1}_{i-1,j})
(F^t_{i,j+1} + F^{t+1}_{i,j})`, Iwao `1803.06251` l.200–204.  The row index is
written `i+1` so that `i-1` is `i` and no truncated subtraction occurs. -/
def udKP (α β : ℕ → ℕ → ℤ) (i j : ℕ) : Prop :=
  psum α (i + 1) j + psum β (i + 1) (j + 1)
    = max (psum α (i + 2) (j + 1) + psum β i j)
          (psum α (i + 1) (j + 1) + psum β (i + 1) j)

/-- **Lemma `lem:reduce`.**  With `X = |α^{(j+1)}|_i - |α^{(j)}|_i` and
`Y = |β^{(j+1)}|_i - |β^{(j)}|_i`, udKP at `(i,j)` is equivalent to
`Y - X = max (α^{(j+1)}_{i+1} - β^{(j)}_i) 0` (`eq:reduced`).

Pure cancellation plus "`max` commutes with adding a constant": no hypothesis on
`α`, `β` whatsoever — in particular no partition hypothesis. -/
theorem udkp_iff_reduced (α β : ℕ → ℕ → ℤ) (i j : ℕ) :
    udKP α β i j ↔
      (psum β (i + 1) (j + 1) - psum β (i + 1) j)
          - (psum α (i + 1) (j + 1) - psum α (i + 1) j)
        = max (α (j + 1) (i + 2) - β j (i + 1)) 0 := by
  unfold udKP
  rw [psum_succ α (i + 1) (j + 1), psum_succ β i j, show i + 1 + 1 = i + 2 from rfl]
  omega

/-! ### The counting half of Lemma `lem:remove`

One slide deletes the corner `p_{s(j)} = (r_j, c_j)` from `λ^{(j)}` for every `j`
simultaneously, so `β^{(j)}_i = α^{(j)}_i - [r_j = i]` and hence
`F_{i,j}(B) = F_{i,j}(A) - [r_j ≤ i]`.  The first identity is taken as a
hypothesis (it is the combinatorial content); the second is the sum of the
first, and that is what is proved here. -/

/-- `∑_{r ≤ i} [k = r] = [k ≤ i]` for `k ≥ 1`. -/
lemma sum_indicator (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    ∑ s ∈ range i, (if k = s + 1 then (1 : ℤ) else 0) = if k ≤ i then 1 else 0 := by
  induction i with
  | zero => simp; omega
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega

/-- Lemma `lem:remove`, second display: `F_{i,j}(B) = F_{i,j}(A) - [r_j ≤ i]`. -/
lemma psum_of_corner_removed (α β : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hr : 1 ≤ r j)
    (hβ : ∀ i, 1 ≤ i → β j i = α j i - (if r j = i then 1 else 0)) (i : ℕ) :
    psum β i j = psum α i j - (if r j ≤ i then 1 else 0) := by
  have : psum β i j = ∑ s ∈ range i, (α j (s + 1) - (if r j = s + 1 then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun s _ => hβ (s + 1) (by omega)
  rw [this, Finset.sum_sub_distrib, sum_indicator (r j) hr i]
  rfl

/-! ### Step 1 of `thm:main`: the local statement -/

/-- `eq:local`: `[r_j ≤ i] - [r_{j+1} ≤ i] = max ([r_j = i] - W_{i,j}) 0`. -/
def localEq (W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (i j : ℕ) : Prop :=
  (if r j ≤ i then (1 : ℤ) else 0) - (if r (j + 1) ≤ i then 1 else 0)
    = max ((if r j = i then (1 : ℤ) else 0) - W i j) 0

/-- **Step 1 of `thm:main`.**  `eq:local` holds at level `j` for every row
`i ≥ 1` **iff** `r_{j+1} = r_j + [W_{r_j,j} = 0]`.

The only inputs are `W_{i,j} ≥ 0` (Lemma `lem:chain`, from `eq:interleave`) and
`r_j ≤ r_{j+1}` (Lemma `lem:prefix`).  Note the forward direction: it is what
makes the paper statement an *equivalence*, and it subsumes any lesion on the
recurrence — a path that violates `r_{j+1} = r_j + [W_{r_j,j} = 0]` violates
udKP at row `r_j` or row `r_j + 1`. -/
theorem local_iff_rec (W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hW : ∀ i, 0 ≤ W i j) (hr : 1 ≤ r j) (hmono : r j ≤ r (j + 1)) :
    (∀ i, 1 ≤ i → localEq W r i j)
      ↔ r (j + 1) = r j + (if W (r j) j = 0 then 1 else 0) := by
  constructor
  · intro h
    have h1 := h (r j) hr
    have h2 := h (r j + 1) (by omega)
    unfold localEq at h1 h2
    have e1 : (if r j ≤ r j then (1 : ℤ) else 0) = 1 := by simp
    have e2 : (if r j = r j then (1 : ℤ) else 0) = 1 := by simp
    have e3 : (if r j ≤ r j + 1 then (1 : ℤ) else 0) = 1 := by simp
    have e4 : (if r j = r j + 1 then (1 : ℤ) else 0) = 0 := by simp
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    have hW1 := hW (r j)
    have hW2 := hW (r j + 1)
    split_ifs at h1 h2 ⊢ <;> omega
  · intro hrec i hi
    unfold localEq
    have hWi := hW i
    have hWr := hW (r j)
    rcases lt_trichotomy i (r j) with hlt | heq | hgt
    · have : ¬ (r (j + 1) ≤ i) := by omega
      simp only [if_neg (show ¬ (r j ≤ i) by omega), if_neg this,
        if_neg (show ¬ (r j = i) by omega)]
      omega
    · have hWeq : W (r j) j = W i j := by rw [heq]
      simp only [if_pos (show r j ≤ i by omega), if_pos (show r j = i by omega)]
      split_ifs at hrec ⊢ <;> omega
    · simp only [if_pos (show r j ≤ i by omega), if_neg (show ¬ (r j = i) by omega),
        if_pos (show r (j + 1) ≤ i by split_ifs at hrec <;> omega)]
      omega

/-! ### The composition: udKP at level `j` for all rows, iff the path recurrence -/

/-- udKP at row `i+1`, level `j`, is exactly `eq:local` at row `i+1`.  This is
`lem:reduce` composed with the counting half of `lem:remove`. -/
theorem udkp_iff_local (α β W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hr : ∀ j', 1 ≤ r j')
    (hβ : ∀ j' i, 1 ≤ i → β j' i = α j' i - (if r j' = i then 1 else 0))
    (hWdef : ∀ i, W i j = α j i - α (j + 1) (i + 1))
    (i : ℕ) : udKP α β i j ↔ localEq W r (i + 1) j := by
  rw [udkp_iff_reduced]
  unfold localEq
  rw [psum_of_corner_removed α β r (j + 1) (hr _) (fun s hs => hβ (j + 1) s hs) (i + 1),
    psum_of_corner_removed α β r j (hr _) (fun s hs => hβ j s hs) (i + 1),
    hβ j (i + 1) (by omega), hWdef (i + 1), show i + 1 + 1 = i + 2 from rfl]
  constructor <;> intro h <;> omega

/-- **`thm:main`, Step 1 (the equivalence), assembled.**

For a jeu-de-taquin slide `A ↦ B` with hole path corner rows `(r_j)`:

  udKP holds at `(i, j)` for every row `i ≥ 1`
    ⟺  `r_{j+1} = r_j + [W_{r_j,j}(A) = 0]`.

Hypotheses, all of them combinatorial facts about the slide that the paper
proves and this file assumes:

* `hr`  — `r_j ≥ 1` (rows are 1-indexed; `r_0 = k`, Lemma `lem:prefix`);
* `hmono` — `r_j ≤ r_{j+1}` (Lemma `lem:prefix`);
* `hβ`  — `β^{(j)}_i = α^{(j)}_i - [r_j = i]`, i.e. one slide deletes the corner
  `p_{s(j)}` from `λ^{(j)}` for every `j` simultaneously (Lemma `lem:remove`);
* `hinter` — `α^{(j+1)}_{i+1} ≤ α^{(j)}_i`, the interleaving `eq:interleave`
  (Lemma `lem:chain`, from column strictness);
* `hWdef` — `W_{i,j} = λ^{(j)}_i - λ^{(j+1)}_{i+1}` (Iwao `1803.06251` l.170).

The right-hand condition is proved to *always hold* in Steps 2–4 of the paper,
which are not formalised here; given it, this theorem delivers udKP. -/
theorem udkp_iff_rec (α β W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hr : ∀ j', 1 ≤ r j') (hmono : r j ≤ r (j + 1))
    (hβ : ∀ j' i, 1 ≤ i → β j' i = α j' i - (if r j' = i then 1 else 0))
    (hinter : ∀ i, α (j + 1) (i + 1) ≤ α j i)
    (hWdef : ∀ i, W i j = α j i - α (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP α β i j)
      ↔ r (j + 1) = r j + (if W (r j) j = 0 then 1 else 0) := by
  have hW : ∀ i, 0 ≤ W i j := fun i => by have := hinter i; have := hWdef i; omega
  rw [← local_iff_rec W r j hW (hr j) hmono]
  constructor
  · intro h i hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact (udkp_iff_local α β W r j hr hβ hWdef i').mp (h i')
  · intro h i
    exact (udkp_iff_local α β W r j hr hβ hWdef i).mpr (h (i + 1) (by omega))

/-! ### `cor:Q`: `Q` is the corner-row indicator (Iwao's unproved `φ_k`) -/

/-- `Q_{i,j} = F_{i,j}(A) + F_{i-1,j}(B) - F_{i-1,j}(A) - F_{i,j}(B)`, at row `i+1`. -/
def Qstat (α β : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  psum α (i + 1) j + psum β i j - psum α i j - psum β (i + 1) j

/-- **`cor:Q`.**  `Q_{i,j} = [r_j = i]`.  Combined with `r_0 = k` and the step
rule of `udkp_iff_rec`, this is exactly the combinatorial description of `φ_k`
printed without proof in Iwao `1803.06251` §2.3 (l.359–371). -/
theorem Qstat_eq (α β : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hβ : ∀ i, 1 ≤ i → β j i = α j i - (if r j = i then 1 else 0)) (i : ℕ) :
    Qstat α β i j = if r j = i + 1 then 1 else 0 := by
  unfold Qstat
  rw [psum_succ α i j, psum_succ β i j, hβ (i + 1) (by omega)]
  ring

/-- **`eq:Wplus`, first form.**  `W_{i,j}(B) = W_{i,j}(A) - [r_j = i] + [r_{j+1} = i+1]`:
Lemma `lem:remove` applied twice. -/
theorem Wplus (α β W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j i : ℕ) (hi : 1 ≤ i)
    (hβ : ∀ j' i, 1 ≤ i → β j' i = α j' i - (if r j' = i then 1 else 0))
    (hWdef : ∀ i, W i j = α j i - α (j + 1) (i + 1)) :
    β j i - β (j + 1) (i + 1)
      = W i j - (if r j = i then 1 else 0) + (if r (j + 1) = i + 1 then 1 else 0) := by
  rw [hβ j i hi, hβ (j + 1) (i + 1) (by omega), hWdef i]
  ring

/-- **`eq:Wplus`, second form**, the one Iwao states as "for each nonzero `W_{i,j}`
on the path, decrease it by one and increase the number at the upper neighbour by
one".  Needs the step rule, so it is stated with the recurrence as a hypothesis. -/
theorem Wplus_rule (W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j i : ℕ)
    (hrec : r (j + 1) = r j + (if W (r j) j = 0 then 1 else 0)) :
    W i j - (if r j = i then 1 else 0) + (if r (j + 1) = i + 1 then 1 else 0)
      = W i j - (if r j = i ∧ W i j ≠ 0 then 1 else 0)
          + (if r j = i + 1 ∧ W (i + 1) j ≠ 0 then 1 else 0) := by
  by_cases hA : r j = i <;> by_cases hB : r j = i + 1 <;>
    by_cases hC : W i j = 0 <;> by_cases hD : W (i + 1) j = 0 <;>
      by_cases hE : W (r j) j = 0 <;> simp_all <;> omega

/-! ### Lesion on the tie-break / step rule

`local_iff_rec` is an *equivalence*, so it already contains every lesion on the
recurrence: a hole path whose rows do not satisfy `r_{j+1} = r_j + [W_{r_j,j}=0]`
breaks udKP.  The brief's lesion — drop the increment, `r_{j+1} = r_j` — is the
explicit form, with the failing row named.  It is non-void exactly when
`W_{r_j,j} = 0` somewhere; `TworowD4KernelTests` tabulates an instance in which
that fires at `j = 0, 1`. -/

/-- **Lesion: drop the increment.**  If the path is frozen (`r_{j+1} = r_j`) at a
level where the increment should fire (`W_{r_j,j} = 0`), then `eq:local` — hence
udKP — fails, and it fails at row `r_j`. -/
theorem lesion_drop_increment (W : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (j : ℕ)
    (hfrozen : r (j + 1) = r j) (hfire : W (r j) j = 0) :
    ¬ localEq W r (r j) j := by
  unfold localEq
  rw [hfrozen, hfire, if_pos (le_refl (r j)), if_pos (rfl : r j = r j)]
  norm_num

end TworowD4Kernel.UdKP
