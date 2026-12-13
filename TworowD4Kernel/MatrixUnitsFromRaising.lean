/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.RingTheory.Idempotents
import Mathlib.Data.Matrix.Basis

/-!
# Matrix units from complete orthogonal idempotents and a degree-one raising element

This formalises the *engine* of `thm:units` of
`proofs/2026-12-12-c2-reached-subalgebra-is-a-borel.tex` (l. 189), namely `lem:supp` (l. 168)
and the absorption identity `eq:absorb` (l. 171).  The paper says of that identity that its
force is that "no scalar appears: it is an identity of projectors, not a computation with the
coefficients".  Accordingly **nothing below mentions a field, a vector space, `q`, or the
five vertices**: `A` is an arbitrary ring.

## The hypotheses

* `hortho`  : `P k * P l = if k = l then P k else 0`   (orthogonal idempotents)
* `hsum`    : `∑ k ∈ range (N+1), P k = 1`             (completeness)
* `hvanish` : `N < k → P k = 0`
* `hraise`  : `B * P k = P (k+1) * B * P k`            (`B` raises the weight by *exactly* one)

`hortho` together with `hsum` is exactly Mathlib's `CompleteOrthogonalIdempotents` structure,
transported along `Fin (N+1) → ℕ`; see `completeOrthogonalIdempotents_comp_val`.  The
remaining content — that a degree-one raising element turns those idempotents into matrix
units — has no Mathlib counterpart (searched `Mathlib/RingTheory/`, `Mathlib/Algebra/`,
`Mathlib/Data/Matrix/` for `raising` and for "matrix unit": no hits).

## Which hypothesis does which work

Tracked deliberately, because it is sharper than the paper:

* `pow_mul_eq_proj_mul` and `absorb_of_eq` (the `l = k+m` clause) use **only idempotence and
  `hraise`** — not orthogonality, not `hsum`, not `hvanish`.
* `absorb_of_ne` (the `l ≠ k+m` clause) is where orthogonality enters.
* `hsum` is used *only* for unitality, and `hvanish` *only* for `E_eq_zero_of_lt`.
  Neither is used for the multiplication table.

## Scope — what is NOT here

The paper's `thm:units` also asserts that the `(N+2).choose 2` elements `E a b` are **linearly
independent** and **nonzero**, hence that `R♭ ≅ U_{N+1}(𝕜)`.  Those are *not* consequences of
the hypotheses above: the paper derives them from the explicit five-vertex computation
`B^m e_{w₀} = q^{mk} e_{2^m 1^{N-k-m} 2^k}` (`lem:supp`, nonvanishing half).  So what is proved
here gives a multiplication table — equivalently a *surjection* onto `U_{N+1}` — and **not**
the isomorphism.  This is not a gap in the paper; it is a correct statement of what the
field-free hypotheses can support.  `TworowD4KernelTests` pins it as a checked refutation
rather than a prose disclaimer: hypotheses 1–4 hold in a witness where `E 1 0 = 0`.
-/

namespace TworowD4Kernel.MatrixUnitsFromRaising

variable {A : Type*} [Ring A] {P : ℕ → A} {B : A} {N : ℕ}

section Engine

/-- Idempotence is the diagonal case of `hortho`. -/
theorem idem_of_ortho (hortho : ∀ k l, P k * P l = if k = l then P k else 0) (k : ℕ) :
    P k * P k = P k := by simpa using hortho k k

/-- **Support lemma** (paper `lem:supp`, first claim): `B^m P_k` is supported in row `k+m`.
Uses only idempotence and `hraise`. -/
theorem pow_mul_eq_proj_mul (hidem : ∀ k, P k * P k = P k)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) (m k : ℕ) :
    B ^ m * P k = P (k + m) * (B ^ m * P k) := by
  induction m with
  | zero => simpa using (hidem k).symm
  | succ m ih =>
    have hstep : B ^ (m + 1) * P k = B * (B ^ m * P k) := by
      rw [pow_succ', mul_assoc]
    have hBX : B * (B ^ m * P k) = P (k + m + 1) * (B * (B ^ m * P k)) :=
      calc B * (B ^ m * P k)
          = B * (P (k + m) * (B ^ m * P k)) := by conv_lhs => rw [ih]
        _ = B * P (k + m) * (B ^ m * P k) := by rw [mul_assoc]
        _ = P (k + m + 1) * B * P (k + m) * (B ^ m * P k) := by rw [hraise (k + m)]
        _ = P (k + m + 1) * (B * (P (k + m) * (B ^ m * P k))) := by simp only [mul_assoc]
        _ = P (k + m + 1) * (B * (B ^ m * P k)) := by rw [← ih]
    change B ^ (m + 1) * P k = P (k + m + 1) * (B ^ (m + 1) * P k)
    rw [hstep]; exact hBX

/-- The `l = k + m` clause of `eq:absorb`.  **No orthogonality**: idempotence suffices. -/
theorem absorb_of_eq (hidem : ∀ k, P k * P k = P k)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) (m k : ℕ) :
    P (k + m) * B ^ m * P k = B ^ m * P k := by
  rw [mul_assoc, ← pow_mul_eq_proj_mul hidem hraise m k]

/-- The `l ≠ k + m` clause of `eq:absorb`.  This is where orthogonality is used. -/
theorem absorb_of_ne (hortho : ∀ k l, P k * P l = if k = l then P k else 0)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) {l : ℕ} (m k : ℕ) (h : l ≠ k + m) :
    P l * B ^ m * P k = 0 := by
  rw [mul_assoc, pow_mul_eq_proj_mul (idem_of_ortho hortho) hraise m k, ← mul_assoc,
    hortho l (k + m), if_neg h, zero_mul]

/-- **The engine** (paper `eq:absorb`, l. 171): `Π_l B^m Π_k = δ_{l,k+m} B^m Π_k`. -/
theorem absorb (hortho : ∀ k l, P k * P l = if k = l then P k else 0)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) (l m k : ℕ) :
    P l * B ^ m * P k = if l = k + m then B ^ m * P k else 0 := by
  by_cases h : l = k + m
  · subst h; rw [if_pos rfl, absorb_of_eq (idem_of_ortho hortho) hraise]
  · rw [if_neg h, absorb_of_ne hortho hraise m k h]

end Engine

section Units

/-- The paper's `E_{a,b} := B^{a-b} Π_b` (`thm:units`).  Truncated `ℕ` subtraction; the
hypothesis `b ≤ a` appears where it is needed. -/
def E (P : ℕ → A) (B : A) (a b : ℕ) : A := B ^ (a - b) * P b

@[simp] theorem E_diag (P : ℕ → A) (B : A) (k : ℕ) : E P B k k = P k := by
  simp [E]

/-- **`thm:units`, multiplication table** (paper `eq:units`): the `E a b` multiply as matrix
units.  No scalars, no field, no vertices. -/
theorem E_mul_E (hortho : ∀ k l, P k * P l = if k = l then P k else 0)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) {a b c d : ℕ}
    (hba : b ≤ a) (hdc : d ≤ c) :
    E P B a b * E P B c d = if b = c then E P B a d else 0 := by
  have key : P b * B ^ (c - d) * P d = if b = c then B ^ (c - d) * P d else 0 := by
    rw [absorb hortho hraise, Nat.add_sub_cancel' hdc]
  have expand : E P B a b * E P B c d = B ^ (a - b) * (P b * B ^ (c - d) * P d) := by
    simp only [E, mul_assoc]
  rw [expand, key]
  by_cases h : b = c
  · rw [if_pos h, if_pos h, E, ← mul_assoc, ← pow_add]
    have : a - b + (c - d) = a - d := by omega
    rw [this]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **Unitality**: the diagonal `E`'s sum to `1`.  This is the only use of `hsum`. -/
theorem sum_E_diag (hsum : ∑ k ∈ Finset.range (N + 1), P k = 1) :
    ∑ k ∈ Finset.range (N + 1), E P B k k = 1 := by
  simpa using hsum

/-- `lem:supp`, *vanishing* half (the easy direction): `E a b = 0` once `a > N`.  This is the
only use of `hvanish`.  The converse — `E a b ≠ 0` for `a ≤ N` — is out of scope; see the
module docstring. -/
theorem E_eq_zero_of_lt (hidem : ∀ k, P k * P k = P k)
    (hraise : ∀ k, B * P k = P (k + 1) * B * P k) (hvanish : ∀ k, N < k → P k = 0)
    {a b : ℕ} (hba : b ≤ a) (h : N < a) : E P B a b = 0 := by
  have hs := pow_mul_eq_proj_mul hidem hraise (a - b) b
  rw [Nat.add_sub_cancel' hba] at hs
  rw [E, hs, hvanish a h, zero_mul]

end Units

section MathlibBridge

/-- Hypotheses 1–2 of the paper **are** Mathlib's `CompleteOrthogonalIdempotents`, transported
along `Fin (N+1) → ℕ`.  Recorded so the paper can cite the structure instead of
re-axiomatising it. -/
theorem completeOrthogonalIdempotents_comp_val
    (hortho : ∀ k l, P k * P l = if k = l then P k else 0)
    (hsum : ∑ k ∈ Finset.range (N + 1), P k = 1) :
    CompleteOrthogonalIdempotents (fun i : Fin (N + 1) => P i.val) :=
  ⟨OrthogonalIdempotents.iff_mul_eq.2 fun i j => by
      simpa [Fin.val_inj] using hortho i.val j.val,
   by rw [Fin.sum_univ_eq_sum_range (fun k => P k) (N + 1)]; exact hsum⟩

end MathlibBridge

end TworowD4Kernel.MatrixUnitsFromRaising
