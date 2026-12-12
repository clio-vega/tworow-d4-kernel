/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Rat.Defs
import Lean.Util.CollectAxioms

/-!
# Non-invertibility at the `0`-Hecke point of six-vertex space

This file formalises Corollary 6.2 (`cor:noninv`) of
`~/projects/proofs/2026-12-11-0hecke-six-vertex-locus.tex` together with the two
determinant identities `eq:NdetM` that it rests on.

## The statement being formalised, and the statement that is NOT

The paper's corollary is about the whole `0`-Hecke **locus**: *if `R` generates a
`0`-Hecke action then either `Rcheck = 1` or `det R = 0`.*  Deriving that from here
needs the classification `thm:classification` (Thm 3.2), which is **not** formalised
in this file and is not formalised anywhere in this development.

What is formalised is the conceptual half of the paper's proof, which needs no
classification at all:

* `cor_noninv` — for **one** matrix of six-vertex shape over a field: idempotent and
  `det ≠ 0` together force `Rcheck = 1`.

So `cor_noninv` is a statement about a single matrix, not about the locus.  Read as a
statement about the locus it would be stronger than what is proved here.

## Where the mathematics actually lives

In Mathlib, as it turns out.  "An invertible idempotent is the identity" is
`IsIdempotentElem.iff_eq_one_of_isUnit`
(`Mathlib/Algebra/Group/Idempotent.lean` l.96), stated for an arbitrary monoid.  The
re-statement `invertible_idempotent_eq_one` below is therefore a citation, not a proof:
it is three lines in the paper and zero lines here.  That is the right shape for the
remark in `rem:baxt` — the obstruction to naive Baxterisation is not an accident of one
formula, it is a one-line consequence of a library lemma about monoids.

## Conventions

The matrix convention is taken verbatim from §2 of the `.tex`, basis order `11, 12, 21, 22`:
`Rcheck = P R` has `a₁` and `a₂` on the outer diagonal entries and the middle block
`M = !![c₂, b₂; b₁, c₁]` on `⟨12, 21⟩`.  The `B1`-`B7` relations of the paper depend on
this order; do not permute it.

## External results used

* `IsIdempotentElem.iff_eq_one_of_isUnit` — Mathlib v4.30.0,
  `Mathlib/Algebra/Group/Idempotent.lean` l.96.
* `Matrix.isUnit_iff_isUnit_det` — Mathlib v4.30.0,
  `Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean` l.127.
* The six-vertex weight convention and the identities `eq:NdetM`:
  `proofs/2026-12-11-0hecke-six-vertex-locus.tex` §2, eq. (2.1)-(2.2).  The `0`-Hecke
  generator `π` at weights `(1,1,1,0,1,0)` is case (iii) of `thm:classification` there.
  Baxter's free-fermion invariant `N = a₁a₂ + b₁b₂ - c₁c₂` is standard; see also
  Bump-Naprienko (arXiv:2404.18425) for the groupoid whose composability requires
  invertible weight data, which is exactly what `cor_noninv` denies.
-/

set_option autoImplicit false

namespace TworowD4Kernel.SixVertex

open Matrix

/-! ### The matrices of §2 -/

variable {k : Type*}

/-- `Rcheck = P R` in the basis order `11, 12, 21, 22` of §2, eq. (2.1). -/
def Rcheck [Zero k] (a₁ a₂ b₁ b₂ c₁ c₂ : k) : Matrix (Fin 4) (Fin 4) k :=
  !![a₁, 0,  0,  0;
     0,  c₂, b₂, 0;
     0,  b₁, c₁, 0;
     0,  0,  0,  a₂]

/-- The middle block `M` of §2, acting on `⟨12, 21⟩`. -/
def Mmid (b₁ b₂ c₁ c₂ : k) : Matrix (Fin 2) (Fin 2) k := !![c₂, b₂; b₁, c₁]

/-- Baxter's free-fermion invariant `N = a₁a₂ + b₁b₂ - c₁c₂`. -/
def ffInv [Add k] [Sub k] [Mul k] (a₁ a₂ b₁ b₂ c₁ c₂ : k) : k :=
  a₁ * a₂ + b₁ * b₂ - c₁ * c₂

/-! ### The identities `eq:NdetM` -/

section CommRing

variable [CommRing k] (a₁ a₂ b₁ b₂ c₁ c₂ : k)

/-- `det M = c₁c₂ - b₁b₂` (§2, just before `eq:NdetM`). -/
theorem det_Mmid : (Mmid b₁ b₂ c₁ c₂).det = c₁ * c₂ - b₁ * b₂ := by
  rw [Mmid, Matrix.det_fin_two_of]; ring

/-- `tr M = c₁ + c₂` (§2, just before `eq:NdetM`). -/
theorem trace_Mmid : (Mmid b₁ b₂ c₁ c₂).trace = c₂ + c₁ := by
  simp [Mmid, Matrix.trace_fin_two_of]

/-- First half of `eq:NdetM`: `N = a₁a₂ - det M`.  This is the identity that ties
Baxter's free-fermion invariant to a determinant; trivial once `det M` is unfolded,
and load-bearing for everything in §3-§6 of the paper. -/
theorem freeFermion_eq :
    ffInv a₁ a₂ b₁ b₂ c₁ c₂ = a₁ * a₂ - (Mmid b₁ b₂ c₁ c₂).det := by
  rw [ffInv, det_Mmid]; ring

/-- `det Rcheck = a₁ a₂ (c₁c₂ - b₁b₂)`. -/
theorem det_Rcheck :
    (Rcheck a₁ a₂ b₁ b₂ c₁ c₂).det = a₁ * a₂ * (c₁ * c₂ - b₁ * b₂) := by
  simp [Rcheck, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

/-- Second half of `eq:NdetM`: `det Rcheck = a₁ a₂ det M`. -/
theorem det_Rcheck_eq_mul_det_Mmid :
    (Rcheck a₁ a₂ b₁ b₂ c₁ c₂).det = a₁ * a₂ * (Mmid b₁ b₂ c₁ c₂).det := by
  rw [det_Rcheck, det_Mmid]

end CommRing

/-! ### Statement 1: an invertible idempotent is the identity

This is **Mathlib's** `IsIdempotentElem.iff_eq_one_of_isUnit`.  Re-stated here only to
name it and to fix the form used below; the proof is `.mp` of a library iff. -/

/-- **An invertible idempotent is the identity**, in any monoid.

This is the conceptual content of `cor:noninv`, and it is already in Mathlib as
`IsIdempotentElem.iff_eq_one_of_isUnit` (Mathlib v4.30.0,
`Mathlib/Algebra/Group/Idempotent.lean` l.96).  The paper's three-line argument
`p = p * 1 = p * (p * u) = (p * p) * u = p * u = 1` is Mathlib's `mp` field verbatim.
Recorded as a *finding*: the corollary is a consequence of a library lemma. -/
theorem invertible_idempotent_eq_one {M : Type*} [Monoid M] {p : M}
    (hp : p * p = p) (hu : IsUnit p) : p = 1 :=
  (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hp

/-! ### Statement 4: the corollary -/

section Field

variable {K : Type*} [Field K] (a₁ a₂ b₁ b₂ c₁ c₂ : K)

/-- **Corollary 6.2 (`cor:noninv`), for one matrix.**  A six-vertex `Rcheck` over a field
that is idempotent and nonsingular is the identity.  Contrapositive: a *non-trivial*
idempotent six-vertex `Rcheck` has `det Rcheck = 0`.

This is the single-matrix statement.  It does **not** say the `0`-Hecke locus lies in
`{det R = 0}`; that needs `thm:classification`, which is not formalised. -/
theorem cor_noninv
    (hidem : Rcheck a₁ a₂ b₁ b₂ c₁ c₂ * Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = Rcheck a₁ a₂ b₁ b₂ c₁ c₂)
    (hdet : (Rcheck a₁ a₂ b₁ b₂ c₁ c₂).det ≠ 0) :
    Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = 1 :=
  invertible_idempotent_eq_one hidem
    (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet))

/-- The contrapositive form, which is how the paper uses it in `rem:baxt`: a non-trivial
idempotent is singular, so it is not an invertible weight datum. -/
theorem det_eq_zero_of_idem_of_ne_one
    (hidem : Rcheck a₁ a₂ b₁ b₂ c₁ c₂ * Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = Rcheck a₁ a₂ b₁ b₂ c₁ c₂)
    (hne : Rcheck a₁ a₂ b₁ b₂ c₁ c₂ ≠ 1) :
    (Rcheck a₁ a₂ b₁ b₂ c₁ c₂).det = 0 := by
  by_contra hdet
  exact hne (cor_noninv a₁ a₂ b₁ b₂ c₁ c₂ hidem hdet)

/-- `a₁ a₂ det M = 0` — the corollary rewritten through `eq:NdetM`, which is the form the
paper's own proof produces. -/
theorem mul_det_Mmid_eq_zero_of_idem_of_ne_one
    (hidem : Rcheck a₁ a₂ b₁ b₂ c₁ c₂ * Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = Rcheck a₁ a₂ b₁ b₂ c₁ c₂)
    (hne : Rcheck a₁ a₂ b₁ b₂ c₁ c₂ ≠ 1) :
    a₁ * a₂ * (Mmid b₁ b₂ c₁ c₂).det = 0 := by
  rw [← det_Rcheck_eq_mul_det_Mmid]
  exact det_eq_zero_of_idem_of_ne_one a₁ a₂ b₁ b₂ c₁ c₂ hidem hne

end Field


/-! ### Controls

Four instruments, each checked for *power* — i.e. each must be able to fail.

1. `pi_*` — a non-vacuous instantiation.  If the theorems above were vacuous (no
   six-vertex matrix is ever idempotent) they would still typecheck; these three
   facts show the hypothesis set of `det_eq_zero_of_idem_of_ne_one` is inhabited,
   and that its conclusion is not inherited from `det ≠ 0` being impossible.
2. `lesion_hdet_necessary` — delete `hdet` from `cor_noninv`; the result is FALSE.
3. `lesion_hidem_necessary` — delete `hidem` from `cor_noninv`; the result is FALSE.
4. `sorry_control` + the axiom audit below — see `§Axiom audit`.
-/

section Controls

/-- The `0`-Hecke generator `π` as a six-vertex matrix: case (iii) of
`thm:classification`, weights `(a₁,a₂,b₁,b₂,c₁,c₂) = (1,1,1,0,1,0)`. -/
abbrev piR : Matrix (Fin 4) (Fin 4) ℚ := Rcheck (1 : ℚ) 1 1 0 1 0

/-- `π` is idempotent. -/
theorem piR_idem : piR * piR = piR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piR, Rcheck, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `π` is singular — the conclusion of `cor:noninv`, on the witness. -/
theorem piR_det_eq_zero : piR.det = 0 := by
  rw [piR, det_Rcheck]; ring

/-- `π ≠ 1`: the `(12,12)` entry is `c₂ = 0`. -/
theorem piR_ne_one : piR ≠ 1 := by
  intro h
  have h11 : piR 1 1 = (1 : Matrix (Fin 4) (Fin 4) ℚ) 1 1 := by rw [h]
  simp [piR, Rcheck] at h11

/-- The instantiation, assembled: `det_eq_zero_of_idem_of_ne_one` applied to `π`
really does return `0`, so neither hypothesis is vacuous. -/
theorem piR_nonvacuous : piR.det = 0 :=
  det_eq_zero_of_idem_of_ne_one (1 : ℚ) 1 1 0 1 0 piR_idem piR_ne_one

/-- **Lesion 1: `hdet` is necessary.**  With the nonsingularity hypothesis deleted,
`cor_noninv` is false.  Witness `π` — a genuine non-trivial idempotent, so the
lesioned *statement* is false, not merely unproved by this route. -/
theorem lesion_hdet_necessary :
    ¬ ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℚ,
        Rcheck a₁ a₂ b₁ b₂ c₁ c₂ * Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = Rcheck a₁ a₂ b₁ b₂ c₁ c₂ →
        Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = 1 :=
  fun h => piR_ne_one (h 1 1 1 0 1 0 piR_idem)

/-- **Lesion 2: `hidem` is necessary.**  With idempotency deleted, `cor_noninv` is
false: `Rcheck 2 1 0 0 1 1 = diag(2,1,1,1)` has `det = 2 ≠ 0` and is not `1`.
This witness is on the branch the proof does *not* get for free — the `IsUnit` half
of `invertible_idempotent_eq_one` is satisfied here and the conclusion still fails. -/
theorem lesion_hidem_necessary :
    ¬ ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℚ,
        (Rcheck a₁ a₂ b₁ b₂ c₁ c₂).det ≠ 0 → Rcheck a₁ a₂ b₁ b₂ c₁ c₂ = 1 := by
  intro h
  have hd : (Rcheck (2 : ℚ) 1 0 0 1 1).det ≠ 0 := by rw [det_Rcheck]; norm_num
  have h1 := h 2 1 0 0 1 1 hd
  have h00 : (Rcheck (2 : ℚ) 1 0 0 1 1) 0 0 = (1 : Matrix (Fin 4) (Fin 4) ℚ) 0 0 := by rw [h1]
  simp [Rcheck] at h00

end Controls


/-! ### Axiom audit

`#print axioms` is an **allowlist**, not a detector: it reports what it finds and says
nothing about what it expected, so "no bad axiom seen" is compatible with the
declaration not existing, with its statement having failed to elaborate (an unresolved
identifier swallowed by `autoImplicit`, which is why `autoImplicit` is off in this file),
and with a `native_decide` axiom named `<decl>._native...` that no blocklist enumerates.

`#assert_axioms_exactly` below asserts **equality** with `{propext, Classical.choice,
Quot.sound}` and is an error — not a message — on any discrepancy, including a missing
declaration.  Its power is checked in `SixVertexNoninvAudit.lean` against a deliberately
sorried control, which is kept out of the root import closure so that the CI
`axiom-audit` step (allowlist `propext,Classical.choice,Quot.sound`, root
`TworowD4Kernel`) does not see it. -/

section AxiomAudit

open Lean Elab Command

/-- `#assert_axioms foo uses [a, b, c]` is an **error** unless the set of axioms `foo`
transitively depends on is **exactly** `{a, b, c}`.

Why an explicit expected list rather than a blanket "exactly the standard three":
because the standard three are an upper bound, and asserting them unconditionally is
itself unsound in the other direction — `invertible_idempotent_eq_one` turns out to use
**no axioms at all** (it is a pure monoid computation), and a check that demanded the
three would have had to be weakened to a subset test to pass, which is exactly the
allowlist shape this is meant to replace.  Writing the expected set per declaration
keeps the check an equality: a new axiom dependency *and* a disappearing one both error.
An unknown `foo` errors too, so this cannot pass vacuously. -/
elab "#assert_axioms " i:ident " uses " "[" as:ident,* "]" : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload i
  let axs ← Lean.collectAxioms n
  let found := ((axs.map toString).qsort (· < ·)).toList
  let expected := ((as.getElems.map (fun x => toString x.getId)).qsort (· < ·)).toList
  unless found == expected do
    throwError "AXIOM AUDIT FAILED for {n}:\n  expected exactly {expected}\n  found    {found}"

/-- `#assert_axiom_present foo uses bar` is an **error** unless `foo` transitively
depends on the axiom `bar`.  Used to arm the audit against a sorried control: the
assertion names `sorryAx` explicitly rather than inferring it from an absence. -/
elab "#assert_axiom_present " i:ident " uses " a:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload i
  let axs ← Lean.collectAxioms n
  let want := a.getId
  unless axs.contains want do
    throwError "AXIOM PRESENCE CHECK FAILED for {n}: {want} not among {axs.toList}"

-- Mathlib style bans `#`-commands in library code; these are the point of the section.
set_option linter.hashCommand false

-- `invertible_idempotent_eq_one` is **axiom-free**: the paper's three-line argument is a
-- pure monoid computation, and Mathlib's `IsIdempotentElem.iff_eq_one_of_isUnit` needs no
-- classical input.  Asserted as the empty set, so acquiring a dependency would error.
#assert_axioms invertible_idempotent_eq_one uses []

-- Everything that touches `Matrix.det`, `Field` or `ℚ` picks up the standard three via
-- Mathlib's order/field API.  Asserted as an exact set, in both directions.
#assert_axioms det_Mmid uses [propext, Classical.choice, Quot.sound]
#assert_axioms trace_Mmid uses [propext, Classical.choice, Quot.sound]
#assert_axioms freeFermion_eq uses [propext, Classical.choice, Quot.sound]
#assert_axioms det_Rcheck uses [propext, Classical.choice, Quot.sound]
#assert_axioms det_Rcheck_eq_mul_det_Mmid uses [propext, Classical.choice, Quot.sound]
#assert_axioms cor_noninv uses [propext, Classical.choice, Quot.sound]
#assert_axioms det_eq_zero_of_idem_of_ne_one uses [propext, Classical.choice, Quot.sound]
#assert_axioms mul_det_Mmid_eq_zero_of_idem_of_ne_one uses [propext, Classical.choice, Quot.sound]
#assert_axioms piR_idem uses [propext, Classical.choice, Quot.sound]
#assert_axioms piR_det_eq_zero uses [propext, Classical.choice, Quot.sound]
#assert_axioms piR_ne_one uses [propext, Classical.choice, Quot.sound]
#assert_axioms piR_nonvacuous uses [propext, Classical.choice, Quot.sound]
#assert_axioms lesion_hdet_necessary uses [propext, Classical.choice, Quot.sound]
#assert_axioms lesion_hidem_necessary uses [propext, Classical.choice, Quot.sound]

end AxiomAudit

end TworowD4Kernel.SixVertex
