/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The absorbing pole of the multiplicative formal group law

Formalisation of `lem:pole` and the mechanism of `thm:main` of
`proofs/2026-12-12-row-yb-algebra-at-the-singular-point.tex` (Clio, 12 Dec 2026), which
concerns the Gorbounov–Korff braid matrix of the five-vertex model
(arXiv:1408.4718, Prop. 5.2 and Cor. 5.4).

## The point of this file

The paper's `thm:main` is stated about a monodromy matrix built from `R`-matrices acting on
`V ⊗ W`, `V = 𝕜²`, `W = V^{⊗N}`. **It has no matrix content whatsoever.** Stripped of the
matrices, the field and the six vertices, the statement is: *a product indexed by a list,
whose factors are a fixed function evaluated at an absorbing fixed point, is a power.* That
is `List.prod_eq_pow_card`, already in Mathlib, for an arbitrary monoid. So the mathematical
content of this file is entirely in Part 1 — one line of formal group law arithmetic — and
Part 2 is an identification, not a proof.

## Part 1: the formal group law

`fglSub β x y` is `x ⊖ y = (x - y) / (1 + β y)`, the subtraction of the multiplicative formal
group law `x ⊕ y = x + y + β x y` (`eq:fgl` of the paper). The key identity is
`one_add_mul_fglSub`: the coordinate `ξ(x) := 1 + β x` is *multiplicative* for `⊖`.

### Finding: `lem:pole` is stated with a hypothesis it does not use

The paper states `lem:pole` as "Let `β ≠ 0`. For all `x, t` with `1 + β t ≠ 0`, …". The
hypothesis `β ≠ 0` is **not used** by either the key identity or the `⊖ = 0` characterisation:
`one_add_mul_fglSub` and `fglSub_eq_zero_iff` below are proved from `1 + β t ≠ 0` alone, and
at `β = 0` the identity degenerates correctly (`fglSub 0 x t = x - t` and both sides are `1`).
It is not used by the absorbing-point consequence either, where it is *derivable*: the
hypothesis `1 + β x = 0` already forces `β ≠ 0` (see `ne_zero_of_one_add_mul_eq_zero`). So
`β ≠ 0` is needed only to *name* the point `-β⁻¹`, i.e. in `fglSub_pole_fixed`, not in the
lemma proper. The paper's hypothesis is harmless but not minimal.

## Part 2: the mechanism of `thm:main`

`prod_const_of_absorbing` and `prod_indep_of_inhomogeneities`: for *any* monoid `M` and *any*
`R : 𝕜 → M`, a product over a list of inhomogeneities `ts` of `R (x* ⊖ tⱼ)` depends on `ts`
only through its length, as soon as `x*` is a fixed point of `⊖ ·` on `ts`. Instantiated at
`x* = -β⁻¹` by Part 1, this is `thm:main`(a): the monodromy `T(-1/β; t)` forgets `t`. The
inhomogeneity permutation that obstructs GK Cor. 5.4 then has nothing to permute.
-/

namespace TworowD4Kernel.AbsorbingPole

variable {k : Type*} [Field k] {β x y t : k}

/-! ### The group law in the multiplicative coordinate -/

/-- The addition of the multiplicative formal group law, `x ⊕ y = x + y + β x y`. -/
def fglAdd (β x y : k) : k := x + y + β * x * y

/-- The subtraction of the multiplicative formal group law, `x ⊖ y = (x - y) / (1 + β y)`.
`eq:fgl` of the paper. -/
def fglSub (β x y : k) : k := (x - y) / (1 + β * y)

/-- `ξ(x) := 1 + β x` is the multiplicative coordinate: it turns `⊕` into multiplication.
This needs **no hypotheses at all**, and it is the reason everything else in this file is
true. -/
theorem one_add_mul_fglAdd (β x y : k) :
    1 + β * fglAdd β x y = (1 + β * x) * (1 + β * y) := by
  unfold fglAdd; ring

/-- **`lem:pole`, key identity `eq:key`.** `ξ` is multiplicative for `⊖` as well:
`1 + β (x ⊖ t) = (1 + β x) / (1 + β t)`.

Note the absence of `β ≠ 0`: the paper's hypothesis is not needed here. -/
theorem one_add_mul_fglSub (ht : 1 + β * t ≠ 0) :
    1 + β * fglSub β x t = (1 + β * x) / (1 + β * t) := by
  unfold fglSub
  field_simp
  ring

/-- **`lem:pole`, second consequence.** `x ⊖ t = 0` iff `x = t`. No `β ≠ 0` needed. -/
theorem fglSub_eq_zero_iff (ht : 1 + β * t ≠ 0) : fglSub β x t = 0 ↔ x = t := by
  unfold fglSub
  rw [div_eq_zero_iff, sub_eq_zero]
  simp [ht]

/-- `1 + β x = 0` already forces `β ≠ 0`. This is why `fglSub_absorbing` below does not need
the paper's standing hypothesis `β ≠ 0`. -/
theorem ne_zero_of_one_add_mul_eq_zero (hx : 1 + β * x = 0) : β ≠ 0 := by
  rintro rfl
  simp at hx

/-- **`lem:pole`, first consequence: the pole is an absorbing fixed point.** If `x` sits at
the pole (`1 + β x = 0`) then `x ⊖ t = -β⁻¹` for *every* `t` in the domain — the value of `t`
is forgotten.

The paper's hypothesis `β ≠ 0` is dropped: it is derivable from `hx`. -/
theorem fglSub_absorbing (ht : 1 + β * t ≠ 0) (hx : 1 + β * x = 0) :
    fglSub β x t = -β⁻¹ := by
  have hβ : β ≠ 0 := ne_zero_of_one_add_mul_eq_zero hx
  have key : 1 + β * fglSub β x t = 0 := by
    rw [one_add_mul_fglSub ht, hx, zero_div]
  field_simp at key ⊢
  linear_combination key

/-- The pole `x* = -β⁻¹` is literally a **fixed point** of `· ⊖ t` for every admissible `t`.
This is the form `thm:main`(a) uses: `x* ⊖ t = x*`. -/
theorem fglSub_pole_fixed (hβ : β ≠ 0) (ht : 1 + β * t ≠ 0) :
    fglSub β (-β⁻¹) t = -β⁻¹ := by
  refine fglSub_absorbing ht ?_
  rw [mul_neg, mul_inv_cancel₀ hβ]
  norm_num

/-! ### Part 2: an absorbing fixed point makes a product forget its parameters

This is `thm:main` with the matrices deleted. `R` is an arbitrary function into an arbitrary
monoid; `ts` is the list of inhomogeneities; the monodromy is the fold. -/

section Monoid

variable {M : Type*} [Monoid M]

/-- **`thm:main`(a), stripped of its matrices.** If `x*` is a fixed point of `· ⊖ t` for
every `t` in the list `ts`, the ordered product of `R (x* ⊖ tⱼ)` over `ts` is just
`R x* ^ ts.length`.

The general fact — *an ordered product all of whose factors are equal to `m` is `m ^ length`*
— is `List.prod_eq_pow_card`, already in Mathlib for an arbitrary monoid. There is nothing to
prove here beyond rewriting the hypothesis under the `map`. -/
theorem prod_const_of_absorbing (R : k → M) (xstar : k) (ts : List k)
    (habs : ∀ t ∈ ts, fglSub β xstar t = xstar) :
    (ts.map fun t => R (fglSub β xstar t)).prod = R xstar ^ ts.length := by
  rw [List.prod_eq_pow_card _ (R xstar), List.length_map]
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  rw [habs t ht]

/-- **The statement the paper actually wants: the monodromy is independent of the
inhomogeneities beyond their number.** Two lists of inhomogeneities of the same length, each
consisting of fixed points of `· ⊖` at `x*`, give the same product. -/
theorem prod_indep_of_inhomogeneities (R : k → M) (xstar : k) (ts us : List k)
    (hlen : ts.length = us.length)
    (habs_t : ∀ t ∈ ts, fglSub β xstar t = xstar)
    (habs_u : ∀ u ∈ us, fglSub β xstar u = xstar) :
    (ts.map fun t => R (fglSub β xstar t)).prod
      = (us.map fun u => R (fglSub β xstar u)).prod := by
  rw [prod_const_of_absorbing R xstar ts habs_t,
    prod_const_of_absorbing R xstar us habs_u, hlen]

/-! ### The chain, instantiated at the pole

`1 + β x = 0 → every bond is at the 0-Hecke value → the product forgets `t`.` Each of the two
theorems below is one `exact`/`rw` away from Part 2 once Part 1 supplies `habs`. -/

/-- **`thm:main`(a).** At the singular fibre `x* = -β⁻¹` the product over *any* list of
admissible inhomogeneities collapses to a power of the single value `R (-β⁻¹)`. -/
theorem prod_pole_eq_pow (hβ : β ≠ 0) (R : k → M) (ts : List k)
    (ht : ∀ t ∈ ts, 1 + β * t ≠ 0) :
    (ts.map fun t => R (fglSub β (-β⁻¹) t)).prod = R (-β⁻¹) ^ ts.length :=
  prod_const_of_absorbing R _ ts fun t htm => fglSub_pole_fixed hβ (ht t htm)

/-- **`thm:main`(a), the `t`-independence.** The monodromy at the pole does not depend on the
inhomogeneities at all — only on how many there are. This is the statement that leaves GK
Cor. 5.4's inhomogeneity permutation with nothing to permute. -/
theorem prod_pole_indep (hβ : β ≠ 0) (R : k → M) (ts us : List k)
    (hlen : ts.length = us.length)
    (ht : ∀ t ∈ ts, 1 + β * t ≠ 0) (hu : ∀ u ∈ us, 1 + β * u ≠ 0) :
    (ts.map fun t => R (fglSub β (-β⁻¹) t)).prod
      = (us.map fun u => R (fglSub β (-β⁻¹) u)).prod :=
  prod_indep_of_inhomogeneities R _ ts us hlen
    (fun t htm => fglSub_pole_fixed hβ (ht t htm))
    (fun u hum => fglSub_pole_fixed hβ (hu u hum))

end Monoid

end TworowD4Kernel.AbsorbingPole
