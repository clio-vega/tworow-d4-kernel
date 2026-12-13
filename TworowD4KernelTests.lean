/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel
import TworowD4Kernel.QwBridge

/-!
# `lake test` driver: the non-vacuity witnesses, evaluated

Every check below is `#guard` on the *same decidable proposition* as a `by decide` witness
theorem in the library. `#guard p` evaluates `p` by kernel reduction and errors if it is `false`,
so a wrong expected value here fails `lake test`.

## Why this library is not in `defaultTargets`

Because it must be able to fail *alone*. If the test driver were part of the default build,
breaking a check would turn the `build` check red too, and the `test` check would carry no
information beyond it — a detector that can only fire when another has already fired is not a
detector. Kept out of `defaultTargets`, this library is built by `lake test` and by nothing else.

Each check names the theorem it shadows.
-/

open TworowD4Kernel Finset

-- `#guard` is exactly the point of this file; the Mathlib style linter bans `#`-commands in
-- library code, which this is not.
set_option linter.hashCommand false


section WindowBridge

-- Shadows `uglovLabel_injective_nonvacuous`.
#guard decide (uglovLabel (0 : Fin 2) (1 : Fin 3) ≠ uglovLabel (1 : Fin 2) (2 : Fin 3))

-- Shadows `uglovLabel_not_injective_mod_n`: the collision it exhibits really collides ...
#guard decide ((((0 : ℕ) + 2 * (0 : ℕ) : ℕ) : ZMod 2) = (((0 : ℕ) + 2 * (1 : ℕ) : ℕ) : ZMod 2))

-- ... and its two arguments really differ.
#guard decide (((0 : Fin 2), (0 : Fin 3)) ≠ ((0 : Fin 2), (1 : Fin 3)))

end WindowBridge

section AbacusRibbonInverse

-- Shadows `addRibbon_removeRibbon_nonvacuous`.
#guard decide (removeRibbon 3 (addRibbon 3 ({0, 1} : Finset ℤ) 0) 3 = ({0, 1} : Finset ℤ))

-- Shadows `removeRibbon_addRibbon`.
#guard decide (addRibbon 3 (removeRibbon 3 ({3, 1} : Finset ℤ) 3) 0 = ({3, 1} : Finset ℤ))

-- Shadows `addRibbon_mem_self`: the bead really is at `b + e` afterwards.
#guard decide ((3 : ℤ) ∈ addRibbon 3 ({0, 1} : Finset ℤ) 0)

-- Shadows `addRibbon_notMem_self`: and `b` really is vacated.
#guard decide ((0 : ℤ) ∉ addRibbon 3 ({0, 1} : Finset ℤ) 0)

end AbacusRibbonInverse

section AbacusRibbonDirection

-- Shadows `sum_addRibbon_nonvacuous`. **This is the check that would have caught the
-- 2026-09-03 DREAM note**: the bead sum of `{0,1}` is `1`, and adding the `3`-ribbon at `0` takes
-- it to `4`, not to `-2`. The sign of `e` is the direction.
#guard decide ((∑ x ∈ addRibbon 3 ({0, 1} : Finset ℤ) 0, x) = 4)

-- Shadows `sum_removeRibbon`: and removing takes `{3,1}` (sum `4`) back down to sum `1`.
#guard decide ((∑ x ∈ removeRibbon 3 ({3, 1} : Finset ℤ) 3, x) = 1)

end AbacusRibbonDirection

section AbacusRibbonHeight

-- Shadows `ribbonHeight_nonvacuous`: an *intermediate* height, neither `0` nor `e - 1`.
#guard decide (ribbonHeight 3 ({0, 2} : Finset ℤ) 0 = 1)

-- Shadows `ribbonHeight_Ico_nonvacuous`: the upper end `e - 1 = 2` is attained.
-- Written out as `{0,1,2}` rather than `Finset.Ico (0 : ℤ) 3` because `#guard` *compiles* its
-- argument, and the `LocallyFiniteOrder ℤ` instance is noncomputable in Mathlib v4.30.0
-- (kernel reduction inside `decide` is fine, native compilation is not). The two are the same
-- Finset, and that is itself checked here rather than asserted:
example : Finset.Ico (0 : ℤ) 3 = ({0, 1, 2} : Finset ℤ) := by decide
#guard decide (ribbonHeight 3 ({0, 1, 2} : Finset ℤ) 0 = 2)

-- Shadows `ribbonHeight_singleton`: the lower end `0` is attained.
#guard decide (ribbonHeight 3 ({0} : Finset ℤ) 0 = 0)

-- Shadows `ribbonHeight_addRibbon`: the height survives the move.
#guard decide (ribbonHeight 3 (addRibbon 3 ({0, 2} : Finset ℤ) 0) 0
  = ribbonHeight 3 ({0, 2} : Finset ℤ) 0)

end AbacusRibbonHeight

section NegativeControl

-- Shadows `addRibbon_collision`: with the side condition `b + e ∉ M` dropped, the two beads
-- collide and the round trip lands on `{0}`.
#guard decide (removeRibbon 2 (addRibbon 2 ({0, 2} : Finset ℤ) 0) 2 = ({0} : Finset ℤ))

-- Shadows `exists_addRibbon_not_removeRibbon_of_mem`: so it is *not* the identity.
#guard decide (removeRibbon 2 (addRibbon 2 ({0, 2} : Finset ℤ) 0) 2 ≠ ({0, 2} : Finset ℤ))

end NegativeControl

section Maya

/-! `Maya.size` is **noncomputable** — `wt` decides set membership through
`Classical.propDecidable` — and `#guard` *compiles* its argument, so the checks in this section
cannot be `#guard`s. They are statement-pinning `example`s instead: each restates the numeral a
library theorem claims and discharges it by that theorem, so editing the numeral in the library
breaks `lake test` here. This is a weaker detector than the `#guard`s above and is labelled as
such: it detects a changed *statement*, not a changed *value*. -/

-- Shadows `Maya.size_nil`: the vacuum has size `0`.
example : Maya.nil.size = 0 := Maya.size_nil

-- Shadows `Maya.size_onebox`: regime 1, the bead crosses the vacuum line. `|(1)| = 1`.
example : Maya.onebox.size = 1 := Maya.size_onebox

-- Shadows `Maya.size_addRibbon_above`: regime 2, entirely above the line. `1 + 2 = 3`.
example : (Maya.onebox.addRibbon 2 0).size = 3 := Maya.size_addRibbon_above

-- Shadows `Maya.size_addRibbon_below`: regime 3, entirely below the line. `1 + 2 = 3`.
example : (Maya.onebox.addRibbon 2 (-3)).size = 3 := Maya.size_addRibbon_below

-- Shadows `Maya.exists_size_addRibbon_ne_of_mem`: the negative control. Dropping `b + e ∉ M`
-- makes the size theorem false, so the hypothesis is load-bearing.
example : ∃ (e : ℕ) (M : Maya) (b : ℤ), 0 < e ∧ b ∈ M.carrier ∧ b + (e : ℤ) ∈ M.carrier ∧
    (M.addRibbon e b).size ≠ M.size + (e : ℤ) := Maya.exists_size_addRibbon_ne_of_mem

end Maya

section SignedCount

/-! `signedSubsetCount` is **computable** — `Finset.Ico` on `ℕ`, `powerset` and `card` all reduce
— so unlike the `Maya` section these are genuine `#guard`s on values, not statement pins. -/

-- Shadows `signedSubsetCount_eq_zero`: the vanishing branch, `m ≤ k - 2`.
#guard decide (signedSubsetCount 5 0 = 0)
#guard decide (signedSubsetCount 5 2 = 0)
#guard decide (signedSubsetCount 5 3 = 0)
#guard decide (signedSubsetCount 7 1 = 0)

-- Shadows `signedSubsetCount_of_succ` / `signedSubsetCount_pred`: `m = k - 1` gives `-1`,
-- the single term `T = ∅`. This is the boundary the paper's prose elides.
#guard decide (signedSubsetCount 5 4 = -1)
#guard decide (signedSubsetCount 1 0 = -1)
#guard decide (signedSubsetCount 7 6 = -1)

-- Shadows `signedSubsetCount_self`: **the sum model returns `-1` at `m = k`, not the paper's
-- `+1`.** If this ever evaluates to `1`, the `m < k` hypothesis has been wrongly dropped.
#guard decide (signedSubsetCount 5 5 = -1)

-- Shadows `signedSubsetCount_eq_neg_zero_pow`: the closed form under `0 ^ 0 = 1`, checked
-- against the sum on both sides of the boundary.
#guard decide (signedSubsetCount 6 4 = -(0 : ℤ) ^ (6 - 1 - 4))
#guard decide (signedSubsetCount 6 5 = -(0 : ℤ) ^ (6 - 1 - 5))

end SignedCount


section PrefixSignSum

/-! `prefixSignSum` is **computable** by construction — `ascList` is `List.range` filtered, not
`Finset.sort`, precisely so that the kernel and the evaluator can both run it. `k = 3,4,5` are
also `decide`-proved in the library; `k = 6,7` are here only, because `decide` blows
`maxRecDepth` on 64 subsets while the compiled evaluator does not. -/

-- Shadows `prefixSignSum_eq_three` / `_four` / `_five`: no nonempty `S̄ ⊆ [k]` disagrees with
-- `prop:N`. The empty counterexample set is the assertion.
#guard ((Icc 1 3).powerset.filter
  (fun S => S ≠ ∅ ∧ prefixSignSum 3 S ≠ prefixSignSumRHS 3 S)) = ∅
#guard ((Icc 1 4).powerset.filter
  (fun S => S ≠ ∅ ∧ prefixSignSum 4 S ≠ prefixSignSumRHS 4 S)) = ∅
#guard ((Icc 1 5).powerset.filter
  (fun S => S ≠ ∅ ∧ prefixSignSum 5 S ≠ prefixSignSumRHS 5 S)) = ∅

-- Beyond what `decide` can reach in the library.
#guard ((Icc 1 6).powerset.filter
  (fun S => S ≠ ∅ ∧ prefixSignSum 6 S ≠ prefixSignSumRHS 6 S)) = ∅
#guard ((Icc 1 7).powerset.filter
  (fun S => S ≠ ∅ ∧ prefixSignSum 7 S ≠ prefixSignSumRHS 7 S)) = ∅

/-! The three branches of `prop:N` at `k = 4`, on named values rather than on a quantifier, so
that a wrong *sign convention* — not just a wrong theorem — fails `lake test`. -/

-- Branch 1: `k-1 ∈ S̄`, `k ∉ S̄`, value `(-1)^|S̄|`.
#guard decide (prefixSignSum 4 {3} = -1)
#guard decide (prefixSignSum 4 {1, 3} = 1)

-- Branch 2: `k ∈ S̄`, `k-1 ∉ S̄`, value `(-1)^(|S̄|-1)`.
#guard decide (prefixSignSum 4 {4} = 1)
#guard decide (prefixSignSum 4 {1, 4} = -1)

-- Branch 3, THE VANISHING BRANCH — both of `k-1, k`, and neither. A lemma whose only tests are
-- nonzero has not tested the case that carries the theorem.
#guard decide (prefixSignSum 4 {3, 4} = 0)
#guard decide (prefixSignSum 4 {1, 2} = 0)
#guard decide (prefixSignSum 4 {1, 2, 3, 4} = 0)

-- Shadows `rho_getElem_peak`: the peak really is at index `|T|`, so `q = |T| + 1` and the
-- source's `(-1)^(q-1)` is `wordSign T`. `ρ_{{1,3}} = [1,3,4,2]` for `k = 4`.
#guard decide (rho 4 {1, 3} = [1, 3, 4, 2])
#guard decide (rho 4 ∅ = [4, 3, 2, 1])
#guard decide (rho 4 {1, 2, 3} = [1, 2, 3, 4])
#guard ((Icc 1 5).powerset.filter (fun T => (rho 6 T)[T.card]? ≠ some 6)) = ∅

/-! ## The general-`k` `prop:N` (2026-09-07)

`prefixSignSum_eq` is proved for all `k ≥ 2`, so the `#guard`s above are no longer the only
evidence at `k = 6,7`. What still needs testing is the *new definition* the Lean proof
introduces: `topBlock`, which replaces the source's `Y = (m*, k-1]`, `m* = max([k-1] \ S̄₀)`
with the convention `m* := 0` when that set is empty. A definition of mine is a primary source
and gets its own warrant — so assert the two agree, on every `S̄₀`, including the empty-`m*` and
empty-`Y` cases the convention exists to paper over. -/

-- The source's `Y`, transcribed literally, `max` convention and all.
private def topBlockPaper (k : ℕ) (S₀ : Finset ℕ) : Finset ℕ :=
  Ioc ((Icc 1 (k - 1) \ S₀).max.getD 0) (k - 1)

#guard ((Icc 1 5).powerset.filter (fun S₀ => topBlock 6 S₀ ≠ topBlockPaper 6 S₀)) = ∅
#guard ((Icc 1 6).powerset.filter (fun S₀ => topBlock 7 S₀ ≠ topBlockPaper 7 S₀)) = ∅
-- `k = 2`: `[k-1] = {1}`, so `S₀ = ∅` gives `m* = 1`, `Y = ∅`, and `S₀ = {1}` gives `m* = 0`,
-- `Y = {1}`. Both extremes of the convention, at the smallest `k` the theorem claims.
#guard decide (topBlock 2 ∅ = (∅ : Finset ℕ))
#guard decide (topBlock 2 {1} = ({1} : Finset ℕ))

-- Shadows `topBlock_eq_empty_iff`: emptiness of `Y` is exactly `k-1 ∉ S̄₀`.
#guard ((Icc 1 5).powerset.filter
  (fun S₀ => (topBlock 6 S₀ = ∅) ≠ (5 ∉ S₀))) = ∅

end PrefixSignSum

/-! ## The one-bead matrix element of `R_f R_e` (2026-09-07)

Independent kernel cross-checks of `TworowD4Kernel.matrixElem_one_bead` and its commutator
corollary — evaluated route sets and weights, **not** a reproof. Two instances, chosen so the
route population varies: the first has both routes present, the second has both absent in one
order and both present in the other. A check that could not distinguish those two would be
constant in the direction it tests.

Instance 1: `e = 2`, `f = 3`, `M = {0,3,4}`, `b = 0`, so `b+e+f = 5 ∉ M`, `M' = {3,4,5}`.
`m(b+e) = m(2) = 0` (route B present), `m(b+f) = m(3) = 1` (route C present), `N = 2`. -/
section CrossRankOneBead

private def M₁ : Finset ℤ := {0, 3, 4}
private def M₁' : Finset ℤ := addRibbon (2 + 3) M₁ 0

#guard decide (M₁' = ({3, 4, 5} : Finset ℤ))
#guard decide (ribbonHeight (2 + 3) M₁ 0 = 2)
-- Route B `(b, b+e) = (0,2)` and route C `(b+f, b) = (3,0)`, and nothing else.
#guard decide (routes 2 3 M₁ M₁' = ({(0, 2), (3, 0)} : Finset (ℤ × ℤ)))
-- The two weights: `N` and `N - 1`. This is the pair the window lemmas compute.
#guard decide (routeWeight 2 3 M₁ 0 2 = 2)
#guard decide (routeWeight 2 3 M₁ 3 0 = 1)
-- `⟨M'|R_f R_e|M⟩ = (1-0) t² + 1·t¹`, evaluated at `t = 3`: `9 + 3 = 12`.
#guard decide (matrixElem 2 3 M₁ M₁' (3 : ℤ) = 12)
-- `⟨M'|R_e R_f|M⟩ = (1-1) t² + 0·t¹ = 0`.
#guard decide (matrixElem 3 2 M₁ M₁' (3 : ℤ) = 0)
-- The commutator, and `1 + t = 4` dividing it: `-12 = -3 * 4`.
#guard decide (matrixElem 3 2 M₁ M₁' (3 : ℤ) - matrixElem 2 3 M₁ M₁' (3 : ℤ) = -12)

/-! Instance 2: `e = 1`, `f = 2`, `M = {0,1}`, `b = 0`, so `b+e+f = 3 ∉ M`, `M' = {1,3}`.
Now `m(b+e) = m(1) = 1` and `m(b+f) = m(2) = 0`, so **both routes are absent** in the order
`R_f R_e` and both are present in the order `R_e R_f`. `N = 1`, so the `t^(N-1) = t^0` term is
the one that would expose an off-by-one in the interval convention. -/
private def M₂ : Finset ℤ := {0, 1}
private def M₂' : Finset ℤ := addRibbon (1 + 2) M₂ 0

#guard decide (M₂' = ({1, 3} : Finset ℤ))
#guard decide (ribbonHeight (1 + 2) M₂ 0 = 1)
#guard decide (routes 1 2 M₂ M₂' = (∅ : Finset (ℤ × ℤ)))
#guard decide (routes 2 1 M₂ M₂' = ({(0, 2), (1, 0)} : Finset (ℤ × ℤ)))
#guard decide (matrixElem 1 2 M₂ M₂' (3 : ℤ) = 0)
-- `t¹ + t⁰ = 3 + 1 = 4` at `t = 3`; the `t⁰` summand is route C's `t^(N-1)`.
#guard decide (matrixElem 2 1 M₂ M₂' (3 : ℤ) = 4)

end CrossRankOneBead

/-! ## The two-bead sector of `[R_e(t), R_f(s)]` (2026-09-08)

Kernel cross-checks of `TworowD4Kernel.twoBeadSector_commutator_eq_zero_of_mul_eq_one` and the
lemmas under it. The instances are chosen so the population *moves*: `k` takes all three of
its values `+1, 0, -1`, the `e = f` instance carries **two** legal assignments with opposite
`k`, and the `ts = 1` vanishing is checked against a neighbouring `ts ≠ 1` instance that does
**not** vanish. A vanishing check whose neighbours also vanish is a kernel, not evidence. -/
section CrossRankTwoBead

/-! Instance 1, `k = +1`. `e = 2`, `f = 3`, `M = {0,1,2}`, `M' = {0,3,5}`; the single legal
assignment is `(x,y) = (1,2)`, with `P = 1`, `Q = 0`, `P' = 0`, `Q' = 1`. -/
private def N₁ : Finset ℤ := {0, 1, 2}
private def N₁' : Finset ℤ := {0, 3, 5}

#guard decide (twoBeadRoutes 2 3 N₁ N₁' = ({(1, 2)} : Finset (ℤ × ℤ)))
#guard decide (twoBeadRoutes 3 2 N₁ N₁' = ({(2, 1)} : Finset (ℤ × ℤ)))
#guard decide (crossIndex 2 3 1 2 = 1)
-- Shadows `crossIndex_swap`: `k' = -k`.
#guard decide (crossIndex 3 2 2 1 = -1)
-- Shadows `twoBead_height_sum`: `P' + Q' = P + Q`, here `0 + 1 = 1 + 0`.
#guard decide (ribbonHeight 2 (addRibbon 3 N₁ 2) 1 + ribbonHeight 3 (addRibbon 2 N₁ 1) 2
  = ribbonHeight 2 N₁ 1 + ribbonHeight 3 N₁ 2)
-- The commutator two-bead part is `1 - st`; at `t = 3`, `s = 5` that is `-14`.
#guard decide (twoBeadSector 3 2 N₁ N₁' (5 : ℤ) 3 - twoBeadSector 2 3 N₁ N₁' (3 : ℤ) 5 = -14)

/-! Instance 2, `k = -1`, so the factor `1 - (ts)^k` is nontrivial in the *other* direction.
`e = 2`, `f = 3`, `M = {0,1,2}`, `M' = {1,3,4}`, assignment `(2,0)`, `P = 0`, `Q = 2`. -/
private def N₂' : Finset ℤ := {1, 3, 4}

#guard decide (twoBeadRoutes 2 3 N₁ N₂' = ({(2, 0)} : Finset (ℤ × ℤ)))
#guard decide (crossIndex 2 3 2 0 = -1)
#guard decide (crossIndex 3 2 0 2 = 1)
#guard decide (ribbonHeight 2 (addRibbon 3 N₁ 0) 2 + ribbonHeight 3 (addRibbon 2 N₁ 2) 0
  = ribbonHeight 2 N₁ 2 + ribbonHeight 3 N₁ 0)
-- The commutator two-bead part is `s²t - s = s(st - 1)`; at `t = 3`, `s = 5` that is `70`.
#guard decide (twoBeadSector 3 2 N₁ N₂' (5 : ℤ) 3 - twoBeadSector 2 3 N₁ N₂' (3 : ℤ) 5 = 70)

/-! Instance 3, `k = 0`. `e = 1`, `f = 3`, `M = {0,1,2}`, `M' = {0,3,4}`, assignment `(2,1)`.
**Labelled as a kernel:** at `k = 0` the two orderings contribute the same monomial for
*every* `t, s`, so this instance is identically zero and cannot distinguish `ts = 1` from
anything else. It is here to pin the third value of `k`, not as evidence for Cor. 4.2(iii). -/
private def N₃' : Finset ℤ := {0, 3, 4}

#guard decide (twoBeadRoutes 1 3 N₁ N₃' = ({(2, 1)} : Finset (ℤ × ℤ)))
#guard decide (crossIndex 1 3 2 1 = 0)
#guard decide (twoBeadSector 3 1 N₁ N₃' (5 : ℤ) 3 - twoBeadSector 1 3 N₁ N₃' (3 : ℤ) 5 = 0)
-- ... and it is zero at a generic point too, which is what makes it a kernel.
#guard decide (twoBeadSector 3 1 N₁ N₃' (7 : ℤ) 2 - twoBeadSector 1 3 N₁ N₃' (2 : ℤ) 7 = 0)

/-! Instance 4 — **the correction**. `e = f = 3`, `M = {0,1,2}`, `M' = {1,3,5}`. There are
**two** legal assignments, `(0,2)` with `k = +1` and `(2,0)` with `k = -1`, and the sector is
`s²t - st² - s + t = (t-s)(1-st)`: nonzero off the two loci, zero at `s = t`, zero at
`ts = 1`. This is exactly the entry that `\cite[Thm.~2.3(2)]{Clio0907}` declared to be `0`;
the one-parameter specialisation `s = t` is why the error survived. -/
private def N₄' : Finset ℤ := {1, 3, 5}

#guard decide (twoBeadRoutes 3 3 N₁ N₄' = ({(0, 2), (2, 0)} : Finset (ℤ × ℤ)))
#guard decide (crossIndex 3 3 0 2 = 1)
#guard decide (crossIndex 3 3 2 0 = -1)
-- Nonzero at `t = 3`, `s = 5`: `75 - 45 - 5 + 3 = 28`. THE SECTOR IS NOT EMPTY AT `e = f`.
#guard decide (twoBeadSector 3 3 N₁ N₄' (5 : ℤ) 3 - twoBeadSector 3 3 N₁ N₄' (3 : ℤ) 5 = 28)
-- Zero at `s = t = 3`: the one-parameter cancellation the old clause mistook for emptiness.
#guard decide (twoBeadSector 3 3 N₁ N₄' (3 : ℤ) 3 - twoBeadSector 3 3 N₁ N₄' (3 : ℤ) 3 = 0)

/-! ## `ts = 1` with `t ≠ s`, against a moving neighbour

Over `ℚ` with `t = 2`, `s = 1/2`: `ts = 1` and `t ≠ s`, so this is not the degenerate
`t = s = -1` point. Each vanishing is paired with the *same instance* at `s = 1` (`ts = 2`),
where it does **not** vanish. -/
#guard decide (twoBeadSector 3 2 N₁ N₁' ((1 : ℚ)/2) 2 - twoBeadSector 2 3 N₁ N₁' (2 : ℚ) (1/2) = 0)
#guard decide (twoBeadSector 3 2 N₁ N₁' (1 : ℚ) 2 - twoBeadSector 2 3 N₁ N₁' (2 : ℚ) 1 ≠ 0)

#guard decide (twoBeadSector 3 2 N₁ N₂' ((1 : ℚ)/2) 2 - twoBeadSector 2 3 N₁ N₂' (2 : ℚ) (1/2) = 0)
#guard decide (twoBeadSector 3 2 N₁ N₂' (1 : ℚ) 2 - twoBeadSector 2 3 N₁ N₂' (2 : ℚ) 1 ≠ 0)

#guard decide (twoBeadSector 3 3 N₁ N₄' ((1 : ℚ)/2) 2 - twoBeadSector 3 3 N₁ N₄' (2 : ℚ) (1/2) = 0)
#guard decide (twoBeadSector 3 3 N₁ N₄' (1 : ℚ) 2 - twoBeadSector 3 3 N₁ N₄' (2 : ℚ) 1 ≠ 0)

/-! ## Negative controls for `crossIndex_swap`

The lemma `k' = -k` needs `x ≠ y` and `x + e ≠ y + f`, and the paper states exactly those
two. Each is shown load-bearing by an instance where dropping it breaks the conclusion. -/

-- Drop `x ≠ y`: at `x = y = 0`, `e = 1`, `f = 2` one gets `k = 1` but `k' = 0 ≠ -1`.
#guard decide (crossIndex 1 2 0 0 = 1)
#guard decide (crossIndex 2 1 0 0 = 0)
#guard decide (crossIndex 2 1 0 0 ≠ -crossIndex 1 2 0 0)

-- Drop `x + e ≠ y + f`: at `x = 1`, `y = 0`, `e = 1`, `f = 2` both land on `2`;
-- `k = -1` but `k' = 0 ≠ 1`.
#guard decide (crossIndex 1 2 1 0 = -1)
#guard decide (crossIndex 2 1 0 1 = 0)
#guard decide (crossIndex 2 1 0 1 ≠ -crossIndex 1 2 1 0)

end CrossRankTwoBead


section RibbonTranspose

/-! ## `hgt(R) + hgt(Rᵀ) = e - 1`

Each `#guard` shadows a `by decide` witness in `TworowD4Kernel.RibbonTranspose` and evaluates
the *same* decidable proposition by kernel reduction, so a wrong expected value fails
`lake test`. -/

-- Shadows `ribbonWindow_four`: the open window at `e = 4, b = 0` is `{1,2,3}`, three sites.
#guard decide (ribbonWindow 4 (0 : ℤ) = ({1, 2, 3} : Finset ℤ))
#guard decide ((ribbonWindow 4 (0 : ℤ)).card = 3)

-- Shadows `ribbonHeight_four_nonvacuous` and `ribbonHeight_transposeConfig_four`: the window
-- is genuinely occupied and the two heights DIFFER, so this is not the fixed point `h + h`.
#guard decide (ribbonHeight 4 ({0, 1, 2} : Finset ℤ) 0 = 2)
#guard decide (transposeConfig 4 ({0, 1, 2} : Finset ℤ) 0 = ({1, 0} : Finset ℤ))
#guard decide (ribbonHeight 4 (transposeConfig 4 ({0, 1, 2} : Finset ℤ) 0) 0 = 1)

-- Shadows `ribbonHeight_add_four`: the identity itself, `2 + 1 = 3 = e - 1`.
#guard decide (ribbonHeight 4 ({0, 1, 2} : Finset ℤ) 0
  + ribbonHeight 4 (transposeConfig 4 ({0, 1, 2} : Finset ℤ) 0) 0 = 3)

-- Shadows `ribbonHeight_four_extreme`: both ends of the split are realised.
#guard decide (ribbonHeight 4 ({0} : Finset ℤ) 0 = 0)
#guard decide (ribbonHeight 4 (transposeConfig 4 ({0} : Finset ℤ) 0) 0 = 3)

-- Shadows `ribbonHeight_four_sideConditions` / `transposeConfig_four_sideConditions`: both
-- configurations are legal ribbons (`b ∈ M`, `b + e ∉ M`), not arbitrary bead sets.
#guard decide ((0 : ℤ) ∈ ({0, 1, 2} : Finset ℤ) ∧ (4 : ℤ) ∉ ({0, 1, 2} : Finset ℤ))
#guard decide ((0 : ℤ) ∈ transposeConfig 4 ({0, 1, 2} : Finset ℤ) 0
  ∧ (4 : ℤ) ∉ transposeConfig 4 ({0, 1, 2} : Finset ℤ) 0)

/-! ### Negative controls -/

-- Shadows `ribbonHeight_reflect_not_transpose`: reflection ALONE preserves the height
-- (`card_image_ribbonReflect_inter`), so the complement is the load-bearing half.
#guard decide (ribbonHeight 4 (({0, 1, 2} : Finset ℤ).image (ribbonReflect 4 0)) 0 = 2)
#guard decide (ribbonHeight 4 ({0, 1, 2} : Finset ℤ) 0
  + ribbonHeight 4 (({0, 1, 2} : Finset ℤ).image (ribbonReflect 4 0)) 0 ≠ 3)

-- Shadows `card_insert_ribbonWindow_four`: the OPEN window (3 sites) and the HALF-OPEN one
-- (4 sites) are distinguishable, differing by exactly the left endpoint, so the convention in
-- force is pinned, not assumed. Stated via `insert` rather than `Finset.Ico` because
-- `Finset.Ico` on `ℤ` is NONCOMPUTABLE here -- `#guard` compiles its argument, so a `#guard`
-- on `ribbonWindow_ne_Ico` fails with `dependsOnNoncomputable` even though the library's
-- `decide` kernel-reduces it. `Finset.Ioo` and `insert` are unaffected.
#guard decide ((0 : ℤ) ∉ ribbonWindow 4 (0 : ℤ))
#guard decide ((insert (0 : ℤ) (ribbonWindow 4 (0 : ℤ))).card = 4)

-- Shadows `ribbonHeight_lt_sub_one_witness`: the bound `e - 1` is not saturated by every
-- configuration, so `ribbonHeight_le_sub_one_of_transpose` is not vacuous-by-saturation.
#guard decide (ribbonHeight 4 ({0, 1} : Finset ℤ) 0 < 3)

end RibbonTranspose

section AdamsDilationTests

open TworowD4Kernel.AdamsDilation

/-! ## `AdamsDilation`: dilation multiplies ribbon SIZE and fixes ribbon HEIGHT

Shadows the witnesses of `TworowD4Kernel.AdamsDilation`. Every value below is the one a
`by decide` theorem in that module asserts, re-evaluated by the compiler. -/

-- Shadows `image_dilate_three_two`: the dilated bead set of the primary witness.
#guard decide ((({0, 1, 2} : Finset ℤ).image (dilate 2 0)) = ({0, 2, 4} : Finset ℤ))

-- Shadows `witness_upstairs` / `witness_downstairs`: the SAME height, 2, upstairs at size 3
-- and downstairs at size 6. This is the load-bearing pair -- size scales, height does not.
#guard decide (ribbonHeight 3 ({0, 1, 2} : Finset ℤ) 0 = 2)
#guard decide (ribbonHeight 6 (({0, 1, 2} : Finset ℤ).image (dilate 2 0)) (dilate 2 0 0) = 2)

-- ... and both are legal ribbon moves (`b ∈ M`, `b + size ∉ M`), not arbitrary bead sets.
#guard decide ((0 : ℤ) ∈ ({0, 1, 2} : Finset ℤ) ∧ (3 : ℤ) ∉ ({0, 1, 2} : Finset ℤ))
#guard decide (dilate 2 0 0 ∈ (({0, 1, 2} : Finset ℤ).image (dilate 2 0))
  ∧ dilate 2 0 0 + (6 : ℤ) ∉ (({0, 1, 2} : Finset ℤ).image (dilate 2 0)))

-- Shadows `witness_addRibbon`: statement 1 instantiated -- ONE ribbon of size 6, not two.
#guard decide ((addRibbon 3 ({0, 1, 2} : Finset ℤ) 0).image (dilate 2 0)
  = addRibbon 6 (({0, 1, 2} : Finset ℤ).image (dilate 2 0)) (dilate 2 0 0))

-- Shadows `witness_strictly_interior`: a height strictly between 0 and d - 1, so neither
-- extreme of `ribbonHeight_le_sub_one` is the witness.
#guard decide (ribbonHeight 4 ({0, 1} : Finset ℤ) 0 = 1)
#guard decide (ribbonHeight 12 (({0, 1} : Finset ℤ).image (dilate 3 0)) (dilate 3 0 0) = 1)

/-! ### The pin test -/

-- Shadows `dilate_zero_not_height_preserving`: `0 < e` is LOAD-BEARING for statement 2 --
-- at e = 0 the image collapses and the height reads 0 against 2. Not merely unproved: false.
#guard decide (ribbonHeight (3 * 0) (({0, 1, 2} : Finset ℤ).image (dilate 0 0)) (dilate 0 0 0)
  = 0)

/-! ### Negative controls -/

-- Shadows `not_dilated_height_differs`: the SAME window (size 12 at base 0) on a set that is
-- not a dilated image gives 2, not 1. So statement 2 is a fact about dilation, not about the
-- window.
#guard decide (ribbonHeight 12 ({0, 3, 4} : Finset ℤ) 0 = 2)

-- Shadows `size_must_multiply`: reading the dilated configuration at the ORIGINAL size 3
-- gives the wrong height, so `addRibbon (d * e)` cannot be weakened to `addRibbon d`.
#guard decide (ribbonHeight 3 (({0, 1, 2} : Finset ℤ).image (dilate 2 0)) (dilate 2 0 0) = 1)

-- Shadows `two_dominoes_two_beads` / `four_ribbon_ne_two_dominoes`: R_4 is not R_2^2. Two
-- dominoes at two DIFFERENT beads reach {2,7}; neither single 4-ribbon move on {0,5} does.
#guard decide (addRibbon 2 (addRibbon 2 ({0, 5} : Finset ℤ) 0) 5 = ({2, 7} : Finset ℤ))
#guard decide (addRibbon 4 ({0, 5} : Finset ℤ) 0 ≠ ({2, 7} : Finset ℤ))
#guard decide (addRibbon 4 ({0, 5} : Finset ℤ) 5 ≠ ({2, 7} : Finset ℤ))

end AdamsDilationTests

section ReciprocityCertificate

open Matrix TworowD4Kernel.ReciprocityCertificate

-- Shadows `cert_annihilates_nonvacuous`: the certificate annihilates a numeric `M`.
#guard decide (cert (2 : ℤ) ᵥ* M (2 : ℤ) = 0)

-- Shadows `cert_pairing_nonvacuous`: and pairs with `b` to `t²(t+1) = 12` at `t = 2` ...
#guard decide (cert (2 : ℤ) ⬝ᵥ (b : Fin 5 → ℤ) = 12)

-- ... which is genuinely nonzero, so `no_solution` is not vacuous at `t = 2`.
#guard decide ((cert (2 : ℤ) ⬝ᵥ (b : Fin 5 → ℤ)) ≠ 0)

-- Shadows `consistent_at_neg_one_nonvacuous`: the anchor witness, denominators cleared.
#guard decide (M (-1 : ℤ) *ᵥ ![1, 1, 1, 1] = ![4, 0, 0, 0, 0])

-- The certificate degenerates at the anchor exactly as the paper says:
-- `cert (-1) = (0, 0, -4, -4, -4)` is nonzero, but its pairing with `b` vanishes.
#guard decide (cert (-1 : ℤ) = ![0, 0, -4, -4, -4])
#guard decide (cert (-1 : ℤ) ⬝ᵥ (b : Fin 5 → ℤ) = 0)

end ReciprocityCertificate

section ReciprocityFamily

open TworowD4Kernel.ReciprocityFamily

-- The index set of the homogeneous equations `E (a, b)` — `a ≥ b ≥ 1`, `a + b ≤ n` — at
-- `n = 4`. It has exactly four members, matching the four two-term rows of
-- `ReciprocityCertificate.M`, i.e. `λ = (3,1), (2,2), (2,1,1), (1,1,1,1)`.
#guard decide
  (((List.range 5).flatMap fun a => (List.range 5).filterMap fun b =>
      if 1 ≤ b ∧ b ≤ a ∧ a + b ≤ 4 then some (a, b) else none)
    = [(1, 1), (2, 1), (2, 2), (3, 1)])

-- And at `n = 5`, six members. (Both lists agree with an independent sympy enumeration.)
#guard decide
  (((List.range 6).flatMap fun a => (List.range 6).filterMap fun b =>
      if 1 ≤ b ∧ b ≤ a ∧ a + b ≤ 5 then some (a, b) else none)
    = [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)])

-- `E (2, 2)` is the single equation that `4 ≤ n` buys: it is absent at `n = 3` ...
#guard decide
  (((List.range 4).flatMap fun a => (List.range 4).filterMap fun b =>
      if 1 ≤ b ∧ b ≤ a ∧ a + b ≤ 3 then some (a, b) else none)
    = [(1, 1), (2, 1)])

-- Shadows `obstruction_nonvacuous`: the conclusion `t (t + 1) = 0` is not vacuous at `t = 2`.
#guard decide ((2 : ℤ) * (2 + 1) = 6)
#guard decide ((2 : ℤ) * (2 + 1) ≠ 0)

-- Shadows `n3_consistent_at_two`, denominators cleared by `3`: the `n = 3` witness
-- `(-1, 2, 2)/3` satisfies `E (1,1)`, `E (2,1)` and `G` at `t = 2` ...
#guard decide (2 * (-1 : ℤ) + 2 = 0)
#guard decide ((-1 : ℤ) + 2 + 2 = 3)

-- ... and shadows `n3_fails_E22`: it violates `E (2,2)`, the equation `4 ≤ n` supplies.
#guard decide (2 * (2 : ℤ) + 2 ≠ 0)

end ReciprocityFamily


section TypedBlocks

-- Shadows `TypedBlocks.card_typedBlockFunctions_ex`: the type-split count on
-- `A = Fin 5`, parts `{0,1,2}` / `{3,4}`, sizes `(2,1)` / `(1,1)`, is `6` --
-- enumerated over all `32` functions `Fin 5 -> Fin 2`.
#guard decide (#(TypedBlocks.typedBlockFunctions (Fin 5) TypedBlocks.tauEx TypedBlocks.mEx) = 6)

-- Shadows `TypedBlocks.prod_multinomial_ex`: the product `3 * 2` the theorem predicts.
#guard decide ((∏ s, Nat.multinomial univ (TypedBlocks.mEx s)) = 6)

-- Shadows `TypedBlocks.sum_mEx`: the summation hypothesis holds here.
#guard decide (∀ s, ∑ v, TypedBlocks.mEx s v
  = Fintype.card (TypedBlocks.typePart TypedBlocks.tauEx s))

-- Negative control, shadowing `TypedBlocks.sum_mBadEx_ne`,
-- `card_typedBlockFunctions_badEx` and `prod_multinomial_badEx`. Sizes `(2,0)` on a
-- part of size `3`: the hypothesis fails, the count is `0`, the product is `2`.
-- `0 ≠ 2`, so the hypothesis is load-bearing and this control fires.
#guard decide (∑ v, TypedBlocks.mBadEx 0 v
  ≠ Fintype.card (TypedBlocks.typePart TypedBlocks.tauEx 0))
#guard decide (#(TypedBlocks.typedBlockFunctions (Fin 5) TypedBlocks.tauEx TypedBlocks.mBadEx) = 0)
#guard decide ((∏ s, Nat.multinomial univ (TypedBlocks.mBadEx s)) = 2)
#guard decide ((0 : ℕ) ≠ 2)

end TypedBlocks


section NonCyclotomicRoot

-- Shadows `D_eval_neg_one` at the odd value `b = 3`: the sign at `-1` that the intermediate
-- value step of `exists_root_Ioo` needs. Evaluated over `ℤ`, where `decide` applies.
#guard decide ((-1 : ℤ) ^ 3 - (-1 : ℤ) ^ 2 + 1 = -1)
#guard decide ((-1 : ℤ) ^ 3 - (-1 : ℤ) ^ 2 + 1 < 0)

-- Shadows `D_eval_zero`: the sign at `0`, the other end of the interval.
#guard decide ((0 : ℤ) ^ 3 - (0 : ℤ) ^ 2 + 1 = 1)

-- Negative control, shadowing `D_four_eval_neg_one` and `not_exists_root_Ioo_four`.
-- Drop `Odd b` and take `b = 4`: the sign at `-1` reverses to `+3`, there is no sign change
-- across `[-1, 0]`, and the conclusion of `exists_root_Ioo` is false for this `b`.
-- `3 > 0 ≠ -1 < 0`, so the parity hypothesis is load-bearing and this control fires.
#guard decide ((-1 : ℤ) ^ 4 - (-1 : ℤ) ^ 3 + 1 = 3)
#guard decide ((-1 : ℤ) ^ 4 - (-1 : ℤ) ^ 3 + 1 > 0)

end NonCyclotomicRoot

/-! ## `RootMultiplicityProduct` — gap 1 of `cyclic-ascent-lemma`

Shadows `Polynomial.rootMultiplicity_prod_one_sub_X_pow_of_one_le` and its ablation
`Polynomial.rootMultiplicity_prod_one_sub_X_pow_eq_zero`.

The first two checks are an **independent mechanism**: the explicit factorisation
`(1-t²)(1-t³) = (t-1)²(t³+2t²+2t+1)` verified by `ring`, with the cofactor evaluating to
`6 ≠ 0` at `t = 1`. Together they pin `ord_{t=1} = 2` exactly *without* using the theorem,
so the agreement with `J.card = 2` below is two mechanisms, not one read twice.

`open Polynomial` is required: this file does not open it, and `autoImplicit` silently turns a
bare `X` into a *universally quantified variable*, under which the `ring` check below holds
generically in any commutative ring and says nothing about `Polynomial.X`. It passed that way
before this line was added. -/

open Polynomial

example : ((1 - X ^ 2 : ℚ[X]) * (1 - X ^ 3)) = (X - 1) ^ 2 * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) := by
  ring

example : Polynomial.eval (1 : ℚ) (X ^ 3 + 2 * X ^ 2 + 2 * X + 1 : ℚ[X]) = 6 := by norm_num

-- `J.card ∈ {0, 1, 2, 3}` with `m ∈ {1, 2, 3}`; the printed value is the cardinality.
example :
    Polynomial.rootMultiplicity (1 : ℚ)
      (∏ i ∈ (∅ : Finset (Fin 2)), (1 - X ^ (![2, 3] i))) = 0 := by
  rw [Polynomial.rootMultiplicity_prod_one_sub_X_pow_of_one_le _ _ (by decide)]; simp

example :
    Polynomial.rootMultiplicity (1 : ℚ)
      (∏ i ∈ (univ : Finset (Fin 1)), (1 - X ^ (![1] i))) = 1 := by
  rw [Polynomial.rootMultiplicity_prod_one_sub_X_pow_of_one_le _ _ (by decide)]; simp

example :
    Polynomial.rootMultiplicity (1 : ℚ)
      (∏ i ∈ (univ : Finset (Fin 2)), (1 - X ^ (![2, 3] i))) = 2 := by
  rw [Polynomial.rootMultiplicity_prod_one_sub_X_pow_of_one_le _ _ (by decide)]; simp

example :
    Polynomial.rootMultiplicity (1 : ℚ)
      (∏ i ∈ (univ : Finset (Fin 3)), (1 - X ^ (![1, 2, 3] i))) = 3 := by
  rw [Polynomial.rootMultiplicity_prod_one_sub_X_pow_of_one_le _ _ (by decide)]; simp

/-- **Ablation.** `m = (0, 3)` with `J.card = 2`: a single zero multiplicity collapses the
count from `2` to `0`. This is the executable witness that `1 ≤ m i` (gap 3) is load-bearing. -/
example :
    Polynomial.rootMultiplicity (1 : ℚ)
      (∏ i ∈ (univ : Finset (Fin 2)), (1 - X ^ (![0, 3] i))) = 0 := by
  rw [Polynomial.rootMultiplicity_prod_one_sub_X_pow_eq_zero _ _ ⟨0, by decide, by decide⟩]

/-! ## Gap 3: the region condition forces `m_i ≥ 1` on `J` (`RegionMultiplicity.lean`)

Three executable witnesses. Types are **pinned** throughout (`h w : ℕ`/`ℤ` given as literals,
`x : ℕ → ℤ` given explicitly) so that no `autoImplicit` variable can widen a control into a
generic statement that holds for a reason other than the one under test. -/

section Gap3
open TworowD4Kernel.Region

/-- Satisfiability + tightness at the **wrapped site** `i = h`. `h = 2`, `w = 2`,
`x = (1,0)`, `θ = (1,0)`, so the endpoint `x + θ = (2,0)` is in `R` (`2 - 2 ≤ 0`) and
`2 ∈ J(θ)` (`θ_2 = 0`, `θ_3 = θ_1 = 1`). Here `m_2(x) = w - (x_1 - x_2) = 1` **exactly**,
so `one_le_mult_of_mem_J` is non-vacuous and its bound is attained. -/
example : Mem 2 (2 : ℤ) (shift (fun i => if i = 1 then (1 : ℤ) else 0) (fun i => decide (i = 1)))
    ∧ inJ 2 (fun i => decide (i = 1)) 2
    ∧ mult 2 (2 : ℤ) (fun i => if i = 1 then (1 : ℤ) else 0) 2 = 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i h1 h2; interval_cases i <;> norm_num [shift, stepVal]
  · norm_num [shift, stepVal]
  · norm_num [inJ]
  · norm_num [inJ, succIdx]
  · norm_num [mult]

/-- Satisfiability + tightness at an **interior site** `i < h`, exercising the other branch of
`(eq:mvec)`. `h = 3`, `w = 5`, `x = (1,0,0)`, `θ = (0,1,0)`; endpoint `(1,1,0) ∈ R`,
`1 ∈ J(θ)`, and `m_1(x) = x_1 - x_2 = 1` exactly. -/
example : Mem 3 (5 : ℤ) (shift (fun i => if i = 1 then (1 : ℤ) else 0) (fun i => decide (i = 2)))
    ∧ inJ 3 (fun i => decide (i = 2)) 1
    ∧ mult 3 (5 : ℤ) (fun i => if i = 1 then (1 : ℤ) else 0) 1 = 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i h1 h2; interval_cases i <;> norm_num [shift, stepVal]
  · norm_num [shift, stepVal]
  · norm_num [inJ]
  · norm_num [inJ, succIdx]
  · norm_num [mult]

/-- **Ablation: the `J` hypothesis is load-bearing.** At `h = 2`, `w = 2`, `x = (0,0)` the
region condition holds, yet `m_1(x) = 0`. So `mult_nonneg`'s bound `0 ≤ m_i` is sharp and
cannot be improved to `1 ≤ m_i` from membership of `R` alone — the upgrade in
`one_le_mult_of_mem_J` comes from `i ∈ J(θ)`, not from the region. -/
example : Mem 2 (2 : ℤ) (fun _ => 0) ∧ mult 2 (2 : ℤ) (fun _ => 0) 1 = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i h1 h2; norm_num
  · norm_num
  · norm_num [mult]

end Gap3

namespace QwBridgeChecks

open TworowD4Kernel.QwBridge

/-- **Both sides of `cor_criterion_Qw` are inhabited** (Q559,
`proofs/2026-10-23-Q559-vanishing-converse.tex`, cor:criterion L395–L409, stated in `ℚ(w)`).
Non-vanishing side: the paper's instance `M = {0,1}`, `θ = (0,0)` (shadows `inst_thm_main_Qw`). -/
example : psiQ ({0, 1} : Finset ℕ) 2 ![0, 0] ≠ 0 := by
  intro h
  rcases (cor_criterion_Qw _ _ _).1 h with hc | ⟨j, k, hjk, hθ⟩
  · simp at hc
  · fin_cases j <;> fin_cases k <;> simp_all

/-- Vanishing side: `θ = (1,0)` is a ρ-shift tie (`θ_0 − θ_1 = 1 = 1 − 0`), so `Ψ = 0` in
`ℚ(w)`. This is the case `lesion_nonzero_refutable` uses. -/
example : psiQ ({0, 1} : Finset ℕ) 2 ![1, 0] = 0 :=
  (cor_criterion_Qw _ _ _).2 (Or.inr ⟨0, 1, by decide, by decide⟩)

end QwBridgeChecks


section GrowthConfluence

open TworowD4Kernel.GrowthConfluence

-- Shadows `control_two_orders_agree`: step-blind rule, both orders agree on the 2×2 grid.
#guard decide
  (snap 4 (run (fun _ a b c => a + 2 * b + 3 * c + 1 : ℕ → ℕ → ℕ → ℕ → ℕ) 0 ordA
      (initWord 2 2, fun t => t)) =
    snap 4 (run (fun _ a b c => a + 2 * b + 3 * c + 1) 0 ordB (initWord 2 2, fun t => t)))

-- Shadows `lesion_step_indexed`: a step-indexed rule separates the two orders.
#guard decide
  (snap 4 (run (fun s _ _ _ => s : ℕ → ℕ → ℕ → ℕ → ℕ) 0 ordA (initWord 2 2, fun _ => 0)) ≠
    snap 4 (run (fun s _ _ _ => s : ℕ → ℕ → ℕ → ℕ → ℕ) 0 ordB (initWord 2 2, fun _ => 0)))

-- Shadows `lesion_unflip`.
#guard decide
  (snap 2 (run (fun _ _ b _ => b + 1 : ℕ → ℕ → ℕ → ℕ → ℕ) 0 [(false, 0)]
      (initWord 1 1, fun _ => 0)) ≠
    snap 2 (run (fun _ _ b _ => b + 1 : ℕ → ℕ → ℕ → ℕ → ℕ) 0 [(false, 0), (true, 0), (false, 0)]
      (initWord 1 1, fun _ => 0)))

end GrowthConfluence


section SlideSwitch

open TworowD4Kernel.SlideSwitch

-- Tier B at |ν| ≤ 6 (495 instances). `#guard` is EVALUATION, not proof; the kernel-checked
-- statement stops at |ν| ≤ 5 (`slide_eq_switch_product_le5`).
#guard slideCheck 6
-- The sample is not vacuous: the hole moves in 380 of the 495 instances and some step sees
-- both an east and a north neighbour in 178 of them (counts printed in session 2026-11-16 c2).
#guard (instances 6 (stdFill 6)).length = 495
-- Lesion 1 (larger of east/north) and lesion 2 (non-standard F) fail at every size tried.
#guard !slideCheck 6 false
#guard !slideCheck 4 true (anyFill 4)

end SlideSwitch


section LemmaD

open TworowD4Kernel.LemmaD TworowD4Kernel.GrowthConfluence TworowD4Kernel.SlideSwitch

-- G4 lem:D, switch form. `lemmaDCheck_true` proves the check for every N from the general
-- theorem; these `#guard`s are an independent EVALUATION of the definitions (no theorem used).
#guard (ldInst 5).length = 231
#guard lemmaDCheck 5
-- Not vacuous: the rows product changes the chain on 120 of the 231 instances.
#guard nontrivCount 5 = 120
-- Lesion (order): `[1,2,0,0]` does not reach `F^2 U^2`.
#guard (swSeq [1, 2, 0, 0] (initWord 2 2, phi (chainOf ∅ exW))).1 != finalWord 2 2

end LemmaD

section SlideIteration

open TworowD4Kernel.LemmaD TworowD4Kernel.SlideSwitch TworowD4Kernel.SlideIteration
  TworowD4Kernel.GrowthConfluence

-- G4 lem:D, slide form (`lemmaD_slides`). Independent EVALUATION: the iterated forward slides
-- (`rowsW`, Σ) and iterated reverse slides (`colsW`, outward) give the same cell WORD on all 231
-- instances with |ν| ≤ 5 (the theorem states chain equality; word equality is the evaluation).
#guard ((ldInst 5).filter fun ⟨m, p, w⟩ => rowsW p m w != colsW m 0 p w).length = 0
-- Not vacuous: Σ moves the filling on 120 of 231 instances.
#guard ((ldInst 5).filter fun ⟨m, p, w⟩ => rowsW p m w != w).length = 120
-- Lesion (`lesion_window_shift`): the window shifted right by one is a no-op on the example.
#guard (swSeq [2] ([Dir.D, Dir.D, Dir.R], phi (chainOf ∅ exCells))).1 = [Dir.D, Dir.D, Dir.R]

end SlideIteration

section StdSlide

open TworowD4Kernel.SlideSwitch TworowD4Kernel.StdSlide

-- Shadows `control_forward_tie`: the tie is met and both fillings go north.
#guard (slide fwdRule 2 tieS oneX (0, 0)).2.2.2 = [(1, 0)]
#guard (slide fwdRule 2 tieS (std tieS oneX) (0, 0)).2.2.2 = [(1, 0)]
-- Shadows `lesion_std_east_first`.
#guard fwdChoice tieS (stdBad tieS oneX) (0, 0) = some (0, 1)
-- Shadows `lesion_reverse_tie_west`.
#guard revChoiceW revTieS oneX (1, 1) = some (1, 0)
#guard revChoiceW revTieS (std revTieS oneX) (1, 1) = some (0, 1)
-- Shadows `lesion_not_colInj_after`: `std` after = 0, moved `std` = 1 at the hole.
#guard std (slide fwdRule 2 badS2 oneX (0, 0)).1 (slide fwdRule 2 badS2 oneX (0, 0)).2.1 (0, 0) = 0
#guard (slide fwdRule 2 badS2 (std badS2 oneX) (0, 0)).2.1 (0, 0) = 1
-- Shadows `control_lemmaC` / `lesion_lemmaC_typo`.
#guard tilde 1 2 rowS oneX (0, 0) = 0 && tilde 1 2 rowS oneX (0, 1) = 1
#guard tildeTypo 1 2 rowS oneX (0, 0) = 1

end StdSlide

section StdSlideBridge

open TworowD4Kernel.SlideSwitch TworowD4Kernel.StdSlide TworowD4Kernel.StdSlideBridge

-- Non-vacuity of `jdt_bridge`: a two-move forward slide (east then north), both sides agree.
#guard (jdt true 3 [(0, 1), (1, 1), (1, 0)] (0, 0)).2 = (1, 1)
#guard (slide fwdRule 3 ([(0, 1), (1, 1), (1, 0)] : List Cell).toFinset
    (valOf [(0, 1), (1, 1), (1, 0)]) (0, 0)).2.2.2 = [(0, 1), (1, 1)]
-- Shadows `lesion_reverse_order` and `lesion_reverse_word_increasing`.
#guard fwdChoice ([(1, 0), (0, 1)] : List Cell).toFinset (valRev [(1, 0), (0, 1)]) (0, 0) = some (0, 1)
#guard revChoice ([(1, 0), (0, 1)] : List Cell).toFinset (valOf [(1, 0), (0, 1)]) (1, 1) = some (0, 1)
#guard (jdtStepRev true [(1, 0), (0, 1)] (1, 1)).map Prod.snd = some (1, 0)

end StdSlideBridge

section PhiOut

open TworowD4Kernel.SlideSwitch TworowD4Kernel.StdSlide TworowD4Kernel.PhiOut
  TworowD4Kernel.PhiOutData

-- EVALUATION, not kernel: Lean Φ (`PhiOut.phi`, tex def:phi(3)) = Python `g4.phi_out` on all
-- 3556 instances |A/B| ≤ 5, R, C ≤ 4. (Kernel form at R, C ≤ 3: `phi_eq_python_33`.)
#guard phiData44.length = 3556
#guard phiData44.all (checkRow phi)
-- The data check is live: shifting every expected value by one fails on all 266 nonempty rows.
#guard (phiData33.filter fun d => !checkRow phi (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
    d.2.2.2.2.2.map fun p => (p.1, p.2 + 1))).length = 266
-- EVALUATION: Lean Σ(rr f) = Python Φ on all 3556 (shadows `g4_finite_33` at R, C ≤ 4);
-- column-order Σ lesion fails on 1664 (shadows `lesion_sigma_column_order`).
#guard phiData44.all (checkRow sigmaRR)
#guard (phiData44.filter fun d => !checkRow (sigmaRRWith sigmaHolesCol) d).length = 1664
-- Shadows `lesion_row_order_count` at R, C ≤ 4.
#guard (phiData44.filter fun d => !checkRow (phiWith revRule tildeRow) d).length = 1151

end PhiOut

section Q585Iota

open Q585Iota

-- Lesion tabulation, done first (lesson 12-01: a lesion can be void on the lattice). Reading C
-- in the transposed frame, the difference takes 9 distinct values on the 5×5 box for
-- (s,σ,n,d) = (−,id,7,4), and (true constant) exactly 1. So the lesion varies with b.
#guard (lesionValues false false 7 4).length = 9
#guard ((boxB.map fun b => phi true false (iota 7 4 b) - phi false false b).dedup).length = 1

-- FIDELITY, evaluation only (not used by any proof). Engine output of
-- `proofs/code-1201-Q585-L/iota_const.py` (run 2026-12-01 c2, dumping (k0,k1,frame B,frame C,dx)):
-- all 134 elements have frame B = −id, frame C = +id, and dx constant per shape; the nine shapes
-- (k0, k1) = (d, n−d) with their dx. Lean: s = false (−1), σ = false (id), n = k0+k1, d = k0.
def iotaEngineData : List (ℤ × ℤ × (ℤ × ℤ)) :=
  [(4, 4, (4, 4)), (4, 5, (4, 5)), (5, 4, (5, 4)), (5, 5, (5, 5)), (6, 4, (6, 4)),
   (6, 5, (6, 5)), (7, 4, (7, 4)), (7, 5, (7, 5)), (8, 4, (8, 4))]
#guard iotaEngineData.all fun (k0, k1, dx) => iotaConst false false (k0 + k1) k0 = dx
-- The induced frame is the negated type: Lean's C-frame for s = false is s = true (= +id). ✓
#guard (!false) = true
-- The check is live: the transposed-rectangle constant matches only the 2 square shapes of 9
-- (Python control: 44/134 elements, the square cases).
#guard (iotaEngineData.filter fun (k0, k1, dx) => iotaConstT false false (k0 + k1) k0 = dx).length = 2
-- And a one-entry mutation is caught.
#guard !((iotaEngineData.map fun (a, b, dx) => (a, b, (dx.1 + 1, dx.2))).all
    fun (k0, k1, dx) => iotaConst false false (k0 + k1) k0 = dx)

end Q585Iota

section Q585IotaComplement

open Q585IotaComplement

-- Lesion tabulation (3×3 box, 20 partitions): reflected complement is a partition 20/20,
-- the plain complement (no reflection through K) only 2/20.
#guard ((allParts 3 3).filter fun c => downB 3 3 (cplB 3 3 c)).length = 20
#guard ((allParts 3 3).filter fun c => downB 3 3 (plainB c)).length = 2
-- Fidelity vs the classical row formula λ^∨_i = m − λ_{d+1−i} (Python, values pasted).
#guard heights 3 3 (cplB 3 3 [2, 1]) = [3, 2, 1]
#guard heights 4 3 (cplB 4 3 [2, 2, 1, 0]) = [3, 2, 1, 1]
#guard heights 2 5 (cplB 2 5 [4, 2]) = [3, 1]
#guard heights 3 3 (plainB [2, 1]) ≠ [3, 2, 1]

end Q585IotaComplement

section Q585IotaRotation

open Q585IotaRotation

-- Lesion non-void at the frame level too: ζ⁴ (120°) does reach a C-frame, ζ⁸ (−120°) reaches none.
#guard (rotF 4 (frame false false EB NB)) = frame false false EC NC
#guard (rotF 8 (frame false false EB NB)) != frame false false EC NC
-- Fidelity: the G1 population (iota_const.py, 134/134) has frame −id on B and +id on C,
-- i.e. (s,σ) = (false,false) ↦ (true,false), the case `induced_frame` forces, by ζ¹⁰ (−60°).
#guard frame true false EC NC = rotF 10 (frame false false EB NB) && near 10
-- Concrete hexagon (d, n) = (4, 7): the walk closes and R maps B ↦ C.
#guard C 7 4 + (7 - 4 : ℤ) • u 9 = A'
#guard R 7 4 (B 7 4) = C 7 4

end Q585IotaRotation

section Q585ReflHex

open Q585IotaRotation Q585ReflHex

/-- Exponent `k` with `ζᵏ = v`, if `v` is a unit power. -/
def reflIdx (v : Q585IotaRotation.Z12) : Option ℕ := (List.range 12).find? (fun k => u k == v)
/-- Engine degrees of `ζᵏ` (the engine is this model rotated by `+15°`). -/
def reflEngDeg (k : ℕ) : ℕ := (30 * k + 15) % 360

-- Fidelity (proofs/code-1202c2-lean-refl/probe.py, 20/20 census boards ≤ 4, engine SIGN = −1):
-- (u,w) of nests A, B, C in engine degrees = (255,45), (135,285), (15,165).
#guard [uA, wA, uB, wB, uC, wC].map (fun v => (reflIdx v).map reflEngDeg)
    = [some 255, some 45, some 135, some 285, some 15, some 165]
-- refl.py's reflection L fixes the line at 150° (engine): Σ = ζ⁹·conj fixes 9·30°/2 = 135°, +15°.
#guard (9 * 30 / 2 + 15 : ℕ) = 150
-- Mutation caught: a one-step error in wB changes the engine angle.
#guard [uA, wA, uB, u 10, uC, wC].map (fun v => (reflIdx v).map reflEngDeg)
    != [some 255, some 45, some 135, some 285, some 15, some 165]
-- Side legs: X_B = X_A + a·wA − b·uB with (a,b) = (k1,k0), (d,n) = (k0,k0+k1); probe rows
-- ((k0,k1),(a,b)): ((4,4),(4,4)), ((4,5),(5,4)), ((5,4),(4,5)), ((5,5),(5,5)), ((6,4),(4,6)).
#guard [((4,4),(4,4)), ((4,5),(5,4)), ((5,4),(4,5)), ((5,5),(5,5)), ((6,4),(4,6))].all
    (fun (r : (ℤ × ℤ) × (ℤ × ℤ)) =>
      XB (r.1.1 + r.1.2) r.1.1 = XA + r.2.1 • wA - r.2.2 • uB)
-- Concrete: Σ hex(7,3) = hex(7,4), nest-A cell (1,2) ↦ (2,1).
#guard sig (XB 7 3) = XC 7 4 && sig (XC 7 3) = XB 7 4
#guard sig (XA + (1 : ℤ) • uA + (2 : ℤ) • wA) = XA + (2 : ℤ) • uA + (1 : ℤ) • wA

end Q585ReflHex

section Q585InvFrames

open Q585IotaRotation Q585ReflHex Q585InvFrames

-- Fidelity against the Step-0 table of proofs/2026-12-03-Q585-INV.tex (l.52–56), engine degrees.
-- Induced orientations: A→B (105,315); A→C (195,345); readout C→A (255,45).
#guard [(rot 2 (wA, uA)).1, (rot 2 (wA, uA)).2, (rot 10 (uA, wA)).1, (rot 10 (uA, wA)).2,
        (rot 2 (-uC, -wC)).1, (rot 2 (-uC, -wC)).2].map (fun v => (reflIdx v).map reflEngDeg)
    = [some 105, some 315, some 195, some 345, some 255, some 45]
-- Inverse directions: B-send 135° (u_B), C-send 165° (w_C), readout 255° (u_A).
#guard [south (rot 2 (wA, uA)), south (rot 10 (uA, wA)), east (rot 2 (-uC, -wC))].map
    (fun v => (reflIdx v).map reflEngDeg) = [some 135, some 165, some 255]
-- The tex's lesion list (l.220): w_B, −u_B (B-send), u_C, −w_C (C-send), w_A (readout) are
-- none of them the Note's inverse.
#guard south (rot 2 (wA, uA)) != wB && south (rot 2 (wA, uA)) != -uB
#guard south (rot 10 (uA, wA)) != uC && south (rot 10 (uA, wA)) != -wC
#guard east (rot 2 (-uC, -wC)) != wA
-- Mutation caught: the wrong-sign rotation (−60° for the B-send) does not give u_B.
#guard south (rot 10 (wA, uA)) != uB

end Q585InvFrames

/-! ### Q585 H2 Lemma L6 (telescoping) — `TworowD4Kernel.Q585Tele`

Fidelity of the abstract PV `d` against the recording matrix `D` that
`proofs/code-1205c2-Q585-H2/rho2.py`'s `gamma_pv` returns on the concrete instance
`n = 3`, `ν = (4,3,2)`, `μ = (4,2)`, `λ = (2,1)`: rows `(2,1,1)` and `(0,1,1)`. -/

section Q585Tele
open TworowD4Kernel.Q585Tele

#guard [d cEx 3 1 1, d cEx 3 1 2, d cEx 3 1 3] == [2, 1, 1]
#guard [d cEx 3 2 1, d cEx 3 2 2, d cEx 3 2 3] == [0, 1, 1]
#guard [d cEx 3 3 1, d cEx 3 3 2, d cEx 3 3 3] == [0, 0, 0]
-- Telescoping, evaluated: ∑_{j=1}^{i'} d_{1,j} for i' = 0,1,2,3 against F (3-i'+1) (3-i').
#guard (List.range 4).map (fun ip => ∑ j ∈ Finset.Icc 1 ip, d cEx 3 1 j)
    == (List.range 4).map (fun ip => F cEx (3 - ip + 1) (3 - ip))
-- Lesion: second upper limit n-j+1 → n-j breaks it at i' = 2 (4 instead of 3).
#guard (∑ j ∈ Finset.Icc 1 2, dLesion cEx 3 1 j) == 4
#guard (∑ j ∈ Finset.Icc 1 2, d cEx 3 1 j) == 3

end Q585Tele

/-! ### Q602 udKP for one jdt slide — `TworowD4Kernel.UdKPKernel`

A Lean-native instance of Theorem `thm:main` of
`proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`, generated here rather
than imported: the `0`-filled skew tableau `T` of shape `ν/μ = (3,3,2)/(2,1)`
below, inside corner `p₀ = (1,2)` (so `k = 1`).  The chain `λ^{(j)}` is computed
from `T` by counting entries `≤ j` in each row, the corner rows `r_j` by the
theorem's own recurrence, and `β` by Lemma `lem:remove`.  Rows `1..5`, levels
`j = 0..4`: 25 sites. -/

section Q602UdKP
open TworowD4Kernel.UdKP

/-- `ν/μ = (3,3,2)/(2,1)`, inner cells written `0`.  Hole path `(1,2) → (2,2) → (3,2)`. -/
def T : List (List ℕ) := [[0, 0, 1], [0, 1, 2], [1, 2]]

/-- `al j r = λ^{(j)}_r`: the number of entries `≤ j` in row `r` (1-indexed). -/
def al (j r : ℕ) : ℤ := ((T.getD (r - 1) []).countP (fun e => decide (e ≤ j)) : ℤ)

/-- `W_{i,j} = λ^{(j)}_i - λ^{(j+1)}_{i+1}` (Iwao `1803.06251` l.170). -/
def Wi (i j : ℕ) : ℤ := al j i - al (j + 1) (i + 1)

/-- The corner rows, built by the theorem's recurrence from `r₀ = k = 1`. -/
def rr : ℕ → ℕ
  | 0 => 1
  | j + 1 => rr j + (if Wi (rr j) j = 0 then 1 else 0)

/-- `β^{(j)}_i = α^{(j)}_i - [r_j = i]` (Lemma `lem:remove`). -/
def be (j i : ℕ) : ℤ := al j i - (if rr j = i then 1 else 0)

/-- Lesion: the increment is dropped, so `r_j = r₀ = 1` for every `j`. -/
def beL (j i : ℕ) : ℤ := al j i - (if 1 = i then 1 else 0)

/-- udKP at row `i+1`, level `j`, as a `Bool`. -/
def udkpB (a b : ℕ → ℕ → ℤ) (i j : ℕ) : Bool :=
  decide (psum a (i + 1) j + psum b (i + 1) (j + 1)
    = max (psum a (i + 2) (j + 1) + psum b i j) (psum a (i + 1) (j + 1) + psum b (i + 1) j))

/-- The two `max` branches at row `i+1`, level `j`, differ. -/
def discB (a b : ℕ → ℕ → ℤ) (i j : ℕ) : Bool :=
  decide (psum a (i + 2) (j + 1) + psum b i j ≠ psum a (i + 1) (j + 1) + psum b (i + 1) j)

def sites : List (ℕ × ℕ) := (List.range 5).flatMap fun i => (List.range 5).map fun j => (i, j)

-- The chain is legitimate: `λ^{(0)} = μ = (2,1)`, `λ^{(j)} = ν` for `j ≥ 2`.
#guard [al 0 1, al 0 2, al 0 3] == [2, 1, 0]
#guard [al 2 1, al 2 2, al 2 3] == [3, 3, 2]
-- `eq:interleave`: `λ^{(j+1)}_{i+1} ≤ λ^{(j)}_i`, which is what gives `W ≥ 0`.
#guard sites.all fun (i, j) => decide (al (j + 1) (i + 2) ≤ al j (i + 1))
#guard sites.all fun (i, j) => decide (0 ≤ Wi (i + 1) j)
-- The corner rows, and `r₀ = k = 1`.
#guard [rr 0, rr 1, rr 2, rr 3, rr 4, rr 5] == [1, 2, 3, 3, 3, 3]
-- NON-VACUITY of the lesion: the increment fires at `j = 0` and `j = 1`.
#guard ((List.range 5).filter fun j => decide (Wi (rr j) j = 0)) == [0, 1]
-- NON-VACUITY of `max`: 9 of the 25 sites have the two branches distinct.
#guard (sites.countP fun (i, j) => discB al be i j) == 9
-- FIDELITY: udKP holds at all 25 sites (Theorem `thm:main`).
#guard sites.all fun (i, j) => udkpB al be i j
-- LESION, scored: freezing the path breaks udKP at 5 of 25 sites — one row per
-- level, and at all 5 of the 5 levels.  (Theorem `lesion_drop_increment` names
-- the failing row as `r_j`; here the frozen `r_j = 1`, i.e. row 1, `i = 0`.)
#guard (sites.countP fun (i, j) => !udkpB al beL i j) == 5
#guard ((List.range 5).filter fun j =>
    (List.range 5).any fun i => !udkpB al beL i j) == [0, 1, 2, 3, 4]
#guard ((List.range 5).filter fun i => !udkpB al beL i 0) == [0]
-- `cor:Q`: `Q_{i,j} = [r_j = i]`.
#guard sites.all fun (i, j) => decide (Qstat al be i j = if rr j = i + 1 then 1 else 0)

end Q602UdKP


section AbsorbingPole

/-! ## `TworowD4Kernel.AbsorbingPole` — negative controls, scored

Each lesion below is stated as a *refutation theorem*: it proves the negation of the lesioned
statement from an explicit witness. That is strictly stronger than a "must fail to compile"
control, because it is checked positively by `lake test` and cannot pass by failing to
elaborate. The `#guard`s score each lesion — they pin the two sides to the values I claim, so
a control that passed for a different arithmetic reason than the one in the comment would
fail here. -/

open TworowD4Kernel.AbsorbingPole

/-- Lesion of `one_add_mul_fglSub`: drop `1 + β * t ≠ 0`.

Lean's `x / 0 = 0` convention does **not** rescue this statement — the brief for this session
flagged that as an open possibility and it is settled here. At `β = 1, x = 0, t = -1` the
numerator is nonzero while the denominator vanishes, so the left side is `1` and the right
side is `1 / 0 = 0`. The hypothesis is needed for the *Lean statement*, not only for the
mathematics. -/
theorem lesion_no_ht :
    ¬ ∀ β x t : ℚ, 1 + β * fglSub β x t = (1 + β * x) / (1 + β * t) := by
  intro h
  have := h 1 0 (-1)
  norm_num [fglSub] at this

-- SCORED: the two sides at the witness are `1` and `0`.
#guard (1 + 1 * fglSub (1 : ℚ) 0 (-1) : ℚ) == 1
#guard ((1 + 1 * (0 : ℚ)) / (1 + 1 * (-1)) : ℚ) == 0

/-- Lesion of `fglSub_absorbing`: drop `1 + β * x = 0`, keeping `β ≠ 0` and `1 + β * t ≠ 0`.
Witness `β = 1, x = 0, t = 1`: `x ⊖ t = -1/2`, but `-β⁻¹ = -1`. -/
theorem lesion_absorbing_needs_hx :
    ¬ ∀ β x t : ℚ, β ≠ 0 → 1 + β * t ≠ 0 → fglSub β x t = -β⁻¹ := by
  intro h
  have := h 1 0 1 (by norm_num) (by norm_num)
  norm_num [fglSub] at this

-- SCORED: `-1/2 ≠ -1`.
#guard fglSub (1 : ℚ) 0 1 == -1/2

/-- Lesion of `prod_const_of_absorbing`: drop `habs` entirely. Witness has **two distinct**
bond values and `R = id` is injective, so this is not a predicted-undetectable lesion: at
`xstar = 0, β = 1, ts = [1, 2]` the bonds are `-1/2` and `-2/3`, product `1/3`, against
`R xstar ^ 2 = 0`. -/
theorem lesion_prod_needs_habs :
    ¬ ∀ (R : ℚ → ℚ) (xstar : ℚ) (ts : List ℚ),
        (ts.map fun t => R (fglSub 1 xstar t)).prod = R xstar ^ ts.length := by
  intro h
  have := h id 0 [1, 2]
  norm_num [fglSub] at this

-- SCORED: the bonds really are distinct, and product `1/3` vs claimed `0`.
#guard ([1, 2].map fun t => fglSub (1 : ℚ) 0 t) == [-1/2, -2/3]
#guard ([1, 2].map fun t => id (fglSub (1 : ℚ) 0 t)).prod == 1/3

/-- Lesion of `prod_const_of_absorbing`, second clause. The prose of `thm:main` says *every*
bond sits at the `0`-Hecke value at once; this weakens `∀ t ∈ ts` to `∃ t ∈ ts`, so one bond
absorbs and one does not.

`R` must be chosen away from `0` for this control to have power: with `R = id` and
`xstar = 0` the absorbing bond contributes a factor `0` to both sides and the lesion is
undetectable. With `R = (· + 1)` at `ts = [0, 1]` the product is `1 * (1/2) = 1/2` against
`R xstar ^ 2 = 1`. -/
theorem lesion_prod_needs_all_bonds :
    ¬ ∀ (R : ℚ → ℚ) (xstar : ℚ) (ts : List ℚ),
        (∃ t ∈ ts, fglSub 1 xstar t = xstar) →
        (ts.map fun t => R (fglSub 1 xstar t)).prod = R xstar ^ ts.length := by
  intro h
  have := h (fun x => x + 1) 0 [0, 1] ⟨0, by norm_num [fglSub]⟩
  norm_num [fglSub] at this

-- SCORED: bond `0` absorbs, bond `1` does not; product `1/2` vs claimed `1`.
#guard fglSub (1 : ℚ) 0 0 == 0
#guard fglSub (1 : ℚ) 0 1 != 0
#guard ([0, 1].map fun t => fglSub (1 : ℚ) 0 t + 1).prod == 1/2
-- NON-VACUITY of the `R`-choice warning above: with `R = id` the same lesion is undetectable.
#guard ([0, 1].map fun t => id (fglSub (1 : ℚ) 0 t)).prod == (0 : ℚ) ^ 2


/-! ### Axiom audit, asserted PER DECLARATION

A blanket "exactly the standard three" is unsound in *both* directions. Four of the ten
declarations below are `Classical.choice`-free — the pure ring/monoid statements, which need
no field inverse — and asserting the standard three for those would have been a false
expectation that silently passed. So the expected set is pinned individually, and
`#guard_msgs` makes a drift in either direction fail `lake test`. -/

/-- info: 'TworowD4Kernel.AbsorbingPole.one_add_mul_fglAdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms one_add_mul_fglAdd

/-- info: 'TworowD4Kernel.AbsorbingPole.one_add_mul_fglSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_add_mul_fglSub

/-- info: 'TworowD4Kernel.AbsorbingPole.fglSub_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fglSub_eq_zero_iff

/-- info: 'TworowD4Kernel.AbsorbingPole.ne_zero_of_one_add_mul_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ne_zero_of_one_add_mul_eq_zero

/-- info: 'TworowD4Kernel.AbsorbingPole.fglSub_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fglSub_absorbing

/-- info: 'TworowD4Kernel.AbsorbingPole.fglSub_pole_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fglSub_pole_fixed

/-- info: 'TworowD4Kernel.AbsorbingPole.prod_const_of_absorbing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prod_const_of_absorbing

/-- info: 'TworowD4Kernel.AbsorbingPole.prod_indep_of_inhomogeneities' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prod_indep_of_inhomogeneities

/-- info: 'TworowD4Kernel.AbsorbingPole.prod_pole_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_pole_eq_pow

/-- info: 'TworowD4Kernel.AbsorbingPole.prod_pole_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_pole_indep

/-- Sorry control for the axiom audit. -/
theorem bad_control : (1 : ℕ) = 2 := by sorry

-- The detector itself: `sorryAx` asserted BY NAME, as a compile-time message check.
-- `#print axioms` alone prints to stdout and a dead check reads as a pass; `#guard_msgs`
-- turns it into an assertion that fails `lake test` if the message differs at all.
/-- info: 'bad_control' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms bad_control

end AbsorbingPole

/-! ## `MatrixUnitsFromRaising`: per-declaration axiom assertions and negative controls

Added LEAN 2026-12-13 c1. See `TworowD4Kernel/MatrixUnitsFromRaising.lean`.

The axiom assertions are `#guard_msgs` around `#print axioms`, **per declaration**, not a blanket
"within the standard three". That matters here: 7 of the 10 declarations are `propext`-only, so a
blanket expectation would be false of them and would still report green. Stated this way, drift in
either direction fails `lake test`.
-/

section MatrixUnitsAxioms
open TworowD4Kernel.MatrixUnitsFromRaising

/-- info: 'TworowD4Kernel.MatrixUnitsFromRaising.absorb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TworowD4Kernel.MatrixUnitsFromRaising.absorb

/-- info: 'TworowD4Kernel.MatrixUnitsFromRaising.pow_mul_eq_proj_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TworowD4Kernel.MatrixUnitsFromRaising.pow_mul_eq_proj_mul

/-- info: 'TworowD4Kernel.MatrixUnitsFromRaising.E_mul_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TworowD4Kernel.MatrixUnitsFromRaising.E_mul_E

/-- info: 'TworowD4Kernel.MatrixUnitsFromRaising.E_eq_zero_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TworowD4Kernel.MatrixUnitsFromRaising.E_eq_zero_of_lt

/-- info: 'TworowD4Kernel.MatrixUnitsFromRaising.sum_E_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TworowD4Kernel.MatrixUnitsFromRaising.sum_E_diag

end MatrixUnitsAxioms

/-! ### Negative control 1: lesion `hraise`

`B` raises the weight by **two**, not one.  Everything else is as in the theorem.  Each clause of
`eq:absorb` gets its own refutation theorem, proved from this one witness, because the identity has
two clauses and a witness that probes only one is a half-control.

`hsum` and `hvanish` are deliberately *not* established for this witness: the module proves that
`absorb` does not use them, so they cannot be what rescues it.  Only `hortho` is checked, which
pins the failure on `hraise`.
-/
namespace LesionRaise

abbrev M := Matrix (Fin 3) (Fin 3) ℚ

/-- `P k = e_{kk}` for `k ≤ 2`. -/
def P : ℕ → M
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 1 1
  | 2 => Matrix.single 2 2 1
  | _ => 0

/-- `e_{20}`: raises by two.  This is the lesion. -/
def B : M := Matrix.single 2 0 1

theorem hortho : ∀ k l, P k * P l = if k = l then P k else 0 := by
  rintro (_ | _ | _ | k) (_ | _ | _ | l) <;>
    simp [P, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.one_fin_three]

/-- `hraise` genuinely fails: `B * P 0 ≠ P 1 * B * P 0`. -/
theorem hraise_fails : ¬ (∀ k, B * P k = P (k + 1) * B * P k) := by
  intro h
  have h0 := h 0
  simp [P, B, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne] at h0
  exact absurd (congrFun (congrFun h0 2) 0) (by norm_num [Matrix.single])

/-- Clause 1 of `eq:absorb` (`l = k + m`, predicted value `B^m P_k`) is **false** for the lesioned
witness: the left side is `0` while `B¹ P₀ = e_{20} ≠ 0`. -/
theorem lesion_clause_one :
    ¬ (∀ l m k : ℕ, P l * B ^ m * P k = if l = k + m then B ^ m * P k else 0) := by
  intro h
  have h1 := h 1 1 0
  simp [P, B, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne] at h1
  exact absurd (congrFun (congrFun h1 2) 0) (by norm_num [Matrix.single])

/-- Clause 2 of `eq:absorb` (`l ≠ k + m`, predicted value `0`) is **false** for the lesioned
witness: `P₂ B¹ P₀ = e_{20} ≠ 0`, yet `2 ≠ 0 + 1`. -/
theorem lesion_clause_two :
    ¬ (∀ l m k : ℕ, P l * B ^ m * P k = if l = k + m then B ^ m * P k else 0) := by
  intro h
  have h2 := h 2 1 0
  simp [P, B, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne] at h2
  exact absurd (congrFun (congrFun h2 2) 0) (by norm_num [Matrix.single])

end LesionRaise

/-! ### Negative control 2 (scope, positive direction)

The module docstring says `E a b ≠ 0` is **not** a consequence of the four hypotheses.  This pins
that as a checked statement: all four hypotheses hold here, the *diagonal* `E k k` are nonzero, and
the off-diagonal `E 1 0` is `0`.  So the abstract theorem gives a surjection onto `U_{N+1}` and not
an isomorphism, exactly as claimed.
-/
namespace ScopeNonzero
open TworowD4Kernel.MatrixUnitsFromRaising

abbrev M := Matrix (Fin 2) (Fin 2) ℚ

def P : ℕ → M
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 1 1
  | _ => 0

/-- The raising element is `0`: a legal choice, since `hraise` is an identity, not a nondegeneracy
condition. -/
def B : M := 0

theorem hortho : ∀ k l, P k * P l = if k = l then P k else 0 := by
  rintro (_ | _ | k) (_ | _ | l) <;>
    simp [P, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]

theorem hsum : ∑ k ∈ Finset.range (1 + 1), P k = 1 := by
  simp [Finset.sum_range_succ, P]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.one_apply]

theorem hvanish : ∀ k, 1 < k → P k = 0 := by
  rintro (_ | _ | k) h <;> simp_all [P]

theorem hraise : ∀ k, B * P k = P (k + 1) * B * P k := by
  intro k; simp [B]

/-- The scope statement, checked: the diagonal matrix units are nonzero but the raising one is not,
so linear independence and nonvanishing are strictly outside what the hypotheses give. -/
theorem E_can_vanish : E P B 1 0 = 0 ∧ E P B 0 0 ≠ 0 ∧ E P B 1 1 ≠ 0 := by
  refine ⟨by simp [E, B], ?_, ?_⟩
  · simp only [E_diag]
    intro h
    exact absurd (congrFun (congrFun h 0) 0) (by norm_num [P, Matrix.single])
  · simp only [E_diag]
    intro h
    exact absurd (congrFun (congrFun h 1) 1) (by norm_num [P, Matrix.single])

end ScopeNonzero
