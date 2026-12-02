/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585Iota
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith

/-!
# Q585 (G1, Step 0): the complement step of Prop `ι` — `ι(b) = K − b` is a theorem

Paper: `projects/proofs/2026-12-01-Q585-K1-L.tex`, Proposition `prop:iota`, the paragraph
"The complement" (l.74–77). Internal result. Registry: child `G1-iota-translation-complement`
of `G1-iota-translation`.

In `Q585Iota` (a807e3a) the map `ι` entered as the *definition* `iota n d b := K n d - b`.
This module derives it: in standard coordinates a box `q` lies in `λ^∨` iff `q` is in the
`d × (n−d)` rectangle and `K − q ∉ λ` (`K = (d−1, n−d−1)`); then

* `cpl_isDown` — `λ^∨` is again a partition (a down-set in the rectangle);
* `cpl_erase` — for `b ∈ λ`, `(λ ∖ {b})^∨ = λ^∨ ∪ {K − b}` and `K − b ∉ λ^∨`;
* `iota_unique_added` — hence `Q585Iota.iota n d b` is the **unique** box of
  `(λ ∖ {b})^∨ ∖ λ^∨`, which is what "`ι(b)` is the added box" means.

`cpl_erase` needs only `b ∈ λ ⊆ rect`; the outer-corner hypothesis (`λ ∖ {b}` a partition) is
what makes `(λ∖{b})^∨` a partition, via `cpl_isDown`, and is used in `iota_outer_corner`.

What this module does **not** do: identify the paper's mosaic complement with `cpl`. The tex
asserts the identification ("In standard coordinates, a box `q` lies in `λ^∨` iff `K − q ∉ λ`",
l.74) and that the rectangle is the same for `B` and `C` (l.75–76); both are by hand.

Lesion (pre-registered, WAKE 2026-12-02): the complement *without the reflection*,
`q ∈ λᶜ ⇔ q ∈ rect ∧ q ∉ λ`, must break (a). Tabulated first on the `3 × 3` box (`#guard`):
of the 20 partitions, the reflected complement is a partition for 20, the plain one for 2
(the empty and the full partition). `lesion_plain_not_down` exhibits `λ = {(0,0)}`.

Fidelity (`#guard`): on six `(λ, d, m)` the Lean complement, read as column heights, equals the
classical row formula `λ^∨_i = m − λ_{d+1−i}` (computed in Python, `/tmp/cpl/rows.py`, values
pasted). `iota_const.py` (12-01) has **no** complement function — it observes `ι` through the
engine's mosaic — so the brief's "Python complement used in `iota_const.py`" does not exist; the
row formula is the substitute, an independent textbook implementation.
-/

namespace Q585IotaComplement

open Q585Iota

/-- The `d × m` rectangle of standard coordinates: `0 ≤ x < d` (the `E`-extent) and `0 ≤ y < m`. -/
def rect (d m : ℤ) : Set (ℤ × ℤ) := {q | 0 ≤ q.1 ∧ q.1 < d ∧ 0 ≤ q.2 ∧ q.2 < m}

/-- A partition in the rectangle: a subset of `rect d m` closed under going south-west inside
the quadrant. -/
def IsDown (d m : ℤ) (S : Set (ℤ × ℤ)) : Prop :=
  S ⊆ rect d m ∧
    ∀ q ∈ S, ∀ r : ℤ × ℤ, 0 ≤ r.1 → 0 ≤ r.2 → r.1 ≤ q.1 → r.2 ≤ q.2 → r ∈ S

/-- The far corner of the `d × m` rectangle. With `m = n − d` this is `Q585Iota.K n d`. -/
def Kc (d m : ℤ) : ℤ × ℤ := (d - 1, m - 1)

theorem Kc_eq_K (n d : ℤ) : Kc d (n - d) = K n d := rfl

/-- The complement in the rectangle (tex l.74): `q ∈ λ^∨ ⇔ q ∈ rect ∧ K − q ∉ λ`. -/
def cpl (d m : ℤ) (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {q | q ∈ rect d m ∧ Kc d m - q ∉ S}

theorem reflect_mem_rect {d m : ℤ} {q : ℤ × ℤ} (hq : q ∈ rect d m) : Kc d m - q ∈ rect d m := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Kc, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- **(a)** The complement of a partition is a partition. -/
theorem cpl_isDown {d m : ℤ} {S : Set (ℤ × ℤ)} (hS : IsDown d m S) : IsDown d m (cpl d m S) := by
  refine ⟨fun q hq => hq.1, ?_⟩
  rintro q ⟨⟨hq1, hq2, hq3, hq4⟩, hqS⟩ r hr1 hr2 hrq1 hrq2
  refine ⟨⟨hr1, by omega, hr2, by omega⟩, fun hrS => hqS ?_⟩
  -- `K − q` is south-west of `K − r ∈ S` and in the quadrant, so it is in `S`.
  refine hS.2 _ hrS _ ?_ ?_ ?_ ?_ <;> simp only [Kc, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- **(b)** Removing a box `b ∈ λ` adds exactly `K − b` to the complement. -/
theorem cpl_erase {d m : ℤ} {S : Set (ℤ × ℤ)} (hS : S ⊆ rect d m) {b : ℤ × ℤ} (hb : b ∈ S) :
    cpl d m (S \ {b}) = cpl d m S ∪ {Kc d m - b} ∧ Kc d m - b ∉ cpl d m S := by
  have hbR : b ∈ rect d m := hS hb
  have key : ∀ q : ℤ × ℤ, Kc d m - q = b ↔ q = Kc d m - b := fun q => by
    constructor
    · rintro rfl; exact (sub_sub_cancel _ _).symm
    · rintro rfl; exact sub_sub_cancel _ _
  refine ⟨?_, fun h => h.2 (by rw [sub_sub_cancel]; exact hb)⟩
  ext q
  simp only [cpl, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, Set.mem_union, not_and,
    not_not, key]
  constructor
  · rintro ⟨hqR, h⟩
    by_cases hq : q = Kc d m - b
    · exact Or.inr hq
    · exact Or.inl ⟨hqR, fun hS' => hq (h hS')⟩
  · rintro (⟨hqR, h⟩ | rfl)
    · exact ⟨hqR, fun hS' => absurd hS' h⟩
    · exact ⟨reflect_mem_rect hbR, fun _ => rfl⟩

/-- **`ι(b) = K − b`**, now derived: `Q585Iota.iota n d b` is the unique box of
`(λ ∖ {b})^∨ ∖ λ^∨` in the `d × (n−d)` rectangle. -/
theorem iota_unique_added {n d : ℤ} {S : Set (ℤ × ℤ)} (hS : S ⊆ rect d (n - d)) {b : ℤ × ℤ}
    (hb : b ∈ S) : cpl d (n - d) (S \ {b}) \ cpl d (n - d) S = {iota n d b} := by
  obtain ⟨h1, h2⟩ := cpl_erase hS hb
  rw [h1, Set.union_diff_left]
  ext q
  simp only [Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl, _⟩; rfl
  · rintro rfl; exact ⟨rfl, h2⟩

/-- The paper's full statement for an outer corner `b` of a partition `λ` (`λ ∖ {b}` a partition):
both complements are partitions, and they differ by the single box `ι(b) = K − b`. -/
theorem iota_outer_corner {n d : ℤ} {S : Set (ℤ × ℤ)} (hS : IsDown d (n - d) S) {b : ℤ × ℤ}
    (hb : b ∈ S) (hcorner : IsDown d (n - d) (S \ {b})) :
    IsDown d (n - d) (cpl d (n - d) S) ∧ IsDown d (n - d) (cpl d (n - d) (S \ {b})) ∧
      cpl d (n - d) (S \ {b}) = cpl d (n - d) S ∪ {iota n d b} ∧
      iota n d b ∉ cpl d (n - d) S ∧
      cpl d (n - d) (S \ {b}) \ cpl d (n - d) S = {iota n d b} :=
  ⟨cpl_isDown hS, cpl_isDown hcorner, (cpl_erase hS.1 hb).1, (cpl_erase hS.1 hb).2,
    iota_unique_added hS.1 hb⟩

/-! ## Lesion: the complement without the reflection -/

/-- The plain complement `q ∈ rect ∧ q ∉ λ` (the lesion: no reflection through `K`). -/
def plainCpl (d m : ℤ) (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {q | q ∈ rect d m ∧ q ∉ S}

/-- The lesioned complement is not a partition: `λ = {(0,0)}` in the `3 × 3` box. -/
theorem lesion_plain_not_down :
    IsDown 3 3 {(0, 0)} ∧ ¬ IsDown 3 3 (plainCpl 3 3 {(0, 0)}) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro q rfl; exact ⟨le_refl _, by norm_num, le_refl _, by norm_num⟩
  · rintro q rfl r hr1 hr2 h1 h2
    exact Prod.ext (le_antisymm h1 hr1) (le_antisymm h2 hr2)
  · rintro ⟨_, h⟩
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ plainCpl 3 3 {(0, 0)} :=
      ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by simp⟩
    exact (h _ h10 (0, 0) le_rfl le_rfl (by norm_num) le_rfl).2 rfl

/-! ## Tabulation on the `3 × 3` box and fidelity (evaluation only)

Partitions are encoded by column heights `c : List ℕ` (box `(x,y)` present iff `y < c[x]`),
membership as a `Bool` predicate, so both complements can be evaluated. -/

/-- Membership of `(x,y)` in the partition with column heights `c`. -/
def memH (c : List ℕ) (x y : ℕ) : Bool := y < c.getD x 0

/-- Down-set test of a Boolean predicate on the `d × m` box. -/
def downB (d m : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  (List.range d).all fun x => (List.range m).all fun y =>
    !P x y || ((List.range (x + 1)).all fun x' => (List.range (y + 1)).all fun y' => P x' y')

/-- The reflected complement, as a predicate (`K − q ∉ λ`). -/
def cplB (d m : ℕ) (c : List ℕ) (x y : ℕ) : Bool := !memH c (d - 1 - x) (m - 1 - y)

/-- The plain complement, as a predicate (the lesion). -/
def plainB (c : List ℕ) (x y : ℕ) : Bool := !memH c x y

/-- All partitions in the `d × m` box, as column-height lists of length `d`. -/
def allParts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, m => (allParts d m).flatMap fun c =>
      ((List.range (m + 1)).filter fun h => c.all fun h' => h ≤ h').map fun h => c ++ [h]

-- Tabulation first (the lesion is not void): 20 partitions in the 3×3 box;
-- reflected complement a partition 20/20, plain complement 2/20.
#guard (allParts 3 3).length = 20
#guard ((allParts 3 3).filter fun c => downB 3 3 (memH c)).length = 20
#guard ((allParts 3 3).filter fun c => downB 3 3 (cplB 3 3 c)).length = 20
#guard ((allParts 3 3).filter fun c => downB 3 3 (plainB c)).length = 2

/-- Column heights of a predicate on the `d × m` box. -/
def heights (d m : ℕ) (P : ℕ → ℕ → Bool) : List ℕ :=
  (List.range d).map fun x => ((List.range m).filter fun y => P x y).length

-- Fidelity: the classical row formula `λ^∨_i = m − λ_{d+1−i}` (Python `/tmp/cpl/rows.py`).
#guard heights 3 3 (cplB 3 3 [2, 1]) = [3, 2, 1]
#guard heights 3 3 (cplB 3 3 [3, 1, 0]) = [3, 2, 0]
#guard heights 3 3 (cplB 3 3 [0, 0, 0]) = [3, 3, 3]
#guard heights 4 3 (cplB 4 3 [2, 2, 1, 0]) = [3, 2, 1, 1]
#guard heights 2 5 (cplB 2 5 [4, 2]) = [3, 1]
#guard heights 2 2 (cplB 2 2 [1]) = [2, 1]
-- Mutation control: the plain complement disagrees with the formula on the first case.
#guard heights 3 3 (plainB [2, 1]) ≠ [3, 2, 1]

end Q585IotaComplement
