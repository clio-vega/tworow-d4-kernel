/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585IotaRotation

/-!
# Q585 (SW-row): the reflection `T` of Lemma `c2refl`, coordinates of the reflected hexagon

Paper: `projects/proofs/2026-12-02-Q585-Sw-phibar.tex`, §c2, Lemma `lem:c2refl` (reflection) and
"Gaps, precisely" item 1. That item lists one step as non-formal: *"Def. M's coordinates of the
reflected hexagon are not written out."* This module writes them out, exactly, in `ℤ[ζ₁₂]`.
Internal result. Registry: child `Sw-JA-SW-row-hexagon` of `Sw-JA-SW-row`.

## Coordinates: the engine, rotated by `−15°`

The engine (`code-1112c2-Q585/mosaic.py`, `SIGN = −1`) places every direction at an odd multiple of
`15°`. Rotating by `−15°` puts all of them in `{k·30°}`, i.e. powers of `ζ = e^{iπ/6}`. The probe
`proofs/code-1202c2-lean-refl/probe.py` (20/20 census boards ≤ 4) reads off, in engine degrees:

| nest | `u` | `w` |       | here |
|------|-----|-----|-------|------|
| A    | 255 | 45  | ⇒     | `uA = ζ⁸`, `wA = ζ¹` |
| B    | 135 | 285 | ⇒     | `uB = ζ⁴`, `wB = ζ⁹` |
| C    | 15  | 165 | ⇒     | `uC = ζ⁰`, `wC = ζ⁵` |

and the reflection `L` found by `refl.py` fixes the line at `150°` (engine), i.e. `135°` here, so
`Σ z = ζ⁹ · z̄`. The corners `X_A, X_B, X_C` are the `150°` vertices of the hexagon, with
`X_B = X_A + (n−d)·wA − d·uB` (and cyclically) on 20/20 boards, `(d, n−d) = (k0, k1)`.
These are transcribed (`#guard` in the test library against the probe's table); the identification
of the engine's frames with these units is by that probe, not derived here.

## Results (all `d, n ∈ ℤ`)

* `hex_closes` — `X_A →(n−d)wA→ V_AB →(−d uB)→ X_B → … → X_A` closes.
* `sigma_frame_A` — `Σ uA = wA`, `Σ wA = uA` (tex: `Σu_A = w_A`, `Σw_A = u_A`).
* `sigma_frame_BC` — `Σ uB = wC`, `Σ wB = uC`, `Σ uC = wB`, `Σ wC = uB`: nests `B`, `C` exchanged, each
  with its frame swapped (this is `refl.py`'s `nb.nest`: `u = L(w)`, `w = L(u)`).
* `sigma_hexagon` — **the reflected hexagon**: `Σ` maps the vertices of `hex(n,d)` to those of
  `hex(n,n−d)`: `X_A ↦ X_A`, `V_AB ↦ V_CA`, `X_B ↦ X_C`, `V_BC ↦ V_BC`, `X_C ↦ X_B`, `V_CA ↦ V_AB`.
  So `T = Σ` (the translation `t` of the tex is `0` here because `X_A = 0`) and `d ↔ n−d`.
* `sigma_cell_A` / `sigma_cell_B` / `sigma_cell_C` — `Σ(X_A + i uA + j wA) = X_A + j uA + i wA` in
  `hex(n,n−d)`, and `B`-cells of `hex(n,d)` go to `C`-cells of `hex(n,n−d)` with `(i,j) ↦ (j,i)`
  (and `C ↦ B`). With `rect_transpose`, the nest-A rectangle `[0,d)×[0,n−d)` goes to `[0,n−d)×[0,d)`.
* `sigma_invol` — `Σ ∘ Σ = id` (so `T` is injective, used in Prop `c2swrow`).
* `sigma_rot` — `Σ(ζᵏ z) = ζ^{12−k} Σ z`: rotation by `θ` is conjugated to `−θ`, so `180° ↦ 180°` and
  `120° ↔ 240°` (tex proof of (ii)). `sigma_norm`: `Σ` is an isometry (`|Σz|² = |z|²`).
* `refl_unique` — among the twelve reflections `z ↦ ζᵏ z̄`, only `k = 9` swaps `uA ↔ wA`.

## Lesion (tabulated first by `refl_unique`, so it is not void)

`ζ¹ z̄ + t_B` — reflection in `B`'s bisector — is a genuine symmetry (`lesion_B_refl_nonvoid`: it maps
`hex(n,d)` to `hex(n,n−d)` fixing `X_B`, exchanging `X_A ↔ X_C`), but it does not fix nest `A`'s
frame (`lesion_B_refl_fails`). So `Σ` is pinned by "fixes `A`, swaps `u_A ↔ w_A`".

## Still by hand (not touched here)

The engine-level parts of Lemma `c2refl`: equivariance of the journey rules (S1)–(S4) under a
plane reflection (tex (ii)) and membership of `T(L)` in class `𝓜` beyond its hexagon (tex (i):
tiles, rhombus packing, `ℤ⁴` labels). Those are the engine's combinatorics, checked `436/436`
and `4012/4012` by `refl.py`, not geometry of the hexagon.
-/

namespace Q585ReflHex

open Q585IotaRotation Q585IotaRotation.Z12

/-- Complex conjugation on `ℤ[ζ₁₂]`: `ζ ↦ ζ¹¹ = ζ⁻¹`. In the basis `1, ζ, ζ², ζ³`:
`ζ¹¹ = ζ − ζ³`, `ζ¹⁰ = 1 − ζ²`, `ζ⁹ = −ζ³` (`conj_basis`). -/
def conj (p : Z12) : Z12 := ⟨p.a0 + p.a2, p.a1, -p.a2, -p.a1 - p.a3⟩

@[simp] lemma conj_def (p : Z12) : conj p = ⟨p.a0 + p.a2, p.a1, -p.a2, -p.a1 - p.a3⟩ := rfl

/-- `conj` is `ζ ↦ ζ¹¹` on the basis. -/
theorem conj_basis : conj 1 = u 0 ∧ conj zeta = u 11 ∧ conj (u 2) = u 10 ∧ conj (u 3) = u 9 := by
  decide

lemma conj_add (p q : Z12) : conj (p + q) = conj p + conj q := by ext <;> simp <;> ring
lemma conj_smul (t : ℤ) (p : Z12) : conj (t • p) = t • conj p := by ext <;> simp <;> ring
lemma conj_mul (p q : Z12) : conj (p * q) = conj p * conj q := by ext <;> simp <;> ring
lemma conj_conj (p : Z12) : conj (conj p) = p := by ext <;> simp

/-- `Σ z = ζ⁹ z̄`: reflection in the line at `135°` (engine: `150°`). -/
def sig (z : Z12) : Z12 := u 9 * conj z

/-! ## Frames (from the engine probe) -/

def uA : Z12 := u 8
def wA : Z12 := u 1
def uB : Z12 := u 4
def wB : Z12 := u 9
def uC : Z12 := u 0
def wC : Z12 := u 5

/-! ## The hexagon `hex(n,d)` -/

section Hexagon
variable (n d : ℤ)

def XA : Z12 := 0
def VAB : Z12 := XA + (n - d) • wA
def XB : Z12 := VAB n d - d • uB
def VBC : Z12 := XB n d + (n - d) • wB
def XC : Z12 := VBC n d - d • uC
def VCA : Z12 := XC n d + (n - d) • wC

/-- The walk closes: `V_CA − d·uA = X_A`. -/
theorem hex_closes : VCA n d - d • uA = XA := by
  ext <;> simp [XA, VAB, XB, VBC, XC, VCA, uA, wA, uB, wB, uC, wC, u, zeta]

/-- The `120°` symmetry: `ζ⁴·` maps A's frame to C's and C's to B's (the engine runs A→C→B
counter-clockwise; cf. `induced_frame_mirror` in `Q585IotaRotation`). -/
theorem frames_rotate : u 4 * uA = uC ∧ u 4 * wA = wC ∧ u 4 * uC = uB ∧ u 4 * wC = wB := by
  decide

end Hexagon

/-! ## `Σ` on frames -/

theorem sigma_frame_A : sig uA = wA ∧ sig wA = uA := by decide

theorem sigma_frame_BC :
    sig uB = wC ∧ sig wB = uC ∧ sig uC = wB ∧ sig wC = uB := by decide

/-- Among `z ↦ ζᵏ z̄`, only `k = 9` swaps `uA ↔ wA`. -/
theorem refl_unique : ∀ k : Fin 12, (u k * conj uA = wA ∧ u k * conj wA = uA) ↔ k = 9 := by
  decide

/-! ## `Σ` is linear, involutive, an isometry, and conjugates rotations -/

lemma sig_add (p q : Z12) : sig (p + q) = sig p + sig q := by
  ext <;> simp [sig, u, zeta] <;> ring
lemma sig_sub (p q : Z12) : sig (p - q) = sig p - sig q := by
  ext <;> simp [sig, u, zeta] <;> ring
lemma sig_smul (t : ℤ) (p : Z12) : sig (t • p) = t • sig p := by
  ext <;> simp [sig, u, zeta]
lemma sig_zero : sig 0 = 0 := by decide

theorem sigma_invol (z : Z12) : sig (sig z) = z := by
  ext <;> simp [sig, u, zeta]

theorem sigma_injective : Function.Injective sig := fun a b h => by
  rw [← sigma_invol a, ← sigma_invol b, h]

/-- `|Σ z|² = |z|²` (as `w·w̄` in `ℤ[ζ₁₂]`). -/
theorem sigma_norm (z : Z12) : sig z * conj (sig z) = z * conj z := by
  ext <;> simp [sig, u, zeta] <;> ring

lemma conj_u : ∀ k : Fin 12, conj (u k) = u ((12 - k.val) % 12) := by decide

/-- `Σ(ζᵏ z) = ζ^{−k} Σ z`: a rotation by `θ` is conjugated to the rotation by `−θ`. -/
theorem sigma_rot (k : Fin 12) (z : Z12) :
    sig (u k * z) = u ((12 - k.val) % 12) * sig z := by
  have h : ∀ z, sig (u k * z) = u 9 * (conj (u k) * conj z) := fun z => by
    simp only [sig, conj_mul]
  rw [h, conj_u]
  generalize u ((12 - k.val) % 12) = v
  ext <;> simp [sig, u, zeta] <;> ring

/-- `180° ↦ 180°`, `120° ↔ 240°`. -/
theorem sigma_rot_special (z : Z12) :
    sig (u 6 * z) = u 6 * sig z ∧ sig (u 4 * z) = u 8 * sig z ∧ sig (u 8 * z) = u 4 * sig z :=
  ⟨sigma_rot 6 z, sigma_rot 4 z, sigma_rot 8 z⟩

/-! ## The reflected hexagon -/

section Reflected
variable (n d : ℤ)

/-- **The reflected hexagon** (Lemma `c2refl`(i), gap item 1): `Σ hex(n,d) = hex(n,n−d)`, with
`X_A` fixed and `B ↔ C`, for all `d, n`. -/
theorem sigma_hexagon :
    sig XA = XA ∧ sig (VAB n d) = VCA n (n - d) ∧ sig (XB n d) = XC n (n - d) ∧
      sig (VBC n d) = VBC n (n - d) ∧ sig (XC n d) = XB n (n - d) ∧
        sig (VCA n d) = VAB n (n - d) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [sig, XA, VAB, XB, VBC, XC, VCA, wA, uB, wB, uC, wC, u, zeta]

/-- Nest-A cells: `Σ(X_A + i uA + j wA) = X_A + j uA + i wA`. -/
theorem sigma_cell_A (i j : ℤ) : sig (XA + i • uA + j • wA) = XA + j • uA + i • wA := by
  ext <;> simp [sig, XA, uA, wA, u, zeta]

/-- Nest-B cells of `hex(n,d)` are nest-C cells of `hex(n,n−d)`, transposed. -/
theorem sigma_cell_B (i j : ℤ) :
    sig (XB n d + i • uB + j • wB) = XC n (n - d) + j • uC + i • wC := by
  ext <;> simp [sig, XA, VAB, XB, VBC, XC, wA, uB, wB, uC, wC, u, zeta] <;> ring

/-- Nest-C cells of `hex(n,d)` are nest-B cells of `hex(n,n−d)`, transposed. -/
theorem sigma_cell_C (i j : ℤ) :
    sig (XC n d + i • uC + j • wC) = XB n (n - d) + j • uB + i • wB := by
  ext <;> simp [sig, XA, VAB, XB, VBC, XC, wA, uB, wB, uC, wC, u, zeta] <;> ring

end Reflected

/-- The nest rectangle `[0,d)×[0,n−d)` transposes to `[0,n−d)×[0,d) = [0,d')×[0,n−d')`, `d' = n−d`. -/
theorem rect_transpose (n d i j : ℤ) :
    (0 ≤ i ∧ i < d ∧ 0 ≤ j ∧ j < n - d) ↔ (0 ≤ j ∧ j < n - d ∧ 0 ≤ i ∧ i < n - (n - d)) := by
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The ideal (down-set) condition is symmetric under `(i,j) ↦ (j,i)` (tex: "admissible packed
positions correspond"). -/
theorem downset_transpose (S : (ℤ × ℤ) → Prop)
    (hS : ∀ i j i' j', S (i, j) → 0 ≤ i' → i' ≤ i → 0 ≤ j' → j' ≤ j → S (i', j')) :
    ∀ i j i' j', S (j, i) → 0 ≤ i' → i' ≤ i → 0 ≤ j' → j' ≤ j → S (j', i') :=
  fun i j i' j' h h1 h2 h3 h4 => hS j i j' i' h h3 h4 h1 h2

/-! ## Lesion: reflection in `B`'s bisector -/

/-- `Σ_B z = ζ¹ z̄ + t_B`, `t_B = X_B(n,n−d) − ζ¹·conj X_B(n,d)`. -/
def sigB (n d : ℤ) (z : Z12) : Z12 := u 1 * conj z + (XB n (n - d) - u 1 * conj (XB n d))

/-- Non-void: `Σ_B` maps `hex(n,d)` onto `hex(n,n−d)`, fixing `X_B` and exchanging `X_A ↔ X_C`. -/
theorem lesion_B_refl_nonvoid (n d : ℤ) :
    sigB n d (XB n d) = XB n (n - d) ∧ sigB n d XA = XC n (n - d) ∧
      sigB n d (XC n d) = XA ∧ sigB n d (VAB n d) = VBC n (n - d) ∧
        sigB n d (VBC n d) = VAB n (n - d) ∧ sigB n d (VCA n d) = VCA n (n - d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [sigB, XA, VAB, XB, VBC, XC, VCA, wA, uB, wB, uC, wC, u, zeta]

/-- …but it does not fix nest A's frame: its linear part sends `(uA, wA)` to `(wC, uC)`, not
`(wA, uA)`. -/
theorem lesion_B_refl_fails :
    u 1 * conj uA = wC ∧ u 1 * conj wA = uC ∧ u 1 * conj uA ≠ wA ∧ u 1 * conj wA ≠ uA := by
  decide

end Q585ReflHex
