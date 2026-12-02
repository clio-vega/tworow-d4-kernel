/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Q585 (G1, Step 0): the rotation step of Prop `ι` — the induced frame on `C` is `−sσ`

Paper: `projects/proofs/2026-12-01-Q585-K1-L.tex`, Proposition `prop:iota`, paragraphs
"The rotation" and "The induced frame" (l.63–73). Internal result. Registry: child
`G1-iota-translation-rotation` of `G1-iota-translation`.

## Exact arithmetic

`ℤ[ζ₁₂] = ℤ[x]/(x⁴ − x² + 1)`, `ζ = e^{iπ/6}`, stored in the basis `1, x, x², x³` (`Z12`). All
hexagon directions are powers of `ζ` (multiples of `30°`), so the plane geometry is exact
integer arithmetic. `u k = ζᵏ`.

## The hexagon

`A′AB′BC′C`, counter-clockwise, built by its turtle walk from `A′ = 0` heading east: sides
`A′A = B′B = C′C = d` and `AB′ = BC′ = CA′ = n − d`; left turns `30°` at `A, B, C` (interior
`150°`) and `90°` at `A′, B′, C′` (interior `90°`). `hex_closes`: the walk returns to `A′` for all
`d, n`, so this is a hexagon with the side–angle sequence of l.64. That the engine's hexagon is
this one (orientation, and which sides have length `d`: `E_B, E_C` run along `B′B, C′C`, l.75–76)
is **by hand**, as in the tex; it is the hexagon's *definition* here.

## Results

* `rot_maps` — `R z = ζ⁴ z + c` (`120°`, `c = B′`) maps `A′,A,B′,B,C′,C ↦ B′,B,C′,C,A′,A`, for
  every `d, n ∈ ℤ` (`ring` in coordinates). In particular `(B,B′,C′) ↦ (C,C′,A′)`.
* `frame_vectors` — `B′−B = d·ζ¹⁰`, `C′−B = (n−d)·ζ⁵`, `C′−C = d·ζ²`, `A′−C = (n−d)·ζ⁹`; hence
  (for `0 < d < n`) `(E_B,N_B) = (ζ¹⁰, ζ⁵)`, `(E_C,N_C) = (ζ², ζ⁹) = ζ⁴·(E_B,N_B)` (`frame_C_eq_rot`).
* `induced_frame` — over all `(s,σ)`, `(s',σ')` and rotations `ζᵏ`: the rotation `ζᵏ` carries the
  frame `sσ(E_B,N_B)` to `s'σ'(E_C,N_C)` **and** `|k·30°| ≤ 60°` iff `s' = −s`, `σ' = σ`,
  `k = −2` (`−60°`). This is l.69–73: the induced frame is `−sσ(E_C,N_C)`.
* `induced_frame_mirror` — the same conclusion (`−sσ`, now by `+60°`) if the hexagon is the mirror
  image, so the hand-fixed orientation does not matter.
* `no_rotation_swaps` — the "det" step (l.69–71): no rotation carries `sσ(E_B,N_B)` to a frame
  with the other `σ`.
* Lesions: `lesion_inv_rot_fails` — with `ζ⁸ = ζ₃⁻¹` (`−120°`) no `c` maps `(B, B′)` to `(C, C′)`
  once `d ≠ 0`; `lesion_inv_rot_nonvoid` — that rotation (with `c = A − ζ⁸B`) is a genuine symmetry,
  mapping `B ↦ A`, `B′ ↦ A′`, `C′ ↦ B′`, so the lesion is the wrong direction, not a non-symmetry.

"Within `60°`" is the tex's selection rule for the induced frame (l.72–73 and the W3 paragraph
after the proof); it is transcribed, not derived from the engine's `induced`.
-/

namespace Q585IotaRotation

/-- `a0 + a1 ζ + a2 ζ² + a3 ζ³ ∈ ℤ[ζ₁₂]`, with `ζ⁴ = ζ² − 1`. -/
@[ext]
structure Z12 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  deriving DecidableEq, Repr

namespace Z12

instance : Add Z12 := ⟨fun p q => ⟨p.a0 + q.a0, p.a1 + q.a1, p.a2 + q.a2, p.a3 + q.a3⟩⟩
instance : Sub Z12 := ⟨fun p q => ⟨p.a0 - q.a0, p.a1 - q.a1, p.a2 - q.a2, p.a3 - q.a3⟩⟩
instance : Neg Z12 := ⟨fun p => ⟨-p.a0, -p.a1, -p.a2, -p.a3⟩⟩
instance : Zero Z12 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Z12 := ⟨⟨1, 0, 0, 0⟩⟩
/-- Product, reduced by `x⁴ = x² − 1`, `x⁵ = x³ − x`, `x⁶ = −1`. -/
instance : Mul Z12 := ⟨fun p q =>
  let c0 := p.a0 * q.a0
  let c1 := p.a0 * q.a1 + p.a1 * q.a0
  let c2 := p.a0 * q.a2 + p.a1 * q.a1 + p.a2 * q.a0
  let c3 := p.a0 * q.a3 + p.a1 * q.a2 + p.a2 * q.a1 + p.a3 * q.a0
  let c4 := p.a1 * q.a3 + p.a2 * q.a2 + p.a3 * q.a1
  let c5 := p.a2 * q.a3 + p.a3 * q.a2
  let c6 := p.a3 * q.a3
  ⟨c0 - c4 - c6, c1 - c5, c2 + c4, c3 + c5⟩⟩
/-- Integer scalar. -/
instance : SMul ℤ Z12 := ⟨fun t p => ⟨t * p.a0, t * p.a1, t * p.a2, t * p.a3⟩⟩

@[simp] lemma add_def (p q : Z12) :
    p + q = ⟨p.a0 + q.a0, p.a1 + q.a1, p.a2 + q.a2, p.a3 + q.a3⟩ := rfl
@[simp] lemma sub_def (p q : Z12) :
    p - q = ⟨p.a0 - q.a0, p.a1 - q.a1, p.a2 - q.a2, p.a3 - q.a3⟩ := rfl
@[simp] lemma neg_def (p : Z12) : -p = ⟨-p.a0, -p.a1, -p.a2, -p.a3⟩ := rfl
@[simp] lemma zero_def : (0 : Z12) = ⟨0, 0, 0, 0⟩ := rfl
@[simp] lemma one_def : (1 : Z12) = ⟨1, 0, 0, 0⟩ := rfl
@[simp] lemma smul_def (t : ℤ) (p : Z12) : t • p = ⟨t * p.a0, t * p.a1, t * p.a2, t * p.a3⟩ := rfl
@[simp] lemma mul_def (p q : Z12) : p * q =
    ⟨p.a0 * q.a0 - (p.a1 * q.a3 + p.a2 * q.a2 + p.a3 * q.a1) - p.a3 * q.a3,
     p.a0 * q.a1 + p.a1 * q.a0 - (p.a2 * q.a3 + p.a3 * q.a2),
     p.a0 * q.a2 + p.a1 * q.a1 + p.a2 * q.a0 + (p.a1 * q.a3 + p.a2 * q.a2 + p.a3 * q.a1),
     p.a0 * q.a3 + p.a1 * q.a2 + p.a2 * q.a1 + p.a3 * q.a0 + (p.a2 * q.a3 + p.a3 * q.a2)⟩ := rfl

end Z12

open Z12

/-- `ζ = e^{iπ/6}`. -/
def zeta : Z12 := ⟨0, 1, 0, 0⟩

/-- `u k = ζᵏ`. -/
def u : ℕ → Z12
  | 0 => 1
  | k + 1 => zeta * u k

-- The twelve units, as literals (evaluation; the reduction rule is the only input).
#guard u 6 = ⟨-1, 0, 0, 0⟩
#guard u 12 = 1
#guard u 3 * u 3 * u 3 * u 3 = 1   -- ζ³ = i has order 4
#guard u 4 + u 8 + 1 = 0           -- 1 + ζ₃ + ζ₃² = 0

theorem u_six : u 6 = -1 := by decide
theorem u_twelve : u 12 = 1 := by decide
/-- The twelve powers are distinct: `ζ` is a primitive 12th root of unity in `Z12`. -/
theorem u_injective : ∀ a b : Fin 12, u a = u b → a = b := by decide

/-! ## The hexagon -/

section Hexagon

variable (n d : ℤ)

/-- `A′ = 0`. -/
def A' : Z12 := 0
/-- `A = A′ + d·ζ⁰`. -/
def A (_n d : ℤ) : Z12 := A' + d • u 0
/-- `B′ = A + (n−d)·ζ¹` (left turn `30°` at `A`). -/
def B' : Z12 := A n d + (n - d) • u 1
/-- `B = B′ + d·ζ⁴` (left turn `90°` at `B′`). -/
def B : Z12 := B' n d + d • u 4
/-- `C′ = B + (n−d)·ζ⁵` (`30°` at `B`). -/
def C' : Z12 := B n d + (n - d) • u 5
/-- `C = C′ + d·ζ⁸` (`90°` at `C′`). -/
def C : Z12 := C' n d + d • u 8

/-- The walk closes: `C + (n−d)·ζ⁹ = A′` (`30°` at `C`, then `90°` at `A′` back to heading `ζ¹² = 1`).
So `A′AB′BC′C` is a closed hexagon with sides `d, n−d, d, n−d, d, n−d` and interior angles
`90°, 150°, 90°, 150°, 90°, 150°` at `A′, A, B′, B, C′, C`, for all `d, n`. -/
theorem hex_closes : C n d + (n - d) • u 9 = A' := by
  ext <;> simp [A', A, B', B, C', C, u, zeta]

/-- The rotation `R z = ζ⁴ z + c` by `120°`, `c = B′ − ζ⁴·A′ = B′`. -/
def R (z : Z12) : Z12 := u 4 * z + B' n d

/-- **The rotation** (l.63–67): `R` maps `A′ ↦ B′ ↦ C′ ↦ A′` and `A ↦ B ↦ C ↦ A`, all `d, n`. -/
theorem rot_maps :
    R n d (A') = B' n d ∧ R n d (A n d) = B n d ∧ R n d (B' n d) = C' n d ∧
      R n d (B n d) = C n d ∧ R n d (C' n d) = A' ∧ R n d (C n d) = A n d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [R, A', A, B', B, C', C, u, zeta]

/-- `R(B, B′, C′) = (C, C′, A′)`: the triple the frames are read from. -/
theorem rot_B_frame_to_C_frame :
    R n d (B n d) = C n d ∧ R n d (B' n d) = C' n d ∧ R n d (C' n d) = A' :=
  ⟨(rot_maps n d).2.2.2.1, (rot_maps n d).2.2.1, (rot_maps n d).2.2.2.2.1⟩

/-- The frame vectors as multiples of units: `E_B ∥ B→B′`, `N_B ∥ B→C′`, `E_C ∥ C→C′`,
`N_C ∥ C→A′` (l.67). -/
theorem frame_vectors :
    B' n d - B n d = d • u 10 ∧ C' n d - B n d = (n - d) • u 5 ∧
      C' n d - C n d = d • u 2 ∧ A' - C n d = (n - d) • u 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [A', A, B', B, C', C, u, zeta]

end Hexagon

/-! ## The induced frame (l.68–73) -/

/-- `(E_B, N_B)` as units, from `frame_vectors` (for `0 < d < n`). -/
def EB : Z12 := u 10
def NB : Z12 := u 5
/-- `(E_C, N_C)` as units. -/
def EC : Z12 := u 2
def NC : Z12 := u 9

/-- `(E_C, N_C) = ζ⁴·(E_B, N_B)`: the frame on `C` is the rotated frame on `B`. -/
theorem frame_C_eq_rot : EC = u 4 * EB ∧ NC = u 4 * NB := by decide

/-- The frame `sσ(E,N)`: `σ = true` swaps, `s = false` negates both (`s = −1`). -/
def frame (s σ : Bool) (E N : Z12) : Z12 × Z12 :=
  let p := if σ then (N, E) else (E, N)
  if s then p else (-p.1, -p.2)

/-- Rotation by `ζᵏ` of a frame. -/
def rotF (k : ℕ) (F : Z12 × Z12) : Z12 × Z12 := (u k * F.1, u k * F.2)

/-- "Within `60°`": `k·30° ∈ {−60°, −30°, 0°, 30°, 60°}` mod `360°`. -/
def near (k : Fin 12) : Bool := k.val ≤ 2 || 10 ≤ k.val

/-- **The induced frame** (l.68–73). For every frame `sσ(E_B,N_B)` on `B`, the frames on `C`
reachable from it by a rotation within `60°` are exactly `−sσ(E_C,N_C)`, by the rotation `−60°`. -/
theorem induced_frame :
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      (frame s' σ' EC NC = rotF k (frame s σ EB NB) ∧ near k = true) ↔
        (s' = !s ∧ σ' = σ ∧ k = 10) := by
  decide

/-- The "det" step (l.69–71): no rotation at all carries `sσ(E_B,N_B)` to a frame on `C` with the
other `σ` (a swap reverses orientation; a rotation preserves it). -/
theorem no_rotation_swaps :
    ∀ s σ s' : Bool, ∀ k : Fin 12, frame s' (!σ) EC NC ≠ rotF k (frame s σ EB NB) := by
  decide

/-- The two rotations that do carry `sσ(E_B,N_B)` to a frame on `C` with the same `σ`:
`120°` (`k = 4`) to `sσ`, and `−60°` (`k = 10`) to `−sσ`. Only the second is within `60°`. -/
theorem two_candidates :
    ∀ s σ : Bool, frame s σ EC NC = rotF 4 (frame s σ EB NB) ∧
      frame (!s) σ EC NC = rotF 10 (frame s σ EB NB) ∧ near 4 = false ∧ near 10 = true := by
  decide

/-- **Orientation robustness.** If the engine's hexagon is the mirror image (clockwise), every
direction is conjugated (`ζᵏ ↦ ζ⁻ᵏ`): `(E_B,N_B) = (ζ², ζ⁷)`, `(E_C,N_C) = (ζ¹⁰, ζ³)`, related by
`ζ⁸` (`−120°`). The conclusion is unchanged: the induced frame is still `−sσ`, now by `+60°`. -/
theorem induced_frame_mirror :
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      (frame s' σ' (u 10) (u 3) = rotF k (frame s σ (u 2) (u 7)) ∧ near k = true) ↔
        (s' = !s ∧ σ' = σ ∧ k = 2) := by
  decide

/-! ## Lesions: the rotation by `−120°` (`ζ₃⁻¹ = ζ⁸`) -/

/-- With `ζ⁸` no translation maps `(B, B′)` to `(C, C′)`, once `d ≠ 0`. -/
theorem lesion_inv_rot_fails (n d : ℤ) (hd : d ≠ 0) :
    ∀ c : Z12, ¬ (u 8 * B n d + c = C n d ∧ u 8 * B' n d + c = C' n d) := by
  rintro c ⟨h1, h2⟩
  have e0 := congrArg Z12.a0 h1
  have e2 := congrArg Z12.a2 h1
  have f0 := congrArg Z12.a0 h2
  have f2 := congrArg Z12.a2 h2
  simp [A', A, B', B, C', C, u, zeta] at e0 e2 f0 f2
  apply hd; linarith

/-- Non-void: `z ↦ ζ⁸ z + (A − ζ⁸ B)` is a symmetry of the hexagon in the other direction
(`B ↦ A`, `B′ ↦ A′`, `C′ ↦ B′`), for all `d, n`. -/
theorem lesion_inv_rot_nonvoid (n d : ℤ) :
    let c := A n d - u 8 * B n d
    u 8 * B n d + c = A n d ∧ u 8 * B' n d + c = A' ∧ u 8 * C' n d + c = B' n d := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [A', A, B', B, C', u, zeta]

/-- Frame-level lesion: `ζ⁸` carries no frame on `B` to any frame on `C`. -/
theorem lesion_inv_rot_frames :
    ∀ s σ s' σ' : Bool, frame s' σ' EC NC ≠ rotF 8 (frame s σ EB NB) := by
  decide

end Q585IotaRotation
