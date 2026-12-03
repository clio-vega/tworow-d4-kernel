/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585ReflHex

/-!
# Q585 (INV), Step 0: the frame match, exactly, in `ℤ[ζ₁₂]`

Paper: `projects/proofs/2026-12-03-Q585-INV.tex`, §`sec:frame` (Step 0) and the table there, plus
the formula `d*_B = i·d_B`, `d*_C = −i·d_C` (l.79). Registry: child `Sw-JA-INV-frames` of
`Sw-JA-INV` (`q585-ybe-train-vs-commutor.json`).

External input (the *dictionary*, not a premise of the engine proof): Purbhoo, *Mosaics and
Littlewood–Richardson...*, arXiv:0705.1184, §2: an orientation `(E,N)` of a nest is one of
`(u,w), (w,u), −(u,w), −(w,u)` (l.369 of the source), the induced orientation on the target nest is
the source one rotated by at most `60°` (l.597), and the Note after Theorem 2 (l.612–616): when that
rotation is non-zero, *east and south are mutually inverse*. Here we only formalise the
finite geometry that the tex reads off; the Note itself is transcribed, not derived.

## Frames
From `Q585ReflHex` (engine rotated by `−15°`, probe 20/20): `uA = ζ⁸, wA = ζ, uB = ζ⁴, wB = ζ⁹,
uC = 1, wC = ζ⁵`. Rotation by `90°` is multiplication by `ζ³ = i`.

## Results
* `induced_AB`, `induced_AC`, `induced_CA` — for every orientation of the source nest, the
  orientations of the target nest reachable by a rotation within `60°` are exactly one, namely the
  sign-flipped one, by `+60°` (A→B, C→A) or `−60°` (A→C). In particular the rotation is never `0`,
  so the Note's second case (east ↔ south) applies.
* `inv_send_B` — send `A→B` along `w_A`, east of `(w_A,u_A)`: induced `(−w_B,−u_B)`, south `= u_B`,
  and `u_B = i·w_A`.
* `inv_send_C` — send `A→C` along `u_A`, east of `(u_A,w_A)`: induced `−(u_C,w_C)`, south `= w_C`,
  and `w_C = −i·u_A`.
* `inv_readout` — readout `C→A` along `w_C`, south of `−(u_C,w_C)`: induced `(u_A,w_A)`,
  east `= u_A`, and `u_A = i·w_C`.
* `inv_north_B` — the second row of the table: north of `(u_A,w_A)` is `w_A`, induced `(−u_B,−w_B)`,
  west `= u_B`.

## Lesion (brief: `w_B` in place of `u_B` must be refuted; `sjr.py` found `w_B` 0/100)
`lesion_wB`: `w_B ≠ i·w_A`, and for *every* `A`-orientation `F` in which `w_A` is east and every
`B`-orientation `F'` within `60°` of it, south of `F'` is not `w_B`. Non-void: `lesion_wB_is_west`
(`w_B` *is* a direction of the induced frame, namely west), so the lesion does not fail for the
trivial reason that `w_B` is foreign to the frame.

## Still by hand
The identification of Purbhoo's east/south with the engine's journey directions is the Note, read
at source (WAKE 12-03). The frame units are the `Q585ReflHex` probe table (`#guard`ed there).
-/

namespace Q585InvFrames

open Q585IotaRotation Q585IotaRotation.Z12 Q585ReflHex

/-- The four orientations of a nest with cone generators `(u,w)`, indexed by sign `s` and swap
`σ`: `(u,w), (w,u), −(u,w), −(w,u)`. -/
def orient (s σ : Bool) (u₀ w₀ : Z12) : Z12 × Z12 := frame s σ u₀ w₀

/-- Rotation of an orientation by `ζᵏ`. -/
def rot (k : Fin 12) (F : Z12 × Z12) : Z12 × Z12 := (u k * F.1, u k * F.2)

def east (F : Z12 × Z12) : Z12 := F.1
def north (F : Z12 × Z12) : Z12 := F.2
def west (F : Z12 × Z12) : Z12 := -F.1
def south (F : Z12 × Z12) : Z12 := -F.2

/-- `i = ζ³`, rotation by `90°`; `−i = ζ⁹`. -/
def I : Z12 := u 3

/-! ## The induced orientation is unique and the rotation is `±60°` -/

/-- A→B: from any orientation of `A`, exactly one orientation of `B` is within `60°`: the
sign-flipped one, by `+60°`. -/
theorem induced_AB :
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      (orient s' σ' uB wB = rot k (orient s σ uA wA) ∧ near k = true) ↔
        (s' = !s ∧ σ' = σ ∧ k = 2) := by
  decide

/-- A→C: the sign-flipped orientation, by `−60°`. -/
theorem induced_AC :
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      (orient s' σ' uC wC = rot k (orient s σ uA wA) ∧ near k = true) ↔
        (s' = !s ∧ σ' = σ ∧ k = 10) := by
  decide

/-- C→A: the sign-flipped orientation, by `+60°`. -/
theorem induced_CA :
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      (orient s' σ' uA wA = rot k (orient s σ uC wC) ∧ near k = true) ↔
        (s' = !s ∧ σ' = σ ∧ k = 2) := by
  decide

/-- The rotation is never `0`: no orientation of the target nest is an orientation of the source
(the Note's second case). -/
theorem no_zero_rotation :
    ∀ s σ s' σ' : Bool,
      orient s' σ' uB wB ≠ orient s σ uA wA ∧ orient s' σ' uC wC ≠ orient s σ uA wA ∧
        orient s' σ' uA wA ≠ orient s σ uC wC := by
  decide

/-! ## The table of Step 0 -/

/-- **Send `A→B` along `w_A`** (row 1). `w_A` is east of `(w_A,u_A)`; the induced orientation is
`(−w_B,−u_B)` by `+60°`; its south is `u_B`; and `u_B = i·w_A` (`d*_B = i·d_B`). -/
theorem inv_send_B :
    east (wA, uA) = wA ∧ rot 2 (wA, uA) = (-wB, -uB) ∧ south (-wB, -uB) = uB ∧ uB = I * wA := by
  decide

/-- Row 2: `w_A` is north of `(u_A,w_A)`; induced `(−u_B,−w_B)`; its west is `u_B`. -/
theorem inv_north_B :
    north (uA, wA) = wA ∧ rot 2 (uA, wA) = (-uB, -wB) ∧ west (-uB, -wB) = uB := by
  decide

/-- **Send `A→C` along `u_A`** (row 3). East of `(u_A,w_A)`; induced `−(u_C,w_C)` by `−60°`; south
`w_C`; and `w_C = −i·u_A` (`d*_C = −i·d_C`). -/
theorem inv_send_C :
    east (uA, wA) = uA ∧ rot 10 (uA, wA) = (-uC, -wC) ∧ south (-uC, -wC) = wC ∧
      wC = -(I * uA) := by
  decide

/-- **Readout `C→A` along `w_C`** (row 4). `w_C` is south of `−(u_C,w_C)`; induced `(u_A,w_A)` by
`+60°`; its east is `u_A`; and `u_A = i·w_C`. -/
theorem inv_readout :
    south (-uC, -wC) = wC ∧ rot 2 (-uC, -wC) = (uA, wA) ∧ east (uA, wA) = uA ∧ uA = I * wC := by
  decide

/-- The packaged frame match (the statement PROVE cites for (INV) Step 0): for each of the three
journeys, the Note's inverse in the unique induced orientation is the forward direction turned by
`±90°`: `+90°` for `B`-sends and the readout, `−90°` for `C`-sends. -/
theorem frame_match :
    south (rot 2 (wA, uA)) = I * wA ∧
    south (rot 10 (uA, wA)) = -(I * uA) ∧
    east (rot 2 (-uC, -wC)) = I * wC := by
  decide

/-! ## Lesion: `w_B` in place of `u_B` -/

/-- `w_B` is not the Note's inverse of the `B`-send: `w_B ≠ i·w_A`, and in every `A`-orientation
with `w_A` east, no `B`-orientation within `60°` has south `w_B`. -/
theorem lesion_wB :
    wB ≠ I * wA ∧
    ∀ s σ s' σ' : Bool, ∀ k : Fin 12,
      east (orient s σ uA wA) = wA → orient s' σ' uB wB = rot k (orient s σ uA wA) →
        near k = true → south (orient s' σ' uB wB) ≠ wB := by
  decide

/-- Non-void: `w_B` is a direction of the induced frame (its west), so `lesion_wB` is not refuted
for the trivial reason that `w_B` lies outside the frame. -/
theorem lesion_wB_is_west : west (rot 2 (wA, uA)) = wB := by
  decide

/-- The literal time reversal `−w_A` is not the Note's inverse either (it is 90° from it); the
tex records that it nevertheless also restores the board ((R1), 24/24). -/
theorem time_reversal_is_not_south : south (rot 2 (wA, uA)) ≠ -wA := by
  decide

end Q585InvFrames
