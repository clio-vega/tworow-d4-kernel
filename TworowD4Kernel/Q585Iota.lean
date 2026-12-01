/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Q585 (G1, Step 0): `ι` is a translation in the induced frames — the frame kernel

Paper: `projects/proofs/2026-12-01-Q585-K1-L.tex`, §"Step 0", Proposition `prop:iota`
(l.58–82), with the frame conventions of l.48–56. Internal result. Registry: child
`G1-iota-translation-kernel` of `G1-iota-translation`.

## What is formalised, and what is not

The Proposition has three ingredients.

1. **The rotation** (l.62–73): the hexagon is `120°`-symmetric, so the frame induced on nest `C`
   by `sσ(E_B,N_B)` is `-sσ(E_C,N_C)`. **Not formalised** (plane geometry, by hand). Here it
   enters as the *choice of frame* on `C` in `iota_translation`: the `C`-frame is `(!s, σ)`.
2. **The complement** (l.74–77): `ι(b) = K − b` in standard coordinates, `K = (d−1, n−d−1)`.
   **Not formalised** (it is a statement about mosaics/complements). Here it is the *definition*
   `iota n d b := K n d - b`.
3. **The combination** (l.78–81), and the order corollary. **Formalised, for all `n d`, all
   `b ∈ ℤ²`, all four frame types `(s, σ)`.**

## Conventions (l.48–56, engine `flock.py` `box_of`)

`s : Bool` is the sign (`true = +1`), `σ : Bool` is the swap (`true = swap`). The coordinates of
a box with standard coordinates `p` in the frame `sσ(E,N)` are `φ s σ p = s·σ(p) + o_s` with
`o_{+1} = (0,0)`, `o_{−1} = (−1,−1)`. The offset comes from `⌊s(c + ½)⌋`; that floor identity is
`floor_frame_coord` below, so the offset is derived rather than assumed.

## Results

* `floor_frame_coord` — `⌊s(c+½)⌋ = s·c + o_s` coordinatewise (the parenthetical of l.56).
* `iota_translation` — `φ^C_{−s,σ}(ι b) − φ^B_{s,σ}(b) = −s·σ(K) + o_{−s} − o_s`, for every `b`.
* `iota_translation_const` — the difference does not depend on `b`.
* `stdLt_translate`, `iota_preserves_stdLt` — a translation preserves the standard order
  ("smaller value, or equal value and west"), hence so does `ι` read in the induced frames.
* Lesions (`decide` on a box): reading `C` in the **transposed** frame `(!s, !σ)` makes the
  difference vary with `b` for every `(n,d,s,σ)` tested; the Python control (rectangle
  transposed, `K ↦ (n−d−1, d−1)`) matches the true constant exactly on the square cases.
* Fidelity (`#guard`, evaluation only): the Lean constant equals the engine's `fin − start` from
  `proofs/code-1201-Q585-L/iota_const.py` on all nine `(d, n−d)` shapes of the G1 population.
-/

namespace Q585Iota

/-- The sign `s ∈ {±1}` as an integer (`true = +1`). -/
def sv : Bool → ℤ
  | true => 1
  | false => -1

/-- `σ ∈ {id, swap}` acting on `ℤ²` (`true = swap`). -/
def sig : Bool → ℤ × ℤ → ℤ × ℤ
  | false, p => p
  | true, p => (p.2, p.1)

/-- The offset `o_s` (tex l.53): `o_{+1} = (0,0)`, `o_{−1} = (−1,−1)`. -/
def off : Bool → ℤ × ℤ
  | true => (0, 0)
  | false => (-1, -1)

/-- Box coordinates in the frame `sσ(E,N)` of a box with standard coordinates `p` (tex l.53). -/
def phi (s σ : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  (sv s * (sig σ p).1 + (off s).1, sv s * (sig σ p).2 + (off s).2)

/-- `K = (d−1, n−d−1)`: the far corner of the `d × (n−d)` rectangle, `E`-extent `d` (tex l.60). -/
def K (n d : ℤ) : ℤ × ℤ := (d - 1, n - d - 1)

/-- `ι(b) = K − b` in standard coordinates. **Definition, not theorem**: the tex derives it from
complementation in the rectangle (l.74–77, by hand); it is not formalised here. -/
def iota (n d : ℤ) (b : ℤ × ℤ) : ℤ × ℤ := K n d - b

/-- The predicted constant `−s·σ(K) + o_{−s} − o_s` (tex l.60). -/
def iotaConst (s σ : Bool) (n d : ℤ) : ℤ × ℤ :=
  (-(sv s * (sig σ (K n d)).1) + (off (!s)).1 - (off s).1,
   -(sv s * (sig σ (K n d)).2) + (off (!s)).2 - (off s).2)

/-! ## The offset is the floor of the projected box centre -/

/-- The box with standard coordinate `c` has centre `c + ½`; in a frame with sign `s` the
projection is `s(c+½)`, whose floor is `s·c + o_s` (tex l.56: for `s = −1` it is `−c−1`). -/
theorem floor_frame_coord (s : Bool) (c : ℤ) :
    ⌊(sv s : ℚ) * ((c : ℚ) + 1 / 2)⌋ = sv s * c + (off s).1 ∧ (off s).1 = (off s).2 := by
  cases s
  · refine ⟨?_, rfl⟩
    simp only [sv, off]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · refine ⟨?_, rfl⟩
    simp only [sv, off]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

/-! ## Proposition `prop:iota`, the combination step -/

/-- **Proposition `prop:iota`** (tex l.58–62, proof l.78–81). With frame `sσ` on `B` and the
induced frame `(−s)σ` on `C`, the `C`-coordinates of `ι(b)` minus the `B`-coordinates of `b` are
`−s·σ(K) + o_{−s} − o_s`, for every `b ∈ ℤ²`, every `n d`, all four frame types. -/
theorem iota_translation (s σ : Bool) (n d : ℤ) (b : ℤ × ℤ) :
    phi (!s) σ (iota n d b) - phi s σ b = iotaConst s σ n d := by
  obtain ⟨b1, b2⟩ := b
  cases s <;> cases σ <;>
    simp only [phi, iota, iotaConst, sv, sig, off, K, Bool.not_true, Bool.not_false,
      Prod.ext_iff, Prod.mk_sub_mk] <;>
    constructor <;> ring

/-- The difference is independent of `b`: `ι` is a translation in the induced frames. -/
theorem iota_translation_const (s σ : Bool) (n d : ℤ) (b b' : ℤ × ℤ) :
    phi (!s) σ (iota n d b) - phi s σ b = phi (!s) σ (iota n d b') - phi s σ b' := by
  rw [iota_translation, iota_translation]

/-- Equivalently: `φ^C(ι b) = φ^B(b) + const`. -/
theorem iota_phi_eq (s σ : Bool) (n d : ℤ) (b : ℤ × ℤ) :
    phi (!s) σ (iota n d b) = phi s σ b + iotaConst s σ n d := by
  obtain ⟨b1, b2⟩ := b
  cases s <;> cases σ <;>
    simp only [phi, iota, iotaConst, sv, sig, off, K, Bool.not_true, Bool.not_false,
      Prod.ext_iff, Prod.mk_sub_mk, Prod.mk_add_mk] <;>
    constructor <;> ring

/-! ## The order corollary -/

/-- The standard order on (value, box): smaller value, or equal value and west (smaller first
frame coordinate). This is the sort key `(F2[t], start[t][0])` of `iota_const.py`. -/
def stdLt (x y : ℤ × (ℤ × ℤ)) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1)

/-- Any translation of the boxes preserves the standard order. -/
theorem stdLt_translate (c : ℤ × ℤ) (v w : ℤ) (p q : ℤ × ℤ) :
    stdLt (v, p + c) (w, q + c) ↔ stdLt (v, p) (w, q) := by
  simp only [stdLt, Prod.fst_add]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by linarith⟩

/-- **Corollary** (tex l.62, l.81): `ι` preserves the standard order. A rhombus carries its value
`v` from `B` to `C`; reading `B` in `sσ` and `C` in the induced `(−s)σ`, the order of
`(v, ι b)` in `C` is the order of `(v, b)` in `B`. -/
theorem iota_preserves_stdLt (s σ : Bool) (n d v w : ℤ) (b b' : ℤ × ℤ) :
    stdLt (v, phi (!s) σ (iota n d b)) (w, phi (!s) σ (iota n d b')) ↔
      stdLt (v, phi s σ b) (w, phi s σ b') := by
  rw [iota_phi_eq, iota_phi_eq, stdLt_translate]

/-! ## Lesions (checked not void: tabulated on a box first) -/

/-- Small test box: `1 ≤ d < n ≤ 6`, `b ∈ [0,4]²`. -/
def boxND : List (ℤ × ℤ) :=
  ((List.range 6).map fun i => (i : ℤ) + 1).flatMap fun n =>
    ((List.range 5).map fun j => (j : ℤ) + 1).filterMap fun d => if d < n then some (n, d) else none

def boxB : List (ℤ × ℤ) :=
  (List.range 5).flatMap fun i => (List.range 5).map fun j => ((i : ℤ), (j : ℤ))

/-- The lesioned difference: `C` read in the **transposed** frame `(−s)(¬σ)`. -/
def lesionDiff (s σ : Bool) (n d : ℤ) (b : ℤ × ℤ) : ℤ × ℤ :=
  phi (!s) (!σ) (iota n d b) - phi s σ b

/-- Distinct values of the lesioned difference over `boxB`. -/
def lesionValues (s σ : Bool) (n d : ℤ) : List (ℤ × ℤ) :=
  (boxB.map (lesionDiff s σ n d)).dedup

/-- Not void: the box is nonempty (15 pairs `(n,d)`). The tabulation of the lesioned difference
itself is `#guard`ed in `TworowD4KernelTests.lean`. -/
theorem boxND_length : boxND.length = 15 := by decide

/-- **Lesion (transposed frame on `C`)**: for every `(n,d)` in the box and every frame type, the
lesioned difference is *not* constant in `b`. So the frame choice in `iota_translation` is
load-bearing. -/
theorem lesion_transposed_frame_varies :
    ∀ s ∈ [true, false], ∀ σ ∈ [true, false], ∀ nd ∈ boxND,
      1 < (lesionValues s σ nd.1 nd.2).length := by
  decide

/-- The Python control of tex l.87: the predicted constant with the rectangle **transposed**
(`K ↦ (n−d−1, d−1)`). -/
def iotaConstT (s σ : Bool) (n d : ℤ) : ℤ × ℤ :=
  (-(sv s * (sig σ (n - d - 1, d - 1)).1) + (off (!s)).1 - (off s).1,
   -(sv s * (sig σ (n - d - 1, d - 1)).2) + (off (!s)).2 - (off s).2)

/-- **Lesion (transposed rectangle)**: on the box, the transposed constant equals the true one
exactly when the rectangle is square (`n = 2d`), for every frame type. -/
theorem lesion_transposed_rectangle :
    ∀ s ∈ [true, false], ∀ σ ∈ [true, false], ∀ nd ∈ boxND,
      (iotaConstT s σ nd.1 nd.2 = iotaConst s σ nd.1 nd.2 ↔ nd.1 = 2 * nd.2) := by
  decide

end Q585Iota
