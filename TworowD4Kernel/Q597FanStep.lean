/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q597Fan
import TworowD4Kernel.Q597Hex

/-!
# Q597 Lemma fan, parts (ii) and (iv), with the notions taken from the TeX

Paper statement: `projects/proofs/2026-11-28-Q597-termination.tex`, Lemma `lem:fan` (l.86–107).

* (ii) "For each filling `Φ`, `R ∪ Φ` passes the engine's hexagon test (six turning corners,
  invariant under `180°` or `120°`)", together with (S1) of
  `proofs/2026-11-20-Q597-no-repeat.tex` l.63: "a convex hexagon, centrally symmetric (type a)
  or 3-fold symmetric (type b)".
* (iv) "On every good configuration in (iii) … the type-b rotation is unique, and the new rhombus
  has an allowed class", with the rotation of (S3), no-repeat l.65, quoted verbatim in
  `lean/scratch/2026-11-29c2-fan-ii-iv-defs.md`: "rotate it about its centre: by `180°` in type a;
  in type b by the unique `k ∈ {120°, 240°}` for which the image of `R` has an edge parallel or
  perpendicular to `d_T`".

**Nothing here calls or ports the engine** (`nslib.py`'s hexagon test, `migrate.Board.step`).
The fillings are the ones generated in `Q597Fan` from the hand rule of (i). The engine enters
only in `engine_step_agrees`, a fidelity check against `proofs/code-1129c2-Q597fan/stepexport.py`
(same loop as `fanstep.py`, printing the engine's new class).

Geometry is in the plane, on `Φ = 4·e^{-iπ/12}·φ` (`Q597Cells.Phi`, coordinates in `ℤ[√3]`,
exact sign `Z3.sgn`, proved sound in `Q597Cells`). Rotation by `θ` about a centre is done on
`Φ`-images by complex multiplication with `2e^{iθ}` (`W180 = -2`, `W120 = -1 + i√3`), so the
`90°` lesion (`W90 = 2i`) is expressible in the same code.
-/

namespace Q597FanStep

open Q597G1 Q597Cells Q597Fan

/-! ## (ii): the hexagon test, from the sentence -/

/-- The tiles of `H = R ∪ Φ`. -/
def Htiles (u : V) (c : Corner) (ch : List Step) : List (List P4) := Rv u :: fanTiles u c ch

/-- Boundary edges of `H`: tile edges used by exactly one tile (edge-to-edge tiling). -/
def bE (u : V) (c : Corner) (ch : List Step) : List (P4 × P4) := Q597Hex.bdry (Htiles u c ch)

def bnbrs (E : List (P4 × P4)) (v : P4) : List P4 :=
  E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

/-- Walk along the boundary: from `cur` (arrived from `prev`) go to the other boundary neighbour. -/
def walk (E : List (P4 × P4)) : ℕ → P4 → P4 → List P4
  | 0, _, _ => []
  | n + 1, prev, cur => cur :: match (bnbrs E cur).filter (· ≠ prev) with
      | [nx] => walk E n cur nx
      | _ => []

/-- The boundary as a vertex cycle, starting from the first boundary edge. -/
def bcyc (E : List (P4 × P4)) : List P4 :=
  match E with
  | [] => []
  | e :: _ => walk E E.length e.1 e.2

/-- The boundary is one simple closed curve: every boundary vertex has exactly two boundary
neighbours, and the walk visits `|E|` distinct vertices and closes up. -/
def oneCycle (E : List (P4 × P4)) : Bool :=
  E.all (fun e => (bnbrs E e.1).length == 2 && (bnbrs E e.2).length == 2) &&
  (bcyc E).length == E.length && (bcyc E).Nodup &&
  (match E with | [] => false | e :: _ => (bcyc E).getLast? == some e.1)

/-- Turning corners, in cycle order: boundary vertices whose two boundary edges are not parallel
in the plane. -/
def turning (cyc : List P4) : List P4 :=
  ((cyc.rotate (cyc.length - 1)).zip (cyc.zip (cyc.rotate 1))).filterMap fun (p, v, n) =>
    if det (Phi (v - p)) (Phi (n - v)) = 0 then none else some v

def corners6 (u : V) (c : Corner) (ch : List Step) : List P4 := turning (bcyc (bE u c ch))

def zmul (n : ℤ) (p : Pt) : Pt := (⟨n, 0⟩ * p.1, ⟨n, 0⟩ * p.2)

/-- `2e^{iθ}` for `θ = 180°, 120°, 90°` (the last is the lesion). -/
def W180 : Pt := (⟨-2, 0⟩, 0)
def W120 : Pt := (⟨-1, 0⟩, ⟨0, 1⟩)
def W90 : Pt := (0, ⟨2, 0⟩)

/-- The corner set is invariant under the plane rotation with `2e^{iθ} = w` about the average of
the corners. (A symmetry of a finite set fixes its average, so "about some centre" is the same as
"about the average".) With `S = Σ Φ(corner)` and six corners, `12Φ(image of P) = 2S + w(6Φ(P) − S)`. -/
def invariant (w : Pt) (cs : List P4) : Bool :=
  let S : Pt := (cs.map Phi).foldr (· + ·) 0
  let img := cs.map fun P => zmul 12 (Phi P)
  cs.all fun P => img.contains (zmul 2 S + cmul w (zmul 6 (Phi P) - S))

/-- Convexity of the corner hexagon (from (S1)): `Q597Hex.convexOK` on the corner cycle. -/
def convex (cs : List P4) : Bool := Q597Hex.convexOK ⟨.a, [], cs⟩

def typeA (u : V) (c : Corner) (ch : List Step) : Bool := invariant W180 (corners6 u c ch)
def typeB (u : V) (c : Corner) (ch : List Step) : Bool := invariant W120 (corners6 u c ch)

/-- The hexagon test of (ii), read from the sentence (plus (S1)'s convexity). -/
def hexTest (w2 w3 : Pt) (u : V) (c : Corner) (ch : List Step) : Bool :=
  oneCycle (bE u c ch) && (corners6 u c ch).length == 6 && convex (corners6 u c ch) &&
  (invariant w2 (corners6 u c ch) || invariant w3 (corners6 u c ch))

/-- **Lemma fan (ii)**: for every `u`, every obtuse corner and every filling generated in
`Q597Fan`, `R ∪ Φ` has a boundary that is one closed curve, exactly six turning corners, is a
convex hexagon, and is invariant under `180°` or `120°` about its centre; and exactly one of the
two holds (the type a/b is determined). `fan_count` (in `Q597Fan`) says the fillings are exactly
three per corner. -/
theorem fan_ii : ∀ i : Fin 6, ∀ c ∈ corners, ∀ ch ∈ fans (U i) c,
    hexTest W180 W120 (U i) c ch = true ∧ (typeA (U i) c ch != typeB (U i) c ch) = true := by
  decide +kernel

/-! ## (iv): the (S3) rotation and the new class -/

/-- Rotation of `ℤ⁴` by `60k°` (`Q597Hex.protk`: both lattice factors by `ζ`).
`Q597Hex.Phi_rot60` proves `Φ` intertwines one step with the plane rotation by `60°`. -/
def rotE (k : ℕ) (e : P4) : P4 := Q597Hex.protk k e

/-- "the image of `R` has an edge parallel or perpendicular to `d_T`" (S3). The image's edge
directions are the rotated edge vectors `U₀, U₁` of `R`. -/
def s3crit (T : Tg) (u : V) (k : ℕ) : Bool :=
  [U0p u, U1p u].any fun e =>
    det (Phi (rotE k e)) (Phi (Dvec T)) == 0 || Q597Cells.inner (Phi (rotE k e)) (Phi (Dvec T)) == 0

/-- The rotations (S3) admits, as multiples of `60°`: `[3]` in type a; in type b the
`k ∈ {2, 4}` (120°, 240°) satisfying the criterion. `filt = false` is the uniqueness lesion. -/
def rots (filt : Bool) (T : Tg) (u : V) (c : Corner) (ch : List Step) : List ℕ :=
  if typeA u c ch then [3] else [2, 4].filter fun k => !filt || s3crit T u k

/-- The new rhombus `ρ^k R` is `[0, ζ^k u] × [0, ζ^k u]` up to translation (no-repeat l.98). -/
def newClass (u : V) (k : ℕ) : V := (rotE k (U0p u)).1

/-- **Lemma fan (iv)**: on every good configuration (allowed `u`, any corner, any filling, `good`
in the sense of `Q597Fan.good`), (S3) yields exactly one rotation, the image of `R` is again a
rhombus of the same shape `[0,u′]×[0,u′]` (both components rotated by the same `ζ^k`), and the new
class is allowed, `η_T(u′) ≠ 0`. `fan_iii` says these are exactly the configurations at `v*`. -/
theorem fan_iv : ∀ T ∈ Ts, ∀ i : Fin 6, eta T (U i) ≠ 0 → ∀ c ∈ corners, ∀ ch ∈ fans (U i) c,
    good T (U i) (fanTiles (U i) c ch) = true →
    (rots true T (U i) c ch).length = 1 ∧
    ∀ k ∈ rots true T (U i) c ch,
      rotE k (U1p (U i)) = U1p (newClass (U i) k) ∧ eta T (newClass (U i) k) ≠ 0 := by
  decide +kernel

/-- Non-vacuity of (iv): 24 good configurations, 8 of them type b. -/
def goodList : List (Tg × Fin 6 × Corner × List Step) :=
  Ts.flatMap fun T => (List.finRange 6).flatMap fun i =>
    if eta T (U i) = 0 then [] else corners.flatMap fun c =>
      ((fans (U i) c).filter fun ch => good T (U i) (fanTiles (U i) c ch)).map (T, i, c, ·)

theorem goodList_count :
    goodList.length = 24 ∧ (goodList.filter fun x => typeB (U x.2.1) x.2.2.1 x.2.2.2 ∧
      ¬ typeA (U x.2.1) x.2.2.1 x.2.2.2 = true).length = 8 := by
  decide +kernel

/-- NR l.94 ("Lemma class"): `η_T(u) ≠ 0` iff `R` has an edge parallel or perpendicular to `d_T`.
Checked independently of (iv), so (S3)'s criterion and "allowed" are separate computations. -/
theorem lemma_class : ∀ T ∈ Ts, ∀ i : Fin 6, (eta T (U i) ≠ 0 ↔ s3crit T (U i) 0 = true) := by
  decide +kernel

/-! ## Fidelity against the engine's `Board.step` -/

/-- `(T, u index, corner, word, engine new class u2)`, the 24 lines printed by
`proofs/code-1129c2-Q597fan/stepexport.py` (engine `NL.gash` normalises the sign of `u2`). -/
def engineStep : List (Tg × Fin 6 × Corner × String × V) := [
  (.B, 1, .U1, "stt", (0, 1)), (.B, 1, .U1, "tst", (-1, 1)), (.B, 1, .U1, "tts", (0, 1)),
  (.B, 2, .U1, "stt", (-1, 1)), (.B, 2, .U1, "tst", (0, 1)), (.B, 2, .U1, "tts", (-1, 1)),
  (.B, 4, .U0, "stt", (0, -1)), (.B, 4, .U0, "tst", (1, -1)), (.B, 4, .U0, "tts", (0, -1)),
  (.B, 5, .U0, "stt", (1, -1)), (.B, 5, .U0, "tst", (0, -1)), (.B, 5, .U0, "tts", (1, -1)),
  (.C, 0, .U1, "stt", (1, 0)), (.C, 0, .U1, "tst", (0, 1)), (.C, 0, .U1, "tts", (1, 0)),
  (.C, 1, .U1, "stt", (0, 1)), (.C, 1, .U1, "tst", (1, 0)), (.C, 1, .U1, "tts", (0, 1)),
  (.C, 3, .U0, "stt", (-1, 0)), (.C, 3, .U0, "tst", (0, -1)), (.C, 3, .U0, "tts", (-1, 0)),
  (.C, 4, .U0, "stt", (0, -1)), (.C, 4, .U0, "tst", (-1, 0)), (.C, 4, .U0, "tts", (0, -1))]

/-- Lean's list of good configurations and its new classes agree with the engine's, row by row,
up to the sign normalisation of `u2`. -/
theorem engine_step_agrees :
    (goodList.map fun x => (x.1, x.2.1, x.2.2.1, word x.2.2.2)) =
      engineStep.map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) ∧
    (List.zip goodList engineStep).all (fun (x, r) =>
      (rots true x.1 (U x.2.1) x.2.2.1 x.2.2.2).all fun k =>
        newClass (U x.2.1) k == r.2.2.2.2 || newClass (U x.2.1) k == -r.2.2.2.2) = true := by
  decide +kernel

-- Fidelity printout on three configurations (B,u=(0,1),U1,·): engine u2 = (0,1), (-1,1), (0,1).
#eval (fans (U 1) .U1).map fun ch =>
  (word ch, typeA (U 1) .U1 ch, rots true .B (U 1) .U1 ch,
    (rots true .B (U 1) .U1 ch).map (newClass (U 1)))

/-! ## Lesions -/

/-- **Lesion (ii), wrong symmetry order.** Prediction: with `90°` in place of `120°`, no hexagon
is `90°`-invariant (6 corners, orbits of size 4, centre not a corner), so exactly the type-b
hexagons fail and the type-a ones still pass. -/
theorem lesion_ii_90 : ∀ i : Fin 6, ∀ c ∈ corners, ∀ ch ∈ fans (U i) c,
    hexTest W180 W90 (U i) c ch = typeA (U i) c ch := by
  decide +kernel

theorem lesion_ii_90_nonvacuous : ∃ i : Fin 6, ∃ c ∈ corners, ∃ ch ∈ fans (U i) c,
    hexTest W180 W90 (U i) c ch = false := by
  decide +kernel

/-- **Lesion (iv), no (S3) filter.** Prediction: on each of the 8 type-b good configurations both
`120°` and `240°` are admitted (uniqueness fails), and exactly one of the two gives an allowed
class (which is the one (S3) picks, by `lemma_class`). -/
theorem lesion_iv_nofilter : ∀ x ∈ goodList, typeA (U x.2.1) x.2.2.1 x.2.2.2 = false →
    (rots false x.1 (U x.2.1) x.2.2.1 x.2.2.2).length = 2 ∧
    ((rots false x.1 (U x.2.1) x.2.2.1 x.2.2.2).filter fun k =>
      eta x.1 (newClass (U x.2.1) k) ≠ 0) = rots true x.1 (U x.2.1) x.2.2.1 x.2.2.2 := by
  decide +kernel

end Q597FanStep

#print axioms Q597FanStep.fan_ii
#print axioms Q597FanStep.fan_iv
#print axioms Q597FanStep.engine_step_agrees
#print axioms Q597FanStep.lemma_class
