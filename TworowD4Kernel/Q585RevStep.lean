/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q597Hex

/-!
# Q585 (INV): Lemma rev (the reverse step), exactly, over the 24 good configurations

Paper: `projects/proofs/2026-12-03-Q585-INV.tex`, Lemma `lem:rev` (l.92–120); Python checks
`proofs/code-1203-Q585-INV/revcheck.py`, `revcheck_exact.py`. Registry child `Sw-JA-INV-rev` of `Sw-JA-INV`.

**Data.** The 24 good forward configurations are *generated here* from the 144 clusters of
`Q597Hex.clusters` (themselves `hexenum.py`'s accepted set, checked by `Q597Hex.hex_on_list`):
for each journey type `T ∈ {B, C}` (`true` = B), each unit `u` with `η_T(u) ≠ 0`, each cluster that
contains the rhombus `R_u = [0,u]×[0,u]` as a tile, keep it if the engine's x-rule holds for `d_T`,
the (S2) across edge of `R_u` is interior or undefined, and (S3) assigns a unique rotation `k`.
That the 144 clusters with an `R_u` tile are *all* hexagons containing `R_u` is (Table) of the
11-20 tex, a computed claim (two Python enumerators agree), not checked here.

**Arithmetic.** Points are `ℤ⁴`; the plane picture is `Q597Cells.Phi = 4e^{-iπ/12}φ ∈ ℤ[√3]²`, and every
order/parallelism test uses the exact sign `Z3.sgn` (proved to be the real sign in `Q597Cells`).
The x-coordinate along a direction `D` is `⟪Φ P, D⟫`; `D` is the unnormalised `Φ`-image of the
direction vector, a positive multiple of the unit direction, so all comparisons are the engine's.
Rotations are computed in coordinates scaled by 6 (`Q597Hex.rotS`, centre `6c` = sum of the six corners)
and divided by 6 only after `img_integral` has checked divisibility.

**Proved here** (`decide +kernel`): `good` has 12 configurations per `T` and equals revcheck's list
(fidelity); (a) 24/24, (b) 24/24, (d) 12/12 (the other 12 images are not of class `(0,±1)`).
**Lesion** (opposite quarter turn): (a) fails on 16/24. (c), the tie-break part, is in `Q585RevStepC`.
-/

namespace Q585RevStep

open Q597G1 Q597Cells Q597Hex

/-! ## Tiles as vertex sets -/

def subL (A B : List P4) : Bool := A.all (B.contains ·)
def setEqP (A B : List P4) : Bool := subL A B && subL B A
def tilesEq (X Y : List (List P4)) : Bool :=
  X.length == Y.length && X.all (fun t => Y.any (setEqP t)) && Y.all (fun t => X.any (setEqP t))

/-- `localenum.edges_of`: two vertices differ by a unit vector in exactly one lattice factor. -/
def unitDiff (d : P4) : Bool := (d.2 == 0 && isUnit d.1) || (d.1 == 0 && isUnit d.2)

/-- The tile `t` has the edge `e` (both ends are vertices of `t`, difference a unit). -/
def tileHas (t : List P4) (e : P4 × P4) : Bool := t.contains e.1 && t.contains e.2 && unitDiff (e.2 - e.1)

/-- `e` is interior to `H`: used by exactly two tiles (`localenum.boundary_edges(H)[1]`). -/
def interior (H : List (List P4)) (e : P4 × P4) : Bool := H.countP (tileHas · e) == 2

/-! ## Directions -/

/-- Multiplication by `i`. -/
def iMul (p : Pt) : Pt := (-p.2, p.1)

/-- `d_B ∝ φ(0,0;0,1)`, `d_C ∝ −φ(0,1;0,0)` (`localenum.DIR`). -/
def dB : Pt := Phi ((0, 0), (0, 1))
def dC : Pt := -Phi ((0, 1), (0, 0))
/-- The Note-inverses (paper l.79): `d*_B ∝ φ(−1,1;0,0) = u_B`, `d*_C ∝ φ(0,0;−1,0) = w_C`. -/
def dBs : Pt := Phi ((-1, 1), (0, 0))
def dCs : Pt := Phi ((0, 0), (-1, 0))

/-- `d*_B = i·d_B` and `d*_C = −i·d_C`, exactly (revcheck's sanity asserts). -/
theorem dstar_quarter_turn : dBs = iMul dB ∧ dCs = -iMul dC := by decide

def dir (T : Bool) : Pt := if T then dB else dC
def star (T : Bool) : Pt := if T then dBs else dCs
/-- Lesion: the opposite quarter turn, `d_B ↦ −i·d_B`, `d_C ↦ i·d_C`. -/
def lesion (T : Bool) : Pt := if T then -iMul dB else iMul dC

/-! ## The engine's step predicates (`localenum.analyse`, `across_edge`) -/

/-- `x_D(P)`, up to the positive factor `16|d|`. -/
def xv (D : Pt) (P : P4) : Z3 := inner (Phi P) D

def xge (D : Pt) (P Q : P4) : Bool := decide (0 ≤ Z3.sgn (xv D P - xv D Q))

/-- (S1) x-rule: every vertex of `H` has `x_D ≥ min_R x_D`. -/
def xrule (D : Pt) (R : List P4) (H : List (List P4)) : Bool :=
  R.any fun P => R.all (xge D · P) && H.all fun t => t.all (xge D · P)

/-- (S2) across edge: the unique `x_D`-minimal vertex of `R` and the edge of `R` from it parallel to `D`. -/
def across (D : Pt) (R : List P4) : Option (P4 × P4) :=
  match R.filter (fun P => R.all (xge D · P)) with
  | [P] => (R.find? fun Q => Q != P && unitDiff (Q - P) && det (Phi (Q - P)) D == 0).map (P, ·)
  | _ => none

def acrossOK (D : Pt) (R : List P4) (H : List (List P4)) : Bool :=
  match across D R with
  | none => true
  | some e => interior H e

def dvd6 (P : P4) : Bool := P.1.1 % 6 == 0 && P.1.2 % 6 == 0 && P.2.1 % 6 == 0 && P.2.2 % 6 == 0
def div6 (P : P4) : P4 := ((P.1.1 / 6, P.1.2 / 6), (P.2.1 / 6, P.2.2 / 6))

/-- (S3): type a rotates by `180°` (`k = 3`); type b by the unique `k ∈ {2,4}` for which the image of `R`
has an edge parallel or perpendicular to `D`. Computed in 6-scaled coordinates; a scaled difference is
a unit edge iff it is divisible by 6 with unit quotient. -/
def kOf (D : Pt) (typ : Typ) (C6 : P4) (R : List P4) : Option ℕ :=
  match typ with
  | .a => some 3
  | .b =>
    let ks := [2, 4].filter fun k =>
      let R6 := R.map fun P => rotS C6 k (smul4 6 P)
      R6.any fun P => R6.any fun Q =>
        dvd6 (Q - P) && unitDiff (div6 (Q - P)) &&
          (det (Phi (Q - P)) D == 0 || inner (Phi (Q - P)) D == 0)
    match ks with
    | [k] => some k
    | _ => none

/-! ## Generating the good configurations from the cluster table -/

def units : List V := (List.finRange 6).map U
def eta (T : Bool) (v : V) : ℤ := if T then v.2 else v.1 + v.2
/-- `R_u = [0,u]_0 × [0,u]_1`. -/
def Ru (u : V) : List P4 := [((0, 0), (0, 0)), (u, (0, 0)), (u, u), ((0, 0), u)]

structure Cfg where
  T : Bool
  u : V
  C : Cluster
  k : ℕ

def goodAt (T : Bool) (u : V) (C : Cluster) : Option Cfg :=
  if xrule (dir T) (Ru u) C.tiles && acrossOK (dir T) (Ru u) C.tiles then
    (kOf (dir T) C.typ (C6 C) (Ru u)).map (⟨T, u, C, ·⟩)
  else none

/-- All hexagons of the table containing `R_u`, for allowed `u`. -/
def table (T : Bool) : List (V × Cluster) :=
  (units.filter (eta T · ≠ 0)).flatMap fun u =>
    (clusters.filter fun C => C.tiles.any (setEqP · (Ru u))).map (u, ·)

def good : List Cfg :=
  [true, false].flatMap fun T => (table T).filterMap fun p => goodAt T p.1 p.2

theorem table_count : (table true).length = 24 ∧ (table false).length = 24 := by decide +kernel

theorem good_count :
    good.length = 24 ∧ (good.filter (·.T)).length = 12 ∧ (good.filter (!·.T)).length = 12 := by
  decide +kernel

/-! ## The image `G′ = rot_{c,k}(G)` and its rhombus `R′` -/

def rot6 (C : Cluster) (k : ℕ) (P : P4) : P4 := rotS (C6 C) k (smul4 6 P)

/-- Every vertex of every image (tiles, boundary cycle, rhombus) is a lattice point. -/
theorem img_integral : good.all (fun g =>
    (g.C.tiles.all fun t => t.all fun P => dvd6 (rot6 g.C g.k P)) &&
    (g.C.cyc.all fun P => dvd6 (rot6 g.C g.k P)) &&
    (Ru g.u).all fun P => dvd6 (rot6 g.C g.k P)) = true := by decide +kernel

def img (g : Cfg) : Cluster :=
  ⟨g.C.typ, g.C.tiles.map (·.map fun P => div6 (rot6 g.C g.k P)), g.C.cyc.map fun P => div6 (rot6 g.C g.k P)⟩

def Rp (g : Cfg) : List P4 := (Ru g.u).map fun P => div6 (rot6 g.C g.k P)

/-- The image is again a cluster of the shape of (Hex), its rhombus is one of its tiles, and the rotation
fixes the centre. -/
theorem img_sane : good.all (fun g =>
    hexOK (img g) && (img g).tiles.any (setEqP · (Rp g)) && C6 (img g) == C6 g.C) = true := by
  decide +kernel

/-! ## Fidelity: the Lean-generated list equals revcheck's -/

def rec (g : Cfg) : Bool × V × Typ × ℕ × List (List P4) := (g.T, g.u, g.C.typ, g.k, (img g).tiles)

def recEq (x y : Bool × V × Typ × ℕ × List (List P4)) : Bool :=
  x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2.1 == y.2.2.2.1 && tilesEq x.2.2.2.2 y.2.2.2.2

def pyGood : List (Bool × V × Typ × ℕ × List (List P4)) := [
  (true, (0,1), Typ.a, 3, [[((0,0),(0,0)), ((1,-1),(0,0)), ((1,0),(0,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((1,0),(0,0)), ((1,0),(0,1))], [((0,0),(0,0)), ((0,1),(0,0)), ((1,0),(0,0))], [((1,-1),(0,0)), ((1,-1),(0,1)), ((1,0),(0,0)), ((1,0),(0,1))]]),
  (true, (0,1), Typ.a, 3, [[((0,0),(0,0)), ((0,0),(1,0)), ((0,1),(0,0)), ((0,1),(1,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((0,1),(1,0))], [((0,0),(1,0)), ((0,0),(1,1)), ((0,1),(1,0)), ((0,1),(1,1))], [((0,1),(0,1)), ((0,1),(1,0)), ((0,1),(1,1))]]),
  (true, (0,1), Typ.b, 4, [[((0,1),(0,1)), ((0,1),(1,0)), ((1,0),(0,1)), ((1,0),(1,0))], [((0,0),(0,0)), ((0,0),(1,0)), ((0,1),(0,0)), ((0,1),(1,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((0,1),(1,0))], [((0,0),(1,0)), ((0,1),(1,0)), ((1,0),(1,0))]]),
  (true, (-1,1), Typ.a, 3, [[((-1,1),(0,0)), ((0,0),(0,0)), ((0,1),(0,0))], [((0,1),(-1,1)), ((0,1),(0,0)), ((1,0),(-1,1)), ((1,0),(0,0))], [((-1,1),(-1,1)), ((-1,1),(0,0)), ((0,1),(-1,1)), ((0,1),(0,0))], [((0,0),(0,0)), ((0,1),(0,0)), ((1,0),(0,0))]]),
  (true, (-1,1), Typ.a, 3, [[((-1,1),(0,0)), ((-1,1),(0,1)), ((0,0),(0,0)), ((0,0),(0,1))], [((-1,1),(-1,2)), ((-1,1),(0,1)), ((0,0),(-1,2)), ((0,0),(0,1))], [((-1,1),(-1,1)), ((-1,1),(0,0)), ((-1,1),(0,1))], [((-1,1),(-1,1)), ((-1,1),(-1,2)), ((-1,1),(0,1))]]),
  (true, (-1,1), Typ.b, 2, [[((-1,1),(0,0)), ((0,0),(0,0)), ((0,1),(0,0))], [((-1,1),(-1,1)), ((-1,1),(0,0)), ((0,1),(-1,1)), ((0,1),(0,0))], [((0,1),(-1,1)), ((0,1),(0,0)), ((0,1),(0,1))], [((0,0),(0,0)), ((0,0),(0,1)), ((0,1),(0,0)), ((0,1),(0,1))]]),
  (true, (0,-1), Typ.a, 3, [[((0,-1),(0,-1)), ((1,-2),(0,-1)), ((1,-1),(0,-1))], [((0,0),(0,-1)), ((0,0),(0,0)), ((1,-1),(0,-1)), ((1,-1),(0,0))], [((1,-2),(0,-1)), ((1,-2),(0,0)), ((1,-1),(0,-1)), ((1,-1),(0,0))], [((0,-1),(0,-1)), ((0,0),(0,-1)), ((1,-1),(0,-1))]]),
  (true, (0,-1), Typ.a, 3, [[((0,0),(0,-1)), ((0,0),(0,0)), ((0,0),(1,-1))], [((0,-1),(1,-1)), ((0,-1),(1,0)), ((0,0),(1,-1)), ((0,0),(1,0))], [((0,0),(0,0)), ((0,0),(1,-1)), ((0,0),(1,0))], [((0,-1),(0,-1)), ((0,-1),(1,-1)), ((0,0),(0,-1)), ((0,0),(1,-1))]]),
  (true, (0,-1), Typ.b, 4, [[((0,0),(0,-1)), ((0,0),(0,0)), ((0,0),(1,-1))], [((0,-1),(1,-1)), ((0,0),(1,-1)), ((1,-1),(1,-1))], [((0,0),(0,0)), ((0,0),(1,-1)), ((1,-1),(0,0)), ((1,-1),(1,-1))], [((0,-1),(0,-1)), ((0,-1),(1,-1)), ((0,0),(0,-1)), ((0,0),(1,-1))]]),
  (true, (1,-1), Typ.a, 3, [[((1,0),(0,0)), ((1,0),(1,-1)), ((2,-1),(0,0)), ((2,-1),(1,-1))], [((0,0),(0,0)), ((0,0),(1,-1)), ((1,0),(0,0)), ((1,0),(1,-1))], [((1,-1),(1,-1)), ((1,0),(1,-1)), ((2,-1),(1,-1))], [((0,0),(1,-1)), ((1,-1),(1,-1)), ((1,0),(1,-1))]]),
  (true, (1,-1), Typ.a, 3, [[((0,0),(0,0)), ((0,0),(1,-1)), ((0,0),(1,0))], [((0,0),(0,1)), ((0,0),(1,0)), ((1,-1),(0,1)), ((1,-1),(1,0))], [((0,0),(0,0)), ((0,0),(0,1)), ((0,0),(1,0))], [((0,0),(1,-1)), ((0,0),(1,0)), ((1,-1),(1,-1)), ((1,-1),(1,0))]]),
  (true, (1,-1), Typ.b, 2, [[((0,0),(0,0)), ((0,0),(1,-1)), ((1,0),(0,0)), ((1,0),(1,-1))], [((1,-1),(1,-1)), ((1,-1),(1,0)), ((1,0),(1,-1)), ((1,0),(1,0))], [((0,0),(1,-1)), ((1,-1),(1,-1)), ((1,0),(1,-1))], [((1,0),(0,0)), ((1,0),(1,-1)), ((1,0),(1,0))]]),
  (false, (1,0), Typ.a, 3, [[((0,-1),(0,0)), ((0,-1),(1,0)), ((1,-1),(0,0)), ((1,-1),(1,0))], [((0,-1),(0,0)), ((0,0),(0,0)), ((1,-1),(0,0))], [((0,0),(0,0)), ((1,-1),(0,0)), ((1,0),(0,0))], [((1,-1),(0,0)), ((1,-1),(1,0)), ((1,0),(0,0)), ((1,0),(1,0))]]),
  (false, (1,0), Typ.a, 3, [[((0,0),(1,-1)), ((0,0),(2,-1)), ((1,0),(1,-1)), ((1,0),(2,-1))], [((0,0),(0,0)), ((0,0),(1,-1)), ((1,0),(0,0)), ((1,0),(1,-1))], [((1,0),(1,-1)), ((1,0),(1,0)), ((1,0),(2,-1))], [((1,0),(0,0)), ((1,0),(1,-1)), ((1,0),(1,0))]]),
  (false, (1,0), Typ.b, 4, [[((0,0),(0,0)), ((0,0),(1,-1)), ((1,0),(0,0)), ((1,0),(1,-1))], [((1,-1),(1,-1)), ((1,-1),(1,0)), ((1,0),(1,-1)), ((1,0),(1,0))], [((0,0),(1,-1)), ((1,-1),(1,-1)), ((1,0),(1,-1))], [((1,0),(0,0)), ((1,0),(1,-1)), ((1,0),(1,0))]]),
  (false, (0,1), Typ.a, 3, [[((0,0),(0,0)), ((1,-1),(0,0)), ((1,0),(0,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((1,0),(0,0)), ((1,0),(0,1))], [((0,0),(0,0)), ((0,1),(0,0)), ((1,0),(0,0))], [((1,-1),(0,0)), ((1,-1),(0,1)), ((1,0),(0,0)), ((1,0),(0,1))]]),
  (false, (0,1), Typ.a, 3, [[((0,0),(0,0)), ((0,0),(1,0)), ((0,1),(0,0)), ((0,1),(1,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((0,1),(1,0))], [((0,0),(1,0)), ((0,0),(1,1)), ((0,1),(1,0)), ((0,1),(1,1))], [((0,1),(0,1)), ((0,1),(1,0)), ((0,1),(1,1))]]),
  (false, (0,1), Typ.b, 2, [[((1,0),(0,0)), ((1,0),(0,1)), ((1,0),(1,0))], [((0,1),(0,0)), ((0,1),(0,1)), ((1,0),(0,0)), ((1,0),(0,1))], [((0,0),(0,0)), ((0,1),(0,0)), ((1,0),(0,0))], [((0,0),(0,0)), ((0,0),(1,0)), ((1,0),(0,0)), ((1,0),(1,0))]]),
  (false, (-1,0), Typ.a, 3, [[((-1,0),(-1,0)), ((0,-1),(-1,0)), ((0,0),(-1,0))], [((-1,-1),(-1,0)), ((-1,0),(-1,0)), ((0,-1),(-1,0))], [((0,-1),(-1,0)), ((0,-1),(0,0)), ((0,0),(-1,0)), ((0,0),(0,0))], [((-1,-1),(-1,0)), ((-1,-1),(0,0)), ((0,-1),(-1,0)), ((0,-1),(0,0))]]),
  (false, (-1,0), Typ.a, 3, [[((-1,0),(0,-1)), ((-1,0),(1,-1)), ((0,0),(0,-1)), ((0,0),(1,-1))], [((-1,0),(-1,0)), ((-1,0),(0,-1)), ((0,0),(-1,0)), ((0,0),(0,-1))], [((0,0),(-1,0)), ((0,0),(0,-1)), ((0,0),(0,0))], [((0,0),(0,-1)), ((0,0),(0,0)), ((0,0),(1,-1))]]),
  (false, (-1,0), Typ.b, 4, [[((0,-1),(0,-1)), ((0,-1),(0,0)), ((0,0),(0,-1)), ((0,0),(0,0))], [((0,0),(-1,0)), ((0,0),(0,-1)), ((0,0),(0,0))], [((-1,0),(-1,0)), ((-1,0),(0,-1)), ((0,0),(-1,0)), ((0,0),(0,-1))], [((-1,0),(0,-1)), ((0,-1),(0,-1)), ((0,0),(0,-1))]]),
  (false, (0,-1), Typ.a, 3, [[((0,-1),(0,-1)), ((1,-2),(0,-1)), ((1,-1),(0,-1))], [((0,0),(0,-1)), ((0,0),(0,0)), ((1,-1),(0,-1)), ((1,-1),(0,0))], [((1,-2),(0,-1)), ((1,-2),(0,0)), ((1,-1),(0,-1)), ((1,-1),(0,0))], [((0,-1),(0,-1)), ((0,0),(0,-1)), ((1,-1),(0,-1))]]),
  (false, (0,-1), Typ.a, 3, [[((0,0),(0,-1)), ((0,0),(0,0)), ((0,0),(1,-1))], [((0,-1),(1,-1)), ((0,-1),(1,0)), ((0,0),(1,-1)), ((0,0),(1,0))], [((0,0),(0,0)), ((0,0),(1,-1)), ((0,0),(1,0))], [((0,-1),(0,-1)), ((0,-1),(1,-1)), ((0,0),(0,-1)), ((0,0),(1,-1))]]),
  (false, (0,-1), Typ.b, 2, [[((0,-1),(0,-1)), ((0,-1),(1,-1)), ((1,-1),(0,-1)), ((1,-1),(1,-1))], [((1,-1),(0,-1)), ((1,-1),(0,0)), ((1,-1),(1,-1))], [((0,0),(0,-1)), ((0,0),(0,0)), ((1,-1),(0,-1)), ((1,-1),(0,0))], [((0,-1),(0,-1)), ((0,0),(0,-1)), ((1,-1),(0,-1))]])
]

theorem fidelity : pyGood.length = good.length ∧
    (good.all fun g => pyGood.any (recEq (rec g))) = true ∧
    (pyGood.all fun p => good.any fun g => recEq (rec g) p) = true := by
  decide +kernel

/-! ## Lemma rev (a), (b), (d) -/

/-- (a): `G′` satisfies the x-rule for `D` at `R′`. -/
def partA (D : Bool → Pt) (g : Cfg) : Bool := xrule (D g.T) (Rp g) (img g).tiles

/-- (b): (S3) for `d*_T` assigns `G′` the rotation `−k` (mod 6). -/
def partB (g : Cfg) : Bool := kOf (star g.T) (img g).typ (C6 (img g)) (Rp g) == some ((6 - g.k) % 6)

/-- The class of `R′`: lexicographic max minus min of its first-factor points. -/
def lexLe (a b : V) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
def lexMin (L : List V) : V := L.foldl (fun m x => if lexLe x m then x else m) (L.headD 0)
def lexMax (L : List V) : V := L.foldl (fun m x => if lexLe m x then x else m) (L.headD 0)
def cls (R : List P4) : V := lexMax (R.map (·.1)) - lexMin (R.map (·.1))

def classA (g : Cfg) : Bool := cls (Rp g) == (0, 1)

/-- (d): if `R′` has class `(0,1)`, the back edge `E_u = {v}×[0,v]` or `E_w = [0,v]×{0}` (canonical
position, `v = (0,1)`) is interior to `G′`; both are edges of `R′`. -/
def partD (g : Cfg) : Bool :=
  let v : V := (0, 1)
  let b0 := lexMin ((Rp g).map (·.1))
  let b1 := lexMin ((Rp g).map (·.2))
  let Eu : P4 × P4 := ((b0 + v, b1), (b0 + v, b1 + v))
  let Ew : P4 × P4 := ((b0, b1), (b0 + v, b1))
  tileHas (Rp g) Eu && tileHas (Rp g) Ew && (interior (img g).tiles Eu || interior (img g).tiles Ew)

/-- **Lemma rev (a)**, 24/24. -/
theorem rev_a : good.all (partA star) = true := by decide +kernel

/-- **Lemma rev (b)**, 24/24. -/
theorem rev_b : good.all partB = true := by decide +kernel

/-- Exactly 12 images have class `(0,±1)`. -/
theorem classA_count : (good.filter classA).length = 12 ∧
    (good.filter fun g => cls (Rp g) == (0, -1)).length = 0 := by decide +kernel

/-- **Lemma rev (d)**, 12/12. -/
theorem rev_d : (good.filter classA).all partD = true := by decide +kernel

/-- **Lemma rev (a)+(b)+(d)** over the generated list. -/
theorem rev_abd : ∀ g ∈ good, partA star g = true ∧ partB g = true ∧ (classA g = true → partD g = true) := by
  intro g hg
  refine ⟨List.all_eq_true.1 rev_a g hg, List.all_eq_true.1 rev_b g hg, fun h => ?_⟩
  exact List.all_eq_true.1 rev_d g (List.mem_filter.2 ⟨hg, h⟩)

/-! ## Lesion: the opposite quarter turn -/

/-- Tabulated first: the lesioned (a) is not constant (8 pass, 16 fail). -/
theorem lesion_tab : (good.filter (partA lesion)).length = 8 ∧
    (good.filter (!partA lesion ·)).length = 16 := by decide +kernel

theorem lesion_a_fails : ¬ (good.all (partA lesion) = true) := by decide +kernel

/-! ## Non-vacuity of (b): type b is present, and the forward `k` (instead of `−k`) fails there -/

theorem typB_count : (good.filter (·.C.typ == .b)).length = 8 := by decide +kernel

theorem lesion_b_forward_k :
    (good.filter (·.C.typ == .b)).all (fun g =>
      kOf (star g.T) (img g).typ (C6 (img g)) (Rp g) != some g.k) = true := by decide +kernel


end Q585RevStep

#print axioms Q585RevStep.rev_abd
#print axioms Q585RevStep.fidelity
#print axioms Q585RevStep.good_count
#print axioms Q585RevStep.img_sane
#print axioms Q585RevStep.lesion_a_fails
#print axioms Q585RevStep.dstar_quarter_turn
