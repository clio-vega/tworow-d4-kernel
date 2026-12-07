import TworowD4Kernel.Q585RevStep
namespace Q585RevStep
open Q597G1 Q597Cells Q597Hex
/-! ## Lemma rev (c): the tie-break

Interior-disjointness of two convex tiles, exactly, by the separating-axis test of `exactsat.overlap`
(the second implementation of revcheck): some edge line of either tile weakly separates them. -/

def sideOf (p q v : P4) : ℤ := Z3.sgn (det (Phi (q - p)) (Phi (v - p)))

def tEdges (t : List P4) : List (P4 × P4) :=
  t.flatMap fun P => (t.filter fun Q => unitDiff (Q - P)).map (P, ·)

def separates (A B : List P4) (e : P4 × P4) : Bool :=
  (A.all (sideOf e.1 e.2 · ≤ 0) && B.all (0 ≤ sideOf e.1 e.2 ·)) ||
  (A.all (0 ≤ sideOf e.1 e.2 ·) && B.all (sideOf e.1 e.2 · ≤ 0))

def disjInt (A B : List P4) : Bool := (tEdges A ++ tEdges B).any (separates A B)

/-- Each tile of `X` equals or is interior-disjoint from each tile of `Y`. -/
def compatible (X Y : List (List P4)) : Bool := X.all fun s => Y.all fun t => setEqP s t || disjInt s t

def shiftT (s : P4) (X : List (List P4)) : List (List P4) := X.map (·.map (· + s))

/-- All table hexagons containing `R′`: every cluster containing some `R_u`, translated so that `R_u`
lands on `R′` (the translation is read off from the lexicographic minima of the two factors). -/
def tableAt (R : List P4) : List (List (List P4)) :=
  units.flatMap fun u =>
    let s : P4 := (lexMin (R.map (·.1)) - lexMin ((Ru u).map (·.1)),
                   lexMin (R.map (·.2)) - lexMin ((Ru u).map (·.2)))
    if setEqP ((Ru u).map (· + s)) R then
      (clusters.filter fun C => C.tiles.any (setEqP · (Ru u))).map fun C => shiftT s C.tiles
    else []

/-- The competitors of `G′` for direction `D`: table hexagons at `R′` that pass the x-rule, differ from
`G′`, and are compatible with it. -/
def rivals (D : Bool → Pt) (g : Cfg) : List (List (List P4)) :=
  (tableAt (Rp g)).filter fun X =>
    xrule (D g.T) (Rp g) X && !tilesEq X (img g).tiles && compatible X (img g).tiles

/-- (c): every competitor is cut by the (S2) filter while `G′` survives it. -/
def partC (D : Bool → Pt) (g : Cfg) : Bool :=
  (rivals D g).isEmpty ||
  match across (D g.T) (Rp g) with
  | none => false
  | some e => interior (img g).tiles e && (rivals D g).all fun X => !interior X e

theorem c_0 : ((good.drop 0).take 1).all (partC star) = true := by decide +kernel
theorem c_1 : ((good.drop 1).take 1).all (partC star) = true := by decide +kernel
theorem c_2 : ((good.drop 2).take 1).all (partC star) = true := by decide +kernel
theorem c_3 : ((good.drop 3).take 1).all (partC star) = true := by decide +kernel
theorem c_4 : ((good.drop 4).take 1).all (partC star) = true := by decide +kernel
theorem c_5 : ((good.drop 5).take 1).all (partC star) = true := by decide +kernel
theorem c_6 : ((good.drop 6).take 1).all (partC star) = true := by decide +kernel
theorem c_7 : ((good.drop 7).take 1).all (partC star) = true := by decide +kernel
theorem c_8 : ((good.drop 8).take 1).all (partC star) = true := by decide +kernel
theorem c_9 : ((good.drop 9).take 1).all (partC star) = true := by decide +kernel
theorem c_10 : ((good.drop 10).take 1).all (partC star) = true := by decide +kernel
theorem c_11 : ((good.drop 11).take 1).all (partC star) = true := by decide +kernel
theorem c_12 : ((good.drop 12).take 1).all (partC star) = true := by decide +kernel
theorem c_13 : ((good.drop 13).take 1).all (partC star) = true := by decide +kernel
theorem c_14 : ((good.drop 14).take 1).all (partC star) = true := by decide +kernel
theorem c_15 : ((good.drop 15).take 1).all (partC star) = true := by decide +kernel
theorem c_16 : ((good.drop 16).take 1).all (partC star) = true := by decide +kernel
theorem c_17 : ((good.drop 17).take 1).all (partC star) = true := by decide +kernel
theorem c_18 : ((good.drop 18).take 1).all (partC star) = true := by decide +kernel
theorem c_19 : ((good.drop 19).take 1).all (partC star) = true := by decide +kernel
theorem c_20 : ((good.drop 20).take 1).all (partC star) = true := by decide +kernel
theorem c_21 : ((good.drop 21).take 1).all (partC star) = true := by decide +kernel
theorem c_22 : ((good.drop 22).take 1).all (partC star) = true := by decide +kernel
theorem c_23 : ((good.drop 23).take 1).all (partC star) = true := by decide +kernel
end Q585RevStep
