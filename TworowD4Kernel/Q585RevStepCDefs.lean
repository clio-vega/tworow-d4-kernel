/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RevStep

/-!
# Q585 (INV): Lemma rev (c), definitions

Paper: `projects/proofs/2026-12-03-Q585-INV.tex`, Lemma `lem:rev`(c). Data and predicates come from
`Q585RevStep`. The per-configuration checks are in `Q585RevStepC0`–`C4`, and they are assembled in `Q585RevStepC`.
-/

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


/-! ### (c) one configuration at a time

A single `decide +kernel` over all 24 was OOM-killed in the container's 4 GB cgroup (peak 4.3 GB);
each configuration alone is about 4 s and about 25 MB (LEAN 12-04 c1). The pieces live in a *linear* import chain
`Q585RevStepC0` → … → `Q585RevStepC4`, so that lake never runs two of them at once, and are reassembled by
`all_of_singletons` in `Q585RevStepC`. -/

theorem all_of_singletons {α : Type} (p : α → Bool) :
    ∀ L : List α, (∀ i < L.length, ((L.drop i).take 1).all p = true) → L.all p = true
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, all_of_singletons p t fun i hi => ?_⟩
    · simpa using h 0 (by simp)
    · simpa using h (i + 1) (by simp; omega)

/-- `G′` itself is one of the table hexagons at `R′` (so `tableAt` is neither empty nor misplaced). -/
def selfIn (g : Cfg) : Bool := (tableAt (Rp g)).any (tilesEq · (img g).tiles)

/-- Lesion for (c): drop the (S2) across-edge cut. Then (c) would need no compatible competitor at all. -/
def partCnoCut (D : Bool → Pt) (g : Cfg) : Bool := (rivals D g).isEmpty

end Q585RevStep
