/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q597Cells

/-!
# Q597 Lemma fan (the fan table), in exact arithmetic, with the notions taken from the TeX

Paper statement: `projects/proofs/2026-11-28-Q597-termination.tex`, Lemma `lem:fan` (l.86–107),
parts (i) and (iii). The Python check is `proofs/code-1128-Q597/fanenum.py`, which runs a verbatim
copy of the engine's candidate test (`nslib.py`). **Nothing here calls or copies the engine.**
Every notion is written from the TeX:

* the plane picture `φ` and `x(P) = Re(φ(P)·conj d_T)`, `d_B = φ(0,0,0,1)/|·|`,
  `d_C = -φ(0,1,0,0)/|·|`: `2026-11-20-Q597-no-repeat.tex` l.58, l.61;
* the x-rule `min_H x = min_R x`: no-repeat l.63 (S1);
* the across edge (unique `x`-minimal vertex `v` of `R`, edge `[v,v']` of `R` parallel to `d_T`)
  and "interior edge of `H`" = "`H` contains the tile across `[v,v']`": no-repeat l.64 (S2);
* good = across edge interior or undefined; bad = across edge on `∂H`: no-repeat l.119–120;
* allowed = `η_T(u) ≠ 0`, `η_B(a,b) = b`, `η_C(a,b) = a+b`: no-repeat l.71;
* `R = [0,U₀]+[0,U₁]`, `U₀=(u,0)`, `U₁=(0,u)`, obtuse corners `U₀`, `U₁`: termination l.49.

We use `Φ = 4·e^{-iπ/12}·φ` (`Q597Cells.Phi`, coordinates in `ℤ[√3]`). Then
`inner (Φ P) (Φ D_T) = 16·|φ D_T|·x(P)`, a positive multiple, so every comparison of `x` values
is decided exactly by `Z3.sgn` (proved to be the real sign, `Z3.sgn_sound`).

**The fillings are generated here, not imported.** Part (i)'s hand proof: going round `v`
counterclockwise from one edge of `R` to the other through the complementary `210°`, a triangle
keeps the lattice and turns by `+60°` (`rot1`), a square switches lattice and turns by `+90°`.
Every turn is `60` or `90`, and `210 = 60a + 90b` only for `(a,b) = (2,1)`, so a filling is a
chain of exactly 3 such tiles ending on `R`'s other edge (a chain of length 2 turns at most
`180°`, one of length `≥ 4` at least `240°`, and `< 570°`). `fans` lists all length-3 chains over
the 12 unit vectors that end on that edge; `fan_count` checks there are exactly three, with
words `stt`, `tst`, `tts`. `chains_len2`/`chains_len4` corroborate that no chain of length 2 or 4
ends there.

The engine's verdicts enter only in `engine_agrees`, a fidelity check against the 72 rows exported
by `proofs/code-1129-Q597fan/fanexport.py` (fanenum.py unchanged).
-/

namespace Q597Fan

open Q597G1 Q597Cells

abbrev P4 := V × V

inductive Tg | B | C
  deriving DecidableEq, Repr

inductive Corner | U0 | U1
  deriving DecidableEq, Repr

def corners : List Corner := [.U0, .U1]
def other : Corner → Corner | .U0 => .U1 | .U1 => .U0

inductive Kind | s | t
  deriving DecidableEq, Repr

/-- `η_T` (no-repeat l.71). -/
def eta : Tg → V → ℤ
  | .B, u => u.2
  | .C, u => u.1 + u.2

/-- The unnormalised journey direction: `d_B ∝ φ(0,0,0,1)`, `d_C ∝ -φ(0,1,0,0)` (no-repeat l.61). -/
def Dvec : Tg → P4
  | .B => ((0, 0), (0, 1))
  | .C => ((0, -1), (0, 0))

/-- `16·|φ D_T|·x(P)`. -/
def xv (T : Tg) (P : P4) : Z3 := Q597Cells.inner (Phi P) (Phi (Dvec T))

def emb (k : Fin 2) (v : V) : P4 := if k = 0 then (v, 0) else (0, v)

/-- The 12 unit vectors (fanenum's `VEC` order: Λ₀ then Λ₁, each in `U` order). -/
def dirs : List P4 := (List.finRange 6).map (fun i => emb 0 (U i)) ++
  (List.finRange 6).map (fun i => emb 1 (U i))

def lat (e : P4) : Bool := e.2 = 0

def rot60 (v : V) : V := (-v.2, v.1 + v.2)
def rot1 (P : P4) : P4 := (rot60 P.1, rot60 P.2)

/-- The tile at `v` with consecutive edges `c`, `n` (counterclockwise), if it is a triangle or a
square: a triangle keeps the lattice and turns by `+60°`; a square switches it and turns by `+90°`
(`inner = 0`, `det > 0`). `sqSign = 1` for the real rule; `-1` is the chirality lesion. -/
def tileStepS (sqSign : ℤ) (c n : P4) : Option Kind :=
  if lat c = lat n ∧ n = rot1 c then some .t
  else if lat c ≠ lat n ∧ Q597Cells.inner (Phi c) (Phi n) = 0 ∧
    Z3.sgn (det (Phi c) (Phi n)) = sqSign then some .s
  else none

abbrev Step := Kind × P4 × P4

/-- All chains of `k` tiles starting from edge `e`. -/
def chainsS (sqSign : ℤ) : ℕ → P4 → List (List Step)
  | 0, _ => [[]]
  | k + 1, e => dirs.flatMap fun n =>
      match tileStepS sqSign e n with
      | some κ => (chainsS sqSign k n).map ((κ, e, n) :: ·)
      | none => []

def lastEdge (e : P4) (ch : List Step) : P4 := (ch.getLast?.map (·.2.2)).getD e

def U0p (u : V) : P4 := (u, 0)
def U1p (u : V) : P4 := (0, u)
def cpt (u : V) : Corner → P4 | .U0 => U0p u | .U1 => U1p u

/-- The vertex cycle of `R` (no-repeat / termination l.49). -/
def Rv (u : V) : List P4 := [0, U0p u, U0p u + U1p u, U1p u]

/-- The two edge vectors of `R` at the corner. -/
def edgesAt (u : V) : Corner → P4 × P4
  | .U0 => (-(U0p u), U1p u)
  | .U1 => (U0p u, -(U1p u))

/-- `(from, to)`: the counterclockwise sweep `to → from` is `R`'s `150°` sector
(`det(Φ to, Φ from) > 0`), so the fan sweeps `from → to` through `210°`. -/
def fromTo (u : V) (c : Corner) : P4 × P4 :=
  let (e1, e2) := edgesAt u c
  if Z3.sgn (det (Phi e2) (Phi e1)) = 1 then (e1, e2) else (e2, e1)

def fansLen (sqSign : ℤ) (k : ℕ) (u : V) (c : Corner) : List (List Step) :=
  let (f, t) := fromTo u c
  (chainsS sqSign k f).filter fun ch => lastEdge f ch = t

def fans (u : V) (c : Corner) : List (List Step) := fansLen 1 3 u c

def tileVs (v : P4) : Step → List P4
  | (.t, c, n) => [v, v + c, v + n]
  | (.s, c, n) => [v, v + c, v + c + n, v + n]

def word (ch : List Step) : String :=
  String.ofList (ch.map fun st => match st.1 with | .s => 's' | .t => 't')

def fanTiles (u : V) (c : Corner) (ch : List Step) : List (List P4) := ch.map (tileVs (cpt u c))

/-! ## The x-rule, the across edge, good and bad (from the TeX) -/

/-- x-rule (S1): `min_H x = min_R x`. `R ⊆ H`, so this is `∀ P ∈ H, ∃ Q ∈ R, x Q ≤ x P`;
`H`'s minimum is attained at a tile vertex (each tile is a convex polygon). -/
def xrule (T : Tg) (u : V) (fan : List (List P4)) : Bool :=
  fan.flatten.all fun P => (Rv u).any fun Q => 0 ≤ Z3.sgn (xv T P - xv T Q)

def Redges (u : V) : List (P4 × P4) :=
  [(0, U0p u), (U0p u, U0p u + U1p u), (U0p u + U1p u, U1p u), (U1p u, 0)]

def nbrs (u : V) (v : P4) : List P4 :=
  (Redges u).filterMap fun pq => if pq.1 = v then some pq.2 else if pq.2 = v then some pq.1 else none

/-- (S2): if `R` has a unique `x`-minimal vertex `v` and an edge `[v,v']` of `R` parallel to
`d_T`, that edge. (`v` is the unique minimum, so `x(v'-v) > 0` and "parallel" needs no sign.) -/
def across (T : Tg) (u : V) : Option (P4 × P4) :=
  match (Rv u).filter (fun v => (Rv u).all fun w => w = v || Z3.sgn (xv T w - xv T v) = 1) with
  | [v] => ((nbrs u v).find? fun v' => det (Phi (v' - v)) (Phi (Dvec T)) = 0).map (v, ·)
  | _ => none

def cycPairs (l : List P4) : List (P4 × P4) := l.zip (l.drop 1 ++ l.take 1)

def hasEdge (p q : P4) (t : List P4) : Bool :=
  (cycPairs t).any fun e => e = (p, q) || e = (q, p)

/-- `[v,v']` is an interior edge of `H = R ∪ fan`: some fan tile is across it. -/
def interior (T : Tg) (u : V) (fan : List (List P4)) : Bool :=
  match across T u with
  | some (p, q) => fan.any (hasEdge p q)
  | none => false

def good (T : Tg) (u : V) (fan : List (List P4)) : Bool :=
  xrule T u fan && ((across T u).isNone || interior T u fan)

def bad (T : Tg) (u : V) (fan : List (List P4)) : Bool :=
  (across T u).isSome && !interior T u fan

def badOrX (T : Tg) (u : V) (fan : List (List P4)) : Bool := bad T u fan || !xrule T u fan

def allGood (T : Tg) (u : V) (c : Corner) : Bool := (fans u c).all fun ch => good T u (fanTiles u c ch)
def allBadOrX (T : Tg) (u : V) (c : Corner) : Bool :=
  (fans u c).all fun ch => badOrX T u (fanTiles u c ch)

/-- `v*` is the obtuse endpoint of the across edge, when it is defined. -/
def endpointOK (T : Tg) (u : V) (c : Corner) : Bool :=
  match across T u with
  | some (p, q) => cpt u c = p || cpt u c = q
  | none => true

/-- The clause of (iii) for one corner `v*`. -/
def starOK (T : Tg) (u : V) (c : Corner) : Bool :=
  allGood T u c && allBadOrX T u (other c) && endpointOK T u c

def Ts : List Tg := [.B, .C]

/-! ## The theorems -/

/-- (i), computed: at each of the 12 (corner, u) pairs, exactly three fillings, `stt, tst, tts`. -/
theorem fan_count : ∀ i : Fin 6, ∀ c ∈ corners,
    ((fans (U i) c).map word) = ["stt", "tst", "tts"] := by
  decide +kernel

theorem chains_len2 : ∀ i : Fin 6, ∀ c ∈ corners, fansLen 1 2 (U i) c = [] := by decide +kernel
theorem chains_len4 : ∀ i : Fin 6, ∀ c ∈ corners, fansLen 1 4 (U i) c = [] := by decide +kernel

/-- **Lemma fan (iii)**, with (NS!)'s *exactly*: for every allowed `(T,u)` there is a corner `v*`
at which all three configurations pass the x-rule and are good, at the other corner each is bad
or fails the x-rule, `v*` is an endpoint of the across edge when it is defined; and `v*` is the
**only** corner carrying even one good configuration. -/
theorem fan_iii : ∀ T ∈ Ts, ∀ i : Fin 6, eta T (U i) ≠ 0 →
    (∃ c ∈ corners, starOK T (U i) c = true) ∧
    (∀ c ∈ corners, starOK T (U i) c = true →
      ∀ c' ∈ corners, (∃ ch ∈ fans (U i) c', good T (U i) (fanTiles (U i) c' ch) = true) → c' = c) := by
  decide +kernel

/-- `badOrX` excludes `good` (so "each of the three is bad or fails the x-rule" really means
"not good"). -/
theorem badOrX_not_good (T : Tg) (u : V) (fan : List (List P4)) :
    badOrX T u fan = true → good T u fan = false := by
  unfold badOrX good bad
  cases xrule T u fan <;> cases across T u <;> cases interior T u fan <;> simp

/-! ## Fidelity against the engine (fanenum.py's verdicts, exported) -/

inductive Verdict | good | bad | xfail
  deriving DecidableEq, Repr

structure EngRow where
  T : Tg
  iu : Fin 6
  c : Corner
  word : String
  tiles : List (List P4)
  v : Verdict

/-- The engine reports `x-fail` before anything else; otherwise good or bad. -/
def leanVerdict (T : Tg) (u : V) (fan : List (List P4)) : Verdict :=
  if !xrule T u fan then .xfail else if good T u fan then .good else .bad

/-- 72 rows exported by `proofs/code-1129-Q597fan/fanexport.py` (fanenum.py + nslib.py unchanged). -/
def engineRows : List EngRow := [
  ⟨.B, 0, .U0, "stt", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 1), (1, 0)), ((1, 1), (0, 0))], [((1, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 1), (0, 0))], [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 0, .U0, "tst", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((1, 0), (0, 0)), ((1, 0), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 0))], [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 0, .U0, "tts", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((1, 0), (0, 0)), ((1, 0), (0, 1)), ((1, 0), (-1, 1))], [((1, 0), (0, 0)), ((1, 0), (-1, 1)), ((0, 0), (-1, 1)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 0, .U1, "stt", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, -1), (0, 0)), ((0, -1), (1, 0))], [((0, 0), (1, 0)), ((0, -1), (1, 0)), ((1, -1), (1, 0))], [((0, 0), (1, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0))]], .xfail⟩,
  ⟨.B, 0, .U1, "tst", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (1, -1))], [((0, 0), (1, 0)), ((0, 0), (1, -1)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((0, 0), (1, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0))]], .xfail⟩,
  ⟨.B, 0, .U1, "tts", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (1, -1))], [((0, 0), (1, 0)), ((0, 0), (1, -1)), ((0, 0), (2, -1))], [((0, 0), (1, 0)), ((0, 0), (2, -1)), ((1, 0), (2, -1)), ((1, 0), (1, 0))]], .xfail⟩,
  ⟨.B, 1, .U0, "stt", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((-1, 2), (0, 1)), ((-1, 2), (0, 0))], [((0, 1), (0, 0)), ((-1, 2), (0, 0)), ((-1, 1), (0, 0))], [((0, 1), (0, 0)), ((-1, 1), (0, 0)), ((0, 0), (0, 0))]], .bad⟩,
  ⟨.B, 1, .U0, "tst", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 1), (0, 0)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1)), ((-1, 1), (0, 0))], [((0, 1), (0, 0)), ((-1, 1), (0, 0)), ((0, 0), (0, 0))]], .bad⟩,
  ⟨.B, 1, .U0, "tts", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 1), (0, 0)), ((0, 1), (-1, 1)), ((0, 1), (-1, 0))], [((0, 1), (0, 0)), ((0, 1), (-1, 0)), ((0, 0), (-1, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 1, .U1, "stt", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((1, -1), (0, 0)), ((1, -1), (0, 1))], [((0, 0), (0, 1)), ((1, -1), (0, 1)), ((1, 0), (0, 1))], [((0, 0), (0, 1)), ((1, 0), (0, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.B, 1, .U1, "tst", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((0, 0), (1, 0))], [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((0, 0), (0, 1)), ((1, 0), (0, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.B, 1, .U1, "tts", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((0, 0), (1, 0))], [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1))], [((0, 0), (0, 1)), ((0, 0), (1, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.B, 2, .U0, "stt", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-2, 1), (-1, 1)), ((-2, 1), (0, 0))], [((-1, 1), (0, 0)), ((-2, 1), (0, 0)), ((-1, 0), (0, 0))], [((-1, 1), (0, 0)), ((-1, 0), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 2, .U0, "tst", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((-1, 1), (0, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, 0))], [((-1, 1), (0, 0)), ((-1, 0), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 2, .U0, "tts", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((-1, 1), (0, 0)), ((-1, 1), (-1, 0)), ((-1, 1), (0, -1))], [((-1, 1), (0, 0)), ((-1, 1), (0, -1)), ((0, 0), (0, -1)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 2, .U1, "stt", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((1, 0), (0, 0)), ((1, 0), (-1, 1))], [((0, 0), (-1, 1)), ((1, 0), (-1, 1)), ((0, 1), (-1, 1))], [((0, 0), (-1, 1)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1))]], .good⟩,
  ⟨.B, 2, .U1, "tst", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((0, 0), (0, 1))], [((0, 0), (-1, 1)), ((0, 0), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 0), (-1, 1)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1))]], .good⟩,
  ⟨.B, 2, .U1, "tts", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((0, 0), (0, 1))], [((0, 0), (-1, 1)), ((0, 0), (0, 1)), ((0, 0), (-1, 2))], [((0, 0), (-1, 1)), ((0, 0), (-1, 2)), ((-1, 1), (-1, 2)), ((-1, 1), (-1, 1))]], .good⟩,
  ⟨.B, 3, .U0, "stt", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, -1), (-1, 0)), ((-1, -1), (0, 0))], [((-1, 0), (0, 0)), ((-1, -1), (0, 0)), ((0, -1), (0, 0))], [((-1, 0), (0, 0)), ((0, -1), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 3, .U0, "tst", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((-1, 0), (0, 0)), ((-1, 0), (0, -1)), ((0, -1), (0, -1)), ((0, -1), (0, 0))], [((-1, 0), (0, 0)), ((0, -1), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 3, .U0, "tts", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((-1, 0), (0, 0)), ((-1, 0), (0, -1)), ((-1, 0), (1, -1))], [((-1, 0), (0, 0)), ((-1, 0), (1, -1)), ((0, 0), (1, -1)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.B, 3, .U1, "stt", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 1), (-1, 0))], [((0, 0), (-1, 0)), ((0, 1), (-1, 0)), ((-1, 1), (-1, 0))], [((0, 0), (-1, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0))]], .good⟩,
  ⟨.B, 3, .U1, "tst", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 0), (-1, 1))], [((0, 0), (-1, 0)), ((0, 0), (-1, 1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((0, 0), (-1, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0))]], .good⟩,
  ⟨.B, 3, .U1, "tts", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 0), (-1, 1))], [((0, 0), (-1, 0)), ((0, 0), (-1, 1)), ((0, 0), (-2, 1))], [((0, 0), (-1, 0)), ((0, 0), (-2, 1)), ((-1, 0), (-2, 1)), ((-1, 0), (-1, 0))]], .good⟩,
  ⟨.B, 4, .U0, "stt", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((1, -2), (0, -1)), ((1, -2), (0, 0))], [((0, -1), (0, 0)), ((1, -2), (0, 0)), ((1, -1), (0, 0))], [((0, -1), (0, 0)), ((1, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 4, .U0, "tst", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, -1), (0, 0)), ((0, -1), (1, -1)), ((1, -1), (1, -1)), ((1, -1), (0, 0))], [((0, -1), (0, 0)), ((1, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 4, .U0, "tts", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, -1), (0, 0)), ((0, -1), (1, -1)), ((0, -1), (1, 0))], [((0, -1), (0, 0)), ((0, -1), (1, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 4, .U1, "stt", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((-1, 1), (0, 0)), ((-1, 1), (0, -1))], [((0, 0), (0, -1)), ((-1, 1), (0, -1)), ((-1, 0), (0, -1))], [((0, 0), (0, -1)), ((-1, 0), (0, -1)), ((0, -1), (0, -1))]], .bad⟩,
  ⟨.B, 4, .U1, "tst", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((0, 0), (-1, 0))], [((0, 0), (0, -1)), ((0, 0), (-1, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((0, 0), (0, -1)), ((-1, 0), (0, -1)), ((0, -1), (0, -1))]], .bad⟩,
  ⟨.B, 4, .U1, "tts", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((0, 0), (-1, 0))], [((0, 0), (0, -1)), ((0, 0), (-1, 0)), ((0, 0), (-1, -1))], [((0, 0), (0, -1)), ((0, 0), (-1, -1)), ((0, -1), (-1, -1)), ((0, -1), (0, -1))]], .xfail⟩,
  ⟨.B, 5, .U0, "stt", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((2, -1), (1, -1)), ((2, -1), (0, 0))], [((1, -1), (0, 0)), ((2, -1), (0, 0)), ((1, 0), (0, 0))], [((1, -1), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 5, .U0, "tst", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((1, -1), (0, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 0))], [((1, -1), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 5, .U0, "tts", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((1, -1), (0, 0)), ((1, -1), (1, 0)), ((1, -1), (0, 1))], [((1, -1), (0, 0)), ((1, -1), (0, 1)), ((0, 0), (0, 1)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.B, 5, .U1, "stt", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((-1, 0), (0, 0)), ((-1, 0), (1, -1))], [((0, 0), (1, -1)), ((-1, 0), (1, -1)), ((0, -1), (1, -1))], [((0, 0), (1, -1)), ((0, -1), (1, -1)), ((1, -1), (1, -1))]], .xfail⟩,
  ⟨.B, 5, .U1, "tst", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((0, 0), (0, -1))], [((0, 0), (1, -1)), ((0, 0), (0, -1)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, 0), (1, -1)), ((0, -1), (1, -1)), ((1, -1), (1, -1))]], .xfail⟩,
  ⟨.B, 5, .U1, "tts", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((0, 0), (0, -1))], [((0, 0), (1, -1)), ((0, 0), (0, -1)), ((0, 0), (1, -2))], [((0, 0), (1, -1)), ((0, 0), (1, -2)), ((1, -1), (1, -2)), ((1, -1), (1, -1))]], .xfail⟩,
  ⟨.C, 0, .U0, "stt", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 1), (1, 0)), ((1, 1), (0, 0))], [((1, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 1), (0, 0))], [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 0, .U0, "tst", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((1, 0), (0, 0)), ((1, 0), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 0))], [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 0, .U0, "tts", [[((1, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((1, 0), (0, 0)), ((1, 0), (0, 1)), ((1, 0), (-1, 1))], [((1, 0), (0, 0)), ((1, 0), (-1, 1)), ((0, 0), (-1, 1)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 0, .U1, "stt", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, -1), (0, 0)), ((0, -1), (1, 0))], [((0, 0), (1, 0)), ((0, -1), (1, 0)), ((1, -1), (1, 0))], [((0, 0), (1, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0))]], .good⟩,
  ⟨.C, 0, .U1, "tst", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (1, -1))], [((0, 0), (1, 0)), ((0, 0), (1, -1)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((0, 0), (1, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0))]], .good⟩,
  ⟨.C, 0, .U1, "tts", [[((0, 0), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (1, -1))], [((0, 0), (1, 0)), ((0, 0), (1, -1)), ((0, 0), (2, -1))], [((0, 0), (1, 0)), ((0, 0), (2, -1)), ((1, 0), (2, -1)), ((1, 0), (1, 0))]], .good⟩,
  ⟨.C, 1, .U0, "stt", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((-1, 2), (0, 1)), ((-1, 2), (0, 0))], [((0, 1), (0, 0)), ((-1, 2), (0, 0)), ((-1, 1), (0, 0))], [((0, 1), (0, 0)), ((-1, 1), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 1, .U0, "tst", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 1), (0, 0)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1)), ((-1, 1), (0, 0))], [((0, 1), (0, 0)), ((-1, 1), (0, 0)), ((0, 0), (0, 0))]], .bad⟩,
  ⟨.C, 1, .U0, "tts", [[((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 1), (0, 0)), ((0, 1), (-1, 1)), ((0, 1), (-1, 0))], [((0, 1), (0, 0)), ((0, 1), (-1, 0)), ((0, 0), (-1, 0)), ((0, 0), (0, 0))]], .bad⟩,
  ⟨.C, 1, .U1, "stt", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((1, -1), (0, 0)), ((1, -1), (0, 1))], [((0, 0), (0, 1)), ((1, -1), (0, 1)), ((1, 0), (0, 1))], [((0, 0), (0, 1)), ((1, 0), (0, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.C, 1, .U1, "tst", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((0, 0), (1, 0))], [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1))], [((0, 0), (0, 1)), ((1, 0), (0, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.C, 1, .U1, "tts", [[((0, 0), (0, 1)), ((0, 0), (0, 0)), ((0, 0), (1, 0))], [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1))], [((0, 0), (0, 1)), ((0, 0), (1, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 1))]], .good⟩,
  ⟨.C, 2, .U0, "stt", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-2, 1), (-1, 1)), ((-2, 1), (0, 0))], [((-1, 1), (0, 0)), ((-2, 1), (0, 0)), ((-1, 0), (0, 0))], [((-1, 1), (0, 0)), ((-1, 0), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 2, .U0, "tst", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((-1, 1), (0, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, 0))], [((-1, 1), (0, 0)), ((-1, 0), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 2, .U0, "tts", [[((-1, 1), (0, 0)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((-1, 1), (0, 0)), ((-1, 1), (-1, 0)), ((-1, 1), (0, -1))], [((-1, 1), (0, 0)), ((-1, 1), (0, -1)), ((0, 0), (0, -1)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 2, .U1, "stt", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((1, 0), (0, 0)), ((1, 0), (-1, 1))], [((0, 0), (-1, 1)), ((1, 0), (-1, 1)), ((0, 1), (-1, 1))], [((0, 0), (-1, 1)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1))]], .xfail⟩,
  ⟨.C, 2, .U1, "tst", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((0, 0), (0, 1))], [((0, 0), (-1, 1)), ((0, 0), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (-1, 1))], [((0, 0), (-1, 1)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 1))]], .xfail⟩,
  ⟨.C, 2, .U1, "tts", [[((0, 0), (-1, 1)), ((0, 0), (0, 0)), ((0, 0), (0, 1))], [((0, 0), (-1, 1)), ((0, 0), (0, 1)), ((0, 0), (-1, 2))], [((0, 0), (-1, 1)), ((0, 0), (-1, 2)), ((-1, 1), (-1, 2)), ((-1, 1), (-1, 1))]], .xfail⟩,
  ⟨.C, 3, .U0, "stt", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, -1), (-1, 0)), ((-1, -1), (0, 0))], [((-1, 0), (0, 0)), ((-1, -1), (0, 0)), ((0, -1), (0, 0))], [((-1, 0), (0, 0)), ((0, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 3, .U0, "tst", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((-1, 0), (0, 0)), ((-1, 0), (0, -1)), ((0, -1), (0, -1)), ((0, -1), (0, 0))], [((-1, 0), (0, 0)), ((0, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 3, .U0, "tts", [[((-1, 0), (0, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((-1, 0), (0, 0)), ((-1, 0), (0, -1)), ((-1, 0), (1, -1))], [((-1, 0), (0, 0)), ((-1, 0), (1, -1)), ((0, 0), (1, -1)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 3, .U1, "stt", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 1), (-1, 0))], [((0, 0), (-1, 0)), ((0, 1), (-1, 0)), ((-1, 1), (-1, 0))], [((0, 0), (-1, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0))]], .xfail⟩,
  ⟨.C, 3, .U1, "tst", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 0), (-1, 1))], [((0, 0), (-1, 0)), ((0, 0), (-1, 1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, 0))], [((0, 0), (-1, 0)), ((-1, 1), (-1, 0)), ((-1, 0), (-1, 0))]], .xfail⟩,
  ⟨.C, 3, .U1, "tts", [[((0, 0), (-1, 0)), ((0, 0), (0, 0)), ((0, 0), (-1, 1))], [((0, 0), (-1, 0)), ((0, 0), (-1, 1)), ((0, 0), (-2, 1))], [((0, 0), (-1, 0)), ((0, 0), (-2, 1)), ((-1, 0), (-2, 1)), ((-1, 0), (-1, 0))]], .xfail⟩,
  ⟨.C, 4, .U0, "stt", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((1, -2), (0, -1)), ((1, -2), (0, 0))], [((0, -1), (0, 0)), ((1, -2), (0, 0)), ((1, -1), (0, 0))], [((0, -1), (0, 0)), ((1, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 4, .U0, "tst", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, -1), (0, 0)), ((0, -1), (1, -1)), ((1, -1), (1, -1)), ((1, -1), (0, 0))], [((0, -1), (0, 0)), ((1, -1), (0, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 4, .U0, "tts", [[((0, -1), (0, 0)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, -1), (0, 0)), ((0, -1), (1, -1)), ((0, -1), (1, 0))], [((0, -1), (0, 0)), ((0, -1), (1, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 0))]], .good⟩,
  ⟨.C, 4, .U1, "stt", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((-1, 1), (0, 0)), ((-1, 1), (0, -1))], [((0, 0), (0, -1)), ((-1, 1), (0, -1)), ((-1, 0), (0, -1))], [((0, 0), (0, -1)), ((-1, 0), (0, -1)), ((0, -1), (0, -1))]], .xfail⟩,
  ⟨.C, 4, .U1, "tst", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((0, 0), (-1, 0))], [((0, 0), (0, -1)), ((0, 0), (-1, 0)), ((-1, 0), (-1, 0)), ((-1, 0), (0, -1))], [((0, 0), (0, -1)), ((-1, 0), (0, -1)), ((0, -1), (0, -1))]], .bad⟩,
  ⟨.C, 4, .U1, "tts", [[((0, 0), (0, -1)), ((0, 0), (0, 0)), ((0, 0), (-1, 0))], [((0, 0), (0, -1)), ((0, 0), (-1, 0)), ((0, 0), (-1, -1))], [((0, 0), (0, -1)), ((0, 0), (-1, -1)), ((0, -1), (-1, -1)), ((0, -1), (0, -1))]], .bad⟩,
  ⟨.C, 5, .U0, "stt", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((2, -1), (1, -1)), ((2, -1), (0, 0))], [((1, -1), (0, 0)), ((2, -1), (0, 0)), ((1, 0), (0, 0))], [((1, -1), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 5, .U0, "tst", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((1, -1), (0, 0)), ((1, -1), (1, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 0))], [((1, -1), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 5, .U0, "tts", [[((1, -1), (0, 0)), ((1, -1), (1, -1)), ((1, -1), (1, 0))], [((1, -1), (0, 0)), ((1, -1), (1, 0)), ((1, -1), (0, 1))], [((1, -1), (0, 0)), ((1, -1), (0, 1)), ((0, 0), (0, 1)), ((0, 0), (0, 0))]], .xfail⟩,
  ⟨.C, 5, .U1, "stt", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((-1, 0), (0, 0)), ((-1, 0), (1, -1))], [((0, 0), (1, -1)), ((-1, 0), (1, -1)), ((0, -1), (1, -1))], [((0, 0), (1, -1)), ((0, -1), (1, -1)), ((1, -1), (1, -1))]], .good⟩,
  ⟨.C, 5, .U1, "tst", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((0, 0), (0, -1))], [((0, 0), (1, -1)), ((0, 0), (0, -1)), ((0, -1), (0, -1)), ((0, -1), (1, -1))], [((0, 0), (1, -1)), ((0, -1), (1, -1)), ((1, -1), (1, -1))]], .good⟩,
  ⟨.C, 5, .U1, "tts", [[((0, 0), (1, -1)), ((0, 0), (0, 0)), ((0, 0), (0, -1))], [((0, 0), (1, -1)), ((0, 0), (0, -1)), ((0, 0), (1, -2))], [((0, 0), (1, -1)), ((0, 0), (1, -2)), ((1, -1), (1, -2)), ((1, -1), (1, -1))]], .good⟩
]

theorem engineRows_count : engineRows.length = 72 := by decide +kernel

/-- The engine rows for one `(T, u, corner)`, in export order. -/
def engSel (T : Tg) (i : Fin 6) (c : Corner) : List EngRow :=
  engineRows.filter fun r => r.T == T && r.iu == i && r.c == c

/-- Every one of the 72 engine rows is reproduced, in the same order, by the TeX-side generator
and the TeX-side verdict: same filling word, same tile vertex cycles, same verdict. -/
theorem engine_agrees : ∀ T ∈ Ts, ∀ i : Fin 6, ∀ c ∈ corners,
    (fans (U i) c).map word = (engSel T i c).map EngRow.word ∧
    (fans (U i) c).map (fanTiles (U i) c) = (engSel T i c).map EngRow.tiles ∧
    (fans (U i) c).map (fun ch => leanVerdict T (U i) (fanTiles (U i) c ch))
      = (engSel T i c).map EngRow.v := by
  decide +kernel

-- Fidelity printout, three rows: (B, u=(0,1), U0, ·), the bad corner. Engine: bad, bad, x-fail.
#eval (fans (U 1) .U0).map fun ch => (word ch, leanVerdict .B (U 1) (fanTiles (U 1) .U0 ch))

/-! ## Lesions -/

/-- **Lesion A (chirality):** squares turn by `-90°` instead of `+90°`. Predicted to fail clause
(i) first: no chain of 3 tiles closes the sector (turns `60+60-90 = 30 ≠ 210`), so every fan list
is empty — and then `allGood` holds vacuously at both corners, so uniqueness fails too. -/
theorem lesionA_no_fillings : ∀ i : Fin 6, ∀ c ∈ corners, fansLen (-1) 3 (U i) c = [] := by
  decide +kernel

/-- **Lesion B (x-rule dropped):** good′ = across undefined or interior. -/
def goodNoX (T : Tg) (u : V) (fan : List (List P4)) : Bool :=
  (across T u).isNone || interior T u fan

def uniqNoX (T : Tg) (i : Fin 6) : Bool :=
  (corners.filter fun c => (fans (U i) c).any fun ch => goodNoX T (U i) (fanTiles (U i) c ch)).length == 1

/-- Prediction: without the x-rule, uniqueness of the good corner fails exactly at the four
allowed `(T,u)` whose across edge is undefined (`B`: `±(1,-1)`; `C`: `±(1,0)`), and survives at
the four where (S2)'s across edge is defined (`±(0,1)`), where (S2) alone separates the corners. -/
theorem lesionB : ∀ T ∈ Ts, ∀ i : Fin 6, eta T (U i) ≠ 0 →
    (uniqNoX T i = true ↔ (across T (U i)).isSome = true) := by
  decide +kernel

theorem lesionB_nonvacuous : uniqNoX .B 2 = false ∧ uniqNoX .C 0 = false ∧ uniqNoX .B 1 = true := by
  decide +kernel

end Q597Fan

#print axioms Q597Fan.fan_iii
#print axioms Q597Fan.fan_count
#print axioms Q597Fan.engine_agrees
#print axioms Q597Fan.lesionB
