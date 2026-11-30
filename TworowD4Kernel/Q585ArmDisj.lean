/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q597FanStep

/-!
# Q585 (Arm-disj): Lemma lift (the 24-row table) and Lemma const, in the kernel

Paper: `projects/proofs/2026-11-29c2-Q585-ArmDisj.tex`, Lemma `lem:lift` (l.74–124, Table
`tab:lift`) and Lemma `lem:const` (l.157–166). Python:
`proofs/code-1129c2-Q585-ArmDisj/liftlocal.py`
and `sqcheck.py`. Internal results only; no external citation.

**The 24 configurations are generated in Lean** (`Q597FanStep.goodList`: allowed `(T,u)`, the
fillings of `Q597Fan.fans` generated from the hand rule of Lemma fan (i), kept when
`Q597Fan.good` holds). Nothing is imported from Python. `liftlocal.py`'s output enters only as a
fidelity check (`table_agrees`: the "extra vertices" column, 24 rows).

Setting (paper §2). Points of `ℤ⁴` are `P = (P₀,P₁ | P₂,P₃)` = `((P₀,P₁),(P₂,P₃))`;
`s₀(P) = P₀+P₁` (`k_B` of the `Λ₀` part), `s₁(P) = P₃` (`-k_C` of the `Λ₁` part).
For a configuration, `R = {0, U₀, U₀+U₁, U₁}` (`Q597Fan.Rv`), `V(S)` = the vertices of the tiles of
`S = R ∪ fan`, and `R'` = image of `R` under the rotation `ρ^k` that (S3) picks (`Q597FanStep.rots`,
unique by `fan_iv`) about the centre `c` = average of the six turning corners. This is the engine's
`Board.step` (`code-1112c2-Q585/migrate.py`, `rotc`), computed exactly with coordinates scaled by
`6` (`Q597Hex.rotS`). `R'_integral` checks the scaled images are divisible by `6`.

The inequality `min_X s ≥ min_R s` is stated as `∀ P ∈ X, ∃ Q ∈ R, s Q ≤ s P` (equivalent for
finite non-empty sets), and dually for `max`. Linearity of `s` makes the check translation
invariant (paper, proof of Lemma lift), so the `b = 0` representatives suffice; `s_translate`
records the one-line fact used.

## Pre-registered lesions (written before the first build)

* L1 (`lesion_planeKB`): replace `s₀` by the plane height `k_B ∘ ψ = P₀+P₁+P₂+P₃`. Prediction:
  (B) still holds 12/12, (C) fails on exactly 2 of the 12 C-rows (liftlocal.py: "plane k_B, C upper
  10/12"), the plane null of c1.
* L2 (`lesion_swap`): swap the senses (use max/≤ for B and min/≥ for C). Prediction: fails for
  both `s₀` and `s₁` on some row of each target.
* L3 (`lesion_const90`): Lemma const with the `Λ₁` embedding turned by `+60°`, which puts
  `φ(1,-1,0,0)` and `φ(0,0,1,0)` at `90°`. Prediction: the triangle half is unaffected (it does not
  use `φ`), the square half fails, witnessed by `v = (1,-1)`, `w = (1,0)`.
-/

namespace Q585ArmDisj

open Q597G1 Q597Cells Q597Fan Q597FanStep

/-! ## The two lift heights -/

def s0 (P : P4) : ℤ := P.1.1 + P.1.2
def s1 (P : P4) : ℤ := P.2.2
/-- Lesion L1: the plane height `k_B ∘ ψ`. -/
def kBplane (P : P4) : ℤ := P.1.1 + P.1.2 + P.2.1 + P.2.2
/-- Control: the plane height `b ∘ ψ = -k_C ∘ ψ`. -/
def bplane (P : P4) : ℤ := P.1.2 + P.2.2

/-- Translation invariance of the inequalities: every height here is additive. -/
theorem s_translate (b P : P4) : s0 (b + P) = s0 b + s0 P ∧ s1 (b + P) = s1 b + s1 P := by
  obtain ⟨⟨b0, b1⟩, b2, b3⟩ := b
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := P
  exact ⟨show b0 + p0 + (b1 + p1) = b0 + b1 + (p0 + p1) by ring, rfl⟩

/-! ## The configuration data (generated) -/

abbrev Cfg := Tg × Fin 6 × Corner × List Step

def cu (x : Cfg) : V := U x.2.1
def cc (x : Cfg) : Corner := x.2.2.1
def cch (x : Cfg) : List Step := x.2.2.2

def Rset (x : Cfg) : List P4 := Rv (cu x)
def Sset (x : Cfg) : List P4 := Rv (cu x) ++ (fanTiles (cu x) (cc x) (cch x)).flatten

/-- `6c`, the sum of the six turning corners. -/
def C6 (x : Cfg) : P4 := (corners6 (cu x) (cc x) (cch x)).foldr (· + ·) 0

def k (x : Cfg) : ℕ := ((rots true x.1 (cu x) (cc x) (cch x)).head?).getD 0

/-- `6·R'`: `6·(c + ρ^k(P − c)) = 6c + ρ^k(6P − 6c)`. -/
def R'6 (x : Cfg) : List P4 := (Rset x).map fun P => Q597Hex.rotS (C6 x) (k x) (Q597Hex.smul4 6 P)

def div6 (P : P4) : P4 := ((P.1.1 / 6, P.1.2 / 6), (P.2.1 / 6, P.2.2 / 6))
def dvd6 (P : P4) : Bool := P.1.1 % 6 == 0 && P.1.2 % 6 == 0 && P.2.1 % 6 == 0 && P.2.2 % 6 == 0

def R' (x : Cfg) : List P4 := (R'6 x).map div6

/-! ## The inequalities -/

/-- `min_X s ≥ min_R s`. -/
def lowerOK (s : P4 → ℤ) (R X : List P4) : Bool := X.all fun P => R.any fun Q => s Q ≤ s P
/-- `max_X s ≤ max_R s`. -/
def upperOK (s : P4 → ℤ) (R X : List P4) : Bool := X.all fun P => R.any fun Q => s P ≤ s Q

/-- The clause of Lemma lift for one configuration and one height. `swap = true` is lesion L2. -/
def liftOK (swap : Bool) (s : P4 → ℤ) (x : Cfg) : Bool :=
  let lower := (x.1 == .B) != swap
  if lower then lowerOK s (Rset x) (Sset x) && lowerOK s (Rset x) (R' x)
  else upperOK s (Rset x) (Sset x) && upperOK s (Rset x) (R' x)

/-! ## Sanity of the generated data -/

/-- 24 configurations, 12 per target; (S3) gives exactly one rotation on each (`fan_iv`), so `k`
is that rotation. -/
theorem cfg_count : goodList.length = 24 ∧ (goodList.filter (·.1 == .B)).length = 12 ∧
    ∀ x ∈ goodList, (rots true x.1 (cu x) (cc x) (cch x)).length = 1 := by
  decide +kernel

/-- `R'` has integral vertices (the rotation about the rational centre lands in `ℤ⁴`), and it is
the rhombus `R' = R'₀ + {0, (u',0), (0,u'), (u',u')}` up to the gash sign: its four vertices,
less the first, are `(u',0)`, `(u',u')`, `(0,u')` for `u' = ±newClass`. -/
theorem R'_integral : ∀ x ∈ goodList, (R'6 x).all dvd6 = true := by
  decide +kernel

theorem R'_shape : ∀ x ∈ goodList, ∃ σ ∈ [(1 : ℤ), -1],
    let u' := σ • newClass (cu x) (k x)
    ((R' x).map fun P => P - (R' x).headD 0).toFinset =
      ({0, (u', 0), (u', u'), (0, u')} : Finset P4) := by
  decide +kernel

/-! ## Lemma lift -/

/-- **Lemma lift** (`lem:lift`, the 24 rows of Table `tab:lift`). For each of the 24 good
configurations, generated in Lean, and each `s ∈ {s₀, s₁}`: if the target is `B`,
`min_{V(S)} s ≥ min_R s` and `min_{R'} s ≥ min_R s`; if it is `C`, `max_{V(S)} s ≤ max_R s` and
`max_{R'} s ≤ max_R s`. -/
theorem lemma_lift : ∀ x ∈ goodList, liftOK false s0 x = true ∧ liftOK false s1 x = true := by
  decide +kernel

/-- The same with the inequalities unfolded, per target. -/
theorem lemma_lift_B : ∀ x ∈ goodList, x.1 = .B → ∀ s ∈ [s0, s1],
    (∀ P ∈ Sset x, ∃ Q ∈ Rset x, s Q ≤ s P) ∧ (∀ P ∈ R' x, ∃ Q ∈ Rset x, s Q ≤ s P) := by
  intro x hx hB s hs
  have h := lemma_lift x hx
  have hs' : liftOK false s x = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  simp only [liftOK, hB, lowerOK] at hs'
  simp only [beq_self_eq_true, Bool.bne_false, if_true, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at hs'
  exact hs'

theorem lemma_lift_C : ∀ x ∈ goodList, x.1 = .C → ∀ s ∈ [s0, s1],
    (∀ P ∈ Sset x, ∃ Q ∈ Rset x, s P ≤ s Q) ∧ (∀ P ∈ R' x, ∃ Q ∈ Rset x, s P ≤ s Q) := by
  intro x hx hC s hs
  have h := lemma_lift x hx
  have hs' : liftOK false s x = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  have hCB : (Tg.C == Tg.B) = false := rfl
  simp only [liftOK, hC, hCB, upperOK, Bool.bne_false, Bool.false_eq_true, if_false,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hs'
  exact hs'

/-! ## Fidelity: liftlocal.py's "extra-verts" column (vertices of `S` outside `R`) -/

/-- `liftlocal.py` (`liftlocal.out`), per row in its order: target, `u`, corner, word, and the
sorted list of hexagon vertices not in `R`. Fidelity only; no theorem above uses it. -/
def pyExtra : List (Tg × V × Corner × String × List P4) := [
  (.B, (0, 1), .U1, "stt", [((1, -1), (0, 0)), ((1, -1), (0, 1)), ((1, 0), (0, 1))]),
  (.B, (0, 1), .U1, "tst", [((0, 0), (1, 0)), ((1, 0), (0, 1)), ((1, 0), (1, 0))]),
  (.B, (0, 1), .U1, "tts", [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 1))]),
  (.B, (-1, 1), .U1, "stt", [((0, 1), (-1, 1)), ((1, 0), (-1, 1)), ((1, 0), (0, 0))]),
  (.B, (-1, 1), .U1, "tst", [((0, 0), (0, 1)), ((0, 1), (-1, 1)), ((0, 1), (0, 1))]),
  (.B, (-1, 1), .U1, "tts", [((-1, 1), (-1, 2)), ((0, 0), (-1, 2)), ((0, 0), (0, 1))]),
  (.B, (0, -1), .U0, "stt", [((1, -2), (0, -1)), ((1, -2), (0, 0)), ((1, -1), (0, 0))]),
  (.B, (0, -1), .U0, "tst", [((0, -1), (1, -1)), ((1, -1), (0, 0)), ((1, -1), (1, -1))]),
  (.B, (0, -1), .U0, "tts", [((0, -1), (1, -1)), ((0, -1), (1, 0)), ((0, 0), (1, 0))]),
  (.B, (1, -1), .U0, "stt", [((1, 0), (0, 0)), ((2, -1), (0, 0)), ((2, -1), (1, -1))]),
  (.B, (1, -1), .U0, "tst", [((1, -1), (1, 0)), ((1, 0), (0, 0)), ((1, 0), (1, 0))]),
  (.B, (1, -1), .U0, "tts", [((0, 0), (0, 1)), ((1, -1), (0, 1)), ((1, -1), (1, 0))]),
  (.C, (1, 0), .U1, "stt", [((0, -1), (0, 0)), ((0, -1), (1, 0)), ((1, -1), (1, 0))]),
  (.C, (1, 0), .U1, "tst", [((0, 0), (1, -1)), ((1, -1), (1, -1)), ((1, -1), (1, 0))]),
  (.C, (1, 0), .U1, "tts", [((0, 0), (1, -1)), ((0, 0), (2, -1)), ((1, 0), (2, -1))]),
  (.C, (0, 1), .U1, "stt", [((1, -1), (0, 0)), ((1, -1), (0, 1)), ((1, 0), (0, 1))]),
  (.C, (0, 1), .U1, "tst", [((0, 0), (1, 0)), ((1, 0), (0, 1)), ((1, 0), (1, 0))]),
  (.C, (0, 1), .U1, "tts", [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 1))]),
  (.C, (-1, 0), .U0, "stt", [((-1, -1), (-1, 0)), ((-1, -1), (0, 0)), ((0, -1), (0, 0))]),
  (.C, (-1, 0), .U0, "tst", [((-1, 0), (0, -1)), ((0, -1), (0, -1)), ((0, -1), (0, 0))]),
  (.C, (-1, 0), .U0, "tts", [((-1, 0), (0, -1)), ((-1, 0), (1, -1)), ((0, 0), (1, -1))]),
  (.C, (0, -1), .U0, "stt", [((1, -2), (0, -1)), ((1, -2), (0, 0)), ((1, -1), (0, 0))]),
  (.C, (0, -1), .U0, "tst", [((0, -1), (1, -1)), ((1, -1), (0, 0)), ((1, -1), (1, -1))]),
  (.C, (0, -1), .U0, "tts", [((0, -1), (1, -1)), ((0, -1), (1, 0)), ((0, 0), (1, 0))])]

def extra (x : Cfg) : Finset P4 := (Sset x).toFinset \ (Rset x).toFinset

/-- Row count and row-by-row agreement with liftlocal.py: same `(T, u, corner, word)` in the
same order, and the same set of new hexagon vertices. -/
theorem table_agrees : goodList.length = pyExtra.length ∧
    (List.zip goodList pyExtra).all (fun (x, r) =>
      x.1 == r.1 && cu x == r.2.1 && cc x == r.2.2.1 && word (cch x) == r.2.2.2.1 &&
      decide (extra x = r.2.2.2.2.toFinset)) = true := by
  decide +kernel

/-! ## Lemma const -/

def tri (c : P4) : List P4 := [0, c, rot1 c]
def sq (v w : V) : List P4 := [0, (v, 0), (v, w), (0, w)]

def const (s : P4 → ℤ) (X : List P4) : Bool := X.all fun P => s P == s 0

def unitsV : List V := (List.finRange 6).map U

/-- **Lemma const** (`lem:const`), the general form via the `ℤ[√3]` normalisation of Lemma 36
(not merely the three side-pairs of the fan squares). Up to translation (`s_translate`):

* every unit triangle tile `{0, c, ρc}` with `c` one of the 12 unit vectors of `Λ₀ ∪ Λ₁` (a triangle
  keeps its lattice and turns by `60°`, `Q597Fan.tileStepS`; the two orientations are the choices
  `c` and `ρc` of first edge) has `s₀` or `s₁` non-constant;
* every square `{0, (v,0), (v,w), (0,w)}` with `v, w` unit and `Φ(v,0) ⊥ Φ(0,w)` exactly in
  `ℤ[√3]` (`isSquareZ Z1`, equal to real orthogonality by `Q597Cells.isSquareZ_real`) has `s₀` or
  `s₁` non-constant. -/
theorem lemma_const :
    (∀ c ∈ dirs, ¬ (const s0 (tri c) = true ∧ const s1 (tri c) = true)) ∧
    (∀ v ∈ unitsV, ∀ w ∈ unitsV, isSquareZ Z1 v w = true →
      ¬ (const s0 (sq v w) = true ∧ const s1 (sq v w) = true)) := by
  decide +kernel

/-- The squares are exactly the `Λ₀/Λ₁` pairs at `90°` and there are 12 of them (non-vacuity). -/
theorem squares_count :
    ((unitsV.flatMap fun v => unitsV.map (v, ·)).filter fun p =>
      isSquareZ Z1 p.1 p.2).length = 12 := by
  decide +kernel

/-- The fan squares of the 24 configurations (sqcheck.py's pairs `{u₁,D}`, `{u₂,u₁}`, `{D,u₂}` up
to sign) are among the squares of `lemma_const`: each square fan tile is `b + sq v w` or a
relabelling, with `Φ(v,0) ⊥ Φ(0,w)`. Checked: every fan square has one `Λ₀` side and one `Λ₁`
side, and they are perpendicular. -/
theorem fan_squares_perp : ∀ x ∈ goodList, ∀ st ∈ cch x, st.1 = .s →
    ((st.2.1.2 = 0 ∧ st.2.2.1 = 0 ∧ isSquareZ Z1 st.2.1.1 st.2.2.2 = true) ∨
     (st.2.1.1 = 0 ∧ st.2.2.2 = 0 ∧ isSquareZ Z1 st.2.2.1 st.2.1.2 = true)) := by
  decide +kernel

/-! ## Lesions (predictions in the module docstring) -/

/-- L1: plane `k_B` in place of `s₀`. (B) survives; (C) fails on exactly two rows. -/
theorem lesion_planeKB :
    (∀ x ∈ goodList, x.1 = .B → liftOK false kBplane x = true) ∧
    (goodList.filter fun x => x.1 == .C && !liftOK false kBplane x).length = 2 := by
  decide +kernel

/-- Control (paper Remark mech): plane `b` fails on exactly two B-rows. -/
theorem control_planeB :
    (goodList.filter fun x => x.1 == .B && !liftOK false bplane x).length = 2 := by
  decide +kernel

/-- L2: senses swapped. Fails for each height on some B-row and some C-row. -/
theorem lesion_swap : ∀ s ∈ [s0, s1], ∀ T ∈ Ts,
    ∃ x ∈ goodList, x.1 = T ∧ liftOK true s x = false := by
  decide +kernel

/-- `Λ₁` embedding turned by `+60°` (and scaled by 2, which does not affect angles):
`(√3 − i)(1 + i√3) = 2√3 + 2i`. -/
def Z1rot : Pt := cmul Z1 (⟨1, 0⟩, ⟨0, 1⟩)

/-- L3: with the wrong embedding the square half of Lemma const fails, at `v = (1,-1)`,
`w = (1,0)`; the triangle half does not mention `Φ` and is unchanged. -/
theorem lesion_const90 :
    Z1rot = ((⟨0, 2⟩, ⟨2, 0⟩) : Pt) ∧
    isSquareZ Z1rot (1, -1) (1, 0) = true ∧
    const s0 (sq (1, -1) (1, 0)) = true ∧ const s1 (sq (1, -1) (1, 0)) = true ∧
    isSquareZ Z1 (1, -1) (1, 0) = false := by
  decide +kernel

/-! ## Stretch: the chaining along a journey (paper, Lemma lift "Consequently", used in Step 3)

The journey's per-step configuration being a `b`-translate of one of the 24 is Lemma reg of the
c1 tex (by hand, not formalised here). Given that, `step_of_translate_B/C` turn the table into the
per-step hypotheses, and `chain_lower/upper` is the induction along the journey. -/

def tr (b : P4) (X : List P4) : List P4 := X.map (b + ·)

theorem s0_tr (b P : P4) : s0 (b + P) = s0 b + s0 P := (s_translate b P).1
theorem s1_tr (b P : P4) : s1 (b + P) = s1 b + s1 P := (s_translate b P).2

/-- A `b`-translate of a B-configuration satisfies the (B) inequalities, for `s₀` and `s₁`. -/
theorem step_of_translate_B (x : Cfg) (hx : x ∈ goodList) (hB : x.1 = .B) (b : P4)
    (s : P4 → ℤ) (hs : s = s0 ∨ s = s1) :
    (∀ P ∈ tr b (Sset x), ∃ Q ∈ tr b (Rset x), s Q ≤ s P) ∧
    (∀ P ∈ tr b (R' x), ∃ Q ∈ tr b (Rset x), s Q ≤ s P) := by
  have hadd : ∀ P, s (b + P) = s b + s P := by
    rcases hs with rfl | rfl
    exacts [s0_tr b, s1_tr b]
  have hmem : s ∈ [s0, s1] := by rcases hs with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := lemma_lift_B x hx hB s hmem
  simp only [tr, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hle⟩ := h1 P hP
    exact ⟨b + Q, ⟨Q, hQ, rfl⟩, by rw [hadd, hadd]; omega⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hle⟩ := h2 P hP
    exact ⟨b + Q, ⟨Q, hQ, rfl⟩, by rw [hadd, hadd]; omega⟩

theorem step_of_translate_C (x : Cfg) (hx : x ∈ goodList) (hC : x.1 = .C) (b : P4)
    (s : P4 → ℤ) (hs : s = s0 ∨ s = s1) :
    (∀ P ∈ tr b (Sset x), ∃ Q ∈ tr b (Rset x), s P ≤ s Q) ∧
    (∀ P ∈ tr b (R' x), ∃ Q ∈ tr b (Rset x), s P ≤ s Q) := by
  have hadd : ∀ P, s (b + P) = s b + s P := by
    rcases hs with rfl | rfl
    exacts [s0_tr b, s1_tr b]
  have hmem : s ∈ [s0, s1] := by rcases hs with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := lemma_lift_C x hx hC s hmem
  simp only [tr, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hle⟩ := h1 P hP
    exact ⟨b + Q, ⟨Q, hQ, rfl⟩, by rw [hadd, hadd]; omega⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, hle⟩ := h2 P hP
    exact ⟨b + Q, ⟨Q, hQ, rfl⟩, by rw [hadd, hadd]; omega⟩

/-- **Chaining, (B).** Steps `0, …, n-1` with rhombi `R i` (`R (i+1)` the rhombus after step `i`)
and hexagons `S i`. If `t ≤ s` on `R 0` and every step satisfies the (B) inequalities, then
`t ≤ s` on every rhombus `R i` (`i ≤ n`) and on every vertex of every hexagon `S i` (`i < n`):
every tile removed at or after the step with rhombus `R 0` has all vertices at `s ≥ t`. -/
theorem chain_lower (s : P4 → ℤ) (t : ℤ) (R S : ℕ → List P4) (n : ℕ)
    (h0 : ∀ Q ∈ R 0, t ≤ s Q)
    (hS : ∀ i < n, ∀ P ∈ S i, ∃ Q ∈ R i, s Q ≤ s P)
    (hR : ∀ i < n, ∀ P ∈ R (i + 1), ∃ Q ∈ R i, s Q ≤ s P) :
    (∀ i ≤ n, ∀ Q ∈ R i, t ≤ s Q) ∧ (∀ i < n, ∀ P ∈ S i, t ≤ s P) := by
  have hRall : ∀ i ≤ n, ∀ Q ∈ R i, t ≤ s Q := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi P hP
      obtain ⟨Q, hQ, hle⟩ := hR i (by omega) P hP
      exact le_trans (ih (by omega) Q hQ) hle
  refine ⟨hRall, fun i hi P hP => ?_⟩
  obtain ⟨Q, hQ, hle⟩ := hS i hi P hP
  exact le_trans (hRall i (by omega) Q hQ) hle

/-- **Chaining, (C)**: the dual, with `≥ s` replaced by `≤ s`. -/
theorem chain_upper (s : P4 → ℤ) (t : ℤ) (R S : ℕ → List P4) (n : ℕ)
    (h0 : ∀ Q ∈ R 0, s Q ≤ t)
    (hS : ∀ i < n, ∀ P ∈ S i, ∃ Q ∈ R i, s P ≤ s Q)
    (hR : ∀ i < n, ∀ P ∈ R (i + 1), ∃ Q ∈ R i, s P ≤ s Q) :
    (∀ i ≤ n, ∀ Q ∈ R i, s Q ≤ t) ∧ (∀ i < n, ∀ P ∈ S i, s P ≤ t) := by
  have := chain_lower (fun P => -s P) (-t) R S n
    (fun Q hQ => by simpa using h0 Q hQ)
    (fun i hi P hP => by obtain ⟨Q, hQ, h⟩ := hS i hi P hP; exact ⟨Q, hQ, by simpa using h⟩)
    (fun i hi P hP => by obtain ⟨Q, hQ, h⟩ := hR i hi P hP; exact ⟨Q, hQ, by simpa using h⟩)
  exact ⟨fun i hi Q hQ => by simpa using this.1 i hi Q hQ,
    fun i hi P hP => by simpa using this.2 i hi P hP⟩

/-- **Step 3's squeeze**, abstractly: a finite vertex set on which `t ≤ s` (it is removed by a
B-step) and `s ≤ t` (removed by a C-step), for both heights, has `s₀` and `s₁` constant; so by
`lemma_const` it is no triangle and no square tile. -/
theorem squeeze (X : List P4) (t0 t1 : ℤ)
    (hB0 : ∀ P ∈ X, t0 ≤ s0 P) (hC0 : ∀ P ∈ X, s0 P ≤ t0)
    (hB1 : ∀ P ∈ X, t1 ≤ s1 P) (hC1 : ∀ P ∈ X, s1 P ≤ t1) :
    (∀ P ∈ X, s0 P = t0) ∧ (∀ P ∈ X, s1 P = t1) :=
  ⟨fun P hP => le_antisymm (hC0 P hP) (hB0 P hP), fun P hP => le_antisymm (hC1 P hP) (hB1 P hP)⟩

end Q585ArmDisj

#print axioms Q585ArmDisj.lemma_lift
#print axioms Q585ArmDisj.lemma_lift_B
#print axioms Q585ArmDisj.lemma_lift_C
#print axioms Q585ArmDisj.lemma_const
#print axioms Q585ArmDisj.table_agrees
#print axioms Q585ArmDisj.chain_lower
#print axioms Q585ArmDisj.chain_upper
#print axioms Q585ArmDisj.step_of_translate_B
#print axioms Q585ArmDisj.step_of_translate_C
