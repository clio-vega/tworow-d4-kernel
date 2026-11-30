/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585ArmDisj

/-!
# Q585 (Arm-disj): Lemma reg (translation equivariance), Lemma apex (Values), Step 3

Paper: `projects/proofs/2026-11-29c2-Q585-ArmDisj.tex`, proof of Lemma `lem:lift` (l.84–88,
"The engine's step on `R ∪ fan` is a rotation about the centre of the hexagon. It commutes with
translation by `b ∈ ℤ⁴`"), Lemma `lem:apex` *Values* part (l.144–155), and §`sec:proof` Step 3.
Internal results only; no external citation.

## What is proved here, and what is not

* **reg (equivariance), general.** `protk` is additive (`protk_add`); hence the ×6-scaled rotation
  about a centre commutes with translation (`rotS_translate`), the corner sum of a translated
  six-corner list is `6b + Σ` (`sum_tr`), and the engine step `stepR cs k R` (rotate `R` by `60k°`
  about the average of the corners `cs`) satisfies `stepR (b+cs) k (b+R) = b + stepR cs k R`
  (`stepR_translate`) whenever `cs` has length 6. Not by enumeration: for all `b`, `cs`, `R`,
  `k`.
* **reg, the discharge.** A `JStep` is a step whose rhombus, hexagon vertices and corners are the
  `b`-translates of a `goodList` configuration and whose next rhombus is the engine step. Its next
  rhombus is `b + R' x` (`JStep.next_eq`), so it satisfies Lemma lift's
  inequalities
  (`JStep.lift_B/C`, no hypothesis left over).
  **Not formalised:** that every step of a journey *is* a `JStep`, i.e. that the journey's
  `(R, fan(v*))` is a translate of a good configuration (c1 Lemma reg via Theorem NS!, Lemma cand,
  Lemma fan (iii)), and that the engine's turning-corner detection and rotation index `k` are
  computed from the translated data the same way (this needs `Phi` linear for `turning`/`invariant`;
  not attempted). The definition `JStep` makes the identification explicit as data.
* **apex, Values.** For every `Ṽ ∈ ℤ⁴`, with `R^B = Ṽ + {0,(w,0),(0,w),(w,w)}`, `w = (-1,1)`, and
  `R^C` the same with `w' = (-1,0)`: `Ṽ ∈ R^B ∩ R^C`, `s Ṽ ≤ s` on `R^B` and `s ≤ s Ṽ` on `R^C`, for
  `s = s₀, s₁` (`apex_values`). **Common-corner part not formalised** (it uses (Hex) and Euler's
  formula); it enters Step 3 as the hypothesis that the two journeys start at `R^B`, `R^C` with the
  same `Ṽ`.
* **Step 3** (`step3`): given a B-journey from `R^B` and a C-journey from `R^C` (per-step lift
  inequalities, e.g. from `JStep`s) and a tile `σ` all of whose vertices lie in a hexagon of each
  (Step 2, by hand), `σ` is neither a unit triangle nor a perpendicular square. Steps 1–2 are
  hypotheses.

## Pre-registered lesions (written before the first build)

* reg-L1 (`lesion_fixed_centre`): rotate about the *untranslated* centre `C6 x` (a fixed point of
  the plane, not one moving with the configuration). Prediction: equivariance fails on every one of
  the 24 configurations for `b = ((1,0),(0,0))` (a rotation by `60k°`, `k ≠ 0`, about a fixed point
  does not commute with a nonzero translation).
* reg-L2 (`lesion_corner_centre`): rotate about the first turning corner instead of the corner
  average. Prediction: equivariance and integrality **survive** (the centre still moves with the
  configuration and is integral; this lesion does not break the reg *argument*), but the image is
  not the engine's `R'` on at least one configuration. LEAN.md predicted "breaks equivariance or
  integrality"; I predict it breaks neither, and record which happens.
* apex-L (`lesion_apex_swap`): swap `w` and `w'`. Prediction: the min = max equality fails for at
  least one of `s₀`, `s₁` (by the paper's table: `s₀` has `-1` on `(w',0)`, so `min_{R^B} s₀ < s₀ Ṽ`
  after the swap).
-/

namespace Q585ArmDisjReg

open Q597G1 Q597Cells Q597Fan Q597FanStep Q585ArmDisj

/-! ## Lemma reg: the rotation commutes with translation -/

theorem rot1_add (P Q : P4) : Q597Hex.rot1 (P + Q) = Q597Hex.rot1 P + Q597Hex.rot1 Q := by
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := P
  obtain ⟨⟨q0, q1⟩, q2, q3⟩ := Q
  simp only [Q597Hex.rot1, Q597Hex.rot60, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem protk_add (k : ℕ) (P Q : P4) :
    Q597Hex.protk k (P + Q) = Q597Hex.protk k P + Q597Hex.protk k Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Q597Hex.protk, ih, rot1_add]

theorem smul4_add (n : ℤ) (P Q : P4) :
    Q597Hex.smul4 n (P + Q) = Q597Hex.smul4 n P + Q597Hex.smul4 n Q := by
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := P
  obtain ⟨⟨q0, q1⟩, q2, q3⟩ := Q
  simp only [Q597Hex.smul4, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- **The ×6-scaled rotation about a centre commutes with translation**: moving the (scaled)
centre by `6b` and the point by `6b` moves the image by `6b`. -/
theorem rotS_translate (b C6 P6 : P4) (k : ℕ) :
    Q597Hex.rotS (Q597Hex.smul4 6 b + C6) k (Q597Hex.smul4 6 b + P6) =
      Q597Hex.smul4 6 b + Q597Hex.rotS C6 k P6 := by
  simp only [Q597Hex.rotS]
  have : Q597Hex.smul4 6 b + P6 - (Q597Hex.smul4 6 b + C6) = P6 - C6 := by abel
  rw [this]; abel

theorem div6_translate (b X : P4) : div6 (Q597Hex.smul4 6 b + X) = b + div6 X := by
  obtain ⟨⟨b0, b1⟩, b2, b3⟩ := b
  obtain ⟨⟨x0, x1⟩, x2, x3⟩ := X
  simp only [div6, Q597Hex.smul4, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- `Σ (b + cᵢ) = |cs|·b + Σ cᵢ`. -/
theorem sum_tr (b : P4) (cs : List P4) :
    (tr b cs).foldr (· + ·) 0 = Q597Hex.smul4 cs.length b + cs.foldr (· + ·) 0 := by
  induction cs with
  | nil =>
    obtain ⟨⟨b0, b1⟩, b2, b3⟩ := b
    simp [tr, Q597Hex.smul4]; rfl
  | cons c cs ih =>
    simp only [tr, List.map_cons, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]
    obtain ⟨⟨b0, b1⟩, b2, b3⟩ := b
    simp only [Q597Hex.smul4]
    ext <;> simp <;> ring

/-- **The engine step** (`migrate.Board.step`, `rotc`): rotate each vertex of `R` by `60k°` about
the average `c` of the corners `cs`, computed as `(6c + ρ^k(6P − 6c)) / 6` with `6c = Σ cs` (six
corners). For `x ∈ goodList`, `stepR (corners6 …) (k x) (Rset x) = R' x` by definition. -/
def stepR (cs : List P4) (k : ℕ) (R : List P4) : List P4 :=
  R.map fun P => div6 (Q597Hex.rotS (cs.foldr (· + ·) 0) k (Q597Hex.smul4 6 P))

theorem stepR_cfg (x : Cfg) :
    stepR (corners6 (cu x) (cc x) (cch x)) (k x) (Rset x) = R' x := by
  unfold stepR R' R'6 C6
  generalize corners6 (cu x) (cc x) (cch x) = cs
  generalize k x = kk
  generalize Rset x = R
  rw [List.map_map]
  rfl

/-- **Lemma reg (equivariance)**: for six corners, the engine step commutes with every
translation `b ∈ ℤ⁴`. -/
theorem stepR_translate (b : P4) (cs : List P4) (hcs : cs.length = 6) (k : ℕ) (R : List P4) :
    stepR (tr b cs) k (tr b R) = tr b (stepR cs k R) := by
  simp only [stepR]
  rw [sum_tr, hcs]
  simp only [tr, List.map_map]
  apply List.map_congr_left
  intro P _
  simp only [Function.comp, smul4_add, Nat.cast_ofNat]
  rw [rotS_translate, div6_translate]

theorem corners6_length : ∀ x ∈ goodList, (corners6 (cu x) (cc x) (cch x)).length = 6 := by
  decide +kernel

/-! ## Lemma reg: discharging the hypothesis of `step_of_translate_B/C` -/

/-- A journey step presented as the `b`-translate of a good configuration: rhombus, hexagon
vertices and turning corners are the translates, the rotation index is the configuration's (S3)
rotation, and the next rhombus is **the engine step on the translated data**. That a journey's
steps have this form is c1 Lemma reg (by hand; see the module docstring). -/
structure JStep where
  x : Cfg
  hx : x ∈ goodList
  b : P4
  R : List P4
  S : List P4
  corners : List P4
  next : List P4
  hR : R = tr b (Rset x)
  hS : S = tr b (Sset x)
  hcorners : corners = tr b (corners6 (cu x) (cc x) (cch x))
  hnext : next = stepR corners (k x) R

theorem JStep.next_eq (J : JStep) : J.next = tr J.b (R' J.x) := by
  rw [J.hnext, J.hcorners, J.hR, stepR_translate _ _ (corners6_length _ J.hx), stepR_cfg]

/-- Non-vacuity: every `b`-translate of every good configuration is a `JStep`. -/
def JStep.ofCfg (x : Cfg) (hx : x ∈ goodList) (b : P4) : JStep :=
  ⟨x, hx, b, tr b (Rset x), tr b (Sset x), tr b (corners6 (cu x) (cc x) (cch x)),
    stepR (tr b (corners6 (cu x) (cc x) (cch x))) (k x) (tr b (Rset x)), rfl, rfl, rfl, rfl⟩

theorem JStep.lift_B (J : JStep) (hB : J.x.1 = .B) (s : P4 → ℤ) (hs : s = s0 ∨ s = s1) :
    (∀ P ∈ J.S, ∃ Q ∈ J.R, s Q ≤ s P) ∧ (∀ P ∈ J.next, ∃ Q ∈ J.R, s Q ≤ s P) := by
  rw [J.next_eq, J.hS, J.hR]; exact step_of_translate_B J.x J.hx hB J.b s hs

theorem JStep.lift_C (J : JStep) (hC : J.x.1 = .C) (s : P4 → ℤ) (hs : s = s0 ∨ s = s1) :
    (∀ P ∈ J.S, ∃ Q ∈ J.R, s P ≤ s Q) ∧ (∀ P ∈ J.next, ∃ Q ∈ J.R, s P ≤ s Q) := by
  rw [J.next_eq, J.hS, J.hR]; exact step_of_translate_C J.x J.hx hC J.b s hs

/-! ## Lemma apex, Values -/

def wB : V := (-1, 1)
def wC : V := (-1, 0)
def rh (w : V) : List P4 := [0, (w, 0), (0, w), (w, w)]

/-- The offset check, `Ṽ = 0`: the paper's table (l.150–153). -/
theorem apex_offsets : ∀ s ∈ [s0, s1],
    (∀ P ∈ rh wB, s 0 ≤ s P) ∧ (∀ P ∈ rh wC, s P ≤ s 0) := by
  decide +kernel

/-- **Lemma apex, Values** (`lem:apex`), for every `Ṽ ∈ ℤ⁴`: `Ṽ` is a corner of both
`R^B = Ṽ + rh w` and `R^C = Ṽ + rh w'`, `s Ṽ` is a lower bound on `R^B` and an upper bound on
`R^C`; hence `min_{R^B} s = s Ṽ = max_{R^C} s`, for `s = s₀, s₁`. -/
theorem apex_values (Vt : P4) (s : P4 → ℤ) (hs : s = s0 ∨ s = s1) :
    Vt ∈ tr Vt (rh wB) ∧ Vt ∈ tr Vt (rh wC) ∧
    (∀ P ∈ tr Vt (rh wB), s Vt ≤ s P) ∧ (∀ P ∈ tr Vt (rh wC), s P ≤ s Vt) := by
  have hadd : ∀ P, s (Vt + P) = s Vt + s P := by
    rcases hs with rfl | rfl
    exacts [s0_tr Vt, s1_tr Vt]
  have h0 : s 0 = 0 := by rcases hs with rfl | rfl <;> rfl
  have hmem : s ∈ [s0, s1] := by rcases hs with rfl | rfl <;> simp
  obtain ⟨hB, hC⟩ := apex_offsets s hmem
  refine ⟨List.mem_map.2 ⟨0, by simp [rh], by simp⟩, List.mem_map.2 ⟨0, by simp [rh], by simp⟩,
    ?_, ?_⟩
  · simp only [tr, List.mem_map]
    rintro _ ⟨P, hP, rfl⟩
    have := hB P hP; rw [hadd]; omega
  · simp only [tr, List.mem_map]
    rintro _ ⟨P, hP, rfl⟩
    have := hC P hP; rw [hadd]; omega

/-! ## Step 3 -/

/-- A tile shape of Lemma const, up to translation: a unit triangle `b + {0, c, ρc}` or a square
`b + {0,(v,0),(v,w),(0,w)}` with `Φ(v,0) ⊥ Φ(0,w)`. -/
def IsTile (σ : List P4) : Prop :=
  (∃ b, ∃ c ∈ dirs, σ = tr b (tri c)) ∨
  (∃ b, ∃ v ∈ unitsV, ∃ w ∈ unitsV, isSquareZ Z1 v w = true ∧ σ = tr b (sq v w))

/-- Lemma const, translated: no tile of either shape has `s₀` and `s₁` both constant. -/
theorem const_tr (σ : List P4) (hσ : IsTile σ) (t0 t1 : ℤ)
    (h0 : ∀ P ∈ σ, s0 P = t0) (h1 : ∀ P ∈ σ, s1 P = t1) : False := by
  have key : ∀ (b : P4) (X : List P4), σ = tr b X → (0 : P4) ∈ X →
      const s0 X = true ∧ const s1 X = true := by
    intro b X hX h0X
    subst hX
    have e0 : ∀ P ∈ X, s0 P = s0 0 := by
      intro P hP
      have a := h0 (b + P) (List.mem_map_of_mem hP)
      have c := h0 (b + 0) (List.mem_map_of_mem h0X)
      rw [s0_tr] at a c; omega
    have e1 : ∀ P ∈ X, s1 P = s1 0 := by
      intro P hP
      have a := h1 (b + P) (List.mem_map_of_mem hP)
      have c := h1 (b + 0) (List.mem_map_of_mem h0X)
      rw [s1_tr] at a c; omega
    simp only [const, List.all_eq_true, beq_iff_eq]
    exact ⟨e0, e1⟩
  rcases hσ with ⟨b, c, hc, rfl⟩ | ⟨b, v, hv, w, hw, hsq, rfl⟩
  · exact lemma_const.1 c hc (key b _ rfl (by simp [Q585ArmDisj.tri]))
  · exact lemma_const.2 v hv w hw hsq (key b _ rfl (by simp [Q585ArmDisj.sq]))

/-- **Step 3** (`sec:proof`). Hypotheses:
* the apex (common-corner part, by hand): both journeys start at rhombi `RB 0 = Ṽ + rh w`,
  `RC 0 = Ṽ + rh w'` sharing the corner `Ṽ`;
* Lemma lift per step for `s₀, s₁` (supplied by `JStep.lift_B/C` when the steps are `JStep`s);
* Steps 1–2 (by hand): the vertices of the tile `σ` lie in the hexagon of B-step `j` and of C-step
  `k`.
Conclusion: `σ` is not a tile, i.e. the situation is contradictory. -/
theorem step3 (Vt : P4) (RB SB RC SC : ℕ → List P4) (nB nC j k : ℕ)
    (hRB0 : RB 0 = tr Vt (rh wB)) (hRC0 : RC 0 = tr Vt (rh wC))
    (hSB : ∀ s, (s = s0 ∨ s = s1) → ∀ i < nB, ∀ P ∈ SB i, ∃ Q ∈ RB i, s Q ≤ s P)
    (hRB : ∀ s, (s = s0 ∨ s = s1) → ∀ i < nB, ∀ P ∈ RB (i + 1), ∃ Q ∈ RB i, s Q ≤ s P)
    (hSC : ∀ s, (s = s0 ∨ s = s1) → ∀ i < nC, ∀ P ∈ SC i, ∃ Q ∈ RC i, s P ≤ s Q)
    (hRC : ∀ s, (s = s0 ∨ s = s1) → ∀ i < nC, ∀ P ∈ RC (i + 1), ∃ Q ∈ RC i, s P ≤ s Q)
    (σ : List P4) (hσ : IsTile σ) (hj : j < nB) (hk : k < nC)
    (hσB : ∀ P ∈ σ, P ∈ SB j) (hσC : ∀ P ∈ σ, P ∈ SC k) : False := by
  have bound : ∀ s, (s = s0 ∨ s = s1) → ∀ P ∈ σ, s P = s Vt := by
    intro s hs P hP
    obtain ⟨-, -, hB, hC⟩ := apex_values Vt s hs
    have lo := (chain_lower s (s Vt) RB SB nB (by rw [hRB0]; exact hB)
      (hSB s hs) (hRB s hs)).2 j hj P (hσB P hP)
    have hi := (chain_upper s (s Vt) RC SC nC (by rw [hRC0]; exact hC)
      (hSC s hs) (hRC s hs)).2 k hk P (hσC P hP)
    exact le_antisymm hi lo
  exact const_tr σ hσ (s0 Vt) (s1 Vt) (bound s0 (.inl rfl)) (bound s1 (.inr rfl))

/-! ## Lesions (predictions in the module docstring) -/

/-- reg-L1: rotating about the fixed (untranslated) centre. -/
def stepFixed (C6 : P4) (k : ℕ) (R : List P4) : List P4 :=
  R.map fun P => div6 (Q597Hex.rotS C6 k (Q597Hex.smul4 6 P))

theorem lesion_fixed_centre : ∀ x ∈ goodList,
    stepFixed (C6 x) (k x) (tr ((1, 0), (0, 0)) (Rset x)) ≠ tr ((1, 0), (0, 0)) (R' x) := by
  decide +kernel

/-- reg-L2: rotating about the first turning corner. -/
def stepCorner (cs : List P4) (k : ℕ) (R : List P4) : List P4 :=
  R.map fun P => Q597Hex.rotS (cs.headD 0) k P

/-- reg-L2 is equivariant (general, any `b`, nonempty corner list): the centre moves with `b`. -/
theorem lesion_corner_equivariant (b c : P4) (cs : List P4) (k : ℕ) (R : List P4) :
    stepCorner (tr b (c :: cs)) k (tr b R) = tr b (stepCorner (c :: cs) k R) := by
  simp only [stepCorner, tr, List.map_cons, List.headD_cons, List.map_map]
  apply List.map_congr_left
  intro P _
  simp only [Function.comp, Q597Hex.rotS]
  have : b + P - (b + c) = P - c := by abel
  rw [this]; abel

/-- reg-L2 is not the engine: its image differs from `R'` on some configuration. -/
theorem lesion_corner_not_engine : ∃ x ∈ goodList,
    stepCorner (corners6 (cu x) (cc x) (cch x)) (k x) (Rset x) ≠ R' x := by
  decide +kernel

/-- apex-L: with `w` and `w'` swapped, the Values equality fails for some `s ∈ {s₀, s₁}`. -/
theorem lesion_apex_swap : ∃ s ∈ [s0, s1],
    ¬ ((∀ P ∈ rh wC, s 0 ≤ s P) ∧ (∀ P ∈ rh wB, s P ≤ s 0)) := by
  decide +kernel

end Q585ArmDisjReg

#print axioms Q585ArmDisjReg.stepR_translate
#print axioms Q585ArmDisjReg.JStep.lift_B
#print axioms Q585ArmDisjReg.JStep.lift_C
#print axioms Q585ArmDisjReg.apex_values
#print axioms Q585ArmDisjReg.step3
#print axioms Q585ArmDisjReg.stepR_cfg
#print axioms Q585ArmDisjReg.JStep.next_eq
#print axioms Q585ArmDisjReg.const_tr
#print axioms Q585ArmDisjReg.lesion_fixed_centre
#print axioms Q585ArmDisjReg.lesion_corner_equivariant
#print axioms Q585ArmDisjReg.lesion_corner_not_engine
#print axioms Q585ArmDisjReg.lesion_apex_swap
