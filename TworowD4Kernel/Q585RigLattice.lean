/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Q585 (RIG-forcing): the lattice kernel — `π : ℤ⁴ → ℝ²` is injective, the families, the types

Paper: `projects/proofs/2026-12-04-Q585-RIG-forcing.tex` — the Setting paragraph (l.31–35), Lemma `lem:Z4`
(l.61–69) and Lemma `lem:types` (l.97–108). Registry: child `Sw-JA-RIG-forcing-lattice-kernel` of
`Sw-JA-RIG-forcing-inhouse` (`q585-ybe-train-vs-commutor.json`).

External source: Purbhoo, *Mosaics and Littlewood–Richardson...*, arXiv:0705.1184, §2.4 (the
engine coordinates and the nests with their frames), §2.5 Lemma 2.6 (the statement the paper
proves in-house). Nothing from Purbhoo is a premise here; this file is the finite/arithmetic
skeleton of the in-house proof.

## Coordinates (paper, Setting)
`(a,b,c,e) ↦ a·u₀ + b·u₆₀ + c·u₃₀ + e·u₉₀`, i.e.
`x = a + b/2 + (√3/2)c`, `y = (√3/2)b + c/2 + e`.

## Results
* `pi_injective` — `π` is injective on `ℤ⁴` (irrational parts give `c, b`; rational parts `a, e`).
* `rho`, `pi_rho` — the integer matrix `ρ(a,b,c,e) = (−e, c+e, a, b)` is rotation by `30°`:
  `π (ρ v) = R (π v)` with `R` the rotation with `cos(π/6) = √3/2`, `sin(π/6) = 1/2`.
* `U k = ρᵏ (1,0,0,0)` — the coordinate vector of `u_{30k}`, `pi_U : π (U k) = Rᵏ (1,0)`;
  `U_table` is the explicit table; `U_family` : `U k` changes only `(a,b)` when `k` is even
  (a `0`-direction) and only `(c,e)` when `k` is odd (a `1`-direction).
* Families (Lemma Z4, second half): `triangle_one_family`, `square_mixed`, `rhombus_mixed`.
* Types (Lemma types): `rhombus_pairs`, `types_alpha_empty` (exactly five), and the lesions
  `types_alpha_allowed` (six: adds `{0,150}`) and `types_wrong_frame_B` (frame `{60,90}` changes
  the list).
-/

namespace Q585RigLattice

open Real

/-! ## 1. Injectivity -/

/-- The `ℤ⁴` of the paper, coordinates `(a,b,c,e)`. -/
abbrev V := ℤ × ℤ × ℤ × ℤ

/-- `π(a,b,c,e) = a u₀ + b u₆₀ + c u₃₀ + e u₉₀` in `ℝ²`. -/
noncomputable def pi (v : V) : ℝ × ℝ :=
  ((v.1 : ℝ) + (v.2.1 : ℝ) / 2 + √3 / 2 * (v.2.2.1 : ℝ),
   √3 / 2 * (v.2.1 : ℝ) + (v.2.2.1 : ℝ) / 2 + (v.2.2.2 : ℝ))

theorem irr3 : Irrational (√3) := by
  simpa using (Nat.prime_three.irrational_sqrt)

/-- `p + q√3 = 0` with `p, q ∈ ℤ` forces `p = q = 0`. -/
theorem int_sqrt3_eq_zero {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * √3 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply irr3
    refine ⟨(-(p : ℚ) / q), ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast; field_simp; linarith

/-- **Lemma Z4 backbone (paper, Setting l.31–33).** `π` is injective on `ℤ⁴`. -/
theorem pi_injective : Function.Injective pi := by
  rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩ h
  simp only [pi, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  -- doubled real part: (2(a-a') + (b-b')) + (c-c')√3 = 0
  have h1 := int_sqrt3_eq_zero (p := 2 * (a - a') + (b - b')) (q := c - c') (by
    push_cast; linear_combination 2 * hx)
  -- doubled imaginary part: ((c-c') + 2(e-e')) + (b-b')√3 = 0
  have h2 := int_sqrt3_eq_zero (p := (c - c') + 2 * (e - e')) (q := b - b') (by
    push_cast; linear_combination 2 * hy)
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  simp only [Prod.mk.injEq]
  omega

/-! ## Rotation by 30° on `ℤ⁴` -/

/-- `ρ` = multiplication by `ζ = e^{iπ/6}`: `u₀↦u₃₀, u₆₀↦u₉₀, u₃₀↦u₆₀, u₉₀↦u₁₂₀ = u₆₀ − u₀`. -/
def rho (v : V) : V := (-v.2.2.2, v.2.2.1 + v.2.2.2, v.1, v.2.1)

/-- Rotation of `ℝ²` by `θ`. -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

theorem pi_rho (v : V) : pi (rho v) = rot (π / 6) (pi v) := by
  obtain ⟨a, b, c, e⟩ := v
  simp only [pi, rho, rot, Real.cos_pi_div_six, Real.sin_pi_div_six, Prod.mk.injEq]
  push_cast
  constructor <;> (ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring)

/-- `U k` = coordinate vector of `u_{30k}`. -/
def U (k : ℕ) : V := rho^[k] (1, 0, 0, 0)

/-- `π (U k)` is the unit vector at angle `k·30°`: it is `(1,0)` rotated `k` times by `π/6`. -/
theorem pi_U (k : ℕ) : pi (U k) = (rot (π / 6))^[k] (1, 0) := by
  induction k with
  | zero => simp [U, pi]
  | succ k ih =>
    rw [U, Function.iterate_succ_apply', ← U, pi_rho, ih, Function.iterate_succ_apply']

/-- The explicit table of the twelve unit vectors, `u₀, u₃₀, …, u₃₃₀`. -/
def table : List V :=
  [(1,0,0,0), (0,0,1,0), (0,1,0,0), (0,0,0,1), (-1,1,0,0), (0,0,-1,1),
   (-1,0,0,0), (0,0,-1,0), (0,-1,0,0), (0,0,0,-1), (1,-1,0,0), (0,0,1,-1)]

theorem U_table : (List.range 12).map U = table := by decide

/-- `ρ¹² = id`: the table closes up (period 12). -/
theorem U_period (k : ℕ) : U (k + 12) = U k := by
  have h12 : ∀ v : V, rho^[12] v = v := by
    rintro ⟨a, b, c, e⟩; simp [rho, Function.iterate_succ_apply']
  simp only [U, Function.iterate_add_apply, h12]

/-- The **family** of a direction `u_{30k}`: `0` for even `k`, `1` for odd `k`. -/
def family (k : ℕ) : ℕ := k % 2

/-- `0`-directions change only `(a,b)` (`p₁ = 0`), `1`-directions change only `(c,e)` (`p₀ = 0`). -/
theorem U_family (k : ℕ) :
    (family k = 0 → (U k).2.2.1 = 0 ∧ (U k).2.2.2 = 0) ∧
    (family k = 1 → (U k).1 = 0 ∧ (U k).2.1 = 0) := by
  have hk : U k = U (k % 12) := by
    conv_lhs => rw [← Nat.mod_add_div k 12]
    generalize k / 12 = q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, U_period, ih]
  have hf : family k = family (k % 12) := by
    simp only [family]; omega
  rw [hk, hf]
  have : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = j at this
  interval_cases j <;> decide

/-! ## 2. Families (Lemma Z4, second half), on `Fin 12` (`k ↔ 30k°`) -/

/-- Family of `t = 30k°`, `k : Fin 12`; well defined since `12` is even. -/
def fam (k : Fin 12) : ℕ := k.val % 2

/-- An equilateral triangle `{t, t+60, t+120}` lies in one family. -/
theorem triangle_one_family : ∀ k : Fin 12, fam (k + 2) = fam k ∧ fam (k + 4) = fam k := by decide

/-- A square `{t, t+90}` is mixed. -/
theorem square_mixed : ∀ k : Fin 12, fam (k + 3) ≠ fam k := by decide

/-- A `30°` rhombus `{t, t±30}` is mixed. -/
theorem rhombus_mixed : ∀ k : Fin 12, fam (k + 1) ≠ fam k ∧ fam (k - 1) ≠ fam k := by decide

/-- `fam` agrees with `family` on the coordinate table. -/
theorem fam_eq_family (k : Fin 12) : fam k = family k.val := rfl

/-! ## 3. Types (Lemma types). Directions mod `180°` are `Fin 6` (`j ↔ 30j°`). -/

/-- Unordered pairs `{i < j}` of directions mod `180°`. -/
def pairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Perpendicular pairs (squares): `90°` apart. -/
def isSq (p : Fin 6 × Fin 6) : Bool := p.2 - p.1 = 3

/-- `30°` apart mod `180°` (rhombi). -/
def isRh (p : Fin 6 × Fin 6) : Bool := p.2 - p.1 = 1 || p.2 - p.1 = 5

/-- Paper: the rhombus pairs are `{0,150},{0,30},{60,30},{60,90},{120,90},{120,150}`. -/
theorem rhombus_pairs :
    pairs.filter (fun p => isRh p) = {(0,5), (0,1), (1,2), (2,3), (3,4), (4,5)} := by decide

/-- Survivors: squares, plus rhombi whose pair is the frame of a permitted (non-empty) nest. -/
def survivors (frames : List (Fin 6 × Fin 6)) : Finset (Fin 6 × Fin 6) :=
  pairs.filter (fun p => isSq p || (isRh p && frames.contains p))

/-- Nest frames mod `180°`: `A = {0,150} = (0,5)`, `B = {60,30} = (1,2)`, `C = {120,90} = (3,4)`
(paper l.33: `A:(u₀,u₁₅₀)`, `B:(u₂₄₀,u₃₀)`, `C:(u₁₂₀,u₂₇₀)`). -/
def frameA : Fin 6 × Fin 6 := (0, 5)
def frameB : Fin 6 × Fin 6 := (1, 2)
def frameC : Fin 6 × Fin 6 := (3, 4)

/-- **Lemma types.** With `α = ∅` (nest `A` forbidden) exactly five types survive:
`u₀×u₉₀, u₆₀×u₁₅₀, u₁₂₀×u₃₀` (squares), `u₆₀×u₃₀` (nest B), `u₁₂₀×u₉₀` (nest C). -/
theorem types_alpha_empty :
    survivors [frameB, frameC] = {(0,3), (2,5), (1,4), (1,2), (3,4)} := by decide

theorem types_alpha_empty_card : (survivors [frameB, frameC]).card = 5 := by decide

/-- The three squares are exactly the perpendicular pairs. -/
theorem squares : pairs.filter (fun p => isSq p) = {(0,3), (1,4), (2,5)} := by decide

/-! ### Lesions (tabulated, non-void) -/

/-- Lesion 1: allowing nest `A` adds `{0,150}`, giving six types. -/
theorem types_alpha_allowed :
    survivors [frameA, frameB, frameC] = {(0,3), (2,5), (1,4), (1,2), (3,4), (0,5)} := by decide

theorem types_alpha_allowed_card : (survivors [frameA, frameB, frameC]).card = 6 := by decide

/-- Lesion 2: a wrong frame for `B` (`{60,90} = (2,3)`) changes the list. -/
theorem types_wrong_frame_B :
    survivors [(2, 3), frameC] = {(0,3), (2,5), (1,4), (2,3), (3,4)} ∧
    survivors [(2, 3), frameC] ≠ survivors [frameB, frameC] := by decide

/-! ## 4. Lemma counts: coefficient comparison (paper l.87–94)

The shoelace evaluation `area(H) = (√3/4)(d²+m²) + (3/2)dm` is taken as a **hypothesis** (the paper
checks it symbolically, §comp); so is the tile-area sum (triangle `√3/4`, square `1`, rhombus `1/2`).
What is formalised is the step "comparing the coefficients of `√3` (irrational) gives the count". -/

/-- **Lemma counts.** If `area = (√3/4)(d²+m²) + (3/2)dm` and also
`area = (√3/4)(N₀+N₁) + N_sq + N_rh/2`, then `N₀ + N₁ = d² + m²` (and `2N_sq + N_rh = 3dm`). -/
theorem counts (d m N0 N1 Nsq Nrh : ℕ) (area : ℝ)
    (hH : area = √3 / 4 * ((d : ℝ) ^ 2 + (m : ℝ) ^ 2) + 3 / 2 * (d : ℝ) * m)
    (hT : area = √3 / 4 * ((N0 : ℝ) + N1) + Nsq + (Nrh : ℝ) / 2) :
    N0 + N1 = d ^ 2 + m ^ 2 ∧ 2 * Nsq + Nrh = 3 * d * m := by
  have h := int_sqrt3_eq_zero (p := 4 * Nsq + 2 * Nrh - 6 * d * m)
    (q := (N0 : ℤ) + N1 - d ^ 2 - m ^ 2) (by push_cast; linear_combination 4 * hH - 4 * hT)
  obtain ⟨h1, h2⟩ := h
  constructor <;> zify <;> linarith

/-- Lesion (the irrationality is load-bearing): replace `√3` by the rational `2`. For `d = m = 1`
the hexagon "area" is `(2/4)·2 + 3/2 = 5/2`, and the tile data `N₀+N₁ = 0, N_sq = 2, N_rh = 1`
gives the same value `0 + 2 + 1/2`, yet `0 ≠ d²+m² = 2`: the coefficient comparison is unavailable. -/
theorem counts_lesion_rational :
    (2 : ℚ) / 4 * (1 + 1) + 3 / 2 * 1 * 1 = 2 / 4 * (0 : ℚ) + 2 + (1 : ℚ) / 2 ∧ (0 : ℕ) ≠ 1 ^ 2 + 1 ^ 2 := by
  norm_num

end Q585RigLattice
