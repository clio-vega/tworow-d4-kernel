/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RigLattice

/-!
# Q585 (RIG-forcing): Lemma counts without the shoelace and tile-area hypotheses

Paper: `projects/proofs/2026-12-04-Q585-RIG-forcing.tex`, Lemma `lem:area` ("counts", l.87–94); the
six vertices of `H` are given in the Setting paragraph, l.41–42:
`A = 0`, `A' = d u₀`, `B' = m u₁₅₀`, `B = B' + d u₆₀`, `C' = B + m u₃₀`, `C = C' + d u₃₀₀ = d u₀ + m u₉₀`.
Registry: child `Sw-JA-RIG-forcing-lattice-kernel` of `Sw-JA-RIG-forcing-inhouse`
(`q585-ybe-train-vs-commutor.json`).

External source: Purbhoo, arXiv:0705.1184, §2.4 (the hexagon and nests), §2.5 Lemma 2.6. Nothing
from Purbhoo is a premise here.

## In `ℤ⁴` coordinates `(a,b,c,e)` (table `U_table`: `u₀=(1,0,0,0)`, `u₆₀=(0,1,0,0)`,
`u₃₀=(0,0,1,0)`, `u₉₀=(0,0,0,1)`, `u₁₅₀=(0,0,-1,1)`, `u₃₀₀=(1,-1,0,0)`)
`A=(0,0,0,0)`, `A'=(d,0,0,0)`, `B'=(0,0,-m,m)`, `B=(0,d,-m,m)`, `C'=(0,d,0,m)`, `C=(d,0,0,m)`.

## Results
* `shoelace_H` — the shoelace formula on the paper's order `A'AB'BC'C` gives
  `−((√3/4)(d²+m²) + (3/2)dm)`: that order is **clockwise**. `shoelace_Hccw`: the reversed order,
  rotated to start at `A` (`A A' C C' B B'`, `Hccw_reverse`), gives `+((√3/4)(d²+m²) + (3/2)dm)` (this is the paper's `hH`).
* `shoelace_lesion_swap` — swapping the adjacent vertices `A, A'` changes the value at `d = m = 1`
  (`√3/2 + 3/4 ≠ √3/2 + 3/2`).
* `triArea_eq` — every unit triangle `{u_t, u_{t+60}}` (all twelve `t`) has area `√3/4`.
* `parArea_survivor` — every parallelogram type of `types_alpha_empty` has area `1` (square) or
  `1/2` (rhombus); `parArea_pairs` the five values one by one.
* `counts'` — Lemma counts with **one** hypothesis, `area_additivity`:
  shoelace(H) = Σ triangle areas + Σ parallelogram areas. Conclusion: the number of triangles is
  `d² + m²` and `2·#squares + #rhombi = 3dm`. Measure additivity over a tiling is **not**
  formalised; it is exactly that hypothesis.
-/

namespace Q585RigLattice

open Real

/-! ## 1. The shoelace formula -/

/-- `det(p, q) = p.x q.y − p.y q.x`. -/
def det2 (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- Shoelace: `½ Σ det(vᵢ, vᵢ₊₁)` cyclically. Positive for counter-clockwise polygons. -/
noncomputable def shoelace (l : List (ℝ × ℝ)) : ℝ :=
  (1 / 2) * ((l.zip (l.rotate 1)).map (fun pq => det2 pq.1 pq.2)).sum

/-- The hexagon in the **paper's** order `A' A B' B C' C` (l.41), as `ℤ⁴` vectors. -/
def Hpaper (d m : ℕ) : List V :=
  [((d : ℤ), 0, 0, 0), (0, 0, 0, 0), (0, 0, -(m : ℤ), m), (0, d, -(m : ℤ), m),
   (0, d, 0, m), (d, 0, 0, m)]

/-- The hexagon in counter-clockwise order `A A' C C' B B'`: the paper's order reversed
(`C C' B B' A A'`) and rotated to start at `A`. -/
def Hccw (d m : ℕ) : List V :=
  [(0, 0, 0, 0), ((d : ℤ), 0, 0, 0), (d, 0, 0, m), (0, d, 0, m),
   (0, d, -(m : ℤ), m), (0, 0, -(m : ℤ), m)]

theorem Hccw_reverse (d m : ℕ) : Hccw d m = ((Hpaper d m).reverse).rotate 4 := by
  simp [Hccw, Hpaper, List.rotate_cons_succ]

/-- The vertices are the paper's constructions from the unit-vector table. -/
theorem H_vertices (d m : ℕ) :
    let A' : V := (d : ℤ) • U 0
    let B' : V := (m : ℤ) • U 5
    let B : V := B' + (d : ℤ) • U 2
    let C' : V := B + (m : ℤ) • U 1
    let C : V := C' + (d : ℤ) • U 10
    Hpaper d m = [A', 0, B', B, C', C] ∧ C = (d : ℤ) • U 0 + (m : ℤ) • U 3 := by
  have h0 : U 0 = (1, 0, 0, 0) := by decide
  have h1 : U 1 = (0, 0, 1, 0) := by decide
  have h2 : U 2 = (0, 1, 0, 0) := by decide
  have h3 : U 3 = (0, 0, 0, 1) := by decide
  have h5 : U 5 = (0, 0, -1, 1) := by decide
  have h10 : U 10 = (1, -1, 0, 0) := by decide
  intro A' B' B C' C
  simp only [A', B', B, C', C, h0, h1, h2, h3, h5, h10, Hpaper]
  refine ⟨?_, ?_⟩
  · simp only [List.cons.injEq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    norm_num
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    norm_num

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- **Shoelace, paper order (clockwise):** the value is minus the area. -/
theorem shoelace_H (d m : ℕ) :
    shoelace ((Hpaper d m).map pi) = -(√3 / 4 * ((d : ℝ) ^ 2 + (m : ℝ) ^ 2) + 3 / 2 * (d : ℝ) * m) := by
  simp only [shoelace, Hpaper, List.map, List.rotate_cons_succ, List.rotate_zero,
    List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil,
    det2, pi, List.cons_append, List.nil_append]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- **Shoelace (hH), counter-clockwise order:** `area(H) = (√3/4)(d²+m²) + (3/2)dm`. -/
theorem shoelace_Hccw (d m : ℕ) :
    shoelace ((Hccw d m).map pi) = √3 / 4 * ((d : ℝ) ^ 2 + (m : ℝ) ^ 2) + 3 / 2 * (d : ℝ) * m := by
  simp only [shoelace, Hccw, List.map, List.rotate_cons_succ, List.rotate_zero,
    List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil,
    det2, pi, List.cons_append, List.nil_append]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- **Lesion:** swap the adjacent vertices `A, A'` of the ccw order. At `d = m = 1` the value is
`√3/2 + 3/4`, not `√3/2 + 3/2`. -/
theorem shoelace_lesion_swap :
    shoelace (([((1:ℤ), 0, 0, 0), (0, 0, 0, 0),
        (1, 0, 0, 1), (0, 1, 0, 1), (0, 1, -1, 1), (0, 0, -1, 1)] : List V).map pi) = √3 / 2 + 3 / 4 ∧
    √3 / 2 + 3 / 4 ≠ √3 / 4 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) + 3 / 2 * (1 : ℝ) * 1 := by
  refine ⟨?_, ?_⟩
  · simp only [shoelace, List.map, List.cons_append,
      List.nil_append, List.rotate_cons_succ, List.rotate_zero, List.zip_cons_cons,
      List.zip_nil_right, List.sum_cons, List.sum_nil, det2, pi]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  · intro h; linarith

/-! ## 2. Per-tile areas -/

/-- Area of the unit triangle spanned by `u_{30k}` and `u_{30(k+2)}` (`60°` apart). -/
noncomputable def triArea (k : ℕ) : ℝ := |det2 (pi (U k)) (pi (U (k + 2)))| / 2

/-- Area of the parallelogram of type `p` (directions `30·p.1°`, `30·p.2°`). -/
noncomputable def parArea (p : Fin 6 × Fin 6) : ℝ := |det2 (pi (U p.1.val)) (pi (U p.2.val))|

theorem U_mod (k : ℕ) : U k = U (k % 12) := by
  conv_lhs => rw [← Nat.mod_add_div k 12]
  generalize k / 12 = q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, U_period, ih]

/-- **Triangles.** Every unit triangle (all twelve orientations) has area `√3/4`. -/
theorem triArea_eq (k : ℕ) : triArea k = √3 / 4 := by
  have hk : triArea k = triArea (k % 12) := by
    simp only [triArea]; rw [U_mod k, U_mod (k + 2), U_mod (k % 12 + 2)]
    congr 5; omega
  rw [hk]
  have : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = j at this
  have hs : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  interval_cases j <;>
  · simp only [triArea, show U 0 = (1, 0, 0, 0) from by decide, show U 1 = (0, 0, 1, 0) from by decide,
      show U 2 = (0, 1, 0, 0) from by decide, show U 3 = (0, 0, 0, 1) from by decide,
      show U 4 = (-1, 1, 0, 0) from by decide, show U 5 = (0, 0, -1, 1) from by decide,
      show U 6 = (-1, 0, 0, 0) from by decide, show U 7 = (0, 0, -1, 0) from by decide,
      show U 8 = (0, -1, 0, 0) from by decide, show U 9 = (0, 0, 0, -1) from by decide,
      show U 10 = (1, -1, 0, 0) from by decide, show U 11 = (0, 0, 1, -1) from by decide,
      show U 12 = (1, 0, 0, 0) from by decide, show U 13 = (0, 0, 1, 0) from by decide,
      det2, pi]
    push_cast
    ring_nf
    rw [abs_of_nonneg (by positivity)]
    ring

/-- **Parallelograms, one by one** (the five types of `types_alpha_empty`). -/
theorem parArea_pairs :
    parArea (0, 3) = 1 ∧ parArea (2, 5) = 1 ∧ parArea (1, 4) = 1 ∧
    parArea (1, 2) = 1 / 2 ∧ parArea (3, 4) = 1 / 2 := by
  have h0 : U 0 = (1, 0, 0, 0) := by decide
  have h1 : U 1 = (0, 0, 1, 0) := by decide
  have h2 : U 2 = (0, 1, 0, 0) := by decide
  have h3 : U 3 = (0, 0, 0, 1) := by decide
  have h4 : U 4 = (-1, 1, 0, 0) := by decide
  have h5 : U 5 = (0, 0, -1, 1) := by decide
  simp only [parArea, Fin.val_zero, Fin.val_one, Fin.val_two, det2, pi]
  simp only [show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl, h0, h1, h2, h3, h4, h5]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

/-- **Parallelograms.** Every type surviving `α = ∅` has area `1` if a square, `1/2` if a rhombus. -/
theorem parArea_survivor (p : Fin 6 × Fin 6) (hp : p ∈ survivors [frameB, frameC]) :
    parArea p = if isSq p then 1 else 1 / 2 := by
  rw [types_alpha_empty] at hp
  obtain ⟨a, b, c, d, e⟩ := parArea_pairs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp_all [isSq]

/-! ## 3. Lemma counts with only area additivity as a hypothesis -/

theorem sum_triArea (T : List ℕ) : (T.map triArea).sum = √3 / 4 * T.length := by
  induction T with
  | nil => simp
  | cons k T ih => simp [ih, triArea_eq]; ring

theorem sum_parArea (P : List (Fin 6 × Fin 6)) (hP : ∀ p ∈ P, p ∈ survivors [frameB, frameC]) :
    (P.map parArea).sum =
      (P.countP (fun p => isSq p) : ℝ) + (P.countP (fun p => !isSq p) : ℝ) / 2 := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hp := parArea_survivor p (hP p (by simp))
    have ih' := ih (fun q hq => hP q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, ih', List.countP_cons, hp]
    cases isSq p <;> simp <;> ring

/-- **Lemma counts (paper l.87–94), hypothesis-reduced.** A tiling of `H` is recorded by its
triangles `T` (triangle `k` has edges `u_{30k}, u_{30(k+2)}`) and its parallelograms `P` (types);
`α = ∅` means every type lies in `survivors [frameB, frameC]` (Lemma types). The single hypothesis
`area_additivity` says the area of `H` (shoelace, ccw) is the sum of the tile areas.
Then `#T = d² + m²` and `2·#squares + #rhombi = 3dm`. -/
theorem counts' (d m : ℕ) (T : List ℕ) (P : List (Fin 6 × Fin 6))
    (hP : ∀ p ∈ P, p ∈ survivors [frameB, frameC])
    (area_additivity :
      shoelace ((Hccw d m).map pi) = (T.map triArea).sum + (P.map parArea).sum) :
    T.length = d ^ 2 + m ^ 2 ∧
      2 * P.countP (fun p => isSq p) + P.countP (fun p => !isSq p) = 3 * d * m := by
  rw [shoelace_Hccw, sum_triArea, sum_parArea P hP] at area_additivity
  -- reuse `counts` (the √3-coefficient comparison) with `N₀ := #T`, `N₁ := 0`; the 0/1 split of
  -- the triangles is not needed for the count `N₀ + N₁ = #T`.
  have h := counts d m T.length 0 (P.countP (fun p => isSq p)) (P.countP (fun p => !isSq p))
    (shoelace ((Hccw d m).map pi)) (shoelace_Hccw d m) (by
      rw [shoelace_Hccw, area_additivity]; push_cast; ring)
  simpa using h

end Q585RigLattice
