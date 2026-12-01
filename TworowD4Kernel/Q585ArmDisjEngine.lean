/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585ArmDisjReg

/-!
# Q585 (Arm-disj): the engine's step on a translated configuration is a `JStep`

Paper: `projects/proofs/2026-11-29c2-Q585-ArmDisj.tex`, Lemma `lem:lift` proof (Lemma reg). The
item comes from the "Not covered" list of `proofs/2026-11-30c2-lean-Q585-ArmDisj-reg-apex.md`, item 1:
push `Phi` linearity through `turning` / `invariant` / `s3crit`. Internal; no external citation.

* `turning_tr`, `bdry_tr`, `bnbrs_tr`, `walk_tr`, `bcyc_tr`, `corners_tr`: the engine's corner
  detection (`turning ∘ bcyc ∘ bdry`) commutes with every translation `b ∈ ℤ⁴`. General.
* `invariant_tr`: the type test (180°/120° about the corner average) is translation-invariant for
  six corners (`Phi_add` + one ring identity `query_tr`). General.
* `s3crit` reads only `(T, u, k)`, which are position-free (direction `d_T`, edge vectors of `R`).
  So it needs no lemma. That `u` is read off the translated `R` as a *difference* is by definition
  of the class, not proved here.
* `engK_tr`, `JStep.ofEngine`, `engStep_tr`: on every good configuration and every `b`, the engine
  run on the translated tiles yields a `JStep`, with next rhombus `tr b (R' x)`.

**Where this stops.** It shows that the engine applied to a *translate of a good configuration*
steps as a `JStep`. It does **not** show that every hexagon met along a journey *is* such a
translate. That is Thm NS! + Lemma cand + Lemma fan(iii) (uniqueness of the good candidate), which
sit by hand in the paper. Fan (iii) is lean-verified only on the generated list (`Q597FanStep`).
Lesions are at the end.
-/

namespace Q585ArmDisjEngine
open Q597G1 Q597Cells Q597Fan Q597FanStep Q585ArmDisj Q585ArmDisjReg

theorem sub_tr (b p v : P4) : (b + v) - (b + p) = v - p := by
  abel

theorem turning_tr (b : P4) (cyc : List P4) : turning (tr b cyc) = tr b (turning cyc) := by
  simp only [turning, tr, List.length_map, ← List.map_rotate, List.zip_map, List.filterMap_map,
    List.map_filterMap]
  apply List.filterMap_congr
  rintro ⟨p, v, n⟩ _
  simp only [Function.comp, Prod.map, sub_tr]
  split <;> simp

theorem Z3_eq {x y : Z3} (h1 : x.re = y.re) (h2 : x.ir = y.ir) : x = y := by
  cases x; cases y; simp_all

theorem Pt_eq {p q : Pt} (h1 : p.1.re = q.1.re) (h2 : p.1.ir = q.1.ir) (h3 : p.2.re = q.2.re)
    (h4 : p.2.ir = q.2.ir) : p = q :=
  Prod.ext (Z3_eq h1 h2) (Z3_eq h3 h4)

theorem Pt_add_left_cancel {t x y : Pt} (h : t + x = t + y) : x = y := by
  have h1 := congrArg (fun p : Pt => p.1.re) h
  have h2 := congrArg (fun p : Pt => p.1.ir) h
  have h3 := congrArg (fun p : Pt => p.2.re) h
  have h4 := congrArg (fun p : Pt => p.2.ir) h
  simp only [Prod.fst_add, Prod.snd_add, Z3.add_re, Z3.add_ir] at h1 h2 h3 h4
  exact Pt_eq (by omega) (by omega) (by omega) (by omega)

theorem contains_translate (t x : Pt) (L : List Pt) :
    (L.map (t + ·)).contains (t + x) = L.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨a, ha, hax⟩
    rwa [← Pt_add_left_cancel hax]
  · exact fun h => ⟨x, h, rfl⟩

theorem zmul_add (n : ℤ) (p q : Pt) : zmul n (p + q) = zmul n p + zmul n q := by
  apply Pt_eq <;> simp [zmul] <;> ring

/-- The (S3)-centre identity: translating all six corners by `b` translates the query point
`2S + w(6Φ(P) − S)` by `12Φ(b)`, where `S` moves by `6Φ(b)`. Pure ring identity in `ℤ[√3]²`. -/
theorem query_tr (w B X S : Pt) :
    zmul 2 (S + (B + B + B + B + B + B)) + cmul w (zmul 6 (B + X) - (S + (B + B + B + B + B + B)))
      = zmul 12 B + (zmul 2 S + cmul w (zmul 6 X - S)) := by
  apply Pt_eq <;> simp [zmul, cmul] <;> ring

/-- **`invariant` is translation-invariant** (six corners). The engine's type test
(`typeA`/`typeB`, hence the (S3) rotation list `rots`) gives the same answer on translated corners. -/
theorem invariant_tr (w : Pt) (b : P4) (cs : List P4) (h6 : cs.length = 6) :
    invariant w (tr b cs) = invariant w cs := by
  match cs, h6 with
  | [c1, c2, c3, c4, c5, c6], _ =>
    have hS : ((tr b [c1, c2, c3, c4, c5, c6]).map Phi).foldr (· + ·) 0
        = ([c1, c2, c3, c4, c5, c6].map Phi).foldr (· + ·) 0
          + (Phi b + Phi b + Phi b + Phi b + Phi b + Phi b) := by
      simp only [tr, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Q597Hex.Phi_add]
      apply Pt_eq <;> simp <;> ring
    unfold invariant
    simp only [hS]
    have himg : (tr b [c1, c2, c3, c4, c5, c6]).map (fun P => zmul 12 (Phi P))
        = ([c1, c2, c3, c4, c5, c6].map (fun P => zmul 12 (Phi P))).map (zmul 12 (Phi b) + ·) := by
      simp only [tr, List.map_cons, List.map_nil, Q597Hex.Phi_add, zmul_add]
    rw [himg]
    simp only [tr, List.all_map]
    apply List.all_congr rfl
    intro P
    simp only [Function.comp_apply, Q597Hex.Phi_add]
    rw [query_tr, contains_translate]

/-! ## The boundary pipeline commutes with translation -/

/-- Translate an edge. -/
def trE (b : P4) (e : P4 × P4) : P4 × P4 := (b + e.1, b + e.2)

theorem cedges_tr (b : P4) (c : List P4) : Q597Hex.cedges (tr b c) = (Q597Hex.cedges c).map (trE b) := by
  simp only [Q597Hex.cedges, tr, ← List.map_rotate, List.zip_map]
  rfl

theorem sameEdge_tr (b : P4) (e f : P4 × P4) :
    Q597Hex.sameEdge (trE b e) (trE b f) = Q597Hex.sameEdge e f := by
  have key : ∀ x y : P4, (b + x == b + y) = (x == y) := by
    intro x y; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
  simp only [Q597Hex.sameEdge, trE, key]

theorem bdry_tr (b : P4) (tiles : List (List P4)) :
    Q597Hex.bdry (tiles.map (tr b)) = (Q597Hex.bdry tiles).map (trE b) := by
  simp only [Q597Hex.bdry, List.flatMap_map, cedges_tr, ← List.map_flatMap, List.filter_map,
    List.countP_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_def, sameEdge_tr]

theorem bnbrs_tr (b : P4) (E : List (P4 × P4)) (v : P4) :
    bnbrs (E.map (trE b)) (b + v) = (bnbrs E v).map (b + ·) := by
  simp only [bnbrs, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro e _
  simp only [Function.comp_apply, trE, add_right_inj]
  split_ifs <;> simp

theorem walk_tr (b : P4) (E : List (P4 × P4)) :
    ∀ n p c, Q597FanStep.walk (E.map (trE b)) n (b + p) (b + c) = tr b (Q597FanStep.walk E n p c)
  | 0, _, _ => by simp [Q597FanStep.walk, tr]
  | n + 1, p, c => by
    have hf : (bnbrs (E.map (trE b)) (b + c)).filter (· ≠ b + p)
        = ((bnbrs E c).filter (· ≠ p)).map (b + ·) := by
      rw [bnbrs_tr, List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp
    rw [Q597FanStep.walk, Q597FanStep.walk, hf, tr, List.map_cons]
    congr 1
    rcases List.filter (fun x => decide (x ≠ p)) (bnbrs E c) with _ | ⟨nx, _ | ⟨_, _⟩⟩
    · rfl
    · exact walk_tr b E n c nx
    · rfl

theorem bcyc_tr (b : P4) (E : List (P4 × P4)) : bcyc (E.map (trE b)) = tr b (bcyc E) := by
  cases E with
  | nil => simp [bcyc, tr]
  | cons e E =>
    rw [List.map_cons]
    simp only [bcyc]
    rw [← List.map_cons, List.length_map]
    exact walk_tr b (e :: E) _ e.1 e.2

/-- **Engine corners commute with translation.** The engine's turning corners of a translated
tile set are the translates of the turning corners. -/
theorem corners_tr (b : P4) (tiles : List (List P4)) :
    turning (bcyc (Q597Hex.bdry (tiles.map (tr b))))
      = tr b (turning (bcyc (Q597Hex.bdry tiles))) := by
  rw [bdry_tr, bcyc_tr, turning_tr]

/-! ## The engine run on positioned tiles, and `JStep` -/

/-- The engine's turning corners, computed from a positioned tile list. -/
def engCorners (tiles : List (List P4)) : List P4 := turning (bcyc (Q597Hex.bdry tiles))

/-- The engine's (S3) rotation index, computed from positioned tiles. The type test reads the
positioned corners. `s3crit` reads only the class data `T` (the direction `d_T`) and `u` (the
edge vectors of `R`). Both are differences of positions, so they carry no position. -/
def engK (T : Tg) (u : V) (tiles : List (List P4)) : ℕ :=
  ((if invariant W180 (engCorners tiles) then [3] else [2, 4].filter fun k => s3crit T u k).head?).getD 0

/-- The engine step on positioned data: rotate `R` about the corner average by `60°·engK`. -/
def engStep (T : Tg) (u : V) (tiles : List (List P4)) (R : List P4) : List P4 :=
  stepR (engCorners tiles) (engK T u tiles) R

theorem engCorners_cfg (x : Cfg) : engCorners (Htiles (cu x) (cc x) (cch x)) = corners6 (cu x) (cc x) (cch x) := rfl

theorem engK_cfg (x : Cfg) : engK x.1 (cu x) (Htiles (cu x) (cc x) (cch x)) = k x := by
  rfl

/-- Corners of the translated hexagon. -/
theorem engCorners_tr (x : Cfg) (b : P4) :
    engCorners ((Htiles (cu x) (cc x) (cch x)).map (tr b)) = tr b (corners6 (cu x) (cc x) (cch x)) :=
  corners_tr b _

/-- **The rotation index is computed identically from translated data** (good configurations). -/
theorem engK_tr (x : Cfg) (hx : x ∈ goodList) (b : P4) :
    engK x.1 (cu x) ((Htiles (cu x) (cc x) (cch x)).map (tr b)) = k x := by
  rw [← engK_cfg]
  unfold engK
  rw [engCorners_tr, engCorners_cfg, invariant_tr _ _ _ (corners6_length x hx)]

/-- **Every engine step on a translated good configuration is a `JStep`.** The engine reads the
translated tiles, computes its own corners (`turning ∘ bcyc ∘ bdry`) and its own (S3) index, and
steps the translated rhombus. That step is a `JStep` with the same `b`. So its `next` is
`tr b (R' x)` by `JStep.next_eq`. -/
def JStep.ofEngine (x : Cfg) (hx : x ∈ goodList) (b : P4) : JStep :=
  ⟨x, hx, b, tr b (Rset x), tr b (Sset x),
    engCorners ((Htiles (cu x) (cc x) (cch x)).map (tr b)),
    engStep x.1 (cu x) ((Htiles (cu x) (cc x) (cch x)).map (tr b)) (tr b (Rset x)),
    rfl, rfl, engCorners_tr x b, by rw [engStep, engK_tr x hx]⟩

theorem engStep_tr (x : Cfg) (hx : x ∈ goodList) (b : P4) :
    engStep x.1 (cu x) ((Htiles (cu x) (cc x) (cch x)).map (tr b)) (tr b (Rset x)) = tr b (R' x) :=
  (JStep.ofEngine x hx b).next_eq

/-! ## Lesions (pre-registered)

**Void lesion, recorded.** A type test about the *origin* (`invariantOrigin`) is false on every
good configuration and on every lattice translate. All 24 type-test centres `c` have
`6c ≢ 0 (mod 6)`, so `c ∉ ℤ⁴` and no translate is centred at `0`. On ℤ⁴ data it is therefore
vacuously translation-invariant and cannot serve as a lesion. `lesion_origin_void` records this.

**Live lesion.** Pin the centre at configuration 0's own `S = ΣΦ(corner)`. The test then says
`true` on that configuration and `false` on its translate by `e₁`, while the engine's
`invariant` says `true` on both (`invariant_tr`). So translation-invariance of the type test is
a property of reading the centre *from the corners*, which is what `invariant` does. -/

def invariantOrigin (w : Pt) (cs : List P4) : Bool :=
  let img := cs.map fun P => zmul 2 (Phi P)
  cs.all fun P => img.contains (cmul w (Phi P))

theorem lesion_origin_void : ∀ x ∈ goodList,
    dvd6 (C6 x) = false ∧ invariantOrigin W180 (corners6 (cu x) (cc x) (cch x)) = false := by
  decide +kernel

def invariantFixed (S0 w : Pt) (cs : List P4) : Bool :=
  let img := cs.map fun P => zmul 12 (Phi P)
  cs.all fun P => img.contains (zmul 2 S0 + cmul w (zmul 6 (Phi P) - S0))

def e1 : P4 := ((1, 0), (0, 0))

theorem lesion_invariant_fixed :
    ∃ x ∈ goodList,
      let cs := corners6 (cu x) (cc x) (cch x)
      let S0 : Pt := (cs.map Phi).foldr (· + ·) 0
      invariantFixed S0 W180 cs = true ∧ invariantFixed S0 W180 (tr e1 cs) = false ∧
      invariant W180 cs = true ∧ invariant W180 (tr e1 cs) = true := by
  refine ⟨goodList[0], List.getElem_mem _, ?_⟩
  decide +kernel

end Q585ArmDisjEngine
