/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602Interleave

/-!
# The jeu-de-taquin slide as a *construction*, and `lem:remove`

Formalisation of `§One slide` and Lemma `lem:remove` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex` (l.220-230 for
the slide rule, l.296-318 for `lem:remove`), whose purpose is to **discharge the
hypothesis `hβ`** of `TworowD4Kernel.Interleave.udkp_iff_rec_of_slide_of_tab`.

Context: Katayama-Kakei / Iwao Theorem 2.1, `arXiv:1803.06251` §2.1 l.170
(definition of `W`), l.200-204 (the equation), `= J. Integrable Syst.` **3**
(2018) xyy011.  No English source proves that theorem; the proof formalised here
is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-slide-removes-corner`.

## Why this file is a construction and not a proof

`udkp_iff_rec_of_slide_of_tab` takes `S : SlideData` and the tableau `(w, A)` as
**independent** arguments, and its own docstring names the consequence: nothing
forces the hole path of `S` to be the hole path of a slide *on* `A`.  So `hβ` is
not merely unproved there, it is **false in general** — choose any `S` whose path
is unrelated to `A`.

The fix is to stop supplying `S` and start *deriving* it.  This file builds the
hole path from `(w, A)` and an inside corner `p₀` by iterating the slide rule of
`§One slide`, and proves the four fields of `SlideData` for the result.  After
that, `S` is a function of `(w, A, p₀)` and `hβ` becomes a statement that can be
true.

## The budget, stated honestly

The slide rule stops when both neighbours of the current cell leave `ν`.  Finding
that index is a search, and `Nat.find` is not kernel-reducible (so `decide` would
get stuck — the standing constraint in this development).  Instead the search
takes an explicit **budget** `N`: `pathLen w A p₀ N` is the number of steps taken
in at most `N` attempts, by structural recursion on `N`, hence computable.

This is not a weakening: `IsPath` holds for **every** budget (§`SlideData` below),
and `Complete` records that the budget was large enough — at which point
`pathLen` is independent of it (`pathLen_eq_of_complete`).

Existence of a sufficient budget is **not** automatic: `Q602Budget.exists_complete`
proves `∃ N, Complete w A p₀ N` only under the row-finiteness hypothesis
`hR : ∀ r, R ≤ r → w r = 0` (`ν` has at most `R` rows), and that hypothesis is
**necessary** — `Q602Budget.lesion_hR_necessary` refutes the same statement with
`hR` weakened to boundedness of the row widths (witness `w ≡ 5`, `p₀ = (1,0)`,
where the slide never stops).  Boundedness of the widths alone does not suffice.
The fixture exhibits a sufficient `N` by `decide`, and `Q602Budget.complete_of_rows`
supplies one in general from `hR`.
-/

namespace TworowD4Kernel.Remove

open TworowD4Kernel.PrefixLemma TworowD4Kernel.Interleave

/-! ### The slide rule of `§One slide` -/

/-- One step of the slide, from `§One slide` l.222-226 verbatim.

For `x = (r,c)` put `D = A(r+1,c)` and `R = A(r,c+1)`, each read as `+∞` when its
cell is outside `ν` (i.e. when `c ≥ w (r+1)`, resp. `c+1 ≥ w r`).  If both are
`+∞` the slide stops (`none`).  Otherwise the step is *down* to `(r+1,c)` when
`D ≤ R` and *right* to `(r,c+1)` when `R < D`.

The two one-sided cases are the `+∞` conventions made explicit: if only `D` is
finite then `D ≤ R = +∞`, a down step; if only `R` is finite then `R < D = +∞`, a
right step.  **Ties go down** — this is the tie-break whose necessity is the
Remark after `lem:corner` (l.288-294). -/
def stepCell (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.2 < w (x.1 + 1) then
    if x.2 + 1 < w x.1 then
      if A (x.1 + 1) x.2 ≤ A x.1 (x.2 + 1) then some (x.1 + 1, x.2)
      else some (x.1, x.2 + 1)
    else some (x.1 + 1, x.2)
  else
    if x.2 + 1 < w x.1 then some (x.1, x.2 + 1) else none

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

/-- Every step is *down* or *right*: the step rule produces no other cell.  This
is the only property of `stepCell` that `IsPath` needs. -/
theorem stepCell_eq (x q : ℕ × ℕ) (h : stepCell w A x = some q) :
    q = (x.1 + 1, x.2) ∨ q = (x.1, x.2 + 1) := by
  unfold stepCell at h
  split_ifs at h <;> simp_all

/-- A step lands inside `ν`: the target cell of a step is a cell of `ν`.  (Used to
know that the path's entries are genuine entries of `A`.) -/
theorem stepCell_mem (x q : ℕ × ℕ) (h : stepCell w A x = some q) : q.2 < w q.1 := by
  have key : (q = (x.1 + 1, x.2) ∧ x.2 < w (x.1 + 1))
      ∨ (q = (x.1, x.2 + 1) ∧ x.2 + 1 < w x.1) := by
    unfold stepCell at h
    split_ifs at h with h1 h2 h3 h4 <;>
      first
        | (refine Or.inl ⟨(Option.some_inj.mp h).symm, ?_⟩; omega)
        | (refine Or.inr ⟨(Option.some_inj.mp h).symm, ?_⟩; omega)
        | simp at h
  rcases key with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;> simpa using hh

/-! ### The hole path, by iteration -/

/-- `pathIter w A p₀ s` is the `s`-th cell `p_s` of the hole path.  Once the slide
stops the cell is repeated, so the function is total; `pathLen` below records
where the repetition starts. -/
def pathIter (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p₀
  | s + 1 => (stepCell w A (pathIter w A p₀ s)).getD (pathIter w A p₀ s)

/-- `pathLen w A p₀ N` is the number of slide steps taken within a budget of `N`
attempts — i.e. `min N L`, where `L` is the true length of the hole path.  By
structural recursion on `N`, hence kernel-reducible. -/
def pathLen (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (stepCell w A (pathIter w A p₀ (pathLen w A p₀ n))).isSome then
        pathLen w A p₀ n + 1
      else pathLen w A p₀ n

variable (p₀ : ℕ × ℕ)

/-- Within the counted prefix, every step really was taken: for `s < pathLen N`
the slide rule returns a cell at `p_s`.  (Induction on the budget.) -/
theorem isSome_of_lt_pathLen (N : ℕ) :
    ∀ s, s < pathLen w A p₀ N → (stepCell w A (pathIter w A p₀ s)).isSome = true := by
  induction N with
  | zero => intro s hs; simp [pathLen] at hs
  | succ n ih =>
      intro s hs
      rw [pathLen] at hs
      split_ifs at hs with h
      · rcases Nat.lt_or_ge s (pathLen w A p₀ n) with hlt | hge
        · exact ih s hlt
        · obtain rfl : s = pathLen w A p₀ n := by omega
          exact h
      · exact ih s hs

/-- **The hole path is a down-or-right lattice path**, for *every* budget.  This
is `SlideData.path`. -/
theorem isPath_pathIter (N : ℕ) : IsPath (pathIter w A p₀) (pathLen w A p₀ N) := by
  intro s hs
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (isSome_of_lt_pathLen p₀ N s hs)
  have hstep : pathIter w A p₀ (s + 1) = q := by rw [pathIter, hq]; rfl
  rw [hstep]
  exact stepCell_eq _ _ hq

/-! ### The budget was large enough -/

/-- `Complete w A p₀ N`: the budget `N` sufficed — the slide has already stopped at
step `pathLen w A p₀ N`, i.e. both neighbours of that cell are outside `ν`.  This
is "if both are `+∞` the slide stops, `L = s`" of `§One slide` l.225. -/
def Complete (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ) : Prop :=
  stepCell w A (pathIter w A p₀ (pathLen w A p₀ N)) = none

/-- **Once the budget suffices, the answer no longer depends on it.**  So
`pathLen w A p₀ N` is the genuine path length `L` of `§One slide`, not an
artefact of the search bound. -/
theorem pathLen_eq_of_complete {N : ℕ} (h : Complete w A p₀ N) :
    ∀ M, N ≤ M → pathLen w A p₀ M = pathLen w A p₀ N := by
  intro M hM
  induction M with
  | zero => obtain rfl : N = 0 := by omega
            rfl
  | succ n ih =>
      rcases Nat.lt_or_ge n N with hlt | hge
      · obtain rfl : N = n + 1 := by omega
        rfl
      · have hn : pathLen w A p₀ n = pathLen w A p₀ N := ih hge
        rw [pathLen, hn, h]
        simp

/-- The path cell at `L` repeats forever: beyond a complete budget the iteration
is constant.  (Recorded because it is what makes `p_L` well defined.) -/
theorem pathIter_stationary {N : ℕ} (h : Complete w A p₀ N) :
    pathIter w A p₀ (pathLen w A p₀ N + 1) = pathIter w A p₀ (pathLen w A p₀ N) := by
  rw [pathIter, h]; rfl

/-! ### The derived `SlideData`: `S` is now a function of `(w, A, p₀)` -/

/-- **The hole path of the slide on `(w, A)` from the inside corner `p₀`, packaged
as a `SlideData`.**

This is the whole point of the file.  In `Interleave.udkp_iff_rec_of_slide_of_tab`
the arguments `S : SlideData` and `(w, A)` are independent, so `hβ` there relates
two unrelated objects and is false in general.  Here `S` is *constructed* from
`(w, A, p₀)` by the slide rule, so every theorem of
`PrefixLemma.SlideData` applies to the actual hole path of the actual slide.

The two hypotheses are exactly what `SlideData` consumes, and no more:

* `h0 : A p₀ = 0` — `p₀` is a cell of `μ` (`def:tab`: `S = 0` exactly on `μ`);
* `hk : 1 ≤ p₀.1` — rows are indexed from `1`, row `0` being the virtual row.

Note what is **not** assumed: `p₀` need not be an inside *corner* (`m = μ_k` and
`μ_{k+1} < m`), semistandardness is not used, and the budget `N` is arbitrary.
Those are consumed later — by `lem:leavemu` and `lem:corner` — not here. -/
def slideOf (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) : SlideData where
  p := pathIter w A p₀
  L := pathLen w A p₀ N
  entry := fun s => A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2
  path := isPath_pathIter p₀ N
  entry_zero := h0
  one_le_row_zero := hk

@[simp] theorem slideOf_p (N : ℕ) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) :
    (slideOf w A p₀ N h0 hk).p = pathIter w A p₀ := rfl

@[simp] theorem slideOf_entry (N : ℕ) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) (s : ℕ) :
    (slideOf w A p₀ N h0 hk).entry s =
      A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2 := rfl

/-- `entry s = A(p_s)` holds **by definition** for the derived slide.  In
`SlideData` this is a field the caller must honour; here it is `rfl`, which is
precisely the abstraction gap being closed. -/
theorem slideOf_entry_eq (N : ℕ) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) (s : ℕ) :
    (slideOf w A p₀ N h0 hk).entry s =
      A ((slideOf w A p₀ N h0 hk).p s).1 ((slideOf w A p₀ N h0 hk).p s).2 := rfl

/-! ### Non-vacuity: a real tableau whose derived path moves, and ties

`ν = (3,3,2)` at rows `1,2,3` (row `0` the virtual row, three wide),
`μ = (2,1)`, filling `row 1 = 0 0 1`, `row 2 = 0 1 2`, `row 3 = 2 3`, inside
corner `p₀ = (1,1)` (`0`-indexed column, so the cell `(1,2)` of `§Setup`'s
`1`-indexed convention; `m = μ_1 = 2`, `μ_2 = 1 < 2`, so it is an inside corner).

Two properties make this fixture worth having rather than any satisfying
instance.  Predicted first by `proofs/code-1208c2-lean-remove/slide_fixture.py`,
then confirmed here by `decide`:

* the derived path is `(1,1) → (2,1) → (2,2)`, so it takes **one down step and
  one right step** and `r_j = (1,2,2,2)` genuinely **moves** — every theorem
  asserted on it is non-trivial;
* the down step at `s = 0` is a **tie**: `D = A(2,1) = 1 = A(1,2) = R`, broken
  downward.  So the fixture exercises the one rule whose necessity is the Remark
  after `lem:corner` (l.288-294) — the opposite tie-break would send the path
  right instead.
-/

/-- Fixture widths: `ν = (3,3,2)` at rows `1,2,3`; row `0` is the virtual row. -/
def remW : ℕ → ℕ := fun r => if r ≤ 2 then 3 else if r = 3 then 2 else 0

/-- Fixture entries: `row 1 = 0 0 1`, `row 2 = 0 1 2`, `row 3 = 2 3`; row `0` is
all `0`s.  So `μ = λ^{(0)} = (2,1)`. -/
def remA : ℕ → ℕ → ℕ := fun r c =>
  if r = 1 then (if c = 2 then 1 else 0)
  else if r = 2 then c
  else if r = 3 then c + 2
  else 0

/-- The inside corner the slide starts from, `p₀ = (1,1)`. -/
def remP : ℕ × ℕ := (1, 1)

theorem remA_remP : remA remP.1 remP.2 = 0 := by decide

theorem remP_row : 1 ≤ remP.1 := by decide

/-- The derived slide on the fixture, with budget `5`. -/
def remSlide : SlideData := slideOf remW remA remP 5 remA_remP remP_row

/-- The budget `5` sufficed: the slide really has stopped, so `remSlide.L` is the
true `L` of `§One slide` and not a truncation. -/
theorem remSlide_complete : Complete remW remA remP 5 := by
  unfold Complete; decide

/-- The derived hole path, computed: `L = 2` and `p = (1,1) → (2,1) → (2,2)`.
Nothing here is asserted by hand — `slideOf` produced it from `remW`, `remA`
and `remP` by the slide rule. -/
theorem remSlide_path :
    remSlide.L = 2 ∧ remSlide.p 0 = (1, 1) ∧ remSlide.p 1 = (2, 1) ∧
      remSlide.p 2 = (2, 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The step at `s = 0` is a **tie** broken downward: `D = R = 1`, and the path
goes down.  This is the fixture's claim to exercising the tie-break rule. -/
theorem remSlide_tie :
    remA (remP.1 + 1) remP.2 = remA remP.1 (remP.2 + 1) ∧
      remSlide.p 1 = (remP.1 + 1, remP.2) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Entries along the derived path are `0, 1, 2`; hence `s(j) = (0,1,2,2)` and
`r_j = (1,2,2,2)` — the corner row **moves**, at `j = 0 → 1`. -/
theorem remSlide_rows :
    (remSlide.entry 0, remSlide.entry 1, remSlide.entry 2) = (0, 1, 2) ∧
    (remSlide.sIdx 0, remSlide.sIdx 1, remSlide.sIdx 2, remSlide.sIdx 3) = (0, 1, 2, 2) ∧
    (remSlide.rowIdx 0, remSlide.rowIdx 1, remSlide.rowIdx 2, remSlide.rowIdx 3) =
      (1, 2, 2, 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The fixture is a genuine `0`-filled skew tableau: `def:tab` in full, so the
three hypotheses of `Interleave.interleave` hold and nothing downstream is
vacuous. -/
theorem remTabHyps :
    (∀ r, remW (r + 1) ≤ remW r) ∧
    (∀ r c, c + 1 < remW r → remA r c ≤ remA r (c + 1)) ∧
    (∀ r c, c < remW (r + 1) → 0 < remA r c → 0 < remA (r + 1) c) ∧
    (∀ r c, c < remW (r + 1) → 0 < remA r c → 0 < remA (r + 1) c →
      remA r c < remA (r + 1) c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r; simp only [remW]; split_ifs <;> omega
  · intro r c hc
    simp only [remW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [remA] <;>
      first | omega | (split_ifs <;> omega)
  · intro r c hc
    simp only [remW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [remA] <;>
      first | omega | (split_ifs <;> omega)
  · intro r c hc
    simp only [remW] at hc
    rcases r with _ | _ | _ | _ | r <;> simp_all [remA] <;>
      first | omega | (split_ifs <;> omega)

/-! ### `lem:remove` on the fixture

The output tableau `B` of `eq:B` (l.228-230): `ν' = ν ∖ {p_L}` with `p_L = (2,2)`,
so `remW'` drops row `2` from width `3` to `2`; and `B(p_s) = A(p_{s+1})` for
`s < L`, i.e. `B(1,1) = A(2,1) = 1` and `B(2,1) = A(2,2) = 2`, with `B = A`
elsewhere.

`lem:remove` asserts `λ^{(j)}(B) = λ^{(j)}(A) ∖ {p_{s(j)}}`, hence
`β^{(j)}_i = α^{(j)}_i - [r_j = i]`.  That is **`hβ`**, and `remove_on_fixture`
below checks it on this instance for all `j ≤ 3` and all real rows `i ≤ 3` —
`λ^{(3)} = ν`, so `j ≤ 3` is the whole chain and the check is exhaustive in `j`.
It is a verification, **not** the general proof: see `§What is still open` in the
module footer. -/

/-- `ν' = ν ∖ {p_L}`, `p_L = (2,2)`: row `2` loses its last cell. -/
def remW' : ℕ → ℕ := fun r => if r = 2 then 2 else remW r

/-- The output tableau `B` of `eq:B`: `B(1,1) = A(2,1) = 1`, `B(2,1) = A(2,2) = 2`,
`B = A` off the path. -/
def remB : ℕ → ℕ → ℕ := fun r c =>
  if r = 1 ∧ c = 1 then 1 else if r = 2 ∧ c = 1 then 2 else remA r c

/-- The output chain, computed: `λ^{(j)}(B)` for `j = 0,1,2,3` is
`(1,1,0), (3,1,0), (3,2,1), (3,2,2)` against
`λ^{(j)}(A) = (2,1,0), (3,2,0), (3,3,1), (3,3,2)`. -/
theorem remB_chain :
    (rowLen remW' remB 1 0, rowLen remW' remB 2 0, rowLen remW' remB 3 0) = (1, 1, 0) ∧
    (rowLen remW' remB 1 1, rowLen remW' remB 2 1, rowLen remW' remB 3 1) = (3, 1, 0) ∧
    (rowLen remW' remB 1 2, rowLen remW' remB 2 2, rowLen remW' remB 3 2) = (3, 2, 1) ∧
    (rowLen remW' remB 1 3, rowLen remW' remB 2 3, rowLen remW' remB 3 3) = (3, 2, 2) ∧
    (rowLen remW remA 1 0, rowLen remW remA 2 0, rowLen remW remA 3 0) = (2, 1, 0) ∧
    (rowLen remW remA 1 3, rowLen remW remA 2 3, rowLen remW remA 3 3) = (3, 3, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`lem:remove` verified on the fixture**, in the `ℕ` form
`β^{(j)}_i + [r_j = i] = α^{(j)}_i`, for every `j` in the whole chain
(`j ≤ 3`, and `λ^{(3)} = ν`) and every real row `i ≤ 3`.

This is the target statement `hβ` evaluated at a derived slide — the hypothesis
is *consistent*, and consistent for the right reason. -/
theorem remove_on_fixture :
    ∀ j ∈ Finset.range 4, ∀ i ∈ Finset.range 4, 1 ≤ i →
      rowLen remW' remB i j + (if remSlide.rowIdx j = i then 1 else 0)
        = rowLen remW remA i j := by decide

/-! ### The payoff: Step 1 with the slide *derived* from the tableau -/

open TworowD4Kernel.UdKP TworowD4Kernel.Interleave in
/-- **`thm:main`, Step 1, with the hole path no longer a free parameter.**

This is `Interleave.udkp_iff_rec_of_slide_of_tab` with the argument
`S : SlideData` **replaced** by `slideOf w A p₀ N h0 hk` — the hole path that the
slide rule of `§One slide` actually produces on `(w, A)` from the inside corner
`p₀`.

What that buys, precisely.  In `udkp_iff_rec_of_slide_of_tab` the hypothesis
`hβ` relates two independent objects, so it is false in general and the theorem
is only as strong as a caller's ability to supply it — which, for an unrelated
`S`, is nil.  Here `hβ` is a statement about `(w, A, p₀)` alone: `β` is claimed
to be the chain statistic of the output tableau, and `r_{j}` is the row of the
cell the *actual* slide removes.  `remove_on_fixture` shows that claim is true on
a real instance, so the hypothesis is consistent and the theorem is not vacuous.

`hβ` itself is still a hypothesis: `lem:remove` is not proved here.  See
`§What is still open`. -/
theorem udkp_iff_rec_of_derived_slide (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (p₀ : ℕ × ℕ) (N : ℕ)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) (β Wst : ℕ → ℕ → ℤ) (j : ℕ)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hβ : ∀ j' i, 1 ≤ i → β j' i = alphaZ w A j' i -
            (if (slideOf w A p₀ N h0 hk).rowIdx j' = i then 1 else 0))
    (hWdef : ∀ i, Wst i j = alphaZ w A j i - alphaZ w A (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP (alphaZ w A) β i j)
      ↔ (slideOf w A p₀ N h0 hk).rowIdx (j + 1)
          = (slideOf w A p₀ N h0 hk).rowIdx j
            + (if Wst ((slideOf w A p₀ N h0 hk).rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_slide_of_tab (slideOf w A p₀ N h0 hk) β Wst j hw hmu hcol hβ hWdef

/-! ### The derived theorem, instantiated

`remBeta` is the statistic `hβ` describes and `remWst` is Iwao's `W`; both are
*definitions*, so `hβ` and `hWdef` hold by `rfl` and the instantiation needs no
unproved input.  `remove_on_fixture` is what says `remBeta` is the real chain
statistic of the real output tableau `(remW', remB)` and not a fiction chosen to
make `hβ` true. -/

open TworowD4Kernel.UdKP TworowD4Kernel.Interleave in
/-- `β^{(j)}_i = α^{(j)}_i - [r_j = i]`, as `hβ` demands. -/
def remBeta : ℕ → ℕ → ℤ := fun j' i =>
  alphaZ remW remA j' i - (if remSlide.rowIdx j' = i then 1 else 0)

open TworowD4Kernel.Interleave in
/-- `W_{i,j} = α^{(j)}_i - α^{(j+1)}_{i+1}` (`1803.06251` l.170). -/
def remWst : ℕ → ℕ → ℤ := fun i j =>
  alphaZ remW remA j i - alphaZ remW remA (j + 1) (i + 1)

open TworowD4Kernel.UdKP TworowD4Kernel.Interleave in
/-- **The derived-slide theorem, instantiated on the fixture, for every `j`.**
The hypothesis set of `udkp_iff_rec_of_derived_slide` is therefore satisfiable;
`decide` is not used anywhere in this chain. -/
theorem udkp_on_fixture (j : ℕ) :
    (∀ i : ℕ, udKP (alphaZ remW remA) remBeta i j)
      ↔ remSlide.rowIdx (j + 1)
          = remSlide.rowIdx j + (if remWst (remSlide.rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_derived_slide remW remA remP 5 remA_remP remP_row remBeta remWst j
    remTabHyps.1 remTabHyps.2.2.1 remTabHyps.2.2.2 (fun _ _ _ => rfl) (fun _ => rfl)

/-! ### What is still open

`hβ` — `lem:remove` — is **not** proved in this file, and the honest statement of
what is missing is short.  `lem:remove` (l.296-318) needs:

1. the output tableau `B` of `eq:B` as a *construction* on arbitrary `(w, A, p₀)`,
   which needs the decidable predicate "`x` is a path cell" and the shape
   `ν' = ν ∖ {p_L}` (here `p_L` is the last cell of its row, since the slide
   stops only when `(r,c+1) ∉ ν`);
2. the index shift `p_s ∈ λ^{(j)}(B) ⟺ p_{s+1} ∈ λ^{(j)}(A) ⟺ s + 1 ≤ s(j)`,
   which is `PrefixLemma.SlideData.mem_iff_le_sIdx` — already a theorem — applied
   at `s + 1`;
3. `lem:corner` (l.296, not yet formalised): `c_j = λ^{(j)}_{r_j}`, needed to know
   *which* row loses the cell.  This is the only place the tie-break is used, and
   the only step of `lem:remove` that is not bookkeeping.

Steps 1-2 are mechanical given this file; step 3 is a genuine lemma.  What this
file settles is the part the previous session named as the blocker — that `S` was
not a function of `(w, A)` — and `remove_on_fixture` confirms the arithmetic of
`lem:remove` on an instance where `r_j` moves and a tie occurs.
-/

end TworowD4Kernel.Remove
