/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602Semistandard

/-!
# `hC`: a sufficient search budget exists

Formalisation of the budget paragraph of `§One slide` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex` (slide rule
l.220-230).  Context: Katayama-Kakei / Iwao Theorem 2.1, `arXiv:1803.06251`
§2.1 l.170 (definition of `W`), l.200-204 (the equation), `= J. Integrable
Syst.` **3** (2018) xyy011.  No English source proves that theorem; the proof
formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-slide-removes-corner`.

## The gap this file closes, and why it was a gap

`Remove.Complete w A p₀ N` says the search budget `N` sufficed.  Half of its
status was already a theorem: `Remove.pathLen_eq_of_complete` shows that *once*
the budget suffices the answer stops depending on it, so `hC` is not a
weakening of the statement.  The other half — **that a sufficient budget
exists** — was formalised nowhere, and `hC` was carried as an unproved
hypothesis through `Q602Corner`, `Q602RemoveB`, `Q602RowLen` and
`Q602Semistandard`, filed as *"a budget, not mathematics"*.

That filing was wrong, and the docstring of `Q602Remove.lean` l.48 says why it
was wrong while asserting the opposite: *"`ν` is finite, so a large enough `N`
always exists"*.  But `w : ℕ → ℕ` is an **arbitrary function** in this
development — nothing anywhere says `ν` is finite.  For `w ≡ 5` the slide never
stops and `Complete w A p₀ N` is false for **every** `N`
(`lesion_no_complete` below).  So `hC` is not a budget; it is an existence
statement with an unstated finiteness hypothesis, and replacing a search by a
fuel parameter is what hid it: it turns a termination *proof* into an existence
*hypothesis*.

## The shape of the fix

The work splits in two, and only the second half knows anything about slides.

* `pathLen_eq_or_complete` — **hypothesis-free**.  Either the budget was spent
  in full (`pathLen … N = N`) or it sufficed.  This is a three-line induction
  about the *recursion* `pathLen`, with no geometry in it at all; it is really
  the statement `pathLen … N = min N L`.
* `pathLen_le` — the path is **short**, and this is the only place a finiteness
  hypothesis enters.

Together they are immediate: at a budget exceeding the bound the first
disjunct is arithmetically impossible, so the second holds.  Nothing new about
the slide rule is needed — both ingredients of `pathLen_le` were already
theorems (`RemoveB.path_sum_eq`, `Semistd.pathIter_mem_succ`).
-/

namespace TworowD4Kernel.Budget

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove
open TworowD4Kernel.Corner TworowD4Kernel.RemoveB TworowD4Kernel.RowLen
open TworowD4Kernel.Semistd

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (p₀ : ℕ × ℕ)

/-! ### Half one: the budget was spent, or it sufficed — with no hypotheses -/

/-- **Either the budget was spent in full, or it sufficed.**

`pathLen w A p₀ N` counts steps taken in at most `N` attempts, so either every
attempt produced a step (`pathLen … N = N`) or some attempt found the slide
already stopped — and `pathLen_eq_of_complete` then pins the count for good, so
"already stopped" at the *current* count is exactly `Complete w A p₀ N`.

Note what is **not** assumed: nothing.  No finiteness, no semistandardness, no
condition on `p₀`.  The whole content is the recursion, which is why this lemma
makes `complete_of_rows` a two-liner.  Read as arithmetic it is the `≥` half of
`pathLen w A p₀ N = min N L`. -/
theorem pathLen_eq_or_complete (N : ℕ) :
    pathLen w A p₀ N = N ∨ Complete w A p₀ N := by
  induction N with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [Complete, pathLen]
      split_ifs with h
      · refine Or.inl ?_
        rcases ih with hl | hr
        · omega
        · rw [Complete] at hr
          rw [hr] at h
          simp at h
      · exact Or.inr (by rw [Option.not_isSome_iff_eq_none] at h; exact h)

/-! ### Half two: the hole path is short

This is where finiteness enters, and it enters once.  The mechanism is the
paper's, and it is two facts about the slide that `Q602RemoveB` and
`Q602Semistandard` already prove:

* every step is **down or right**, so the coordinate sum `r + c` measures the
  step index exactly (`RemoveB.path_sum_eq` applied to `Remove.isPath_pathIter`);
* every step **lands inside `ν`** (`Semistd.pathIter_mem_succ`), so the cell
  reached at step `L` satisfies `c < w r`.

A cell with `c < w r` has `w r ≠ 0`, so `hR` puts its row below `R`, and `hW`
puts its column below `W`.  Hence `r + c < R + W`, and the coordinate sum says
`r + c = p₀.1 + p₀.2 + L ≥ L`.
-/

/-- **The hole path is no longer than `R + W`**, for every budget, where `R`
bounds the rows of `ν` and `W` bounds its widths.

`hR` is the finiteness hypothesis the development never stated: `ν` has at most
`R` rows.  `hW` is implied by it (`pathLen_le_of_rows` below), and is taken
separately here only because the bound `R + W` is then explicit. -/
theorem pathLen_le {R W : ℕ} (hR : ∀ r, R ≤ r → w r = 0) (hW : ∀ r, w r ≤ W) (N : ℕ) :
    pathLen w A p₀ N ≤ R + W := by
  rcases Nat.eq_zero_or_pos (pathLen w A p₀ N) with hz | hpos
  · omega
  obtain ⟨s, hs⟩ : ∃ s, pathLen w A p₀ N = s + 1 :=
    ⟨pathLen w A p₀ N - 1, by omega⟩
  have hmem : (pathIter w A p₀ (s + 1)).2 < w (pathIter w A p₀ (s + 1)).1 :=
    pathIter_mem_succ p₀ N (by omega)
  have hsum := path_sum_eq (isPath_pathIter (w := w) (A := A) p₀ N)
    (Nat.zero_le (pathLen w A p₀ N)) (le_refl (pathLen w A p₀ N))
  rw [hs] at hsum
  have hrow : (pathIter w A p₀ (s + 1)).1 < R := by
    by_contra hcon
    rw [hR _ (by omega)] at hmem
    omega
  have hcol := hW (pathIter w A p₀ (s + 1)).1
  omega

/-! ### The gap, closed -/

/-- `maxW w R` is the width of the widest of the rows `0, …, R-1`.

Hand-rolled rather than `Finset.sup` over `Finset.range R`: this development does
not import Mathlib's `Finset` lattice order, and a structural recursion on `R` is
in any case **kernel-reducible**, so `budget` below can be evaluated by `decide`
— which is the point of giving an explicit bound instead of a bare `∃`. -/
def maxW (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | R + 1 => max (w R) (maxW w R)

/-- The explicit sufficient budget: `R` rows, plus the width of the widest row,
plus one. -/
def budget (w : ℕ → ℕ) (R : ℕ) : ℕ := R + maxW w R + 1

/-- **`hC` discharged: a budget of `R + W + 1` always suffices.**

Immediate from the two halves.  At `N = R + W + 1` the bound gives
`pathLen … N ≤ R + W < N`, so the left disjunct of `pathLen_eq_or_complete` is
false and the right one holds. -/
theorem complete_of_finite {R W : ℕ} (hR : ∀ r, R ≤ r → w r = 0) (hW : ∀ r, w r ≤ W) :
    Complete w A p₀ (R + W + 1) := by
  rcases pathLen_eq_or_complete (w := w) (A := A) p₀ (R + W + 1) with heq | hc
  · exfalso
    have := pathLen_le (A := A) p₀ hR hW (R + W + 1)
    omega
  · exact hc

/-- Completeness is **monotone in the budget**: a budget past a sufficient one
is still sufficient.  (`pathLen_eq_of_complete` says the count does not move;
`Complete` is a statement about that count.) -/
theorem complete_of_le {N M : ℕ} (h : Complete w A p₀ N) (hM : N ≤ M) :
    Complete w A p₀ M := by
  rw [Complete, pathLen_eq_of_complete p₀ h M hM]
  exact h

/-- **`hW` is redundant.**  If `ν` has at most `R` rows then its widths are
bounded — by the largest of the finitely many `w r` with `r < R` — so the single
honest hypothesis is *"`ν` has finitely many rows"*.

This is the lesion the proof covers for free: dropping `hW` from `pathLen_le`
costs nothing, because `hR` already confines `w`'s support to the rows below `R`
and a maximum over finitely many rows exists.  Dropping `hR` is a different
matter — see `lesion_no_complete`. -/
theorem le_maxW {R : ℕ} : ∀ r, r < R → w r ≤ maxW w R := by
  induction R with
  | zero => intro r hr; omega
  | succ n ih =>
      intro r hr
      rcases Nat.lt_or_ge r n with h | h
      · exact le_trans (ih r h) (Nat.le_max_right _ _)
      · obtain rfl : r = n := by omega
        exact Nat.le_max_left _ _

/-- **`hW` is redundant given `hR`.** -/
theorem maxW_spec {R : ℕ} (hR : ∀ r, R ≤ r → w r = 0) (r : ℕ) :
    w r ≤ maxW w R := by
  rcases Nat.lt_or_ge r R with h | h
  · exact le_maxW r h
  · rw [hR r h]; exact Nat.zero_le _

/-- `pathLen_le` with `hW` deleted. -/
theorem pathLen_le_of_rows {R : ℕ} (hR : ∀ r, R ≤ r → w r = 0) (N : ℕ) :
    pathLen w A p₀ N ≤ R + maxW w R :=
  pathLen_le p₀ hR (maxW_spec hR) N

/-- 🎯 **`hC` from finiteness alone, at every sufficiently large budget.**

The one hypothesis is `hR`: `ν` has at most `R` rows.  This is the statement the
`Q602Remove` docstring asserted without proof, now with the quantifier in the
right place and the threshold explicit. -/
theorem complete_of_rows {R N : ℕ} (hR : ∀ r, R ≤ r → w r = 0)
    (hN : budget w R ≤ N) : Complete w A p₀ N :=
  complete_of_le p₀ (complete_of_finite p₀ hR (maxW_spec hR)) hN

/-- The `∃` form, for downstream `hC` arguments that do not care which budget. -/
theorem exists_complete {R : ℕ} (hR : ∀ r, R ≤ r → w r = 0) :
    ∃ N, Complete w A p₀ N :=
  ⟨budget w R, complete_of_rows p₀ hR (le_refl _)⟩


/-! ### The lesion: `hR` is load-bearing, and `hW` alone is not enough

The brief's prediction, checked below, is that the two hypotheses of
`pathLen_le` fail very differently when dropped.

* Dropping **`hW`** is a lesion the proof covers **for free**: `maxW_spec` above
  derives it from `hR`, so the lesioned statement is still a theorem
  (`pathLen_le_of_rows`).  A lesion whose statement is still true is not a
  failed control — there is nothing to detect.
* Dropping **`hR`** is detectable, and the witness is explicit: `w ≡ 5`.  Then
  `ν` is an infinite strip five columns wide, `hW` holds with `W = 5`, and the
  slide **never stops** — so `Complete w A p₀ N` is false for every `N` and
  every `A`.

The mechanism is worth stating because it is not "the path runs off to
infinity by accident".  The guard `c < w (r+1)` for a down step reads `c < 5`,
and `Corner.pathIter_mem` keeps every path cell inside `ν`, i.e. `c < 5`
forever.  So the down branch is *always* available and `stepCell` is never
`none`.  The column cannot escape either: at `c = 4` the right guard
`c + 1 < w r` reads `5 < 5`, false, so the rule forces a down step.  The path
marches down the strip for ever.
-/

/-- Lesion widths: `w ≡ 5`.  `ν` is an infinite strip, five columns wide. -/
def lesW : ℕ → ℕ := fun _ => 5

/-- `lesW` satisfies `hW` with `W = 5`. -/
theorem lesW_bounded : ∀ r, lesW r ≤ 5 := fun _ => le_refl 5

/-- `lesW` fails `hR` for every `R`: `ν` has infinitely many rows. -/
theorem lesW_no_rows : ¬ ∃ R, ∀ r, R ≤ r → lesW r = 0 := by
  rintro ⟨R, hR⟩
  have := hR R (le_refl R)
  rw [lesW] at this
  omega

/-- **The negative control: with `hR` dropped, the slide never stops.**

For `w ≡ 5`, any filling `A`, and any start cell inside the strip, the budget is
*never* sufficient.  So `complete_of_rows` cannot be stated with `hW` in place of
`hR`, and `hC` was never "a budget, not mathematics". -/
theorem lesion_no_complete (A : ℕ → ℕ → ℕ) (q₀ : ℕ × ℕ) (hq : q₀.2 < 5) (N : ℕ) :
    ¬ Complete lesW A q₀ N := by
  have hmem := Corner.pathIter_mem (w := lesW) (A := A) q₀
    (by rw [lesW]; exact hq) (pathLen lesW A q₀ N)
  rw [lesW] at hmem
  rw [Complete, stepCell, lesW, lesW]
  split_ifs <;> simp_all

/-- **`hR` is necessary**: `exists_complete` with the finiteness hypothesis
replaced by boundedness of the widths is **false**.  Witness `w ≡ 5`,
`p₀ = (1,0)`. -/
theorem lesion_hR_necessary :
    ¬ ∀ (w' : ℕ → ℕ) (A' : ℕ → ℕ → ℕ) (q₀ : ℕ × ℕ) (W : ℕ), (∀ r, w' r ≤ W) →
        q₀.2 < w' q₀.1 → ∃ N, Complete w' A' q₀ N := by
  intro h
  obtain ⟨N, hN⟩ := h lesW (fun _ _ => 0) (1, 0) 5 lesW_bounded (by rw [lesW]; omega)
  exact lesion_no_complete _ (1, 0) (by omega) N hN

/-- **The lesion's mechanism, on a filling that exercises the escape clause.**

`lesion_no_complete` is proved for every `A`, but the all-zero filling is a poor
witness for *why*: it steps down from `(1,0)` immediately and never probes the
column bound at all.  With `A(r,c) = 7r + 3c` the path first goes **right** to
column `4`; there the right guard `c + 1 < w r` reads `5 < 5` and fails, so the
rule forces a down step, and the path marches down column `4` for ever.  That is
the second half of the mechanism — the column cannot escape the strip — and this
is the instance that tests it. -/
theorem lesion_right_then_down :
    (List.range 10).map (fun s => pathIter lesW (fun r c => r * 7 + c * 3) (1, 0) s)
      = [(1,0),(1,1),(1,2),(1,3),(1,4),(2,4),(3,4),(4,4),(5,4),(6,4)] ∧
    (List.range 10).map (fun N => pathLen lesW (fun r c => r * 7 + c * 3) (1, 0) N)
      = [0,1,2,3,4,5,6,7,8,9] := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### Non-vacuity: the fixture's `hC`, from the theorem instead of `decide`

`Remove.remSlide_complete` proved `Complete remW remA remP 5` by `decide` — one
kernel computation on one `3 × 3` tableau.  Here the same fact comes out of
`complete_of_rows`, which knows nothing about this fixture: `remW` is supported
on rows `0,1,2,3`, so `hR` holds with `R = 4`, the widest row is `3`, and the
theorem's bound is `budget remW 4 = 8`.

The bound is larger than `5`, as expected — it is the generic
rows-plus-widest-row estimate, not the actual path length.  `remBudget_agrees`
closes the gap in the right direction: `pathLen_eq_of_complete` says the two
budgets give the *same* path length, so the general theorem and the fixture's
`decide` describe one object and not two.
-/

section Fixture

/-- `remW` is supported on rows `0,1,2,3`: `hR` with `R = 4`. -/
theorem remW_rows : ∀ r, 4 ≤ r → remW r = 0 := by
  intro r hr
  rw [remW]
  split_ifs <;> omega

/-- The theorem's explicit budget for the fixture, computed: `4 + 3 + 1 = 8`. -/
theorem remBudget : budget remW 4 = 8 := by decide

/-- **The fixture's `hC`, from `complete_of_rows` rather than `decide`.** -/
theorem remSlide_complete_general : Complete remW remA remP 8 :=
  complete_of_rows remP remW_rows (by rw [remBudget])

/-- The two routes describe the same slide: the generic budget `8` and the
fixture's computed budget `5` give the same path length, namely `2`
(`Remove.remSlide_path`). -/
theorem remBudget_agrees :
    pathLen remW remA remP 8 = pathLen remW remA remP 5 ∧
      pathLen remW remA remP 8 = 2 :=
  ⟨pathLen_eq_of_complete remP remSlide_complete 8 (by omega), by decide⟩

end Fixture

/-! ### The payoff: Step 1 with no budget hypothesis

`Semistd.udkp_iff_rec_of_derived_slide_of_outTab'` was the top of the chain and
its docstring named `hC` as the one surviving hypothesis beyond `def:tab` and
the inside-corner conditions.  Here `hC` is **deleted**, replaced by `hR` — "`ν`
has at most `R` rows" — together with the explicit threshold `budget w R ≤ N`.

That is the honest end state of the chain: what remains is `hWdef`, which is
Iwao's *definition* of `W` (`arXiv:1803.06251` §2.1 l.170) and holds by `rfl` at
the fixture, plus `def:tab` and the inside-corner hypotheses.  No unproved
mathematics.
-/

variable (N : ℕ)

/-- **`rowLen_outTab` with `hC` deleted.** -/
theorem rowLen_outTab_of_rows {R : ℕ} (hRz : ∀ r, R ≤ r → w r = 0)
    (hN : budget w R ≤ N)
    (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0) (j i : ℕ) :
    rowLen (outWidth w A p₀ N) (outTab w A p₀ N) i j
      = rowLen w A i j - (if (slideOf w A p₀ N h0 hk).rowIdx j = i then 1 else 0) :=
  Semistd.rowLen_outTab' p₀ N hp0 h0 hk (complete_of_rows p₀ hRz hN)
    hw hrow hcol0 hcol hcorner hstrict j i

open TworowD4Kernel.UdKP in
/-- 🎯 **`thm:main`, Step 1, with no budget hypothesis.**

`Semistd.udkp_iff_rec_of_derived_slide_of_outTab'` with `hC` replaced by the
finiteness of `ν` — the hypothesis the development had been assuming silently —
and an explicit threshold on the budget.  This is the statement the
`Q602Remove.lean` docstring at l.48 was reaching for. -/
theorem udkp_iff_rec_of_derived_slide_of_outTab_of_rows {R : ℕ}
    (hRz : ∀ r, R ≤ r → w r = 0) (hN : budget w R ≤ N)
    (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (Wst : ℕ → ℕ → ℤ) (j : ℕ)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (hWdef : ∀ i, Wst i j = alphaZ w A j i - alphaZ w A (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP (alphaZ w A) (alphaZ (outWidth w A p₀ N) (outTab w A p₀ N)) i j)
      ↔ (slideOf w A p₀ N h0 hk).rowIdx (j + 1)
          = (slideOf w A p₀ N h0 hk).rowIdx j
            + (if Wst ((slideOf w A p₀ N h0 hk).rowIdx j) j = 0 then 1 else 0) :=
  Semistd.udkp_iff_rec_of_derived_slide_of_outTab' p₀ N hp0 h0 hk
    (complete_of_rows p₀ hRz hN) Wst j hw hrow hcol0 hcol hcorner hstrict hWdef

end TworowD4Kernel.Budget
