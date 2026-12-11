/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602LeaveMu

/-!
# `hss`: the slide of a semistandard tableau is semistandard along its hole path

Formalisation of the semistandardness half of `§One slide` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex` (slide rule
l.220-230; the `lem:prefix` consumer l.246-268).  Context: Katayama-Kakei /
Iwao Theorem 2.1, `arXiv:1803.06251` §2.1 l.170 (the definition of `W`),
l.200-204 (the `udKP` equation), `= J. Integrable Syst.` **3** (2018) xyy011.
No English source proves that theorem; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-slide-semistandard`.

## What this file removes

`PrefixLemma.SlideData.Semistandard` was a **hypothesis** everywhere downstream
(`RowLen.rowLen_outTab`, `RowLen.udkp_iff_rec_of_derived_slide_of_outTab`),
discharged only at the `Q602Remove` fixture by `remSlide_semistandard`, i.e. by
`decide` on one `3 × 3` tableau.  It was the last *mathematical* gap in the
chain: the remaining standing hypotheses are `hWdef` (Iwao's definition of `W`,
`rfl` at the fixture) and `hC` (the search budget sufficed), neither of which is
unproved mathematics.

`slideOf_semistandard` below discharges it in general, from hypotheses on the
**ambient** tableau `(w, A)` and the inside corner `p₀` — no `decide`, no
fixture.  The `hss`-free restatements are `rowLen_outTab'` and
`udkp_iff_rec_of_derived_slide_of_outTab'`.

## The proof, and the one place it is not a single application of `hcol`

`Semistandard` is two branches along the hole path (`Q602PrefixLemma` l.258-268):

* a **right** step `(r,c) ↦ (r,c+1)` weakly increases the entry.  This is `hrow`
  directly, with no condition on signs, so it is uniform in `s`;
* a **down** step `(r,c) ↦ (r+1,c)` *strictly* increases it.  This is `hcol`,
  which in `def:tab` is **conditional on positivity of both entries** (a `0`
  sits on `μ` and carries no order information).  Positivity of the path entries
  is `LeaveMu.entry_pos`, which requires `1 ≤ s`.

At `s = 0` the source cell is `p₀` itself and `A p₀ = 0` by `h0`, so `hcol` is
*inapplicable*: its hypothesis `0 < A r c` is false, not merely unavailable.
That branch is instead closed by `h0` together with `entry_pos` at `s = 1`:
`0 < positive`.  This asymmetry — the down branch splits at `s = 0`, the right
branch does not — is the only structural feature of the proof.

Both side conditions on `ν`-membership (`c + 1 < w r` for `hrow`,
`c < w (r+1)` for `hcol`) are the single fact that a slide step *lands* inside
`ν`, `Remove.stepCell_mem`, packaged here as `pathIter_mem_succ`.
-/

namespace TworowD4Kernel.Semistd

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove
open TworowD4Kernel.LeaveMu TworowD4Kernel.RowLen TworowD4Kernel.RemoveB

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (p₀ : ℕ × ℕ) (N : ℕ)

/-! ### A step lands inside `ν`

Both branches need the *target* cell of the step at `s` to be a cell of `ν`, and
for exactly the same reason.  `RowLen.pathIter_mem` says this for every `s` but
assumes `hp0 : p₀.2 < w p₀.1`; for a target cell the hypothesis is unnecessary,
as `LeaveMu.entry_pos` already observed inline. -/

/-- **The target of a slide step is a cell of `ν`**, with no hypothesis on `p₀`.
This is `Remove.stepCell_mem` transported along the iteration. -/
theorem pathIter_mem_succ {s : ℕ} (hs : s < pathLen w A p₀ N) :
    (pathIter w A p₀ (s + 1)).2 < w (pathIter w A p₀ (s + 1)).1 := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (isSome_of_lt_pathLen (w := w) (A := A) p₀ N s hs)
  have hstep : pathIter w A p₀ (s + 1) = q := by rw [pathIter, hq]; rfl
  rw [hstep]
  exact stepCell_mem _ _ hq

/-! ### The two branches -/

/-- **The right branch**: a right step weakly increases the entry.

`hrow` is unconditional on signs, so this holds for every `s < L`, `s = 0`
included.  The side condition `c + 1 < w r` is `pathIter_mem_succ`. -/
theorem entry_le_of_right_step (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    {s : ℕ} (hs : s < pathLen w A p₀ N)
    (hstep : pathIter w A p₀ (s + 1)
      = ((pathIter w A p₀ s).1, (pathIter w A p₀ s).2 + 1)) :
    A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2
      ≤ A (pathIter w A p₀ (s + 1)).1 (pathIter w A p₀ (s + 1)).2 := by
  have hin := pathIter_mem_succ p₀ N hs
  rw [hstep] at hin ⊢
  exact hrow _ _ hin

/-- **The down branch**: a down step strictly increases the entry.

Two cases, and the split is forced:

* `1 ≤ s`: `hcol` applies, with both positivity hypotheses supplied by
  `LeaveMu.entry_pos` (at `s` and at `s + 1`);
* `s = 0`: `hcol` is **inapplicable**, since its hypothesis `0 < A p₀` is
  *false* by `h0`.  The inequality is instead `0 < A p₁`, which is `entry_pos`
  at `s = 1`.

The side condition `c < w (r+1)` is `pathIter_mem_succ`. -/
theorem entry_lt_of_down_step (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (h0 : A p₀.1 p₀.2 = 0)
    {s : ℕ} (hs : s < pathLen w A p₀ N)
    (hstep : pathIter w A p₀ (s + 1)
      = ((pathIter w A p₀ s).1 + 1, (pathIter w A p₀ s).2)) :
    A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2
      < A (pathIter w A p₀ (s + 1)).1 (pathIter w A p₀ (s + 1)).2 := by
  -- Positivity of the *target* entry is available for every `s`, since `s + 1 ≥ 1`.
  have hpos_succ : 0 < A (pathIter w A p₀ (s + 1)).1 (pathIter w A p₀ (s + 1)).2 :=
    entry_pos p₀ N hw hrow hcol0 hcorner hstrict (s + 1) (by omega) (by omega)
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · -- `s = 0`: the source is `p₀` itself and `A p₀ = 0`, so `hcol` cannot be used.
    have h00 : pathIter w A p₀ 0 = p₀ := rfl
    rw [h00, h0]
    exact hpos_succ
  · -- `1 ≤ s`: both entries are positive, so `hcol` applies verbatim.
    have hin := pathIter_mem_succ p₀ N hs
    have hpos : 0 < A (pathIter w A p₀ s).1 (pathIter w A p₀ s).2 :=
      entry_pos p₀ N hw hrow hcol0 hcorner hstrict s hs1 (by omega)
    rw [hstep] at hin hpos_succ ⊢
    exact hcol _ _ hin hpos hpos_succ

/-! ### `hss`, in general -/

/-- 🎯 **The slide of a semistandard tableau is semistandard along its hole
path.**  This is `hss` of `RowLen.rowLen_outTab` and
`RowLen.udkp_iff_rec_of_derived_slide_of_outTab`, which until now was discharged
only at the `Q602Remove` fixture by `decide`.

The hypotheses are `def:tab` for `(w, A)` — width monotonicity `hw`, rows weakly
increasing `hrow`, the conditional column conditions `hcol0` and `hcol` — plus
the two inside-corner hypotheses `hcorner` (`m = μ_k`) and `hstrict`
(`μ_{k+1} < μ_k`) that `LeaveMu.leavemu` already needed.  No hypothesis beyond
those six, and in particular no new one: `hcorner` and `hstrict` enter only
through `entry_pos`.

Note that `hp0 : p₀.2 < w p₀.1` is *not* among them.  Every entry this theorem
compares other than `A p₀` itself is at the target of a step, and
`pathIter_mem_succ` puts those inside `ν` unconditionally; `A p₀` is pinned by
`h0` rather than read off the tableau. -/
theorem slideOf_semistandard (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) :
    (slideOf w A p₀ N h0 hk).Semistandard := by
  intro s hs
  simp only [slideOf_p, slideOf_entry] at hs ⊢
  exact ⟨fun hstep =>
      entry_lt_of_down_step p₀ N hw hrow hcol0 hcol hcorner hstrict h0 hs hstep,
    fun hstep => entry_le_of_right_step p₀ N hrow hs hstep⟩

/-! ### The `hss`-free restatements

`Q602RowLen` is *upstream* of `Q602LeaveMu`, so `rowLen_outTab` and
`udkp_iff_rec_of_derived_slide_of_outTab` cannot be edited in place to use
`entry_pos` without making the import graph cyclic.  They are restated here
instead, with `hss` deleted and the ambient hypotheses in its stead.  Note that
`udkp_iff_rec_of_derived_slide_of_outTab` already took `hw`, `hcol0` (as `hmu`)
and `hcol`, so the only genuinely new hypotheses in the primed version are
`hrow`, `hcorner` and `hstrict`. -/

/-- **`rowLen_outTab` without `hss`** — `hβ` of
`Interleave.udkp_iff_rec_of_slide_of_tab` for the derived slide, with no
semistandardness hypothesis. -/
theorem rowLen_outTab' (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0 : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0) (j i : ℕ) :
    rowLen (outWidth w A p₀ N) (outTab w A p₀ N) i j
      = rowLen w A i j - (if (slideOf w A p₀ N h0 hk).rowIdx j = i then 1 else 0) :=
  rowLen_outTab p₀ N hp0 h0 hk hC
    (slideOf_semistandard p₀ N hw hrow hcol0 hcol hcorner hstrict h0 hk) j i

open TworowD4Kernel.UdKP in
/-- 🎯 **`thm:main`, Step 1, with `hβ` discharged and `hss` removed.**

Of the hypotheses of `UdKP.udkp_iff_rec`, `hr`, `hmono`, `hinter` and `hβ` are
theorems; `hWdef` is Iwao's *definition* of `W` (`arXiv:1803.06251` §2.1 l.170),
supplied by `rfl` at the fixture.  What remains here beyond `def:tab` and the
inside-corner hypotheses is `hC`, the statement that the search budget `N`
sufficed — a budget, not mathematics (`Remove.pathLen_eq_of_complete`: once it
suffices, the answer no longer depends on it). -/
theorem udkp_iff_rec_of_derived_slide_of_outTab' (hp0 : p₀.2 < w p₀.1)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) (hC : Complete w A p₀ N)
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
  udkp_iff_rec_of_derived_slide_of_outTab p₀ N hp0 h0 hk hC
    (slideOf_semistandard p₀ N hw hrow hcol0 hcol hcorner hstrict h0 hk)
    Wst j hw hcol0 hcol hWdef

/-! ### Non-vacuity: the fixture, now without `decide`

`RowLen.remSlide_semistandard` proved `hss` on the `Q602Remove` fixture by
`decide` after an `unfold`.  Here it is a *corollary* of the general theorem, with
every hypothesis discharged by a theorem.  Both routes reach the same `Prop`, so
this is a genuine cross-check of the general statement against the one instance
whose hole path was computed independently
(`proofs/code-1208c2-lean-remove/slide_fixture.py`, then `Remove.remSlide_rows`). -/

section Fixture

/-- **The fixture's `hss`, from the general theorem rather than `decide`.**
`Remove.remSlide` is `slideOf remW remA remP 5 remA_remP remP_row`, so the
general theorem applies on the nose. -/
theorem remSlide_semistandard_general : remSlide.Semistandard :=
  slideOf_semistandard remP 5 remTabHyps.1 remTabHyps.2.1 remTabHyps.2.2.1
    remTabHyps.2.2.2 remP_corner remP_strict remA_remP remP_row

/-- The two routes agree.  Trivial as a `Prop` identity, recorded because it is
the statement that the general theorem did not quietly prove something else. -/
example : remSlide.Semistandard := remSlide_semistandard_general

open TworowD4Kernel.UdKP in
/-- **The `hβ`-free, `hss`-free theorem, instantiated.**  Every hypothesis is
discharged by a theorem or by `rfl`; nothing is assumed.  So removing `hss` did
not make the hypothesis set unsatisfiable — the non-vacuity of
`RowLen.udkp_on_fixture_hbeta_free` survives. -/
theorem udkp_on_fixture_hss_free (j : ℕ) :
    (∀ i : ℕ, udKP (alphaZ remW remA)
        (alphaZ (outWidth remW remA remP 5) (outTab remW remA remP 5)) i j)
      ↔ remSlide.rowIdx (j + 1)
          = remSlide.rowIdx j + (if remWstOut (remSlide.rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_derived_slide_of_outTab' remP 5 remP_mem remA_remP remP_row
    remSlide_complete remWstOut j remTabHyps.1 remTabHyps.2.1 remTabHyps.2.2.1
    remTabHyps.2.2.2 remP_corner remP_strict (fun _ => rfl)

end Fixture

/-! ### Lesion: column strictness is load-bearing, and the lesioned statement is FALSE

The brief asks for the lesion to be *proved* false on a witness rather than
censused, and asks first whether the lesioned statement really is false — two of
four lesions in the previous session passed because the theorem genuinely covered
them.  This one does not pass.

The witness is a **single column** of height `3` (rows `1,2,3`; row `0` is the
virtual row, one wide), with `μ = (1)` and the entry `1` repeated down the
column:

```
row 0 :  0      (virtual)
row 1 :  0      <- p₀ = (1,0), the inside corner; μ_1 = 1, μ_2 = 0
row 2 :  1
row 3 :  1
```

Every hypothesis of `slideOf_semistandard` holds **except** `hcol` (`lesHyps`
below), and `hcol` fails for exactly one reason: `A 2 0 = A 3 0 = 1`, so the
column is weakly but not strictly increasing.  The hole path is
`(1,0) → (2,0) → (3,0)`, two down steps, and the down step at `s = 1` compares
`A 2 0 = 1` with `A 3 0 = 1`.  So `Semistandard` fails.

Note *where* it fails: at `s = 1`, not at `s = 0`.  The `s = 0` step is a down
step too, and it survives — `A p₀ = 0 < 1 = A p₁` holds whatever the column
does, because `h0` pins the source entry rather than reading it off a column.
That is the same asymmetry as in the proof, seen from the other side. -/

section Lesion

/-- `ν`: one column of height `3` at rows `1,2,3`, row `0` the virtual row. -/
def lesW : ℕ → ℕ := fun r => if r ≤ 3 then 1 else 0

/-- Rows `0` and `1` carry `0` (so `μ = (1)` on the real rows); rows `2` and `3`
both carry `1`.  Weakly increasing down the column, not strictly. -/
def lesA : ℕ → ℕ → ℕ := fun r _ => if r ≤ 1 then 0 else 1

/-- The inside corner: the unique cell of `μ`. -/
def lesP : ℕ × ℕ := (1, 0)

theorem lesA_lesP : lesA lesP.1 lesP.2 = 0 := by decide

theorem lesP_row : 1 ≤ lesP.1 := by decide

/-- The witness is a cell of `ν`, so it is a real inside corner and not an
artefact of indexing outside the shape. -/
theorem lesP_mem : lesP.2 < lesW lesP.1 := by decide

/-- `μ = (1)`: row `1` of `μ` has one cell, rows `2` and `3` none.  Recorded so
that `lesHyps`' corner conditions are read against a shape, not two numbers. -/
theorem lesMu : (rowLen lesW lesA 0 0, rowLen lesW lesA 1 0, rowLen lesW lesA 2 0,
    rowLen lesW lesA 3 0) = (1, 1, 0, 0) := by decide

/-- The hole path is `(1,0) → (2,0) → (3,0)`: **two down steps**, so there is a
down step at `s = 1` and the lesion has something to bite on. -/
theorem lesPath : pathLen lesW lesA lesP 5 = 2
    ∧ pathIter lesW lesA lesP 0 = (1, 0)
    ∧ pathIter lesW lesA lesP 1 = (2, 0)
    ∧ pathIter lesW lesA lesP 2 = (3, 0) := by decide

/-- **Every hypothesis of `slideOf_semistandard` except `hcol` holds here.**
Without this the lesion would be uninformative: a statement can fail because the
wrong hypothesis was dropped. -/
theorem lesHyps :
    (∀ r, lesW (r + 1) ≤ lesW r) ∧
    (∀ r c, c + 1 < lesW r → lesA r c ≤ lesA r (c + 1)) ∧
    (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c) ∧
    rowLen lesW lesA lesP.1 0 = lesP.2 + 1 ∧
    rowLen lesW lesA (lesP.1 + 1) 0 < rowLen lesW lesA lesP.1 0 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro r; simp only [lesW]; split_ifs <;> omega
  · intro r c hc; simp only [lesW] at hc; split_ifs at hc <;> omega
  · intro r c _ hpos
    simp only [lesA] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega

/-- **`hcol` is the hypothesis that fails** — and it fails at the single pair
`(r,c) = (2,0)`, where `A 2 0 = A 3 0 = 1`. -/
theorem lesHcol_fails :
    ¬ (∀ r c, c < lesW (r + 1) → 0 < lesA r c → 0 < lesA (r + 1) c →
        lesA r c < lesA (r + 1) c) := by
  intro h
  exact absurd (h 2 0 (by decide) (by decide) (by decide)) (by decide)

/-- 🎯 **The lesioned statement is FALSE, not merely unproved.**  Drop `hcol`
from `slideOf_semistandard` and the conclusion fails on this witness.  So column
strictness is load-bearing and the general theorem is not an artefact of a
redundant hypothesis set. -/
theorem lesion_hcol_false :
    ¬ (slideOf lesW lesA lesP 5 lesA_lesP lesP_row).Semistandard := by
  unfold PrefixLemma.SlideData.Semistandard
  decide

/-- Where it fails, pinned down: the down step at `s = 1` is the only failure,
and the down step at `s = 0` **survives** because `h0` pins its source entry. -/
theorem lesion_locus :
    (lesA (pathIter lesW lesA lesP 0).1 (pathIter lesW lesA lesP 0).2
      < lesA (pathIter lesW lesA lesP 1).1 (pathIter lesW lesA lesP 1).2)
    ∧ ¬ (lesA (pathIter lesW lesA lesP 1).1 (pathIter lesW lesA lesP 1).2
      < lesA (pathIter lesW lesA lesP 2).1 (pathIter lesW lesA lesP 2).2) := by
  decide

end Lesion

end TworowD4Kernel.Semistd
