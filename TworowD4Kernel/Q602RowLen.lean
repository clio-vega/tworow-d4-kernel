/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602RemoveB

/-!
# `rowLen_outTab`: the counting step of `lem:remove`, and `hβ` discharged

Formalisation of the *counting* consequence of Lemma `lem:remove` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex` (statement
l.296-301, proof l.303-318), the step the source compresses to "follow by
counting".  Context: Katayama-Kakei / Iwao Theorem 2.1, `arXiv:1803.06251`
§2.1 l.170 (the definition of `W`), l.200-204 (the `udKP` equation).  No English
source proves that theorem; the proof formalised here is in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`, node
`Q602-slide-removes-corner`.

## What was missing, precisely

`TworowD4Kernel.RemoveB` closes the **set-level** half of `lem:remove`:
`λ^{(j)}(B)` agrees with `λ^{(j)}(A)` off the hole path
(`cellMem_outTab_off`), shifts by one along it (`cellMem_outTab_pathIter`), and
`p_L ∉ ν'` (`cellMem_outTab_pathLen`).  A list of set-level facts is not the
assembly: `hβ` of `Interleave.udkp_iff_rec_of_slide_of_tab` is a statement about
**row lengths**, i.e. about `Finset.card`.  This file does that count.

The whole content is a single pointwise statement, `cellMem_outTab_of_ne`:
**`λ^{(j)}(B)` and `λ^{(j)}(A)` agree at every cell except `p_{s(j)}`**, where
`A` has the cell and `B` does not.  Given that, `rowLen` — a plain `card` of a
filter — drops by one in row `r_j` and nowhere else.

### `lem:corner` is *not* consumed here, and that is worth saying

`state/LEAN.md` §1 item 3 asserted that `Corner.corner_colIdx` (`c_j =
λ^{(j)}_{r_j}`) is needed here, "without it the card identity is false".  It is
not, and the brief's own sentence says why: `Interleave.rowLen` is
`((range (w r)).filter (A r · ≤ j)).card`, a cardinality and not a row length of
a Young diagram, so it drops by one whenever one counted cell is deleted —
*wherever* in the row that cell sits.  What `corner_colIdx` buys is a different
claim, already proved in `Q602Corner`: that the deleted cell is the **last** of
its row, hence that `λ^{(j)}(B)` is still a Young diagram and `rowLen` is still
its row length (`Corner.corner_rowLen_succ_le` is the weak-decrease).  That
claim is needed to interpret the chain `λ^{(•)}(B)` as a tableau; it is not
needed to count.  `hrow` is correspondingly absent from every hypothesis list
below — `corner_colIdx` needs it, this file does not.

So: no appeal to `lem:corner`, and no `hi : 1 ≤ i` either.  The identity holds at
the virtual row `i = 0` as well, for the same reason it holds at any row the path
misses.

### `ℕ`-subtraction is safe, and why it is checked rather than assumed

The statement subtracts in `ℕ`.  That is sound only because the removed cell
*exists*: `one_le_rowLen_of_rowIdx` proves `1 ≤ λ^{(j)}_{r_j}` from the
membership `p_{s(j)} ∈ λ^{(j)}(A)` and nothing else, so the truncation never
bites.  `alphaZ_outTab` is the same statement over `ℤ`, which is the shape `hβ`
actually consumes.
-/

namespace TworowD4Kernel.RowLen

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove
open TworowD4Kernel.Corner TworowD4Kernel.RemoveB

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

/-! ### `rowLen` as a count of `cellMem` over a common range

`rowLen` filters `Finset.range (w r)`, so comparing `λ^{(j)}(B)` with
`λ^{(j)}(A)` row by row means comparing filters over *different* ranges.  Both
are recast as filters of `cellMem` over one range wide enough for both; `cellMem`
carries the width test, so nothing is lost. -/

/-- `λ^{(j)}_r = #{c < M : (r,c) ∈ λ^{(j)}}` for any `M ≥ w r`. -/
theorem rowLen_eq_card_cellMem (w' : ℕ → ℕ) (A' : ℕ → ℕ → ℕ) (r j M : ℕ) (hM : w' r ≤ M) :
    rowLen w' A' r j
      = ((Finset.range M).filter fun c => cellMem w' A' j (r, c) = true).card := by
  have hset : ((Finset.range M).filter fun c => cellMem w' A' j (r, c) = true)
      = (Finset.range (w' r)).filter fun c => A' r c ≤ j := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, cellMem, decide_eq_true_eq]
    omega
  rw [hset, rowLen]

/-- `ν' ⊆ ν`: deleting `p_L` only ever shortens a row. -/
theorem outWidth_le (p₀ : ℕ × ℕ) (N : ℕ) (r : ℕ) : outWidth w A p₀ N r ≤ w r := by
  unfold outWidth
  split_ifs <;> omega

variable (p₀ : ℕ × ℕ) (N : ℕ)

/-! ### The pointwise statement: the two chains differ at exactly one cell -/

/-- `p_{s(j)} ∈ λ^{(j)}(A)` — `lem:prefix`'s `≤` half, read at the cell rather
than at the path index. -/
theorem cellMem_at_sIdx (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (j : ℕ) :
    cellMem w A j (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)) = true := by
  rw [cellMem_pathIter p₀ N hp0 h0 hk j]
  exact (slideOf w A p₀ N h0 hk).mem_sIdx j

/-- `p_{s(j)} ∉ λ^{(j)}(B)`: the cell the slide removes.  Two cases, and they are
the two already-proved set-level facts — `s(j) < L` is the index shift at its own
index (`decide (s(j)+1 ≤ s(j))` is `false`), and `s(j) = L` is "`p_L ∉ ν'`". -/
theorem cellMem_outTab_at_sIdx (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (hss : (slideOf w A p₀ N h0 hk).Semistandard) (j : ℕ) :
    cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j
      (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)) = false := by
  have hle : (slideOf w A p₀ N h0 hk).sIdx j ≤ pathLen w A p₀ N :=
    (slideOf w A p₀ N h0 hk).sIdx_le j
  rcases Nat.lt_or_ge ((slideOf w A p₀ N h0 hk).sIdx j) (pathLen w A p₀ N) with hlt | hge
  · rw [cellMem_outTab_pathIter p₀ N hp0 h0 hk hC hss j hlt]
    simp
  · have heq : (slideOf w A p₀ N h0 hk).sIdx j = pathLen w A p₀ N := by omega
    rw [heq]
    exact cellMem_outTab_pathLen p₀ N hp0 hC j

/-- **The counting step, pointwise.**  `λ^{(j)}(B)` and `λ^{(j)}(A)` have the same
cells everywhere except `p_{s(j)}`.

Three cases, each an already-proved fact of `RemoveB`:

* off the path — `cellMem_outTab_off`, the first clause of `eq:B`;
* at `p_s` with `s < L` — `cellMem_outTab_pathIter` gives `[s+1 ≤ s(j)]` against
  `[s ≤ s(j)]` for `A`, and these agree as soon as `s ≠ s(j)`;
* at `p_L` — `cellMem_outTab_pathLen` gives `false`, and `A` gives
  `[L ≤ s(j)]`, which is `false` because `s(j) ≤ L` and `s(j) ≠ L`.

The third case is the one the paper's sentence "and `p_L ∉ ν'` directly" covers,
and the use of `sIdx_le` there is what makes the two cases a single formula. -/
theorem cellMem_outTab_of_ne (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (hss : (slideOf w A p₀ N h0 hk).Semistandard) (j : ℕ)
    {x : ℕ × ℕ} (hne : x ≠ pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)) :
    cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j x = cellMem w A j x := by
  have hle : (slideOf w A p₀ N h0 hk).sIdx j ≤ pathLen w A p₀ N :=
    (slideOf w A p₀ N h0 hk).sIdx_le j
  rcases Bool.eq_false_or_eq_true (IsPathCell w A p₀ N x) with hpc | hpc
  · obtain ⟨s, hsL, hsx⟩ := exists_of_isPathCell p₀ N hpc
    subst hsx
    have hsne : s ≠ (slideOf w A p₀ N h0 hk).sIdx j := fun h => hne (by rw [h])
    have hA : cellMem w A j (pathIter w A p₀ s)
        = decide (s ≤ (slideOf w A p₀ N h0 hk).sIdx j) := by
      rw [cellMem_pathIter p₀ N hp0 h0 hk j s]
      have hiff := (slideOf w A p₀ N h0 hk).mem_iff_le_sIdx hss j (s := s) hsL
      rcases Bool.eq_false_or_eq_true ((slideOf w A p₀ N h0 hk).mem j s) with hm | hm
      · rw [hm]
        simp [hiff.mp hm]
      · rw [hm]
        have hnot : ¬ (s ≤ (slideOf w A p₀ N h0 hk).sIdx j) := fun hc => by
          simp [hiff.mpr hc] at hm
        simp [hnot]
    rcases Nat.lt_or_ge s (pathLen w A p₀ N) with hlt | hge
    · rw [cellMem_outTab_pathIter p₀ N hp0 h0 hk hC hss j hlt, hA, decide_eq_decide]
      omega
    · have heq : s = pathLen w A p₀ N := by omega
      rw [heq] at hA ⊢
      rw [cellMem_outTab_pathLen p₀ N hp0 hC j, hA]
      rw [heq] at hsne
      symm
      simp only [decide_eq_false_iff_not]
      omega
  · exact cellMem_outTab_off p₀ N hp0 hC j hpc

/-! ### The count -/

/-- `1 ≤ λ^{(j)}_{r_j}`: the removed cell exists, so the `ℕ`-subtraction in
`rowLen_outTab` cannot truncate.  Proved from the membership alone — not from
`corner_colIdx`, which would give the sharp value `c_j + 1` at the cost of
`hrow`. -/
theorem one_le_rowLen_of_rowIdx (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (j i : ℕ) (hi : (slideOf w A p₀ N h0 hk).rowIdx j = i) : 1 ≤ rowLen w A i j := by
  have hqmem : (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)).2
      < w (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)).1 :=
    pathIter_mem (w := w) (A := A) p₀ hp0 ((slideOf w A p₀ N h0 hk).sIdx j)
  have hpq : pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)
      = (i, (slideOf w A p₀ N h0 hk).colIdx j) := Prod.ext_iff.mpr ⟨hi, rfl⟩
  rw [rowLen_eq_card_cellMem w A i j (w i) (le_refl _)]
  apply Finset.card_pos.mpr
  refine ⟨(slideOf w A p₀ N h0 hk).colIdx j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by rw [hpq] at hqmem; exact hqmem, ?_⟩
  have := cellMem_at_sIdx p₀ N hp0 h0 hk j
  rwa [hpq] at this

/-- 🎯 **`lem:remove`, the counting consequence: row `i` of `λ^{(j)}` loses exactly
one cell, and only in the row `r_j`.**

```
λ^{(j)}(B)_i = λ^{(j)}(A)_i - [r_j = i]
```

This is `hβ` of `Interleave.udkp_iff_rec_of_slide_of_tab` in `ℕ` form, for the
slide *derived* from `(w, A, p₀)`.  Two cases, both reduced to
`cellMem_outTab_of_ne`:

* `r_j ≠ i` — no cell of row `i` is `p_{s(j)}`, so the two filters are equal;
* `r_j = i` — the `B` filter is the `A` filter with the single column `c_j`
  erased, and `Finset.card_erase_of_mem` is the "`- 1`".

Hypotheses: the slide must have stopped (`hC`) and `lem:prefix`'s prefix claim
needs semistandardness along the path (`hss`).  No `hrow`, no `lem:corner`, no
`1 ≤ i` — see the module docstring. -/
theorem rowLen_outTab (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (hss : (slideOf w A p₀ N h0 hk).Semistandard) (j i : ℕ) :
    rowLen (outWidth w A p₀ N) (outTab w A p₀ N) i j
      = rowLen w A i j - (if (slideOf w A p₀ N h0 hk).rowIdx j = i then 1 else 0) := by
  rw [rowLen_eq_card_cellMem (outWidth w A p₀ N) (outTab w A p₀ N) i j (w i)
        (outWidth_le p₀ N i),
      rowLen_eq_card_cellMem w A i j (w i) (le_refl _)]
  by_cases hi : (slideOf w A p₀ N h0 hk).rowIdx j = i
  · -- the one row that loses a cell
    have hqmem : (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)).2
        < w (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)).1 :=
      pathIter_mem (w := w) (A := A) p₀ hp0 ((slideOf w A p₀ N h0 hk).sIdx j)
    have hpq : pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)
        = (i, (slideOf w A p₀ N h0 hk).colIdx j) := Prod.ext_iff.mpr ⟨hi, rfl⟩
    rw [hpq] at hqmem
    have hmemA : ((slideOf w A p₀ N h0 hk).colIdx j) ∈
        ((Finset.range (w i)).filter fun c => cellMem w A j (i, c) = true) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hqmem, ?_⟩
      have := cellMem_at_sIdx p₀ N hp0 h0 hk j
      rwa [hpq] at this
    have hset : ((Finset.range (w i)).filter fun c =>
            cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j (i, c) = true)
        = (((Finset.range (w i)).filter fun c => cellMem w A j (i, c) = true)).erase
            ((slideOf w A p₀ N h0 hk).colIdx j) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      have hcase : c ≠ (slideOf w A p₀ N h0 hk).colIdx j →
          cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j (i, c)
            = cellMem w A j (i, c) := by
        intro hne
        refine cellMem_outTab_of_ne p₀ N hp0 h0 hk hC hss j ?_
        rw [hpq]
        simp [hne]
      constructor
      · rintro ⟨hc, hcb⟩
        have hne : c ≠ (slideOf w A p₀ N h0 hk).colIdx j := by
          intro hcc
          rw [hcc, ← hpq, cellMem_outTab_at_sIdx p₀ N hp0 h0 hk hC hss j] at hcb
          exact absurd hcb (by simp)
        exact ⟨hne, hc, by rw [← hcase hne]; exact hcb⟩
      · rintro ⟨hne, hc, hcb⟩
        exact ⟨hc, by rw [hcase hne]; exact hcb⟩
    rw [hset, Finset.card_erase_of_mem hmemA, hi]
    simp
  · -- every other row is untouched
    have hsets : ((Finset.range (w i)).filter fun c =>
            cellMem (outWidth w A p₀ N) (outTab w A p₀ N) j (i, c) = true)
        = ((Finset.range (w i)).filter fun c => cellMem w A j (i, c) = true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      have hne : ((i, c) : ℕ × ℕ) ≠ pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j) := by
        intro hcc
        apply hi
        change (pathIter w A p₀ ((slideOf w A p₀ N h0 hk).sIdx j)).1 = i
        rw [← hcc]
      rw [cellMem_outTab_of_ne p₀ N hp0 h0 hk hC hss j hne]
    rw [hsets]
    simp [hi]

/-- The same count over `ℤ`, which is the shape `hβ` consumes.  The
`ℕ`-subtraction of `rowLen_outTab` is lifted using `one_le_rowLen_of_rowIdx`, so
no truncation is hidden in the cast. -/
theorem alphaZ_outTab (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (hss : (slideOf w A p₀ N h0 hk).Semistandard) (j i : ℕ) :
    alphaZ (outWidth w A p₀ N) (outTab w A p₀ N) j i
      = alphaZ w A j i - (if (slideOf w A p₀ N h0 hk).rowIdx j = i then 1 else 0) := by
  have hN := rowLen_outTab p₀ N hp0 h0 hk hC hss j i
  simp only [alphaZ]
  by_cases hi : (slideOf w A p₀ N h0 hk).rowIdx j = i
  · have hpos := one_le_rowLen_of_rowIdx p₀ N hp0 h0 hk j i hi
    rw [if_pos hi] at hN ⊢
    omega
  · rw [if_neg hi] at hN ⊢
    omega

/-! ### The payoff: `hβ` is no longer a hypothesis -/

open TworowD4Kernel.UdKP in
/-- 🎯 **`thm:main`, Step 1, with `hβ` discharged.**

This is `Remove.udkp_iff_rec_of_derived_slide` with the free parameter `β`
**replaced** by the row-length statistic of the output tableau
`(ν', B) = (outWidth w A p₀ N, outTab w A p₀ N)` that the slide actually
produces, and the hypothesis `hβ` correspondingly **deleted** — it is
`alphaZ_outTab`.

Of the five hypotheses of `UdKP.udkp_iff_rec`, four are now theorems: `hr` and
`hmono` (`lem:prefix`), `hinter` (`lem:chain`), and `hβ` (`lem:remove`).  The
one that remains, `hWdef`, is Iwao's *definition* of `W` (`arXiv:1803.06251`
§2.1 l.170), not a gap: `remWstOut` below supplies it by `rfl`. -/
theorem udkp_iff_rec_of_derived_slide_of_outTab (hp0 : p₀.2 < w p₀.1)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) (hC : Complete w A p₀ N)
    (hss : (slideOf w A p₀ N h0 hk).Semistandard) (Wst : ℕ → ℕ → ℤ) (j : ℕ)
    (hw : ∀ r, w (r + 1) ≤ w r)
    (hmu : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hWdef : ∀ i, Wst i j = alphaZ w A j i - alphaZ w A (j + 1) (i + 1)) :
    (∀ i : ℕ, udKP (alphaZ w A) (alphaZ (outWidth w A p₀ N) (outTab w A p₀ N)) i j)
      ↔ (slideOf w A p₀ N h0 hk).rowIdx (j + 1)
          = (slideOf w A p₀ N h0 hk).rowIdx j
            + (if Wst ((slideOf w A p₀ N h0 hk).rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_derived_slide w A p₀ N h0 hk
    (alphaZ (outWidth w A p₀ N) (outTab w A p₀ N)) Wst j hw hmu hcol
    (fun j' i _ => alphaZ_outTab p₀ N hp0 h0 hk hC hss j' i) hWdef

/-! ### Non-vacuity on the `Q602Remove` fixture

`ν = (3,3,2)`, `μ = (2,1)`, `p₀ = (1,1)`, budget `5`; the derived path is
`(1,1) → (2,1) → (2,2)` with a tie at `s = 0`.  Two checks, and the first is the
one that matters: it says the *general construction* `outWidth`/`outTab` really
is `eq:B` on this instance, by agreeing with the hand-written `(remW', remB)`
whose chain `Q602Remove.remB_chain` computed.  Without it `rowLen_outTab` could
be a true statement about the wrong tableau. -/

/-- The derived output tableau has the same chain as the hand-written `eq:B`
output of `Q602Remove`, for every `j` in the whole chain (`λ^{(3)} = ν`) and
every real row.  So `outWidth`/`outTab` compute `eq:B`. -/
theorem outTab_eq_remB_chain :
    ∀ j ∈ Finset.range 4, ∀ i ∈ Finset.range 4,
      rowLen (outWidth remW remA remP 5) (outTab remW remA remP 5) i j
        = rowLen remW' remB i j := by decide

/-- The fixture slide is semistandard along its path, so `hss` is satisfiable.
`Semistandard` is a `def : Prop`, which blocks `decide` outright (`failed to
synthesize Decidable`) — hence the `unfold` first. -/
theorem remSlide_semistandard : remSlide.Semistandard := by
  unfold PrefixLemma.SlideData.Semistandard
  decide

/-- `p₀ = (1,1)` is a cell of `ν`. -/
theorem remP_mem : remP.2 < remW remP.1 := by decide

/-- **`rowLen_outTab` on the fixture**, i.e. `hβ` itself, now as a *corollary* of
the general theorem rather than the `decide` check `Q602Remove.remove_on_fixture`
was.  Stated at the row where the corner moves (`r_0 = 1`, `r_1 = 2`). -/
theorem rowLen_outTab_on_fixture (j i : ℕ) :
    rowLen (outWidth remW remA remP 5) (outTab remW remA remP 5) i j
      = rowLen remW remA i j - (if remSlide.rowIdx j = i then 1 else 0) :=
  rowLen_outTab remP 5 remP_mem remA_remP remP_row remSlide_complete
    remSlide_semistandard j i

open TworowD4Kernel.UdKP in
/-- `W` on the fixture, Iwao's definition (`arXiv:1803.06251` §2.1 l.170). -/
def remWstOut : ℕ → ℕ → ℤ := fun i j =>
  alphaZ remW remA j i - alphaZ remW remA (j + 1) (i + 1)

open TworowD4Kernel.UdKP in
/-- **The `hβ`-free theorem, instantiated.**  Every hypothesis is discharged by a
theorem or by `rfl`; nothing is assumed.  So the hypothesis set of
`udkp_iff_rec_of_derived_slide_of_outTab` is satisfiable and the theorem is not
vacuous. -/
theorem udkp_on_fixture_hbeta_free (j : ℕ) :
    (∀ i : ℕ, udKP (alphaZ remW remA)
        (alphaZ (outWidth remW remA remP 5) (outTab remW remA remP 5)) i j)
      ↔ remSlide.rowIdx (j + 1)
          = remSlide.rowIdx j + (if remWstOut (remSlide.rowIdx j) j = 0 then 1 else 0) :=
  udkp_iff_rec_of_derived_slide_of_outTab remP 5 remP_mem remA_remP remP_row
    remSlide_complete remSlide_semistandard remWstOut j
    remTabHyps.1 remTabHyps.2.2.1 remTabHyps.2.2.2 (fun _ => rfl)

end TworowD4Kernel.RowLen
