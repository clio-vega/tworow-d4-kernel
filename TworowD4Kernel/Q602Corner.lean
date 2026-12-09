/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q602Remove

/-!
# `lem:corner`: `p_{s(j)}` is a removable corner of `λ^{(j)}`

Formalisation of Lemma `lem:corner` of
`projects/proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`, statement
l.265-267, proof l.270-287.  This is item 3 of the `§What is still open` list in
`TworowD4Kernel.Q602Remove` (l.421-443) — the only step of `lem:remove` that is
not bookkeeping, and the only place the slide's tie-break is load-bearing.

Context: Katayama-Kakei / Iwao Theorem 2.1, `arXiv:1803.06251` §2.1 l.170
(definition of `W`), l.200-204 (the equation).  The proof formalised here is
in-house.

Registry: `proofs/registry/q585-ybe-train-vs-commutor.json`.

## Statement, and the `0`-indexing shift

The paper is `1`-indexed in columns, so `(r,c) ∈ λ ⟺ c ≤ λ_r` and the conclusion
reads `c_j = λ^{(j)}_{r_j}`.  Here columns are `0`-indexed (`Interleave.rowLen`
counts `c < w r`), so `(r,c) ∈ λ^{(j)} ⟺ c < λ^{(j)}_r` and the same statement is

  `rowLen w A (rowIdx j) j = colIdx j + 1`.

`corner_colIdx` below is that equation; `corner_neighbours_out` is the first
sentence ("neither `(r_j+1,c_j)` nor `(r_j,c_j+1)` lies in `λ^{(j)}`"), and
`corner_rowLen_succ_le` is the last ("removing the cell leaves a Young diagram")
in row-length form.

## No `Nat.find`

Everything is stated through `Interleave.rowLen` (a `Finset.card` of a filter)
and `Remove.pathIter`/`pathLen` (structural recursion on an explicit budget), per
the standing constraint of this development.  `YoungDiagram.rowLen` is `Nat.find`
and would make the *statement* kernel-irreducible; it is not used.

## What this file had to prove that the brief expected to find

`state/LEAN.md` for this session asserted that the `≤` half `c_j ≤ λ^{(j)}_{r_j}`
of `lem:prefix` was "already formalised".  It is not — and
`PrefixLemma.SlideData.mem_sIdx`'s own docstring says so: that theorem is the
`≤` half **in membership form** (`entry (sIdx j) ≤ j`), and the passage to row
lengths needs "rows of `λ^{(j)}` are initial segments", which it records as
"not re-proved here".  That bridge is `lt_rowLen_iff` below and it is the one
place this file needs row weak-increase `hrow` — the hypothesis
`Q602Interleave.lean` l.95-101 deliberately does **not** use ("row weak-increase
is *not* used.  In the paper it does other work: it makes `{c : S(r,c) ≤ j}` an
initial segment").  So `hrow` enters the development here, for the first time,
and exactly where that docstring predicted it would.
-/

namespace TworowD4Kernel.Corner

open TworowD4Kernel.Interleave TworowD4Kernel.PrefixLemma TworowD4Kernel.Remove

variable {w : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

/-! ### Rows are initial segments: the bridge from membership to row lengths

`Bool`-valued on purpose: a `def : Prop` blocks `decide` (`failed to synthesize
Decidable`), which the lesion section at the end needs.
-/

/-- `[(r,c) ∈ λ^{(j)}(A)]`: the cell is in `ν` and its entry is `≤ j`.  This is
`def:tab`'s `λ^{(j)}` as a predicate on cells, matching `PrefixLemma.mem` (which
is the same predicate read along the hole path). -/
def cellMem (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (j : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (x.2 < w x.1 ∧ A x.1 x.2 ≤ j)

/-- Entries weakly increase along a row, iterated from the one-step hypothesis. -/
theorem row_mono (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1)) (r : ℕ) :
    ∀ {c c' : ℕ}, c ≤ c' → c' < w r → A r c ≤ A r c' := by
  intro c c'
  induction c' with
  | zero =>
      intro hcc _
      obtain rfl : c = 0 := by omega
      exact le_refl _
  | succ n ih =>
      intro hcc hc'
      rcases Nat.lt_or_ge c (n + 1) with hlt | hge
      · exact le_trans (ih (by omega) (by omega)) (hrow r n (by omega))
      · obtain rfl : c = n + 1 := by omega
        exact le_refl _

/-- **Rows of `λ^{(j)}` are initial segments.**  `c < λ^{(j)}_r` iff `(r,c)` is a
cell of `ν` with entry `≤ j`.  This is the sentence the proof of `lem:chain`
leaves implicit and `PrefixLemma.mem_sIdx`'s docstring records as missing; it is
the only use of `hrow` in the `lem:corner` chain. -/
theorem lt_rowLen_iff (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1)) (r j c : ℕ) :
    c < rowLen w A r j ↔ (c < w r ∧ A r c ≤ j) := by
  constructor
  · intro hc
    by_contra hcon
    rcases Nat.lt_or_ge c (w r) with hlt | hge
    · -- `c ∈ ν` but `A r c > j`: then no `c' ≥ c` is counted, so `λ^{(j)}_r ≤ c`
      have hgt : j < A r c := by
        by_contra h; exact hcon ⟨hlt, by omega⟩
      have hsub : ((Finset.range (w r)).filter fun c' => A r c' ≤ j) ⊆ Finset.range c := by
        intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_range] at hc' ⊢
        obtain ⟨hc1, hc2⟩ := hc'
        by_contra hge'
        have hmono : A r c ≤ A r c' := @row_mono w A hrow r c c' (by omega) hc1
        omega
      have := Finset.card_le_card hsub
      simp only [Finset.card_range] at this
      exact absurd hc (by simp only [rowLen]; omega)
    · exact absurd hc (by have := rowLen_le_width w A r j; omega)
  · intro ⟨hcw, hce⟩
    -- `{0,…,c} ⊆ λ^{(j)}_r`, so `c + 1 ≤ λ^{(j)}_r`
    have hsub : Finset.range (c + 1) ⊆ (Finset.range (w r)).filter fun c' => A r c' ≤ j := by
      intro c' hc'
      simp only [Finset.mem_range] at hc'
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans (@row_mono w A hrow r c' c (by omega) hcw) hce⟩
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    simp only [rowLen]; omega

/-- Contrapositive form, as used twice below: a cell outside `λ^{(j)}` bounds the
row length. -/
theorem rowLen_le_of_not_cellMem (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    {j : ℕ} {x : ℕ × ℕ} (h : cellMem w A j x = false) : rowLen w A x.1 j ≤ x.2 := by
  simp only [cellMem, decide_eq_false_iff_not, not_and] at h
  by_contra hcon
  have := (lt_rowLen_iff hrow x.1 j x.2).mp (by omega)
  exact absurd this.2 (h this.1)

/-! ### The two neighbours of the stopping cell

The case split of the paper proof, l.272-283, on the step rule at `p_{s(j)}`.
These two lemmas are about `stepCell` alone — no path, no `s(j)` — which is what
makes the tie-break's role visible: it is the comparison `D ≤ R` in `stepCell`
and nothing else (`state/LEAN.md` §4, item (i)).
-/

/-- **Case `s(j) = L`** (l.274): the slide stopped, so by the `+∞` convention both
neighbours are outside `ν`, hence outside `λ^{(j)}`. -/
theorem out_of_stop {x : ℕ × ℕ} (h : stepCell w A x = none) (j : ℕ) :
    cellMem w A j (x.1 + 1, x.2) = false ∧ cellMem w A j (x.1, x.2 + 1) = false := by
  unfold stepCell at h
  split_ifs at h with h1 h2
  constructor <;> simp only [cellMem, decide_eq_false_iff_not, not_and] <;> intro hc <;> omega

/-- **Cases `down` and `right`** (l.276-283).  If the step from `x` lands on `q`
and `A(q) > j` — which is maximality of `s(j)` — then *both* neighbours of `x`
are outside `λ^{(j)}`.

The four branches of `stepCell`, in order, are:

* `D`, `R` both finite, `D ≤ R`: down step.  `j < D ≤ R`, so `(r,c+1)` is out
  **because ties go down** — had the tie gone right this branch would conclude
  nothing about `D`;
* `D`, `R` both finite, `R < D`: right step.  `j < R < D`, so `(r+1,c)` is out.
  **This is the strictness the Remark l.288-294 names**: `R < D` is strict
  exactly because `D ≤ R` sends ties down;
* only `D` finite: down step, `(r,c+1) ∉ ν`;
* only `R` finite: right step, `(r+1,c) ∉ ν`. -/
theorem out_of_step {x q : ℕ × ℕ} (hq : stepCell w A x = some q) (j : ℕ)
    (hgt : j < A q.1 q.2) :
    cellMem w A j (x.1 + 1, x.2) = false ∧ cellMem w A j (x.1, x.2 + 1) = false := by
  unfold stepCell at hq
  simp only [cellMem, decide_eq_false_iff_not, not_and]
  split_ifs at hq with h1 h2 h3
  · -- down step at a weak tie `D ≤ R`: `j < D ≤ R`
    obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm
    replace hgt : j < A (x.1 + 1) x.2 := hgt
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · -- right step, `R < D` strict: `j < R < D`
    obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm
    replace hgt : j < A x.1 (x.2 + 1) := hgt
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · -- only `D` finite: `(r,c+1) ∉ ν`
    obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm
    replace hgt : j < A (x.1 + 1) x.2 := hgt
    exact ⟨fun _ => by omega, fun hc => absurd hc (by omega)⟩
  · -- only `R` finite: `(r+1,c) ∉ ν`
    obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm
    replace hgt : j < A x.1 (x.2 + 1) := hgt
    exact ⟨fun hc => absurd hc (by omega), fun _ => by omega⟩

/-! ### The hole path stays inside `ν` -/

/-- Every hole-path cell is a cell of `ν`.  Needed for the `≤` half: `p_{s(j)}`
has to be a genuine cell before `A(p_{s(j)}) ≤ j` says anything about
`λ^{(j)}_{r_j}`.  No budget and no completeness — pure induction on `s`. -/
theorem pathIter_mem (p₀ : ℕ × ℕ) (hp0 : p₀.2 < w p₀.1) :
    ∀ s, (pathIter w A p₀ s).2 < w (pathIter w A p₀ s).1 := by
  intro s
  induction s with
  | zero => exact hp0
  | succ n ih =>
      rcases Option.eq_none_or_eq_some (stepCell w A (pathIter w A p₀ n)) with h | ⟨q, hq⟩
      · rw [pathIter, h]; exact ih
      · have : pathIter w A p₀ (n + 1) = q := by rw [pathIter, hq]; rfl
        rw [this]; exact stepCell_mem _ _ hq

/-! ### The engine, stated on `pathIter` alone

Factored out of the `slideOf` wrapper below: the `SlideData` projections
`rowIdx`/`colIdx` are `let`-bound in the wrapper's proof and `subst` cannot act
on them, so the case split lives here where the only terms are `pathIter` and
`pathLen`.
-/

/-- Both neighbours of `p_s` are outside `λ^{(j)}`, given maximality at `s`.
This is the paper proof l.272-283 with `s = s(j)` not yet substituted: the
hypothesis `hmax` is exactly "`p_{s+1} ∉ λ^{(j)}`, when there is an `s+1`". -/
theorem neighbours_out_at (p₀ : ℕ × ℕ) (N : ℕ) {s j : ℕ}
    (hsL : s ≤ pathLen w A p₀ N) (hC : Complete w A p₀ N)
    (hmax : s < pathLen w A p₀ N →
      j < A (pathIter w A p₀ (s + 1)).1 (pathIter w A p₀ (s + 1)).2) :
    cellMem w A j ((pathIter w A p₀ s).1 + 1, (pathIter w A p₀ s).2) = false ∧
      cellMem w A j ((pathIter w A p₀ s).1, (pathIter w A p₀ s).2 + 1) = false := by
  rcases Nat.lt_or_ge s (pathLen w A p₀ N) with hlt | hge
  · -- the step at `s` was taken; maximality says its target has entry `> j`
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (isSome_of_lt_pathLen p₀ N s hlt)
    have hnext : pathIter w A p₀ (s + 1) = q := by rw [pathIter, hq]; rfl
    have hgt : j < A q.1 q.2 := by rw [← hnext]; exact hmax hlt
    exact out_of_step hq j hgt
  · -- `s = L`: the slide has stopped, so `Complete` applies verbatim
    obtain rfl : s = pathLen w A p₀ N := le_antisymm hsL hge
    exact out_of_stop hC j

/-! ### `lem:corner` on the derived slide -/

variable (p₀ : ℕ × ℕ) (N : ℕ)

/-- **`lem:corner`, first sentence** (l.265-266): neither `(r_j+1, c_j)` nor
`(r_j, c_j+1)` lies in `λ^{(j)}(A)`.

The slide is the one *derived* from `(w, A, p₀)` by `Remove.slideOf`, so `r_j`
and `c_j` are the row and column of the cell the actual slide rule reaches.
`hC : Complete w A p₀ N` is the paper's "`L` is the true length": without it the
budget could cut the path short and `s(j) = L` would be an artefact rather than
the stopping condition. -/
theorem corner_neighbours_out (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (j : ℕ) :
    cellMem w A j ((slideOf w A p₀ N h0 hk).rowIdx j + 1,
        (slideOf w A p₀ N h0 hk).colIdx j) = false ∧
      cellMem w A j ((slideOf w A p₀ N h0 hk).rowIdx j,
        (slideOf w A p₀ N h0 hk).colIdx j + 1) = false := by
  have key := neighbours_out_at (w := w) (A := A) (j := j) p₀ N
    ((slideOf w A p₀ N h0 hk).sIdx_le j) hC ?_
  · exact key
  · intro hlt
    have hnot : (slideOf w A p₀ N h0 hk).mem j ((slideOf w A p₀ N h0 hk).sIdx j + 1) = false :=
      (slideOf w A p₀ N h0 hk).not_mem_of_sIdx_lt (Nat.lt_succ_self _) hlt
    simp only [PrefixLemma.SlideData.mem, slideOf_entry, decide_eq_false_iff_not,
      Nat.not_le] at hnot
    exact hnot

/-- **`lem:corner`, the equation** (l.267, l.285-286): `c_j = λ^{(j)}_{r_j}`, in
the `0`-indexed form `λ^{(j)}_{r_j} = c_j + 1`.

The two inequalities glued, exactly as the paper does it:

* `λ^{(j)}_{r_j} ≤ c_j + 1` from `(r_j, c_j+1) ∉ λ^{(j)}`, i.e. from
  `corner_neighbours_out`;
* `c_j + 1 ≤ λ^{(j)}_{r_j}` from `p_{s(j)} ∈ λ^{(j)}` — `lem:prefix`'s `≤` half,
  which is `PrefixLemma.mem_sIdx` *plus* `lt_rowLen_iff`. -/
theorem corner_colIdx (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (j : ℕ) :
    rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j) j =
      (slideOf w A p₀ N h0 hk).colIdx j + 1 := by
  -- `≥`: `lem:prefix`, via `mem_sIdx` and `lt_rowLen_iff`
  have hin : (slideOf w A p₀ N h0 hk).colIdx j
      < rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j) j := by
    refine (lt_rowLen_iff hrow _ _ _).mpr ⟨?_, ?_⟩
    · exact pathIter_mem (w := w) (A := A) p₀ hp0 ((slideOf w A p₀ N h0 hk).sIdx j)
    · have hm := (slideOf w A p₀ N h0 hk).mem_sIdx j
      simp only [PrefixLemma.SlideData.mem, slideOf_entry, decide_eq_true_eq] at hm
      exact hm
  -- `≤`: `corner_neighbours_out` at the right neighbour
  have hout := (corner_neighbours_out p₀ N h0 hk hC j).2
  have hle := rowLen_le_of_not_cellMem (w := w) (A := A)
    (x := ((slideOf w A p₀ N h0 hk).rowIdx j, (slideOf w A p₀ N h0 hk).colIdx j + 1)) hrow hout
  simp only at hle
  omega

/-- **`lem:corner`, last sentence** (l.286-287): "removing a cell whose right and
lower neighbours are both absent from a Young diagram leaves a Young diagram",
in row-length form — the only row whose length drops is `r_j`, and the result is
still weakly decreasing because `λ^{(j)}_{r_j+1} ≤ λ^{(j)}_{r_j} - 1`. -/
theorem corner_rowLen_succ_le (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (j : ℕ) :
    rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j + 1) j + 1
      ≤ rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j) j := by
  have hout := (corner_neighbours_out p₀ N h0 hk hC j).1
  have hle := rowLen_le_of_not_cellMem (w := w) (A := A)
    (x := ((slideOf w A p₀ N h0 hk).rowIdx j + 1, (slideOf w A p₀ N h0 hk).colIdx j)) hrow hout
  have heq := corner_colIdx p₀ N hrow hp0 h0 hk hC j
  simp only at hle
  omega

/-- **`lem:corner`, assembled.**  The statement of l.265-267 in one declaration:
both neighbours out, the equation `c_j = λ^{(j)}_{r_j}`, and the Young-diagram
claim. -/
theorem corner (hrow : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hp0 : p₀.2 < w p₀.1) (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1)
    (hC : Complete w A p₀ N) (j : ℕ) :
    cellMem w A j ((slideOf w A p₀ N h0 hk).rowIdx j + 1,
        (slideOf w A p₀ N h0 hk).colIdx j) = false ∧
      cellMem w A j ((slideOf w A p₀ N h0 hk).rowIdx j,
        (slideOf w A p₀ N h0 hk).colIdx j + 1) = false ∧
      rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j) j =
        (slideOf w A p₀ N h0 hk).colIdx j + 1 ∧
      rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j + 1) j + 1
        ≤ rowLen w A ((slideOf w A p₀ N h0 hk).rowIdx j) j :=
  ⟨(corner_neighbours_out p₀ N h0 hk hC j).1,
   (corner_neighbours_out p₀ N h0 hk hC j).2,
   corner_colIdx p₀ N hrow hp0 h0 hk hC j,
   corner_rowLen_succ_le p₀ N hrow hp0 h0 hk hC j⟩

/-! ### The tie-break lesion (`state/LEAN.md` §3), run

The lesion pre-registered for this session: flip `stepCell`'s tie-break from
"ties go down" (`D ≤ R`) to "ties go right" (`D < R`), and ask whether
`lem:corner` survives.  §4 of the brief fixes the dependency set of the
`lem:corner` proof as (i) the comparison `D ≤ R`, (ii) maximality of `s(j)`,
(iii) `lem:prefix`'s `≤` half, (iv) the `+∞`-outside-`ν` convention, and names
(i) as the tie-break and the only thing a tie-break lesion may touch.
`stepCellLesion` differs from `stepCell` in (i) and nothing else.

**Outcome: the lesion is VOID on `lem:corner`, and void by proof rather than by
failing to fire.**  `out_of_step_lesion` below is `out_of_step` with `stepCell`
replaced by `stepCellLesion`, same statement, and it goes through.  So no census
is needed and no eligibility count can rescue the Remark: the claim holds for
*every* instance, eligible or not.

**This contradicts the Remark at l.288-294 of the source**, which asserts that
the strictness `R < D` is what makes `p_{s(j)}` a corner and that `p_{s(j)}`
"need not be a corner" under the opposite tie-break.  Reading my own proof back:
the right-step branch needs only `j < R → j < D`, and it gets that from
`R ≤ D` just as well as from `R < D`.  What the argument actually consumes is
that **the step goes to the neighbour of smaller entry** — so the unchosen
neighbour's entry is `≥` the chosen one's, hence also `> j`.  Which of the two
neighbours a *tie* is awarded to is irrelevant, because on a tie the two entries
are equal and both exceed `j`.  The tie-break is not item (i)-load-bearing for
`lem:corner`; it is only load-bearing for *which* corner is removed, not for
whether the removed cell is one.

The paper's separate measurement — 142 of 142 slides-with-a-tie violating
`eq:udKP` under the opposite tie-break — is *not* contradicted by this.  It
locates the tie-break's real load somewhere downstream of `lem:corner`
(`lem:remove`'s identification of `B`, or the recursion for `r_{j+1}`), not
here.  See the session note for the separating census.
-/

/-- **The lesion.**  `stepCell` with the tie-break reversed: `D < R` goes down,
so a tie `D = R` now goes **right**.  Identical to `stepCell` in every other
branch — the `+∞` conventions, the stopping rule and the two one-sided cases are
untouched, which is what makes this the tie-break lesion and not another one. -/
def stepCellLesion (w : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.2 < w (x.1 + 1) then
    if x.2 + 1 < w x.1 then
      if A (x.1 + 1) x.2 < A x.1 (x.2 + 1) then some (x.1 + 1, x.2)
      else some (x.1, x.2 + 1)
    else some (x.1 + 1, x.2)
  else
    if x.2 + 1 < w x.1 then some (x.1, x.2 + 1) else none

/-- **The lesion is firable**: on the `Q602Remove` fixture (`ν = (3,3,2)`,
`μ = (2,1)`, `p₀ = (1,1)`), the step at `p₀` is a tie `D = R = 1`, and the two
rules award it to different cells — `stepCell` goes down to `(2,1)`,
`stepCellLesion` goes right to `(1,2)`.  So `out_of_step_lesion` is not void
because the lesion is a no-op. -/
theorem lesion_fires :
    remA (remP.1 + 1) remP.2 = remA remP.1 (remP.2 + 1) ∧
      stepCell remW remA remP = some (2, 1) ∧
      stepCellLesion remW remA remP = some (1, 2) ∧
      stepCell remW remA remP ≠ stepCellLesion remW remA remP := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **The lesion is void on `lem:corner`**, by proof.  Word-for-word the
statement of `out_of_step`, with `stepCell` replaced by `stepCellLesion`; and the
proof is the same four-branch case split, with the tie now landing in the
right-step branch instead of the down-step branch.

The two interesting branches, to see that nothing was weakened:

* `D < R` (down): `j < D` and `D < R` give `j < R`.  Was `j < D ≤ R` before;
  now strict, which is *stronger* than needed.
* `R ≤ D` (right): `j < R` and `R ≤ D` give `j < D`.  Was `j < R < D` before;
  now weak — and weak is **enough**, which is precisely why the Remark is wrong.
-/
theorem out_of_step_lesion {x q : ℕ × ℕ} (hq : stepCellLesion w A x = some q) (j : ℕ)
    (hgt : j < A q.1 q.2) :
    cellMem w A j (x.1 + 1, x.2) = false ∧ cellMem w A j (x.1, x.2 + 1) = false := by
  unfold stepCellLesion at hq
  simp only [cellMem, decide_eq_false_iff_not, not_and]
  split_ifs at hq with h1 h2 h3
  · -- down step, `D < R` strict: `j < D < R`
    obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm
    replace hgt : j < A (x.1 + 1) x.2 := hgt
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · -- right step at a weak tie `R ≤ D`: `j < R ≤ D` — the Remark says this fails
    obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm
    replace hgt : j < A x.1 (x.2 + 1) := hgt
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · -- only `D` finite: `(r,c+1) ∉ ν`
    obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm
    replace hgt : j < A (x.1 + 1) x.2 := hgt
    exact ⟨fun _ => by omega, fun hc => absurd hc (by omega)⟩
  · -- only `R` finite: `(r+1,c) ∉ ν`
    obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm
    replace hgt : j < A x.1 (x.2 + 1) := hgt
    exact ⟨fun hc => absurd hc (by omega), fun _ => by omega⟩

/-- The stopping rule is untouched by the lesion, so the `s(j) = L` case of
`lem:corner` transfers verbatim.  Together with `out_of_step_lesion` this is
every branch of the `lem:corner` proof: **the tie-break is not used anywhere in
`lem:corner`.** -/
theorem out_of_stop_lesion {x : ℕ × ℕ} (h : stepCellLesion w A x = none) (j : ℕ) :
    cellMem w A j (x.1 + 1, x.2) = false ∧ cellMem w A j (x.1, x.2 + 1) = false := by
  unfold stepCellLesion at h
  split_ifs at h with h1 h2
  constructor <;> simp only [cellMem, decide_eq_false_iff_not, not_and] <;> intro hc <;> omega

/-- **What the `lem:corner` proof actually consumes**, isolated.  Not the
tie-break: only that the step goes to a neighbour whose entry is minimal among
the available ones.  Both `stepCell` and `stepCellLesion` have this property, and
`out_of_step`/`out_of_step_lesion` are two instances of it.

Stated as: if the step from `x` lands on `q`, then `A(q)` is `≤` the entry of
*either* in-`ν` neighbour.  This is the honest replacement for the Remark. -/
theorem step_min_entry {x q : ℕ × ℕ} (hq : stepCell w A x = some q) :
    (x.2 < w (x.1 + 1) → A q.1 q.2 ≤ A (x.1 + 1) x.2) ∧
      (x.2 + 1 < w x.1 → A q.1 q.2 ≤ A x.1 (x.2 + 1)) := by
  unfold stepCell at hq
  split_ifs at hq with h1 h2 h3 <;>
    [ (obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm);
      (obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm);
      (obtain rfl : q = (x.1 + 1, x.2) := (Option.some_inj.mp hq).symm);
      (obtain rfl : q = (x.1, x.2 + 1) := (Option.some_inj.mp hq).symm) ] <;>
    exact ⟨fun _ => by simp only; omega, fun _ => by simp only; omega⟩

end TworowD4Kernel.Corner
