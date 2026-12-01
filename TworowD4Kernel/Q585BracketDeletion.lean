/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import Mathlib.Data.List.Basic

/-!
# Q585 (K1, two-row reduction): the bracket-deletion kernel

Paper: `projects/proofs/2026-11-30c2-Q585-K1-ACM-SL2.tex`, proof of Theorem `thm:red`
(l.173–183), the two paragraphs *"Deleting 2's can only unmatch 1's"* and *"The counts agree"*.
This is the pure word lemma on which that proof rests. It is an internal result; the bracket rule
itself is the standard `𝔰𝔩₂` tensor-product (signature) rule. Lemma (L), (T1) and (Br) are **not**
formalised here. The reduction node keeps its own grade.

## Setting

A word is a `List α` together with a letter test `isTwo : α → Bool`: `true` is the letter `2` and
`false` is the letter `1`. Positions are carried by the letters themselves. With `α = ℕ × Bool`
and distinct tags, a list of letters is a set of positions. Deleting some letters `2` is
`w.filter keep` where `keep` holds on every `1` of `w`. Every subset of positions has this form.

`scan isTwo n w` runs the bracket scan with `n` unmatched `2`s already on the stack. A `2` pushes,
and a `1` pops if the stack is nonempty; otherwise the `1` is unmatched and is emitted. This is
`crys.unmatched(T, 1)` of `proofs/code-1130-Q585-K1/crys.py`, which the fidelity checks at the end
compare against all 127 words of length `≤ 6`.

## Results

* `scan_filter_sublist` (the stack-size induction `s′(t) ≤ s(t)` of l.176–178): for `n' ≤ n`,
  the unmatched `1`s of `w` from stack `n` form a sublist of those of `w.filter keep` from `n'`.
* `unmatched_sublist_of_delete_twos`, part (a): every unmatched `1` of `w` stays unmatched after
  deleting `2`s, in order.
* `unmatched_eq_of_delete_twos`, part (b): if the counts agree, the two lists are equal. So the
  sets of positions coincide, and so does the rightmost unmatched `1` (`getLast?`).
* `lesion_delete_one`: deleting a **`1`** instead breaks (a), on the word `2 1 1`.
-/

namespace Q585Bracket

variable {α : Type*} (isTwo : α → Bool)

/-- Bracket scan with `n` unmatched `2`s on the stack; returns the unmatched `1`s in order. -/
def scan : ℕ → List α → List α
  | _, [] => []
  | n, x :: xs =>
      if isTwo x then scan (n + 1) xs
      else if n = 0 then x :: scan 0 xs
      else scan (n - 1) xs

/-- The unmatched `1`s of a word: the scan from an empty stack. -/
def unmatched (w : List α) : List α := scan isTwo 0 w

/-- **Stack-size induction** (tex l.176–178). If `keep` keeps every `1` of `w` and `n' ≤ n`
(the deleted word's stack is no larger), the unmatched `1`s of `w` are a sublist of those of
`w.filter keep`. The invariant `n' ≤ n` is `s′(t) ≤ s(t)`: a deleted `2` pushes only in `w`,
and a `1` pops in both, or pops only in `w` when `s′ = 0`. -/
theorem scan_filter_sublist (keep : α → Bool) :
    ∀ (w : List α), (∀ x ∈ w, isTwo x = false → keep x = true) →
      ∀ n n' : ℕ, n' ≤ n → (scan isTwo n w).Sublist (scan isTwo n' (w.filter keep))
  | [], _, n, n', _ => by simp [scan]
  | x :: xs, hk, n, n', hle => by
      have hk' : ∀ y ∈ xs, isTwo y = false → keep y = true :=
        fun y hy => hk y (List.mem_cons_of_mem x hy)
      have IH := scan_filter_sublist keep xs hk'
      cases h2 : isTwo x with
      | true =>
          cases hkx : keep x with
          | true =>
              simp only [scan, h2, List.filter_cons, hkx, if_true]
              exact IH (n + 1) (n' + 1) (by omega)
          | false =>
              simp only [scan, h2, List.filter_cons, hkx, if_true]
              simpa using IH (n + 1) n' (by omega)
      | false =>
          have hkx : keep x = true := hk x List.mem_cons_self h2
          simp only [scan, h2, List.filter_cons, hkx, if_true]
          simp only [Bool.false_eq_true, if_false]
          by_cases hn : n = 0
          · have hn' : n' = 0 := by omega
            subst hn hn'
            simp only [if_true]
            exact (IH 0 0 (Nat.le_refl _)).cons_cons x
          · simp only [hn, if_false]
            by_cases hn' : n' = 0
            · subst hn'
              simp only [if_true]
              exact (IH (n - 1) 0 (by omega)).cons x
            · simp only [hn', if_false]
              exact IH (n - 1) (n' - 1) (by omega)

/-- **Part (a).** Deleting letters `2` can only unmatch `1`s: every unmatched `1` of `w` is
unmatched in `w.filter keep`, and they appear in the same order. -/
theorem unmatched_sublist_of_delete_twos (keep : α → Bool) (w : List α)
    (hk : ∀ x ∈ w, isTwo x = false → keep x = true) :
    (unmatched isTwo w).Sublist (unmatched isTwo (w.filter keep)) :=
  scan_filter_sublist isTwo keep w hk 0 0 (Nat.le_refl _)

/-- **Part (b).** If the deleted word has the same number of unmatched `1`s, the two lists of
unmatched `1`s are equal. -/
theorem unmatched_eq_of_delete_twos (keep : α → Bool) (w : List α)
    (hk : ∀ x ∈ w, isTwo x = false → keep x = true)
    (hlen : (unmatched isTwo (w.filter keep)).length = (unmatched isTwo w).length) :
    unmatched isTwo w = unmatched isTwo (w.filter keep) :=
  (unmatched_sublist_of_delete_twos isTwo keep w hk).eq_of_length hlen.symm

/-- **Part (b), as used at l.183.** The rightmost unmatched `1`s coincide. -/
theorem rightmost_eq_of_delete_twos (keep : α → Bool) (w : List α)
    (hk : ∀ x ∈ w, isTwo x = false → keep x = true)
    (hlen : (unmatched isTwo (w.filter keep)).length = (unmatched isTwo w).length) :
    (unmatched isTwo w).getLast? = (unmatched isTwo (w.filter keep)).getLast? := by
  rw [unmatched_eq_of_delete_twos isTwo keep w hk hlen]

/-! ## Positions: words in `{1,2}` with their indices -/

/-- A word in `{1,2}` (as naturals) tagged by position: `(index, isTwo)`. -/
def tagged (w : List ℕ) : List (ℕ × Bool) :=
  (List.range w.length).zip (w.map (· == 2))

/-- Positions of the unmatched `1`s of a `{1,2}`-word. -/
def unmatchedPos (w : List ℕ) : List ℕ := (unmatched Prod.snd (tagged w)).map Prod.fst

/-! ## Lesion (pre-registered): deleting a `1` breaks (a)

`w = 2 1 1` at positions `0 1 2`. Its unmatched `1` is position `2`. Deleting the `1` at
position `1` (not a `2`) leaves `2 1`, which has no unmatched `1`. So the sublist claim fails, and
the hypothesis `hk` is exactly what is violated. -/

/-- Keep everything but position `1`. -/
def keepNot1 (x : ℕ × Bool) : Bool := x.1 != 1

theorem lesion_delete_one :
    unmatched Prod.snd (tagged [2, 1, 1]) = [(2, false)] ∧
    unmatched Prod.snd ((tagged [2, 1, 1]).filter keepNot1) = [] ∧
    ¬ (unmatched Prod.snd (tagged [2, 1, 1])).Sublist
        (unmatched Prod.snd ((tagged [2, 1, 1]).filter keepNot1)) ∧
    ¬ (∀ x ∈ tagged [2, 1, 1], x.2 = false → keepNot1 x = true) := by
  have h1 : unmatched Prod.snd (tagged [2, 1, 1]) = [(2, false)] := by decide
  have h2 : unmatched Prod.snd ((tagged [2, 1, 1]).filter keepNot1) = [] := by decide
  refine ⟨h1, h2, ?_, by decide⟩
  rw [h1, h2]
  exact fun h => by simpa using h.length_le

/-! ## Fidelity: the Lean scan against `crys.unmatched` (all words of length ≤ 6)

Exported by Python from `proofs/code-1130-Q585-K1/crys.py` (`unmatched(T,1)` on a one-row
tableau, which reads left to right). Kept apart from the proof: nothing above uses it. -/

/-- `(word, Python's unmatched-1 positions)` for all 127 words in `{1,2}` of length `≤ 6`. -/
def pyData : List (List ℕ × List ℕ) := [
  ([], []),
  ([1], [0]),
  ([2], []),
  ([1, 1], [0, 1]),
  ([1, 2], [0]),
  ([2, 1], []),
  ([2, 2], []),
  ([1, 1, 1], [0, 1, 2]),
  ([1, 1, 2], [0, 1]),
  ([1, 2, 1], [0]),
  ([1, 2, 2], [0]),
  ([2, 1, 1], [2]),
  ([2, 1, 2], []),
  ([2, 2, 1], []),
  ([2, 2, 2], []),
  ([1, 1, 1, 1], [0, 1, 2, 3]),
  ([1, 1, 1, 2], [0, 1, 2]),
  ([1, 1, 2, 1], [0, 1]),
  ([1, 1, 2, 2], [0, 1]),
  ([1, 2, 1, 1], [0, 3]),
  ([1, 2, 1, 2], [0]),
  ([1, 2, 2, 1], [0]),
  ([1, 2, 2, 2], [0]),
  ([2, 1, 1, 1], [2, 3]),
  ([2, 1, 1, 2], [2]),
  ([2, 1, 2, 1], []),
  ([2, 1, 2, 2], []),
  ([2, 2, 1, 1], []),
  ([2, 2, 1, 2], []),
  ([2, 2, 2, 1], []),
  ([2, 2, 2, 2], []),
  ([1, 1, 1, 1, 1], [0, 1, 2, 3, 4]),
  ([1, 1, 1, 1, 2], [0, 1, 2, 3]),
  ([1, 1, 1, 2, 1], [0, 1, 2]),
  ([1, 1, 1, 2, 2], [0, 1, 2]),
  ([1, 1, 2, 1, 1], [0, 1, 4]),
  ([1, 1, 2, 1, 2], [0, 1]),
  ([1, 1, 2, 2, 1], [0, 1]),
  ([1, 1, 2, 2, 2], [0, 1]),
  ([1, 2, 1, 1, 1], [0, 3, 4]),
  ([1, 2, 1, 1, 2], [0, 3]),
  ([1, 2, 1, 2, 1], [0]),
  ([1, 2, 1, 2, 2], [0]),
  ([1, 2, 2, 1, 1], [0]),
  ([1, 2, 2, 1, 2], [0]),
  ([1, 2, 2, 2, 1], [0]),
  ([1, 2, 2, 2, 2], [0]),
  ([2, 1, 1, 1, 1], [2, 3, 4]),
  ([2, 1, 1, 1, 2], [2, 3]),
  ([2, 1, 1, 2, 1], [2]),
  ([2, 1, 1, 2, 2], [2]),
  ([2, 1, 2, 1, 1], [4]),
  ([2, 1, 2, 1, 2], []),
  ([2, 1, 2, 2, 1], []),
  ([2, 1, 2, 2, 2], []),
  ([2, 2, 1, 1, 1], [4]),
  ([2, 2, 1, 1, 2], []),
  ([2, 2, 1, 2, 1], []),
  ([2, 2, 1, 2, 2], []),
  ([2, 2, 2, 1, 1], []),
  ([2, 2, 2, 1, 2], []),
  ([2, 2, 2, 2, 1], []),
  ([2, 2, 2, 2, 2], []),
  ([1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5]),
  ([1, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4]),
  ([1, 1, 1, 1, 2, 1], [0, 1, 2, 3]),
  ([1, 1, 1, 1, 2, 2], [0, 1, 2, 3]),
  ([1, 1, 1, 2, 1, 1], [0, 1, 2, 5]),
  ([1, 1, 1, 2, 1, 2], [0, 1, 2]),
  ([1, 1, 1, 2, 2, 1], [0, 1, 2]),
  ([1, 1, 1, 2, 2, 2], [0, 1, 2]),
  ([1, 1, 2, 1, 1, 1], [0, 1, 4, 5]),
  ([1, 1, 2, 1, 1, 2], [0, 1, 4]),
  ([1, 1, 2, 1, 2, 1], [0, 1]),
  ([1, 1, 2, 1, 2, 2], [0, 1]),
  ([1, 1, 2, 2, 1, 1], [0, 1]),
  ([1, 1, 2, 2, 1, 2], [0, 1]),
  ([1, 1, 2, 2, 2, 1], [0, 1]),
  ([1, 1, 2, 2, 2, 2], [0, 1]),
  ([1, 2, 1, 1, 1, 1], [0, 3, 4, 5]),
  ([1, 2, 1, 1, 1, 2], [0, 3, 4]),
  ([1, 2, 1, 1, 2, 1], [0, 3]),
  ([1, 2, 1, 1, 2, 2], [0, 3]),
  ([1, 2, 1, 2, 1, 1], [0, 5]),
  ([1, 2, 1, 2, 1, 2], [0]),
  ([1, 2, 1, 2, 2, 1], [0]),
  ([1, 2, 1, 2, 2, 2], [0]),
  ([1, 2, 2, 1, 1, 1], [0, 5]),
  ([1, 2, 2, 1, 1, 2], [0]),
  ([1, 2, 2, 1, 2, 1], [0]),
  ([1, 2, 2, 1, 2, 2], [0]),
  ([1, 2, 2, 2, 1, 1], [0]),
  ([1, 2, 2, 2, 1, 2], [0]),
  ([1, 2, 2, 2, 2, 1], [0]),
  ([1, 2, 2, 2, 2, 2], [0]),
  ([2, 1, 1, 1, 1, 1], [2, 3, 4, 5]),
  ([2, 1, 1, 1, 1, 2], [2, 3, 4]),
  ([2, 1, 1, 1, 2, 1], [2, 3]),
  ([2, 1, 1, 1, 2, 2], [2, 3]),
  ([2, 1, 1, 2, 1, 1], [2, 5]),
  ([2, 1, 1, 2, 1, 2], [2]),
  ([2, 1, 1, 2, 2, 1], [2]),
  ([2, 1, 1, 2, 2, 2], [2]),
  ([2, 1, 2, 1, 1, 1], [4, 5]),
  ([2, 1, 2, 1, 1, 2], [4]),
  ([2, 1, 2, 1, 2, 1], []),
  ([2, 1, 2, 1, 2, 2], []),
  ([2, 1, 2, 2, 1, 1], []),
  ([2, 1, 2, 2, 1, 2], []),
  ([2, 1, 2, 2, 2, 1], []),
  ([2, 1, 2, 2, 2, 2], []),
  ([2, 2, 1, 1, 1, 1], [4, 5]),
  ([2, 2, 1, 1, 1, 2], [4]),
  ([2, 2, 1, 1, 2, 1], []),
  ([2, 2, 1, 1, 2, 2], []),
  ([2, 2, 1, 2, 1, 1], []),
  ([2, 2, 1, 2, 1, 2], []),
  ([2, 2, 1, 2, 2, 1], []),
  ([2, 2, 1, 2, 2, 2], []),
  ([2, 2, 2, 1, 1, 1], []),
  ([2, 2, 2, 1, 1, 2], []),
  ([2, 2, 2, 1, 2, 1], []),
  ([2, 2, 2, 1, 2, 2], []),
  ([2, 2, 2, 2, 1, 1], []),
  ([2, 2, 2, 2, 1, 2], []),
  ([2, 2, 2, 2, 2, 1], []),
  ([2, 2, 2, 2, 2, 2], [])
]

theorem pyData_length : pyData.length = 127 := by
  decide +kernel

theorem fidelity_python : pyData.all (fun p => unmatchedPos p.1 == p.2) = true := by
  decide +kernel

end Q585Bracket
