# LEAN 2026-12-11 — `hss` in general: the slide of a semistandard tableau is semistandard

**Target declaration:** `TworowD4Kernel.Semistd.slideOf_semistandard`
**Project:** `/home/clio/projects/lean/tworow_d4_kernel`, new module
`TworowD4Kernel/Q602Semistandard.lean` (added to the root module's import list).
**Paper proof:** `proofs/2026-12-06c2-Q602-tropical-KP-vs-migration.tex`, `§One slide`
l.220–230 (the slide rule) and the `lem:prefix` consumer l.246–268.
**External citation carried into the Lean docstrings:** Katayama-Kakei / Iwao Theorem 2.1,
`arXiv:1803.06251` §2.1 l.170 (definition of `W`), l.200–204 (the `udKP` equation),
`= J. Integrable Syst.` **3** (2018) xyy011.

---

## 1. Result

`hss : (slideOf w A p₀ N h0 hk).Semistandard` was a **hypothesis** everywhere downstream
(`RowLen.rowLen_outTab`, `RowLen.udkp_iff_rec_of_derived_slide_of_outTab`), discharged only at
the `Q602Remove` fixture by `decide` after an `unfold`. The brief identified it as the last
*mathematical* gap in the chain. It is now a theorem:

```lean
theorem slideOf_semistandard (hw   : ∀ r, w (r + 1) ≤ w r)
    (hrow    : ∀ r c, c + 1 < w r → A r c ≤ A r (c + 1))
    (hcol0   : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c)
    (hcol    : ∀ r c, c < w (r + 1) → 0 < A r c → 0 < A (r + 1) c → A r c < A (r + 1) c)
    (hcorner : rowLen w A p₀.1 0 = p₀.2 + 1)
    (hstrict : rowLen w A (p₀.1 + 1) 0 < rowLen w A p₀.1 0)
    (h0 : A p₀.1 p₀.2 = 0) (hk : 1 ≤ p₀.1) :
    (slideOf w A p₀ N h0 hk).Semistandard
```

No `decide`, no fixture. The four `def:tab` hypotheses plus the two inside-corner hypotheses
`hcorner`/`hstrict` that `LeaveMu.entry_pos` already consumed.

**Everything in the module is sorry-free.** 0 sorries, 0 linter warnings.

### `hss`-free restatements (brief §5)

`Q602RowLen` is *upstream* of `Q602LeaveMu`, so `rowLen_outTab` and
`udkp_iff_rec_of_derived_slide_of_outTab` cannot be edited in place to use `entry_pos` without
making the import graph cyclic. They are restated in the new module instead:

- `Semistd.rowLen_outTab'` — `hss` deleted, ambient hypotheses in its stead.
- `Semistd.udkp_iff_rec_of_derived_slide_of_outTab'` — likewise. It already took `hw`, `hcol0`
  (as `hmu`) and `hcol`, so the only genuinely new hypotheses are `hrow`, `hcorner`, `hstrict`.
- `Semistd.udkp_on_fixture_hss_free` — the non-vacuity re-instantiation the brief asked for.
  Every hypothesis discharged by a theorem or `rfl`; nothing assumed. **Non-vacuity survives.**
- `Semistd.remSlide_semistandard_general` — the fixture's `hss`, now a *corollary* of the
  general theorem rather than `decide`. A cross-check of the general statement against the one
  instance whose hole path was computed independently.

### ⚠ What still stands — and a correction to the inherited judgement about `hC`

The brief's §1 table listed `hC : Complete w A p₀ N` as "budget, not mathematics", flagged as
*previous sessions' judgement — re-check that judgement, don't inherit it*. I re-checked it, and
**it is too generous.** `hC` splits into two claims:

1. **Budget-independence** — once `N` suffices the answer stops depending on it. This is
   `Remove.pathLen_eq_of_complete`, a **theorem**. Not a gap.
2. **Existence of a sufficient `N`** for an arbitrary `(w, A, p₀)`. This is **not formalised
   anywhere in the project** — `grep` for `∃ N, Complete` / `exists_complete` / `complete_of`
   returns nothing, and every consumer takes `hC` as a hypothesis. The fixture exhibits one `N`
   by `decide`; nothing supplies one in general.

And claim 2 is not merely unwritten, it is **false without a hypothesis that is nowhere stated**:
if `w` is never `0` then `ν` is infinite and the slide can run forever, so no `N` completes.
What it needs is `w` finitely supported, after which the argument is short — `RemoveB.path_sum_eq`
gives `r + c = k + m + s` along the path, and path cells stay in `ν`, so `s` is bounded and some
`N` completes. Short, but a real **termination lemma**, and unwritten.

So the honest statement of what remains in the chain is:

| hypothesis | status |
|---|---|
| `hWdef` | Iwao's **definition** of `W` (`arXiv:1803.06251` §2.1 l.170); `rfl` at the fixture. **Not a gap.** |
| `hC` | half theorem (`pathLen_eq_of_complete`), half **unformalised termination lemma** needing a finiteness hypothesis on `w` that no declaration currently states. **A small genuine gap.** |

This is a *downgrade of my own project's recorded status* and I state it as one. It does not touch
`slideOf_semistandard`, which holds for **every** budget `N` and never mentions `hC`.

## 2. The `s = 0` finding — my §3 prediction HELD

Pre-registered in `scratch/2026-12-11-lean-ss-prereg.md` before any Lean was written.

**P1 (the brief's prediction): HELD.** The down branch at `s = 0` needs its own case and cannot
be closed by `hcol`. `hcol`'s premise is `0 < A r c`; at `s = 0` the source cell *is* `p₀` and
`h0 : A p₀.1 p₀.2 = 0` makes that premise **false**, not merely unavailable. The branch closes
instead by rewriting the source to `0` with `h0` and taking `0 < A p₁` from `entry_pos` at
`s = 1`. In the Lean this is literally `rcases Nat.eq_zero_or_pos s` inside
`entry_lt_of_down_step`.

**P2 (mine, not in the brief): HELD.** The right branch does *not* split. `hrow` is
unconditional on signs, so `entry_le_of_right_step` is uniform in `s`, `s = 0` included. The
branch structure is genuinely asymmetric: down splits, right does not. (The `s = 0` right step
is also trivial in `ℕ` as `0 ≤ _`, but the uniform `hrow` route is the one taken, so the proof
does not depend on the entry type being `ℕ`.)

**P3 (hypothesis count): HELD exactly — six, no seventh.** `hw`, `hrow`, `hcol0`, `hcol`,
`hcorner`, `hstrict`. `hcol` is used only in the down branch at `s ≥ 1`; `hrow` twice (right
branch directly, and inside `entry_pos`); `hcorner`/`hstrict` only through `entry_pos`.

**P4 (side conditions): HELD.** Both `ν`-membership side conditions — `c + 1 < w r` for `hrow`,
`c < w (r+1)` for `hcol` — are the single fact `Remove.stepCell_mem`, that a slide step *lands*
inside `ν`, packaged once as `Semistd.pathIter_mem_succ`. No new in-`ν` lemma was needed.

**One thing I did not predict, and it is the reason the hypothesis list is six and not seven:**
`hp0 : p₀.2 < w p₀.1` is **not** needed. `RowLen.pathIter_mem` gives `ν`-membership for every
`s` but assumes `hp0`; for a *target* cell the hypothesis is unnecessary. Every entry the
theorem compares other than `A p₀` is at the target of a step, and `A p₀` is pinned by `h0`
rather than read off the tableau. `entry_pos` had already noticed this inline; `pathIter_mem_succ`
makes it reusable. So the brief's §3 second hazard ("check the unfolding lemmas exist before
planning") cost nothing: `slideOf_p` and `slideOf_entry` are both `@[simp]` and `rfl`, and a
single `simp only [slideOf_p, slideOf_entry]` bridges the abstract `SlideData` to the ambient.

## 3. Lesion: `hcol` is load-bearing and the lesioned statement is FALSE

Brief §4 item 6 asks for the lesion to be *proved* false on a witness rather than censused, and
asks first whether the lesioned statement really is false — two of four lesions in the previous
session passed because the theorem genuinely covered them. **This one does not pass.**

Witness: a single column of height `3` (rows `1,2,3`; row `0` the virtual row, one wide),
`μ = (1)`, with the entry `1` repeated down the column.

```
row 0 :  0      (virtual)
row 1 :  0      <- p₀ = (1,0), the inside corner;  μ_1 = 1,  μ_2 = 0
row 2 :  1
row 3 :  1
```

- `lesMu` — `μ` really is `(1)`: `(rowLen 0, rowLen 1, rowLen 2, rowLen 3) = (1,1,0,0)`.
- `lesPath` — the hole path is `(1,0) → (2,0) → (3,0)`: **two** down steps, so there is a down
  step at `s = 1` for the lesion to bite on. `pathLen = 2`.
- `lesHyps` — **every** hypothesis except `hcol` holds. Without this the lesion would be
  uninformative: a statement can fail because the wrong hypothesis was dropped.
- `lesHcol_fails` — `hcol` is the one that fails, at exactly one pair `(r,c) = (2,0)`, where
  `A 2 0 = A 3 0 = 1` (weakly but not strictly increasing down the column).
- **`lesion_hcol_false`** — `¬ (slideOf lesW lesA lesP 5 _ _).Semistandard`. Proved, not
  censused.
- `lesion_locus` — the failure is at the down step `s = 1`, and the down step at `s = 0`
  **survives**: `A p₀ = 0 < 1 = A p₁` holds whatever the column does, because `h0` pins the
  source entry instead of reading it off a column. That is the §2 asymmetry seen from the other
  side, and it is why the witness needed height 3 rather than 2 — a two-row column has only the
  `s = 0` step, which the theorem covers regardless of `hcol`, so it would have been a
  predicted-undetectable lesion rather than a real one.

## 4. Build evidence

Asserted per brief §4 item 2 — exit code **and** that the root target actually ran, not merely
the absence of an `^error` line.

```
$ timeout 1800 lake build ; echo "EXIT=$?"
✔ [3557/3558] Built TworowD4Kernel (31s)
Build completed successfully (3558 jobs).
EXIT=0
```

Root target `TworowD4Kernel` built at job **3557/3558**. Baseline before this session was 3557
jobs; +1 is the new module. Test driver, which is outside `defaultTargets` so it can fail
independently:

```
$ timeout 1800 lake build TworowD4KernelTests ; echo "EXIT=$?"
Build completed successfully (3545 jobs).
EXIT=0
```

`grep -c sorry TworowD4Kernel/Q602Semistandard.lean` → **0**. No linter warning anywhere in the
new file.

## 5. `#print axioms` — allowlist, with an armed negative control

Checked by **equality** against `[propext, Classical.choice, Quot.sound]`, not by absence of
`sorryAx` (brief §4 item 3). The control is in the same scratch file and fires first, so the
check is armed:

```
/tmp/axcheck2.lean:5:8: warning: declaration uses `sorry`
'bad_control' depends on axioms: [sorryAx]                       <-- CONTROL FIRES
'TworowD4Kernel.Semistd.slideOf_semistandard'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.rowLen_outTab''                           depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.udkp_iff_rec_of_derived_slide_of_outTab'' depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.remSlide_semistandard_general'            depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.udkp_on_fixture_hss_free'                 depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.lesHyps'                                  depends on axioms: [propext, Classical.choice, Quot.sound]
'TworowD4Kernel.Semistd.lesion_hcol_false'                        depends on axioms: [propext, Quot.sound]
'TworowD4Kernel.Semistd.lesHcol_fails'                            does not depend on any axioms
'TworowD4Kernel.Semistd.lesion_locus'                             does not depend on any axioms
'TworowD4Kernel.Semistd.lesPath'                                  does not depend on any axioms
```

Every entry is the standard three or a subset. No `native_decide` anywhere, so no
`<decl>._native...` entry to worry about.

## 6. Sorry ledger

**Empty.** Nothing in `Q602Semistandard.lean` is sorried, and nothing upstream was weakened to
get it: the two restatements are new declarations, so `rowLen_outTab` and
`udkp_iff_rec_of_derived_slide_of_outTab` keep their original `hss` forms and their original
proofs. Nothing was deleted.

## 7. Registry

`proofs/registry/q585-ybe-train-vs-commutor.json`, new node
`Q602-slide-semistandard-lean` under `Q602-slide-removes-corner` (sibling of
`Q602-lem-leavemu-lean`), `trust: lean-verified`, `lean` field naming the declarations.
`python3 code/registry_validate.py` last line: see §8 of the session log — the 6 warnings are
pre-existing `sources.json` misses on *other* `Q602c-*` nodes, not on this one.
