/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.SixVertexNoninv

/-!
# Power check for the axiom audit of `SixVertexNoninv`

A checker that has never been observed to fail is not evidence.  This file arms the two
commands of `SixVertexNoninv.§AxiomAudit` against a control that *must* trip them.

## Why this file is NOT imported at the root

CI's only Lean detector is `lean-action`'s `axiom-audit` step, allowlist
`propext,Classical.choice,Quot.sound`, root `TworowD4Kernel` — and it follows the root's
**import closure**, not the namespace.  The control below depends on `sorryAx`, so if this
file were in that closure CI would go red by design.  It is still built, by the
`TworowD4Kernel.+` glob in `lakefile.toml`, so the assertions below do run on every
`lake build`; they are simply invisible to the CI allowlist.

## Why the control's statement provably elaborates

On 2026-12-11 a sorried control reported "does not depend on any axioms" because an
identifier in its statement was unresolved and `autoImplicit` silently turned it into a
variable — a dead check reading as a pass.  Two defences here:

* `sorryControl` restates, verbatim, the already-proved `piR_det_eq_zero`.  The same
  statement elaborates sorry-free in the imported file, so it cannot be a phantom.
* `autoImplicit` is off in `SixVertexNoninv.lean` and off below.

## Recorded power

`#assert_axioms` was observed to fail twice while this development was written, both times
on a true discrepancy: it rejected `expected [Classical.choice, Quot.sound, propext]` for
`invertible_idempotent_eq_one`, whose true axiom set is `[]`.  That is what forced the
command from a blanket "exactly the standard three" to a per-declaration expected set.
-/

set_option autoImplicit false

namespace TworowD4Kernel.SixVertex.Audit

set_option linter.hashCommand false

/-- **Negative control.**  Verbatim the statement of `piR_det_eq_zero`, which is proved
sorry-free in `SixVertexNoninv.lean`; here it is deliberately sorried.  A checker that
reports this clean is dead. -/
theorem sorryControl : piR.det = 0 := by
  sorry

-- The control trips the presence check, with `sorryAx` named explicitly.
#assert_axiom_present sorryControl uses sorryAx

-- And it trips the equality check.  Measured, not guessed: the true set is the standard
-- three (which the *statement's* type pulls in, via `ℚ` and `Matrix.det`) **plus**
-- `sorryAx`.  My first attempt here asserted `[sorryAx]` alone and the command correctly
-- errored — a third observed failure, and the reason the expected set is written out.
-- Auditing the control itself means a future change that silently discharged the `sorry`
-- would error rather than pass quietly.
#assert_axioms sorryControl uses [propext, Classical.choice, Quot.sound, sorryAx]

-- The same statement, sorry-free, in the imported file: `sorryAx` absent, standard three
-- present.  The pair of lines is the detector: same proposition, different proof,
-- different verdict.
#assert_axioms piR_det_eq_zero uses [propext, Classical.choice, Quot.sound]

end TworowD4Kernel.SixVertex.Audit
