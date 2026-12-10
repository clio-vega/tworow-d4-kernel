import TworowD4Kernel.Q602LeaveMu

/-!
`state/LEAN.md` §3 (owed since 2026-12-09): **is `lem:prefix`'s `≤` half consumed
by `rowLen_outTab`?**  The brief believes the dependency runs
`rowLen_outTab → cellMem_at_sIdx → SlideData.mem_sIdx`, with
`one_le_rowLen_of_rowIdx` as the consumer.

A lesion cannot answer this: the `≤` half (`mem_sIdx`) is a *theorem*, not a
hypothesis, so there is nothing to weaken without editing its proof.  The exact
question is a **declaration-dependency** question, and Lean's own environment
answers it exactly — no guessing, no false negative from a tactic that happened
to find another route.

`getUsedConstants` of both the value and the type, transitively.  Over-reports if
anything, so a `false` here is a strong negative.
-/

open Lean

partial def transDeps (env : Environment) : List Name → NameSet → NameSet
  | [], acc => acc
  | c :: cs, acc =>
    if acc.contains c then transDeps env cs acc
    else
      let acc := acc.insert c
      let next : Array Name :=
        match env.find? c with
        | some ci => ((ci.value?.map Expr.getUsedConstants).getD #[]) ++ ci.type.getUsedConstants
        | none => #[]
      transDeps env (next.toList ++ cs) acc

def probes : List Name :=
  [ `TworowD4Kernel.PrefixLemma.SlideData.mem_sIdx          -- the `≤` half itself
  , `TworowD4Kernel.PrefixLemma.lastTrue_mem                -- its engine
  , `TworowD4Kernel.RowLen.cellMem_at_sIdx                  -- the believed bridge
  , `TworowD4Kernel.RowLen.one_le_rowLen_of_rowIdx          -- the believed consumer
  , `TworowD4Kernel.RemoveB.path_inj                        -- omitted from my own residue list
  , `TworowD4Kernel.Corner.corner_colIdx                    -- the 12-10 false hinge
  , `TworowD4Kernel.PrefixLemma.SlideData.mem_iff_le_sIdx   -- the `prefix` half
  -- KNOWN POSITIVES: these are rewritten with on the first line of `rowLen_outTab`'s
  -- proof, so a `not used` here condemns the instrument, not the development.
  , `TworowD4Kernel.RowLen.rowLen_eq_card_cellMem
  , `TworowD4Kernel.RowLen.outWidth_le
  , `Finset.card_le_card ]

def targets : List Name :=
  [ `TworowD4Kernel.RowLen.rowLen_outTab
  , `TworowD4Kernel.RowLen.alphaZ_outTab
  , `TworowD4Kernel.LeaveMu.leavemu ]

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  for t in targets do
    let deps := transDeps env [t] {}
    let hasVal := ((env.find? t).bind ConstantInfo.value?).isSome
    IO.println s!"--- {t} ({deps.size} transitive constants, value? present = {hasVal})"
    for q in probes do
      let mark := if deps.contains q then "CONSUMED" else "not used"
      IO.println s!"    {mark}  {q}"
