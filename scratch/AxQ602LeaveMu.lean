import TworowD4Kernel.Q602LeaveMu

/-!
Axiom audit for `TworowD4Kernel.Q602LeaveMu`, with its own negative control.

`#print axioms` is an allowlist: it prints what a declaration depends on, so
"no `sorryAx`" is evidence only against a known positive in the same `lean`
invocation.  `bad_control_1211` is that positive.  Run:

  lean scratch/AxQ602LeaveMu.lean   (with LEAN_PATH set, see the snapshot note)

and check that every real declaration prints exactly
`[propext, Classical.choice, Quot.sound]` while the control prints `sorryAx`.
-/

namespace Control
/-- The known positive. -/
theorem bad_control_1211 : 0 = 1 := by sorry
end Control

open TworowD4Kernel.LeaveMu

-- the negative control FIRST, so a truncated log still shows it
#print axioms Control.bad_control_1211

#print axioms TworowD4Kernel.LeaveMu.leavemu
#print axioms TworowD4Kernel.LeaveMu.leavemu_neighbours
#print axioms TworowD4Kernel.LeaveMu.entry_pos
#print axioms TworowD4Kernel.LeaveMu.notMem_mu_of_ge
#print axioms TworowD4Kernel.LeaveMu.mem_mu_of_mem_mu_succ
#print axioms TworowD4Kernel.LeaveMu.mu_le_succ
#print axioms TworowD4Kernel.LeaveMu.mu_antitone
#print axioms TworowD4Kernel.LeaveMu.IsPath.col_le_succ
#print axioms TworowD4Kernel.LeaveMu.IsPath.col_mono
#print axioms TworowD4Kernel.LeaveMu.pathIter_ge
#print axioms TworowD4Kernel.LeaveMu.pathIter_ne
#print axioms TworowD4Kernel.LeaveMu.remP_corner
#print axioms TworowD4Kernel.LeaveMu.remP_strict
#print axioms TworowD4Kernel.LeaveMu.remMu
#print axioms TworowD4Kernel.LeaveMu.leavemu_on_fixture
#print axioms TworowD4Kernel.LeaveMu.leavemu_on_fixture_cells
#print axioms TworowD4Kernel.LeaveMu.entry_pos_on_fixture
#print axioms TworowD4Kernel.LeaveMu.lesTabHyps
#print axioms TworowD4Kernel.LeaveMu.lesP_corner
#print axioms TworowD4Kernel.LeaveMu.lesP_not_strict
#print axioms TworowD4Kernel.LeaveMu.lesP_pathLen
#print axioms TworowD4Kernel.LeaveMu.lesion_hstrict_false
