import TworowD4Kernel.Q602RowLen

/-- Negative control: a planted `sorry` in the SAME invocation, so a green read
above is meaningful rather than a silent no-op. -/
theorem bad_control_1210 : 2 + 2 = 5 := by sorry

open TworowD4Kernel.RowLen

#print axioms TworowD4Kernel.RowLen.rowLen_outTab
#print axioms TworowD4Kernel.RowLen.alphaZ_outTab
#print axioms TworowD4Kernel.RowLen.cellMem_outTab_of_ne
#print axioms TworowD4Kernel.RowLen.one_le_rowLen_of_rowIdx
#print axioms TworowD4Kernel.RowLen.udkp_iff_rec_of_derived_slide_of_outTab
#print axioms TworowD4Kernel.RowLen.udkp_on_fixture_hbeta_free
#print axioms TworowD4Kernel.RowLen.outTab_eq_remB_chain
#print axioms TworowD4Kernel.RowLen.remSlide_semistandard
#print axioms TworowD4Kernel.RowLen.rowLen_outTab_on_fixture
#print axioms bad_control_1210
