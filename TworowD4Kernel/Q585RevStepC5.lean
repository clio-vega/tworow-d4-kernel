/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RevStepC4

/-! Cut lesion for Lemma rev (c): with the (S2) across-edge cut dropped, a compatible x-rule competitor of `G′`
survives in each of the 12 configurations 0,4,5,7,9,11,12,14,15,19,20,22 (`#eval` this session: 4 rivals in
each, 0 in the other 12). The exact count `length == 4` as a `decide` did not finish in 14 min. `isEmpty` is lazy. -/

namespace Q585RevStep

theorem nc_0 : ((good.drop 0).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_4 : ((good.drop 4).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_5 : ((good.drop 5).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_7 : ((good.drop 7).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_9 : ((good.drop 9).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_11 : ((good.drop 11).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_12 : ((good.drop 12).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_14 : ((good.drop 14).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_15 : ((good.drop 15).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_19 : ((good.drop 19).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_20 : ((good.drop 20).take 1).all (!partCnoCut star ·) = true := by decide +kernel
theorem nc_22 : ((good.drop 22).take 1).all (!partCnoCut star ·) = true := by decide +kernel

end Q585RevStep
