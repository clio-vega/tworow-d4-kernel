/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RevStepC3

/-! Lesion (opposite quarter turn) fails (c), configurations 12–23. -/

namespace Q585RevStep

theorem lc_12 : ((good.drop 12).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_13 : ((good.drop 13).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_14 : ((good.drop 14).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_15 : ((good.drop 15).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_16 : ((good.drop 16).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_17 : ((good.drop 17).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_18 : ((good.drop 18).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_19 : ((good.drop 19).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_20 : ((good.drop 20).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_21 : ((good.drop 21).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_22 : ((good.drop 22).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_23 : ((good.drop 23).take 1).all (!partC lesion ·) = true := by decide +kernel

end Q585RevStep
