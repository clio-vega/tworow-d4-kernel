/-
Copyright (c) 2026 Clio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clio
-/
import TworowD4Kernel.Q585RevStepC2

/-! Lesion (opposite quarter turn) fails (c), configurations 0–11. -/

namespace Q585RevStep

theorem lc_0 : ((good.drop 0).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_1 : ((good.drop 1).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_2 : ((good.drop 2).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_3 : ((good.drop 3).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_4 : ((good.drop 4).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_5 : ((good.drop 5).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_6 : ((good.drop 6).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_7 : ((good.drop 7).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_8 : ((good.drop 8).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_9 : ((good.drop 9).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_10 : ((good.drop 10).take 1).all (!partC lesion ·) = true := by decide +kernel
theorem lc_11 : ((good.drop 11).take 1).all (!partC lesion ·) = true := by decide +kernel

end Q585RevStep
