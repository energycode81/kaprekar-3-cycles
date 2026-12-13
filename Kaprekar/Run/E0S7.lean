import KCore.Defs

/-! Case analysis for parity 0, smallest difference 7 (compiled evaluation). -/

theorem run_0_7_7 : PL.checkLabel 0 7 7 = true := by native_decide

theorem run_0_7_8 : PL.checkLabel 0 7 8 = true := by native_decide

theorem run_0_7_9 : PL.checkLabel 0 7 9 = true := by native_decide

