import KCore.Defs

/-! Case analysis for parity 1, smallest difference 7 (compiled evaluation). -/

theorem run_1_7_7 : PL.checkLabel 1 7 7 = true := by native_decide

theorem run_1_7_8 : PL.checkLabel 1 7 8 = true := by native_decide

theorem run_1_7_9 : PL.checkLabel 1 7 9 = true := by native_decide

