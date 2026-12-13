import KCore.Defs

/-! Case analysis for parity 1, smallest difference 5 (compiled evaluation). -/

theorem run_1_5_5 : PL.checkLabel 1 5 5 = true := by native_decide

theorem run_1_5_6 : PL.checkLabel 1 5 6 = true := by native_decide

theorem run_1_5_7 : PL.checkLabel 1 5 7 = true := by native_decide

theorem run_1_5_8 : PL.checkLabel 1 5 8 = true := by native_decide

theorem run_1_5_9 : PL.checkLabel 1 5 9 = true := by native_decide

