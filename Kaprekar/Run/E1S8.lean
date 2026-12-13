import KCore.Defs

/-! Case analysis for parity 1, smallest difference 8 (compiled evaluation). -/

theorem run_1_8_8 : PL.checkLabel 1 8 8 = true := by native_decide

theorem run_1_8_9 : PL.checkLabel 1 8 9 = true := by native_decide

