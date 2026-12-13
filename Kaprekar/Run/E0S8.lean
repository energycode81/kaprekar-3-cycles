import KCore.Defs

/-! Case analysis for parity 0, smallest difference 8 (compiled evaluation). -/

theorem run_0_8_8 : PL.checkLabel 0 8 8 = true := by native_decide

theorem run_0_8_9 : PL.checkLabel 0 8 9 = true := by native_decide

