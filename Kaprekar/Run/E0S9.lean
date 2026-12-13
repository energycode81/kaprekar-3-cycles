import KCore.Defs

/-! Case analysis for parity 0, smallest difference 9 (compiled evaluation). -/

theorem run_0_9_9 : PL.checkLabel 0 9 9 = true := by native_decide

