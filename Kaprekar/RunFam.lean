import KCore.Fam

/-! Each family is mapped by one step onto the stated family (compiled evaluation). -/

theorem runX0 : PL.checkStep (PL.famX 0) (PL.famX' 0) = true := by native_decide
theorem runX1 : PL.checkStep (PL.famX 1) (PL.famX' 1) = true := by native_decide
theorem runYA : PL.checkStep PL.famYA PL.famYB = true := by native_decide
theorem runYB : PL.checkStep PL.famYB PL.famYC = true := by native_decide
theorem runYC : PL.checkStep PL.famYC PL.famYA = true := by native_decide
