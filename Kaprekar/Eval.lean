import Kaprekar.Sound

/-! # Explicit form of each layer of the Kaprekar step (generated file) -/

deriving instance DecidableEq for PL.E

namespace PL

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem layerA_eq : layerA = [
      .inp 0,
      .inp 1,
      .inp 2,
      .inp 3,
      .inp 4,
      .inp 5,
      .inp 6,
      .inp 7,
      .inp 8,
      .inp 9,
      .inp 10,
      .max (.min (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.max (.min (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))) (.max (.min (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.const 0))))))) (.max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.const 0)))))))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.const 0))))))))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.const 0)))))))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.const 0))))))))))))))))))] := by decide

theorem layerB_eq : layerB = [
      .inp 11,
      .max (.min (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.max (.min (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))) (.max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.const 0))))))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.const 0)))))))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.const 0))))))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.const 0)))))))))))))))),
      .max (.min (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.const 0))))))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.const 0)))))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.const 0)))))))))))))),
      .max (.min (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.const 0))))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.const 0)))))))))))),
      .max (.min (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.const 0)))))))))),
      .max (.min (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0))))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0))))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.const 0)))))))),
      .max (.min (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))) (.add (.inp 0) (.const 0))) (.max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.add (.inp 1) (.const 0)))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.const 0)))))),
      .max (.min (.add (.inp 8) (.add (.inp 9) (.const 0))) (.add (.inp 0) (.const 0))) (.min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.add (.inp 1) (.const 0)))),
      .min (.add (.inp 9) (.const 0)) (.add (.inp 0) (.const 0)),
      .add (.inp 0) (.add (.inp 1) (.add (.inp 2) (.add (.inp 3) (.add (.inp 4) (.add (.inp 5) (.add (.inp 6) (.add (.inp 7) (.add (.inp 8) (.add (.inp 9) (.const 0)))))))))),
      .inp 10] := by decide

theorem layerC_eq : layerC = [
      .inp 0,
      .inp 1,
      .inp 2,
      .inp 3,
      .inp 4,
      .inp 5,
      .inp 6,
      .inp 7,
      .inp 8,
      .inp 9,
      .inp 10,
      .ite (.sub (.inp 0) (.inp 1)) (.const 1) (.ite (.sub (.inp 1) (.inp 2)) (.const 2) (.ite (.sub (.inp 2) (.inp 3)) (.const 3) (.ite (.sub (.inp 3) (.inp 4)) (.const 4) (.ite (.sub (.inp 4) (.inp 5)) (.const 5) (.ite (.sub (.inp 5) (.inp 6)) (.const 6) (.ite (.sub (.inp 6) (.inp 7)) (.const 7) (.ite (.sub (.inp 7) (.inp 8)) (.const 8) (.ite (.inp 8) (.const 9) (.const 0))))))))),
      .ite (.inp 8) (.const 9) (.ite (.inp 7) (.const 8) (.ite (.inp 6) (.const 7) (.ite (.inp 5) (.const 6) (.ite (.inp 4) (.const 5) (.ite (.inp 3) (.const 4) (.ite (.inp 2) (.const 3) (.ite (.inp 1) (.const 2) (.ite (.inp 0) (.const 1) (.const 0))))))))),
      .ite (.inp 0) (.ite (.inp 1) (.const 1) (.ite (.sub (.inp 0) (.const 1)) (.const 1) (.const 0))) (.const 0)] := by decide

theorem layerD_eq : layerD = [
      .sub (.add (.inp 8) (.ite (.add (.sub (.inp 11) (.const 1)) (.const 1)) (.ite (.add (.sub (.const 1) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 9)) (.const 1)) (.ite (.add (.sub (.const 9) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 0) (.inp 1)) (.sub (.inp 7) (.inp 8))) (.ite (.add (.sub (.inp 11) (.const 1)) (.const 1)) (.ite (.add (.sub (.const 1) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 2)) (.const 1)) (.ite (.add (.sub (.const 2) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 8)) (.const 1)) (.ite (.add (.sub (.const 8) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 9)) (.const 1)) (.ite (.add (.sub (.const 9) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 1) (.inp 2)) (.sub (.inp 6) (.inp 7))) (.ite (.add (.sub (.inp 11) (.const 2)) (.const 1)) (.ite (.add (.sub (.const 2) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 3)) (.const 1)) (.ite (.add (.sub (.const 3) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 7)) (.const 1)) (.ite (.add (.sub (.const 7) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 8)) (.const 1)) (.ite (.add (.sub (.const 8) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 2) (.inp 3)) (.sub (.inp 5) (.inp 6))) (.ite (.add (.sub (.inp 11) (.const 3)) (.const 1)) (.ite (.add (.sub (.const 3) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 4)) (.const 1)) (.ite (.add (.sub (.const 4) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 6)) (.const 1)) (.ite (.add (.sub (.const 6) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 7)) (.const 1)) (.ite (.add (.sub (.const 7) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 3) (.inp 4)) (.sub (.inp 4) (.inp 5))) (.ite (.add (.sub (.inp 11) (.const 4)) (.const 1)) (.ite (.add (.sub (.const 4) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 5)) (.const 1)) (.ite (.add (.sub (.const 5) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 5)) (.const 1)) (.ite (.add (.sub (.const 5) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 6)) (.const 1)) (.ite (.add (.sub (.const 6) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 4) (.inp 5)) (.sub (.inp 3) (.inp 4))) (.ite (.add (.sub (.inp 11) (.const 5)) (.const 1)) (.ite (.add (.sub (.const 5) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 6)) (.const 1)) (.ite (.add (.sub (.const 6) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 4)) (.const 1)) (.ite (.add (.sub (.const 4) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 5)) (.const 1)) (.ite (.add (.sub (.const 5) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 5) (.inp 6)) (.sub (.inp 2) (.inp 3))) (.ite (.add (.sub (.inp 11) (.const 6)) (.const 1)) (.ite (.add (.sub (.const 6) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 7)) (.const 1)) (.ite (.add (.sub (.const 7) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 3)) (.const 1)) (.ite (.add (.sub (.const 3) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 4)) (.const 1)) (.ite (.add (.sub (.const 4) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 6) (.inp 7)) (.sub (.inp 1) (.inp 2))) (.ite (.add (.sub (.inp 11) (.const 7)) (.const 1)) (.ite (.add (.sub (.const 7) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 8)) (.const 1)) (.ite (.add (.sub (.const 8) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 2)) (.const 1)) (.ite (.add (.sub (.const 2) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 3)) (.const 1)) (.ite (.add (.sub (.const 3) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.sub (.add (.sub (.inp 7) (.inp 8)) (.sub (.inp 0) (.inp 1))) (.ite (.add (.sub (.inp 11) (.const 8)) (.const 1)) (.ite (.add (.sub (.const 8) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 11) (.const 9)) (.const 1)) (.ite (.add (.sub (.const 9) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 1)) (.const 1)) (.ite (.add (.sub (.const 1) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 2)) (.const 1)) (.ite (.add (.sub (.const 2) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .add (.sub (.add (.inp 8) (.sub (.inp 9) (.add (.inp 0) (.inp 0)))) (.ite (.add (.sub (.inp 11) (.const 9)) (.const 1)) (.ite (.add (.sub (.const 9) (.inp 11)) (.const 1)) (.const 1) (.const 0)) (.const 0))) (.ite (.add (.sub (.inp 12) (.const 1)) (.const 1)) (.ite (.add (.sub (.const 1) (.inp 12)) (.const 1)) (.const 1) (.const 0)) (.const 0)),
      .inp 10,
      .inp 13] := by decide

theorem evalA (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a : Int) :
    runL layerA [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] =
      [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k,
        max (min (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))))) (r0 + 0)) (max (min (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))))) (r0 + (r1 + 0))) (max (min (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))) (r0 + (r1 + (r2 + 0)))) (max (min (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))) (r0 + (r1 + (r2 + (r3 + 0))))) (max (min (r5 + (r6 + (r7 + (r8 + (r9 + 0))))) (r0 + (r1 + (r2 + (r3 + (r4 + 0)))))) (max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + 0))))))) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + 0)))))))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + 0))))))))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + 0)))))))))))))))))] := by
  rw [layerA_eq]
  simp only [runL, List.map_cons, List.map_nil, E.eval, nthI]
  all_goals rfl

theorem evalB (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k d1 : Int) :
    runL layerB [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, d1] =
      [d1,
        max (min (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))))) (r0 + 0)) (max (min (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))) (r0 + (r1 + 0))) (max (min (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))) (r0 + (r1 + (r2 + 0)))) (max (min (r5 + (r6 + (r7 + (r8 + (r9 + 0))))) (r0 + (r1 + (r2 + (r3 + 0))))) (max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + (r1 + (r2 + (r3 + (r4 + 0)))))) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + 0))))))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + 0)))))))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + 0))))))))))))))),
        max (min (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))) (r0 + 0)) (max (min (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))) (r0 + (r1 + 0))) (max (min (r5 + (r6 + (r7 + (r8 + (r9 + 0))))) (r0 + (r1 + (r2 + 0)))) (max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + (r1 + (r2 + (r3 + 0))))) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + (r2 + (r3 + (r4 + 0)))))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + 0))))))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + 0))))))))))))),
        max (min (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))) (r0 + 0)) (max (min (r5 + (r6 + (r7 + (r8 + (r9 + 0))))) (r0 + (r1 + 0))) (max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + (r1 + (r2 + 0)))) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + (r2 + (r3 + 0))))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + (r3 + (r4 + 0)))))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + 0))))))))))),
        max (min (r5 + (r6 + (r7 + (r8 + (r9 + 0))))) (r0 + 0)) (max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + (r1 + 0))) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + (r2 + 0)))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + (r3 + 0))))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + (r4 + 0))))))))),
        max (min (r6 + (r7 + (r8 + (r9 + 0)))) (r0 + 0)) (max (min (r7 + (r8 + (r9 + 0))) (r0 + (r1 + 0))) (max (min (r8 + (r9 + 0)) (r0 + (r1 + (r2 + 0)))) (min (r9 + 0) (r0 + (r1 + (r2 + (r3 + 0))))))),
        max (min (r7 + (r8 + (r9 + 0))) (r0 + 0)) (max (min (r8 + (r9 + 0)) (r0 + (r1 + 0))) (min (r9 + 0) (r0 + (r1 + (r2 + 0))))),
        max (min (r8 + (r9 + 0)) (r0 + 0)) (min (r9 + 0) (r0 + (r1 + 0))),
        min (r9 + 0) (r0 + 0),
        r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))))), k] := by
  rw [layerB_eq]
  simp only [runL, List.map_cons, List.map_nil, E.eval, nthI]
  all_goals rfl

theorem evalC (d1 d2 d3 d4 d5 d6 d7 d8 d9 n k : Int) :
    runL layerC [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k] =
      [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k,
        if 1 ≤ d1 - d2 then 1 else (if 1 ≤ d2 - d3 then 2 else (if 1 ≤ d3 - d4 then 3 else (if 1 ≤ d4 - d5 then 4 else (if 1 ≤ d5 - d6 then 5 else (if 1 ≤ d6 - d7 then 6 else (if 1 ≤ d7 - d8 then 7 else (if 1 ≤ d8 - d9 then 8 else (if 1 ≤ d9 then 9 else (0))))))))),
        if 1 ≤ d9 then 9 else (if 1 ≤ d8 then 8 else (if 1 ≤ d7 then 7 else (if 1 ≤ d6 then 6 else (if 1 ≤ d5 then 5 else (if 1 ≤ d4 then 4 else (if 1 ≤ d3 then 3 else (if 1 ≤ d2 then 2 else (if 1 ≤ d1 then 1 else (0))))))))),
        if 1 ≤ d1 then (if 1 ≤ d2 then 1 else (if 1 ≤ d1 - 1 then 1 else 0)) else 0] := by
  rw [layerC_eq]
  simp only [runL, List.map_cons, List.map_nil, E.eval, nthI]
  all_goals rfl

theorem evalD (d1 d2 d3 d4 d5 d6 d7 d8 d9 n k s t al : Int) :
    runL layerD [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k, s, t, al] =
      [d9 + (if 1 ≤ s - 1 + 1 then (if 1 ≤ 1 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 9 + 1 then (if 1 ≤ 9 - t + 1 then 1 else 0) else 0),
        (d1 - d2) + (d8 - d9) - (if 1 ≤ s - 1 + 1 then (if 1 ≤ 1 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 2 + 1 then (if 1 ≤ 2 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 8 + 1 then (if 1 ≤ 8 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 9 + 1 then (if 1 ≤ 9 - t + 1 then 1 else 0) else 0),
        (d2 - d3) + (d7 - d8) - (if 1 ≤ s - 2 + 1 then (if 1 ≤ 2 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 3 + 1 then (if 1 ≤ 3 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 7 + 1 then (if 1 ≤ 7 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 8 + 1 then (if 1 ≤ 8 - t + 1 then 1 else 0) else 0),
        (d3 - d4) + (d6 - d7) - (if 1 ≤ s - 3 + 1 then (if 1 ≤ 3 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 4 + 1 then (if 1 ≤ 4 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 6 + 1 then (if 1 ≤ 6 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 7 + 1 then (if 1 ≤ 7 - t + 1 then 1 else 0) else 0),
        (d4 - d5) + (d5 - d6) - (if 1 ≤ s - 4 + 1 then (if 1 ≤ 4 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 5 + 1 then (if 1 ≤ 5 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 5 + 1 then (if 1 ≤ 5 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 6 + 1 then (if 1 ≤ 6 - t + 1 then 1 else 0) else 0),
        (d5 - d6) + (d4 - d5) - (if 1 ≤ s - 5 + 1 then (if 1 ≤ 5 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 6 + 1 then (if 1 ≤ 6 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 4 + 1 then (if 1 ≤ 4 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 5 + 1 then (if 1 ≤ 5 - t + 1 then 1 else 0) else 0),
        (d6 - d7) + (d3 - d4) - (if 1 ≤ s - 6 + 1 then (if 1 ≤ 6 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 7 + 1 then (if 1 ≤ 7 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 3 + 1 then (if 1 ≤ 3 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 4 + 1 then (if 1 ≤ 4 - t + 1 then 1 else 0) else 0),
        (d7 - d8) + (d2 - d3) - (if 1 ≤ s - 7 + 1 then (if 1 ≤ 7 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 8 + 1 then (if 1 ≤ 8 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 2 + 1 then (if 1 ≤ 2 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 3 + 1 then (if 1 ≤ 3 - t + 1 then 1 else 0) else 0),
        (d8 - d9) + (d1 - d2) - (if 1 ≤ s - 8 + 1 then (if 1 ≤ 8 - s + 1 then 1 else 0) else 0) + (if 1 ≤ s - 9 + 1 then (if 1 ≤ 9 - s + 1 then 1 else 0) else 0) - (if 1 ≤ t - 1 + 1 then (if 1 ≤ 1 - t + 1 then 1 else 0) else 0) + (if 1 ≤ t - 2 + 1 then (if 1 ≤ 2 - t + 1 then 1 else 0) else 0),
        d9 + (n - (d1 + d1)) - (if 1 ≤ s - 9 + 1 then (if 1 ≤ 9 - s + 1 then 1 else 0) else 0) + (if 1 ≤ t - 1 + 1 then (if 1 ≤ 1 - t + 1 then 1 else 0) else 0),
        k, al] := by
  rw [layerD_eq]
  simp only [runL, List.map_cons, List.map_nil, E.eval, nthI]
  all_goals rfl

end PL
