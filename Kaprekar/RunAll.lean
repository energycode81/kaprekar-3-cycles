import Mathlib.Tactic
import Kaprekar.Run.E0S1
import Kaprekar.Run.E0S2
import Kaprekar.Run.E0S3
import Kaprekar.Run.E0S4
import Kaprekar.Run.E0S5
import Kaprekar.Run.E0S6
import Kaprekar.Run.E0S7
import Kaprekar.Run.E0S8
import Kaprekar.Run.E0S9
import Kaprekar.Run.E1S1
import Kaprekar.Run.E1S2
import Kaprekar.Run.E1S3
import Kaprekar.Run.E1S4
import Kaprekar.Run.E1S5
import Kaprekar.Run.E1S6
import Kaprekar.Run.E1S7
import Kaprekar.Run.E1S8
import Kaprekar.Run.E1S9

attribute [local irreducible] PL.checkLabel

/-- The checker succeeds for both parities and every label pair `1 ≤ s ≤ t ≤ 9`. -/
theorem checkAll (eps : Int) (s t : Nat) (he : eps = 0 ∨ eps = 1) (hs : 1 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 9) : PL.checkLabel eps s t = true := by
  have hs9 : s ≤ 9 := le_trans hst ht
  rcases he with rfl | rfl
  · interval_cases s
    · interval_cases t
      exacts [run_0_1_1, run_0_1_2, run_0_1_3, run_0_1_4, run_0_1_5, run_0_1_6, run_0_1_7, run_0_1_8, run_0_1_9]
    · interval_cases t
      exacts [run_0_2_2, run_0_2_3, run_0_2_4, run_0_2_5, run_0_2_6, run_0_2_7, run_0_2_8, run_0_2_9]
    · interval_cases t
      exacts [run_0_3_3, run_0_3_4, run_0_3_5, run_0_3_6, run_0_3_7, run_0_3_8, run_0_3_9]
    · interval_cases t
      exacts [run_0_4_4, run_0_4_5, run_0_4_6, run_0_4_7, run_0_4_8, run_0_4_9]
    · interval_cases t
      exacts [run_0_5_5, run_0_5_6, run_0_5_7, run_0_5_8, run_0_5_9]
    · interval_cases t
      exacts [run_0_6_6, run_0_6_7, run_0_6_8, run_0_6_9]
    · interval_cases t
      exacts [run_0_7_7, run_0_7_8, run_0_7_9]
    · interval_cases t
      exacts [run_0_8_8, run_0_8_9]
    · interval_cases t
      exacts [run_0_9_9]
  · interval_cases s
    · interval_cases t
      exacts [run_1_1_1, run_1_1_2, run_1_1_3, run_1_1_4, run_1_1_5, run_1_1_6, run_1_1_7, run_1_1_8, run_1_1_9]
    · interval_cases t
      exacts [run_1_2_2, run_1_2_3, run_1_2_4, run_1_2_5, run_1_2_6, run_1_2_7, run_1_2_8, run_1_2_9]
    · interval_cases t
      exacts [run_1_3_3, run_1_3_4, run_1_3_5, run_1_3_6, run_1_3_7, run_1_3_8, run_1_3_9]
    · interval_cases t
      exacts [run_1_4_4, run_1_4_5, run_1_4_6, run_1_4_7, run_1_4_8, run_1_4_9]
    · interval_cases t
      exacts [run_1_5_5, run_1_5_6, run_1_5_7, run_1_5_8, run_1_5_9]
    · interval_cases t
      exacts [run_1_6_6, run_1_6_7, run_1_6_8, run_1_6_9]
    · interval_cases t
      exacts [run_1_7_7, run_1_7_8, run_1_7_9]
    · interval_cases t
      exacts [run_1_8_8, run_1_8_9]
    · interval_cases t
      exacts [run_1_9_9]
