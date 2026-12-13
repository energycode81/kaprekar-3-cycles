import Kaprekar.Final

/-! # Conjecture 23 of Kauers–Koutschan (OEIS A164735): final assembly -/

namespace Kap

/-- 40 × (number of 3-cycle points, in terms of the parameter counts). -/
def T (n : ℕ) : ℤ := 40 * (((A6 n).card : ℤ) - ((D4 n).card : ℤ) + 3 * ((PYset n).card : ℤ))

theorem total' (q r : ℕ) (hr : r < 18) (h3 : 3 ≤ 18 * q + r) :
    T (18 * q + r) = 3 * conjPoly r (q : ℤ) := by
  interval_cases r
  · obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [show 18 * (t + 1) + 0 = 18 * t + 18 from by omega,
      show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 from Nat.cast_succ t]
    exact main_18 t
  · obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [show 18 * (t + 1) + 1 = 18 * t + 19 from by omega,
      show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 from Nat.cast_succ t]
    exact main_19 t
  · obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [show 18 * (t + 1) + 2 = 18 * t + 20 from by omega,
      show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 from Nat.cast_succ t]
    exact main_20 t
  · exact main_3 q
  · rcases q with _ | t
    · show T 4 = 3 * conjPoly 4 ((0 : ℕ) : ℤ)
      rw [Nat.cast_zero]
      exact base_4
    · rw [show 18 * (t + 1) + 4 = 18 * t + 22 from by omega,
        show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 from Nat.cast_succ t]
      exact main_22 t
  · exact main_5 q
  · rcases q with _ | t
    · show T 6 = 3 * conjPoly 6 ((0 : ℕ) : ℤ)
      rw [Nat.cast_zero]
      exact base_6
    · rw [show 18 * (t + 1) + 6 = 18 * t + 24 from by omega,
        show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 from Nat.cast_succ t]
      exact main_24 t
  · exact main_7 q
  · exact main_8 q
  · exact main_9 q
  · exact main_10 q
  · exact main_11 q
  · exact main_12 q
  · exact main_13 q
  · exact main_14 q
  · exact main_15 q
  · exact main_16 q
  · exact main_17 q

end Kap

open Kap in
/-- **Conjecture 23** (Kauers–Koutschan; OEIS A164735). -/
theorem conjecture23 : Conjecture23 := by
  unfold Conjecture23
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 18 ∧ n = 18 * q + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), by omega⟩
  have hmod : (18 * q + r) % 18 = r := by omega
  rw [hmod, show (((18 * q + r : ℕ) : ℤ) / 18) = (q : ℤ) from by omega]
  have ht := total' q r hr hn
  have hc := card_cycle (18 * q + r) (by omega)
  have hp := card_PX (18 * q + r)
  unfold numThreeCycles
  unfold T at ht
  rw [hc]
  generalize conjPoly r (q : ℤ) = c at ht ⊢
  generalize (PXset (18 * q + r)).card = x at hp ⊢
  generalize (PYset (18 * q + r)).card = y at ht ⊢
  generalize (A6 (18 * q + r)).card = a at ht hp
  generalize (D4 (18 * q + r)).card = d at ht hp
  omega

#print axioms conjecture23
