import Kaprekar.FamStep

/-! # From single steps to 3-cycles of numbers (partly generated) -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem condFixed_eq : condFixed = [
      .sub (.inp 12) (.add (.inp 0) (.const 0)),
      .sub (.add (.inp 0) (.const 0)) (.inp 12),
      .sub (.inp 13) (.add (.inp 1) (.const 0)),
      .sub (.add (.inp 1) (.const 0)) (.inp 13),
      .sub (.inp 14) (.add (.inp 2) (.const 0)),
      .sub (.add (.inp 2) (.const 0)) (.inp 14),
      .sub (.inp 15) (.add (.inp 3) (.const 0)),
      .sub (.add (.inp 3) (.const 0)) (.inp 15),
      .sub (.inp 16) (.add (.inp 4) (.const 0)),
      .sub (.add (.inp 4) (.const 0)) (.inp 16),
      .sub (.inp 17) (.add (.inp 5) (.const 0)),
      .sub (.add (.inp 5) (.const 0)) (.inp 17),
      .sub (.inp 18) (.add (.inp 6) (.const 0)),
      .sub (.add (.inp 6) (.const 0)) (.inp 18),
      .sub (.inp 19) (.add (.inp 7) (.const 0)),
      .sub (.add (.inp 7) (.const 0)) (.inp 19),
      .sub (.inp 20) (.add (.inp 8) (.const 0)),
      .sub (.add (.inp 8) (.const 0)) (.inp 20),
      .sub (.inp 21) (.add (.inp 9) (.const 0)),
      .sub (.add (.inp 9) (.const 0)) (.inp 21)] := by decide
theorem condX_eq : condX = [
      .sub (.inp 1) (.add (.inp 8) (.const 0)),
      .sub (.add (.inp 8) (.const 0)) (.inp 1),
      .sub (.inp 2) (.add (.inp 7) (.const 0)),
      .sub (.add (.inp 7) (.const 0)) (.inp 2),
      .sub (.inp 3) (.add (.inp 6) (.const 0)),
      .sub (.add (.inp 6) (.const 0)) (.inp 3),
      .sub (.inp 4) (.add (.inp 5) (.const 0)),
      .sub (.add (.inp 5) (.const 0)) (.inp 4),
      .sub (.inp 0) (.const 1),
      .sub (.inp 9) (.inp 0),
      .sub (.inp 1) (.add (.sub (.inp 9) (.inp 0)) (.const 1)),
      .sub (.inp 2) (.add (.sub (.inp 9) (.inp 0)) (.const 1)),
      .sub (.inp 4) (.add (.sub (.inp 9) (.inp 0)) (.const 1)),
      .sub (.inp 3) (.sub (.inp 9) (.inp 0))] := by decide
theorem condYA_eq : condYA = [
      .sub (.inp 0) (.const 0),
      .sub (.const 0) (.inp 0),
      .sub (.inp 1) (.const 0),
      .sub (.const 0) (.inp 1),
      .sub (.inp 9) (.const 0),
      .sub (.const 0) (.inp 9),
      .sub (.inp 8) (.const 1),
      .sub (.const 1) (.inp 8),
      .sub (.inp 4) (.add (.inp 5) (.const 0)),
      .sub (.add (.inp 5) (.const 0)) (.inp 4),
      .sub (.inp 4) (.const 1),
      .sub (.inp 6) (.add (.inp 3) (.const 1)),
      .sub (.add (.inp 3) (.const 1)) (.inp 6),
      .sub (.inp 3) (.const 1),
      .sub (.inp 2) (.add (.inp 7) (.const 2)),
      .sub (.add (.inp 7) (.const 2)) (.inp 2)] := by decide
theorem condYB_eq : condYB = [
      .sub (.inp 0) (.const 1),
      .sub (.const 1) (.inp 0),
      .sub (.inp 2) (.const 0),
      .sub (.const 0) (.inp 2),
      .sub (.inp 7) (.const 0),
      .sub (.const 0) (.inp 7),
      .sub (.inp 9) (.const 0),
      .sub (.const 0) (.inp 9),
      .sub (.inp 8) (.add (.inp 1) (.const 1)),
      .sub (.add (.inp 1) (.const 1)) (.inp 8),
      .sub (.inp 6) (.add (.inp 3) (.const 1)),
      .sub (.add (.inp 3) (.const 1)) (.inp 6),
      .sub (.inp 3) (.const 1),
      .sub (.inp 4) (.add (.inp 5) (.const 1)),
      .sub (.add (.inp 5) (.const 1)) (.inp 4),
      .sub (.inp 5) (.const 1)] := by decide
theorem condYC_eq : condYC = [
      .sub (.inp 0) (.const 1),
      .sub (.const 1) (.inp 0),
      .sub (.inp 4) (.const 0),
      .sub (.const 0) (.inp 4),
      .sub (.inp 5) (.const 0),
      .sub (.const 0) (.inp 5),
      .sub (.inp 9) (.const 0),
      .sub (.const 0) (.inp 9),
      .sub (.inp 8) (.add (.inp 1) (.const 2)),
      .sub (.add (.inp 1) (.const 2)) (.inp 8),
      .sub (.inp 2) (.add (.inp 7) (.const 1)),
      .sub (.add (.inp 7) (.const 1)) (.inp 2),
      .sub (.inp 7) (.const 1),
      .sub (.inp 3) (.add (.inp 6) (.const 0)),
      .sub (.add (.inp 6) (.const 0)) (.inp 3),
      .sub (.inp 3) (.const 1)] := by decide

/-- The goal of the case analysis in plain terms. -/
theorem goal_explicit (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 k' a' : ℤ)
    (h : GoalI ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] ++ [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k', a'])) :
    (q0 = r0 ∧ q1 = r1 ∧ q2 = r2 ∧ q3 = r3 ∧ q4 = r4 ∧ q5 = r5 ∧ q6 = r6 ∧ q7 = r7 ∧ q8 = r8 ∧ q9 = r9) ∨
    (r1 = r8 ∧ r2 = r7 ∧ r3 = r6 ∧ r4 = r5 ∧ 1 ≤ r0 ∧ r0 ≤ r9 ∧ r9 - r0 + 1 ≤ r1 ∧ r9 - r0 + 1 ≤ r2 ∧ r9 - r0 + 1 ≤ r4 ∧ r9 - r0 ≤ r3) ∨
    (r0 = 0 ∧ r1 = 0 ∧ r9 = 0 ∧ r8 = 1 ∧ r4 = r5 ∧ 1 ≤ r4 ∧ r6 = r3 + 1 ∧ 1 ≤ r3 ∧ r2 = r7 + 2) ∨
    (r0 = 1 ∧ r2 = 0 ∧ r7 = 0 ∧ r9 = 0 ∧ r8 = r1 + 1 ∧ r6 = r3 + 1 ∧ 1 ≤ r3 ∧ r4 = r5 + 1 ∧ 1 ≤ r5) ∨
    (r0 = 1 ∧ r4 = 0 ∧ r5 = 0 ∧ r9 = 0 ∧ r8 = r1 + 2 ∧ r2 = r7 + 1 ∧ 1 ≤ r7 ∧ r3 = r6 ∧ 1 ≤ r3) := by
  obtain ⟨cs, hcs, hall⟩ := h
  simp only [goalConds, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl
  · rw [condFixed_eq] at hall
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.eval, nthI, List.cons_append, List.nil_append] at hall
    left
    omega
  · rw [condX_eq] at hall
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.eval, nthI, List.cons_append, List.nil_append] at hall
    right; left
    omega
  · rw [condYA_eq] at hall
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.eval, nthI, List.cons_append, List.nil_append] at hall
    right; right; left
    omega
  · rw [condYB_eq] at hall
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.eval, nthI, List.cons_append, List.nil_append] at hall
    right; right; right; left
    omega
  · rw [condYC_eq] at hall
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, E.eval, nthI, List.cons_append, List.nil_append] at hall
    right; right; right; right
    omega

/-- the ten digit counts of a number -/
def cl (x : ℕ) : List ℕ :=
  [cnt 0 (Nat.digits 10 x), cnt 1 (Nat.digits 10 x), cnt 2 (Nat.digits 10 x), cnt 3 (Nat.digits 10 x), cnt 4 (Nat.digits 10 x), cnt 5 (Nat.digits 10 x), cnt 6 (Nat.digits 10 x), cnt 7 (Nat.digits 10 x), cnt 8 (Nat.digits 10 x), cnt 9 (Nat.digits 10 x)]

theorem stateN_stL (x : ℕ) : stateN x = stL (cl x) ((Nat.digits 10 x).length / 2) := by
  simp [stateN, stateOf, stL, cl]

theorem val_lt : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 9) → val l < 10 ^ l.length
  | [], _ => by simp [val]
  | d :: r, h => by
    have hd : d ≤ 9 := h d (by simp)
    have ih := val_lt r (fun x hx => h x (by simp [hx]))
    simp only [val, List.length_cons, pow_succ]
    have : (d : ℤ) ≤ 9 := by exact_mod_cast hd
    linarith

theorem len_kap_le (y : ℕ) :
    (Nat.digits 10 (kaprekar y)).length ≤ (Nat.digits 10 y).length := by
  apply len_digits_le
  have h1 : kaprekar y ≤ Nat.ofDigits 10 (sortedDigits y) := Nat.sub_le _ _
  have h2 := val_lt (sortedDigits y) (sortedDigits_le9 y)
  rw [← val_ofDigits, sortedDigits_length] at h2
  have h3 : Nat.ofDigits 10 (sortedDigits y) < 10 ^ (Nat.digits 10 y).length := by
    exact_mod_cast h2
  omega

theorem sorted_perm_eq : ∀ (l1 l2 : List ℕ), l1.Pairwise (· ≤ ·) → l2.Pairwise (· ≤ ·) →
    l1.Perm l2 → l1 = l2
  | [], l2, _, _, hp => by
    have := hp.length_eq
    cases l2 with
    | nil => rfl
    | cons b r => simp at this
  | a :: r, l2, h1, h2, hp => by
    cases l2 with
    | nil =>
      have := hp.length_eq
      simp at this
    | cons b r2 =>
      rw [List.pairwise_cons] at h1 h2
      have ha : a ∈ b :: r2 := hp.mem_iff.mp (by simp)
      have hb : b ∈ a :: r := hp.mem_iff.mpr (by simp)
      have hab : a = b := by
        rcases List.mem_cons.mp ha with e | e
        · exact e
        · rcases List.mem_cons.mp hb with e' | e'
          · exact e'.symm
          · exact Nat.le_antisymm (h1.1 b e') (h2.1 a e)
      subst hab
      rw [sorted_perm_eq r r2 h1.2 h2.2 (List.Perm.cons_inv hp)]

/-- Numbers with the same digit counts have the same Kaprekar image. -/
theorem same_cl (x y : ℕ) (h : cl x = cl y) : kaprekar x = kaprekar y := by
  simp only [cl, List.cons.injEq, and_true] at h
  have hperm : (Nat.digits 10 x).Perm (Nat.digits 10 y) := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a ≤ 9
    · rw [← cnt_eq_count, ← cnt_eq_count]
      interval_cases a <;> omega
    · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
      · intro hm
        have := Nat.digits_lt_base (by norm_num : 1 < 10) hm
        omega
      · intro hm
        have := Nat.digits_lt_base (by norm_num : 1 < 10) hm
        omega
  have hp : (sortedDigits x).Perm (sortedDigits y) :=
    (sortedDigits_perm x).trans (hperm.trans (sortedDigits_perm y).symm)
  have hs : sortedDigits x = sortedDigits y :=
    sorted_perm_eq _ _ (sortedDigits_pairwise x) (sortedDigits_pairwise y) hp
  show Nat.ofDigits 10 (sortedDigits x) - Nat.ofDigits 10 (sortedDigits x).reverse =
    Nat.ofDigits 10 (sortedDigits y) - Nat.ofDigits 10 (sortedDigits y).reverse
  rw [hs]

theorem validState_stateN (y : ℕ) : ValidState (stateN y) := by
  have h9 : ∀ d ∈ Nat.digits 10 y, d ≤ 9 := fun d hd => by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
    omega
  have hsum := nsum (Nat.digits 10 y) h9
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_⟩
  · refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  · omega

end Kap
