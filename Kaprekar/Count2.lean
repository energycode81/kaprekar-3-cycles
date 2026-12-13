import Kaprekar.Count

/-! # Closed forms for the parameter counts (partly generated) -/

namespace Kap

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem card_A1 (n : ℕ) : (A1 n).card = if 8 ≤ n ∧ n % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨(n - 8) / 2, ?_⟩
    ext e
    simp only [A1, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor <;> intro h' <;> omega
  · unfold A1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    omega

theorem zero_A5 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (A5 n).card = 0 := by
  unfold A5
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, a, b, c, e⟩ _
  first | omega | (dsimp only; omega)

theorem zero_A4 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (A4 n).card = 0 := by
  unfold A4
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c, e⟩ _
  first | omega | (dsimp only; omega)

theorem zero_A3 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (A3 n).card = 0 := by
  unfold A3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨b, c, e⟩ _
  first | omega | (dsimp only; omega)

theorem zero_A2 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (A2 n).card = 0 := by
  unfold A2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨c, e⟩ _
  first | omega | (dsimp only; omega)

theorem zero_A1 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (A1 n).card = 0 := by
  unfold A1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e _
  first | omega | (dsimp only; omega)

theorem zero_D3 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (D3 n).card = 0 := by
  unfold D3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, j, c⟩ _
  first | omega | (dsimp only; omega)

theorem zero_D2 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (D2 n).card = 0 := by
  unfold D2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, c⟩ _
  first | omega | (dsimp only; omega)

theorem zero_PYset (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (PYset n).card = 0 := by
  unfold PYset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, g⟩ _
  first | omega | (dsimp only; omega)

theorem zero_Y2 (n : ℕ) (h : n < 8 ∨ n % 2 = 1) : (Y2 n).card = 0 := by
  unfold Y2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨b, g⟩ _
  first | omega | (dsimp only; omega)

theorem zero_A6 (n : ℕ) (h : n < 8) : (A6 n).card = 0 := by
  unfold A6
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, m, a, b, c, e⟩ _
  first | omega | (dsimp only; omega)

theorem zero_D4 (n : ℕ) (h : n < 8) : (D4 n).card = 0 := by
  unfold D4
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, m, j, c⟩ _
  first | omega | (dsimp only; omega)

theorem c2 (N : ℕ) : (N + 3).choose 2 = (N + 2).choose 2 + (N + 2) := by
  have h : (N + 3).choose 2 = (N + 2).choose 1 + (N + 2).choose 2 := Nat.choose_succ_succ (N + 2) 1
  rw [Nat.choose_one_right] at h
  omega

theorem c3 (N : ℕ) : (N + 4).choose 3 = (N + 3).choose 3 + (N + 3).choose 2 := by
  have h : (N + 4).choose 3 = (N + 3).choose 2 + (N + 3).choose 3 := Nat.choose_succ_succ (N + 3) 2
  omega

theorem c4 (N : ℕ) : (N + 5).choose 4 = (N + 4).choose 4 + (N + 4).choose 3 := by
  have h : (N + 5).choose 4 = (N + 4).choose 3 + (N + 4).choose 4 := Nat.choose_succ_succ (N + 4) 3
  omega

theorem card_A1_even (N : ℕ) : (A1 (2 * N + 8)).card = 1 := by
  rw [card_A1, if_pos (by omega)]

theorem card_A2 : ∀ N : ℕ, (A2 (2 * N + 8)).card = N + 1
  | 0 => by
    rw [peel_A2, if_pos (by norm_num), zero_A2 _ (Or.inl (by norm_num)), card_A1_even 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_A2 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    rw [peel_A2, if_pos (by omega), e, ih, card_A1_even (N + 1)]
    all_goals omega

theorem card_D2 : ∀ N : ℕ, (D2 (2 * N + 8)).card = N + 1
  | 0 => by
    rw [peel_D2, if_pos (by norm_num), zero_D2 _ (Or.inl (by norm_num)), card_A1_even 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_D2 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    rw [peel_D2, if_pos (by omega), e, ih, card_A1_even (N + 1)]
    all_goals omega

theorem card_Y2 : ∀ N : ℕ, (Y2 (2 * N + 8)).card = N + 1
  | 0 => by
    rw [peel_Y2, if_pos (by norm_num), zero_Y2 _ (Or.inl (by norm_num)), card_A1_even 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_Y2 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    rw [peel_Y2, if_pos (by omega), e, ih, card_A1_even (N + 1)]
    all_goals omega

theorem card_A3 : ∀ N : ℕ, (A3 (2 * N + 8)).card = (N + 2).choose 2
  | 0 => by
    rw [peel_A3, if_pos (by norm_num), zero_A3 _ (Or.inl (by norm_num)), card_A2 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_A3 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    show (A3 (2 * (N + 1) + 8)).card = (N + 3).choose 2
    rw [peel_A3, if_pos (by omega), e, ih, card_A2 (N + 1)]
    have := c2 N
    omega

theorem card_PYset : ∀ N : ℕ, (PYset (2 * N + 8)).card = (N + 2).choose 2
  | 0 => by
    rw [peel_PYset, if_pos (by norm_num), zero_PYset _ (Or.inl (by norm_num)), card_Y2 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_PYset N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    show (PYset (2 * (N + 1) + 8)).card = (N + 3).choose 2
    rw [peel_PYset, if_pos (by omega), e, ih, card_Y2 (N + 1)]
    have := c2 N
    omega

theorem card_A4 : ∀ N : ℕ, (A4 (2 * N + 8)).card = (N + 3).choose 3
  | 0 => by
    rw [peel_A4, if_pos (by norm_num), zero_A4 _ (Or.inl (by norm_num)), card_A3 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_A4 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    show (A4 (2 * (N + 1) + 8)).card = (N + 4).choose 3
    have hs : (A3 (2 * (N + 1) + 8)).card = (N + 3).choose 2 := card_A3 (N + 1)
    rw [peel_A4, if_pos (by omega), e, ih, hs]
    have := c3 N
    omega

theorem card_A5 : ∀ N : ℕ, (A5 (2 * N + 8)).card = (N + 4).choose 4
  | 0 => by
    rw [peel_A5, if_pos (by norm_num), zero_A5 _ (Or.inl (by norm_num)), card_A4 0]
    all_goals (first | rfl | norm_num [Nat.choose])
  | N + 1 => by
    have ih := card_A5 N
    have e : 2 * (N + 1) + 8 - 2 = 2 * N + 8 := by omega
    show (A5 (2 * (N + 1) + 8)).card = (N + 5).choose 4
    have hs : (A4 (2 * (N + 1) + 8)).card = (N + 4).choose 3 := card_A4 (N + 1)
    rw [peel_A5, if_pos (by omega), e, ih, hs]
    have := c4 N
    omega

/-- `D3 (2N+8)` with `N = 3q + r`. -/
theorem card_D3 (r : ℕ) (hr : r < 3) : ∀ q : ℕ,
    2 * (D3 (2 * (3 * q + r) + 8)).card = 2 * (q + 1) * (r + 1) + 3 * q * (q + 1)
  | 0 => by
    rw [peel_D3, if_pos (by omega), zero_D3 _ (Or.inl (by omega)), card_D2]
    ring
  | q + 1 => by
    have ih := card_D3 r hr q
    have e : 2 * (3 * (q + 1) + r) + 8 - 6 = 2 * (3 * q + r) + 8 := by omega
    rw [peel_D3, if_pos (by omega), e, card_D2]
    linear_combination ih

/-- The X parameters are the general solutions minus the diagonal ones. -/
theorem card_PX (n : ℕ) : (PXset n).card + (D4 n).card = (A6 n).card := by
  have hsplit := card_split (A6 n) (fun p => p.2.2.1 = p.2.2.2.1 ∧ p.2.2.2.1 = p.2.2.2.2.2)
  have h1 : ((A6 n).filter fun p => p.2.2.1 = p.2.2.2.1 ∧ p.2.2.2.1 = p.2.2.2.2.2).card =
      (D4 n).card := by
    apply Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1))
    · rintro ⟨w, m, a, b, c, e⟩ hp
      simp only [A6, D4, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨w, m, a, b, c, e⟩ hp ⟨w', m', a', b', c', e'⟩ hp' h
      simp only [A6, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hp'
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨w, m, j, c⟩ hp
      simp only [D4, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(w, m, j, j, c, j), ?_, rfl⟩
      simp only [A6, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_self, and_true, true_and]
      omega
  have h2 : ((A6 n).filter fun p => ¬(p.2.2.1 = p.2.2.2.1 ∧ p.2.2.2.1 = p.2.2.2.2.2)).card =
      (PXset n).card := by
    apply Finset.card_bij (fun p _ =>
      (p.1, p.2.1, p.2.2.1 + p.2.1 + 1, p.2.2.2.1 + p.2.1 + 1, p.2.2.2.2.1 + p.2.1,
        p.2.2.2.2.2 + p.2.1 + 1))
    · rintro ⟨w, m, a, b, c, e⟩ hp
      simp only [A6, PXset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨w, m, a, b, c, e⟩ _ ⟨w', m', a', b', c', e'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨w, m, a, b, c, e⟩ hp
      simp only [PXset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(w, m, a - m - 1, b - m - 1, c - m, e - m - 1), ?_, ?_⟩
      · simp only [A6, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [Prod.mk.injEq, and_true, true_and]
        omega
  omega

end Kap
