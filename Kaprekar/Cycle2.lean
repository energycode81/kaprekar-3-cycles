import Kaprekar.Cycle

/-! # 3-cycles of numbers lie in the two families, and every family member is on a 3-cycle -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def IsX (l : List ℕ) : Prop :=
  ∃ w m a b c e, l = vX w m a b c e ∧ 1 ≤ w ∧ m + 1 ≤ a ∧ m + 1 ≤ b ∧ m ≤ c ∧ m + 1 ≤ e
def IsYA (l : List ℕ) : Prop := ∃ a b g, l = vYA a b g ∧ 1 ≤ a ∧ 1 ≤ b
def IsYB (l : List ℕ) : Prop := ∃ a b g, l = vYB a b g ∧ 1 ≤ a ∧ 1 ≤ b
def IsYC (l : List ℕ) : Prop := ∃ a b g, l = vYC a b g ∧ 1 ≤ a ∧ 1 ≤ b
def IsFam (l : List ℕ) : Prop := IsX l ∨ IsYA l ∨ IsYB l ∨ IsYC l

theorem stL_inj (l l' : List ℕ) (k k' : ℕ) (h : stL l k = stL l' k')
    (hl : l.length = l'.length) : l = l' := by
  unfold stL at h
  have h1 := (List.append_inj h (by simp [hl])).1
  exact List.map_injective_iff.mpr Nat.cast_injective h1

theorem sum_cl (y : ℕ) :
    cnt 0 (Nat.digits 10 y) + cnt 1 (Nat.digits 10 y) + cnt 2 (Nat.digits 10 y) + cnt 3 (Nat.digits 10 y) + cnt 4 (Nat.digits 10 y) + cnt 5 (Nat.digits 10 y) + cnt 6 (Nat.digits 10 y) + cnt 7 (Nat.digits 10 y) + cnt 8 (Nat.digits 10 y) + cnt 9 (Nat.digits 10 y) = (Nat.digits 10 y).length := by
  have h9 : ∀ d ∈ (Nat.digits 10 y), d ≤ 9 := fun d hd => by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
    omega
  have := nsum (Nat.digits 10 y) h9
  omega

theorem cl_length (y : ℕ) : (cl y).length = 10 := rfl

/-- The classification goal for two consecutive states of numbers. -/
theorem goalN (y y' : ℕ) (h : GoalI (stateN y ++ stateN y')) : cl y' = cl y ∨ IsFam (cl y) := by
  unfold stateN stateOf at h
  rcases goal_explicit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h with hf | hx | ha | hb | hc
  · left
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
    omega
  · right; left
    refine ⟨cnt 0 (Nat.digits 10 y), cnt 9 (Nat.digits 10 y) - cnt 0 (Nat.digits 10 y), cnt 1 (Nat.digits 10 y), cnt 2 (Nat.digits 10 y), cnt 3 (Nat.digits 10 y), cnt 4 (Nat.digits 10 y), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
      omega
    all_goals omega
  · right; right; left
    refine ⟨cnt 3 (Nat.digits 10 y), cnt 4 (Nat.digits 10 y), cnt 7 (Nat.digits 10 y), ?_, ?_, ?_⟩
    · simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
      omega
    all_goals omega
  · right; right; right; left
    refine ⟨cnt 3 (Nat.digits 10 y), cnt 8 (Nat.digits 10 y), cnt 5 (Nat.digits 10 y) - 1, ?_, ?_, ?_⟩
    · simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
      omega
    all_goals omega
  · right; right; right; right
    refine ⟨cnt 3 (Nat.digits 10 y), cnt 7 (Nat.digits 10 y), cnt 1 (Nat.digits 10 y), ?_, ?_, ?_⟩
    · simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
      omega
    all_goals omega

theorem famX_stepN (y w m a b c e : ℕ) (hy : 1 ≤ (Nat.digits 10 y).length) (h : cl y = vX w m a b c e)
    (hw : 1 ≤ w) (ha : m + 1 ≤ a) (hb : m + 1 ≤ b) (hc : m ≤ c) (he : m + 1 ≤ e) :
    (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = vX w m e a c b := by
  have hsum := sum_cl y
  have hk : 2 * w + m + 2 * (a + b + c + e) = 2 * ((Nat.digits 10 y).length / 2) ∨
      2 * w + m + 2 * (a + b + c + e) = 2 * ((Nat.digits 10 y).length / 2) + 1 := by
    have h' := h
    simp only [cl, vX, List.cons.injEq, and_true] at h'
    omega
  obtain ⟨hal, hstep⟩ := stX_step w m a b c e ((Nat.digits 10 y).length / 2) hw ha hb hc he hk
  obtain ⟨hiff, hst⟩ := kap_state y hy
  rw [stateN_stL, h] at hiff hst
  have hl := hiff.mpr hal
  refine ⟨hl, ?_⟩
  have h2 := hst hl
  rw [hstep, stateN_stL, hl] at h2
  exact (stL_inj _ _ _ _ h2 rfl).symm

theorem famYA_stepN (y a b g : ℕ) (hy : 1 ≤ (Nat.digits 10 y).length) (h : cl y = vYA a b g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = vYB a b g := by
  have hsum := sum_cl y
  have hk : (Nat.digits 10 y).length / 2 = a + b + g + 2 := by
    have h' := h
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at h'
    omega
  obtain ⟨hal, hstep⟩ := stYA_step a b g ((Nat.digits 10 y).length / 2) ha hb hk
  obtain ⟨hiff, hst⟩ := kap_state y hy
  rw [stateN_stL, h] at hiff hst
  have hl := hiff.mpr hal
  refine ⟨hl, ?_⟩
  have h2 := hst hl
  rw [hstep, stateN_stL, hl] at h2
  exact (stL_inj _ _ _ _ h2 rfl).symm

theorem famYB_stepN (y a b g : ℕ) (hy : 1 ≤ (Nat.digits 10 y).length) (h : cl y = vYB a b g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = vYC a b g := by
  have hsum := sum_cl y
  have hk : (Nat.digits 10 y).length / 2 = a + b + g + 2 := by
    have h' := h
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at h'
    omega
  obtain ⟨hal, hstep⟩ := stYB_step a b g ((Nat.digits 10 y).length / 2) ha hb hk
  obtain ⟨hiff, hst⟩ := kap_state y hy
  rw [stateN_stL, h] at hiff hst
  have hl := hiff.mpr hal
  refine ⟨hl, ?_⟩
  have h2 := hst hl
  rw [hstep, stateN_stL, hl] at h2
  exact (stL_inj _ _ _ _ h2 rfl).symm

theorem famYC_stepN (y a b g : ℕ) (hy : 1 ≤ (Nat.digits 10 y).length) (h : cl y = vYC a b g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = vYA a b g := by
  have hsum := sum_cl y
  have hk : (Nat.digits 10 y).length / 2 = a + b + g + 2 := by
    have h' := h
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at h'
    omega
  obtain ⟨hal, hstep⟩ := stYC_step a b g ((Nat.digits 10 y).length / 2) ha hb hk
  obtain ⟨hiff, hst⟩ := kap_state y hy
  rw [stateN_stL, h] at hiff hst
  have hl := hiff.mpr hal
  refine ⟨hl, ?_⟩
  have h2 := hst hl
  rw [hstep, stateN_stL, hl] at h2
  exact (stL_inj _ _ _ _ h2 rfl).symm

/-- The families are closed under the Kaprekar map, which keeps the number of digits. -/
theorem fam_stepN (y : ℕ) (hy : 1 ≤ (Nat.digits 10 y).length) (h : IsFam (cl y)) :
    (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ IsFam (cl (kaprekar y)) := by
  rcases h with ⟨w, m, a, b, c, e, h, hw, ha, hb, hc, he⟩ | ⟨a, b, g, h, ha, hb⟩ |
    ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩
  · obtain ⟨h1, h2⟩ := famX_stepN y w m a b c e hy h hw ha hb hc he
    exact ⟨h1, Or.inl ⟨w, m, e, a, c, b, h2, hw, he, ha, hc, hb⟩⟩
  · obtain ⟨h1, h2⟩ := famYA_stepN y a b g hy h ha hb
    exact ⟨h1, Or.inr (Or.inr (Or.inl ⟨a, b, g, h2, ha, hb⟩))⟩
  · obtain ⟨h1, h2⟩ := famYB_stepN y a b g hy h ha hb
    exact ⟨h1, Or.inr (Or.inr (Or.inr ⟨a, b, g, h2, ha, hb⟩))⟩
  · obtain ⟨h1, h2⟩ := famYC_stepN y a b g hy h ha hb
    exact ⟨h1, Or.inr (Or.inl ⟨a, b, g, h2, ha, hb⟩)⟩

/-- **Every number on a 3-cycle has its digit counts in one of the families.** -/
theorem cycle_in_fam (x : ℕ) (hx : 1 ≤ (Nat.digits 10 x).length)
    (hper : kaprekar (kaprekar (kaprekar x)) = x) (hne : kaprekar x ≠ x) : IsFam (cl x) := by
  have l1 := len_kap_le x
  have l2 := len_kap_le (kaprekar x)
  have l3 := len_kap_le (kaprekar (kaprekar x))
  rw [hper] at l3
  have e1 : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length := by omega
  have e2 : (Nat.digits 10 (kaprekar (kaprekar x))).length =
      (Nat.digits 10 (kaprekar x)).length := by omega
  have e3 : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length := by rw [hper]; omega
  have hx1 : 1 ≤ (Nat.digits 10 (kaprekar x)).length := by omega
  have hx2 : 1 ≤ (Nat.digits 10 (kaprekar (kaprekar x))).length := by omega
  obtain ⟨i0, s0⟩ := kap_state x hx
  obtain ⟨i1, s1⟩ := kap_state (kaprekar x) hx1
  obtain ⟨i2, s2⟩ := kap_state (kaprekar (kaprekar x)) hx2
  have a0 := i0.mp e1
  have a1 := i1.mp e2
  have a2 := i2.mp e3
  have t0 := s0 e1
  have t1 := s1 e2
  have t2 := s2 e3
  rw [hper] at t2
  have hc := class3 (validState_stateN x) a0 (by rw [t0]; exact a1) (by rw [t0, t1]; exact a2)
    (by rw [t0, t1, t2])
  rw [t0, t1] at hc
  rcases hc with hc | hc | hc
  · rcases goalN _ _ hc with hf | hfam
    · exfalso
      have k1 := same_cl _ _ hf
      have h3 : kaprekar (kaprekar (kaprekar x)) = kaprekar x := by rw [k1, k1]
      exact hne (h3.symm.trans hper)
    · exact hfam
  · rcases goalN _ _ hc with hf | hfam
    · exfalso
      have k1 := same_cl _ _ hf
      rw [hper] at k1
      apply hne
      have k2 : kaprekar x = kaprekar (kaprekar (kaprekar x)) := by rw [← k1]
      rw [k2, hper]
    · obtain ⟨_, f1⟩ := fam_stepN _ hx1 hfam
      obtain ⟨_, f2⟩ := fam_stepN _ hx2 f1
      rw [hper] at f2
      exact f2
  · rcases goalN _ _ hc with hf | hfam
    · exfalso
      have k1 := same_cl _ _ hf
      rw [hper] at k1
      exact hne k1
    · obtain ⟨_, f1⟩ := fam_stepN _ hx2 hfam
      rw [hper] at f1
      exact f1

end Kap
