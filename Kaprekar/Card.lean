import Kaprekar.Cycle3

/-! # Counting: 3-cycle points correspond to family parameters (partly generated) -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Parameters `(w, m, a, b, c, e)` of family X with `n` digits, excluding fixed points. -/
def PXset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p =>
      1 ≤ p.1 ∧ p.2.1 + 1 ≤ p.2.2.1 ∧ p.2.1 + 1 ≤ p.2.2.2.1 ∧ p.2.1 ≤ p.2.2.2.2.1 ∧
        p.2.1 + 1 ≤ p.2.2.2.2.2 ∧
        2 * p.1 + p.2.1 + 2 * (p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2) = n ∧
        ¬(p.2.2.1 = p.2.2.2.1 ∧ p.2.2.2.1 = p.2.2.2.2.2)

/-- Parameters `(a, b, g)` of each family Y with `n` digits. -/
def PYset (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p =>
    1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 * (p.1 + p.2.1 + p.2.2) + 4 = n

/-- which family: 0 = X, 1 = Y_A, 2 = Y_B, 3 = Y_C -/
def typN (x : ℕ) : ℕ :=
  if 1 ≤ cnt 9 (Nat.digits 10 x) then 0
  else if cnt 0 (Nat.digits 10 x) = 0 then 1
  else if cnt 2 (Nat.digits 10 x) = 0 then 2 else 3

theorem mem_S {n x : ℕ} (h : x ∈ threeCyclePoints n) :
    (Nat.digits 10 x).length = n ∧ kaprekar (kaprekar (kaprekar x)) = x ∧ kaprekar x ≠ x := by
  simp only [threeCyclePoints, Finset.mem_filter, Finset.mem_range] at h
  exact h.2

theorem mem_S_mk {n x : ℕ} (hl : (Nat.digits 10 x).length = n)
    (hper : kaprekar (kaprekar (kaprekar x)) = x) (hne : kaprekar x ≠ x) :
    x ∈ threeCyclePoints n := by
  simp only [threeCyclePoints, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hl, hper, hne⟩
  have := lt_pow_len x
  rw [hl] at this
  exact this

theorem eq_of_cl {n x y : ℕ} (hx : x ∈ threeCyclePoints n) (hy : y ∈ threeCyclePoints n)
    (h : cl x = cl y) : x = y := by
  obtain ⟨_, px, _⟩ := mem_S hx
  obtain ⟨_, py, _⟩ := mem_S hy
  have hK := same_cl _ _ h
  calc x = kaprekar (kaprekar (kaprekar x)) := px.symm
    _ = kaprekar (kaprekar (kaprekar y)) := by rw [hK]
    _ = y := py

theorem specX {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ threeCyclePoints n) (ht : typN x = 0) :
    cl x = vX (cnt 0 (Nat.digits 10 x)) (cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x)) (cnt 1 (Nat.digits 10 x)) (cnt 2 (Nat.digits 10 x)) (cnt 3 (Nat.digits 10 x)) (cnt 4 (Nat.digits 10 x)) ∧
      1 ≤ cnt 0 (Nat.digits 10 x) ∧ cnt 0 (Nat.digits 10 x) ≤ cnt 9 (Nat.digits 10 x) ∧
      cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x) + 1 ≤ cnt 1 (Nat.digits 10 x) ∧ cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x) + 1 ≤ cnt 2 (Nat.digits 10 x) ∧
      cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x) ≤ cnt 3 (Nat.digits 10 x) ∧ cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x) + 1 ≤ cnt 4 (Nat.digits 10 x) ∧
      ¬(cnt 1 (Nat.digits 10 x) = cnt 2 (Nat.digits 10 x) ∧ cnt 2 (Nat.digits 10 x) = cnt 4 (Nat.digits 10 x)) := by
  obtain ⟨hl, hper, hne⟩ := mem_S hx
  have h9 : 1 ≤ cnt 9 (Nat.digits 10 x) := by
    unfold typN at ht
    split_ifs at ht <;> omega
  have hx1 : 1 ≤ (Nat.digits 10 x).length := by omega
  rcases cycle_in_fam x hx1 hper hne with ⟨w, m, a, b, c, e, h, hw, ha, hb, hc, he⟩ |
    ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩
  · have hstep := (famX_stepN x w m a b c e hx1 h hw ha hb hc he).2
    have h' := h
    simp only [cl, vX, List.cons.injEq, and_true] at h'
    have hnd : ¬(a = b ∧ b = e) := by
      rintro ⟨e1, e2⟩
      apply no_fix x hper hne
      rw [hstep, h, ← e2, ← e1]
    refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    simp only [cl, vX, List.cons.injEq, and_true, true_and]
    omega
  all_goals
    exfalso
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    omega

theorem fiberX (n : ℕ) (hn : 1 ≤ n) :
    ((threeCyclePoints n).filter fun x => typN x = 0).card = (PXset n).card := by
  apply Finset.card_bij
    (fun x _ => (cnt 0 (Nat.digits 10 x), cnt 9 (Nat.digits 10 x) - cnt 0 (Nat.digits 10 x), cnt 1 (Nat.digits 10 x), cnt 2 (Nat.digits 10 x), cnt 3 (Nat.digits 10 x), cnt 4 (Nat.digits 10 x)))
  · intro x hx
    obtain ⟨hxS, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, _, _⟩ := mem_S hxS
    obtain ⟨h, s1, s2, s3, s4, s5, s6, s7⟩ := specX hn hxS ht
    have hsum := sum_cl x
    simp only [cl, vX, List.cons.injEq, and_true] at h
    simp only [PXset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro x hx y hy hxy
    obtain ⟨hxS, htx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hty⟩ := Finset.mem_filter.mp hy
    have hcx := (specX hn hxS htx).1
    have hcy := (specX hn hyS hty).1
    have hv := congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      vX p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) hxy
    simp only [] at hv
    exact eq_of_cl hxS hyS (by rw [hcx, hcy]; exact hv)
  · rintro ⟨w, m, a, b, c, e⟩ hp
    simp only [PXset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨_, hw, ha, hb, hc, he, hsum, hnd⟩ := hp
    obtain ⟨x0, hc0, hl0⟩ := exists_number w a b c e e c b a (w + m) (Or.inl (by omega))
    obtain ⟨x, hl, hper, hne, hcl⟩ := exists_cycle_point (vX w m a b c e) (vX w m e a c b)
      (vX w m b e c a) x0 (by omega) hc0
      (fun y hy h => famX_stepN y w m a b c e hy h hw ha hb hc he)
      (fun y hy h => famX_stepN y w m e a c b hy h hw he ha hc hb)
      (fun y hy h => famX_stepN y w m b e c a hy h hw hb he hc ha)
      (by
        intro h
        simp only [vX, List.cons.injEq, and_true] at h
        omega)
    have hcl' := hcl
    simp only [cl, vX, List.cons.injEq, and_true] at hcl'
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_S_mk (by omega) hper hne, ?_⟩, ?_⟩
    · unfold typN
      rw [if_pos (by omega)]
    · simp only [Prod.mk.injEq]
      omega

theorem specYA {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ threeCyclePoints n) (ht : typN x = 1) :
    cl x = vYA (cnt 3 (Nat.digits 10 x)) (cnt 4 (Nat.digits 10 x)) (cnt 7 (Nat.digits 10 x)) ∧ 1 ≤ cnt 3 (Nat.digits 10 x) ∧ 1 ≤ cnt 4 (Nat.digits 10 x) := by
  obtain ⟨hl, hper, hne⟩ := mem_S hx
  have hty : ¬ 1 ≤ cnt 9 (Nat.digits 10 x) ∧ cnt 0 (Nat.digits 10 x) = 0 := by
    unfold typN at ht
    split_ifs at ht <;> omega
  have hx1 : 1 ≤ (Nat.digits 10 x).length := by omega
  rcases cycle_in_fam x hx1 hper hne with ⟨w, m, a, b, c, e, h, hw, ha, hb, hc, he⟩ |
    ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩
  all_goals
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    first
      | (exfalso; omega)
      | (refine ⟨?_, by omega, by omega⟩
         simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
         omega)

theorem fiberYA (n : ℕ) (hn : 1 ≤ n) :
    ((threeCyclePoints n).filter fun x => typN x = 1).card = (PYset n).card := by
  apply Finset.card_bij (fun x _ => (cnt 3 (Nat.digits 10 x), cnt 4 (Nat.digits 10 x), cnt 7 (Nat.digits 10 x)))
  · intro x hx
    obtain ⟨hxS, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, _, _⟩ := mem_S hxS
    obtain ⟨h, s1, s2⟩ := specYA hn hxS ht
    have hsum := sum_cl x
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro x hx y hy hxy
    obtain ⟨hxS, htx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hty⟩ := Finset.mem_filter.mp hy
    have hcx := (specYA hn hxS htx).1
    have hcy := (specYA hn hyS hty).1
    have hv := congrArg (fun p : ℕ × ℕ × ℕ => vYA p.1 p.2.1 p.2.2) hxy
    simp only [] at hv
    exact eq_of_cl hxS hyS (by rw [hcx, hcy]; exact hv)
  · rintro ⟨a, b, g⟩ hp
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨_, ha, hb, hsum⟩ := hp
    obtain ⟨x0, hc0, hl0⟩ := exists_number 0 0 (g + 2) a b b (a + 1) g 1 0 (Or.inr ⟨rfl, by omega⟩)
    obtain ⟨x, hl, hper, hne, hcl⟩ := exists_cycle_point (vYA a b g) (vYB a b g)
      (vYC a b g) x0 (by omega) hc0
      (fun y hy h => famYA_stepN y a b g hy h ha hb)
      (fun y hy h => famYB_stepN y a b g hy h ha hb)
      (fun y hy h => famYC_stepN y a b g hy h ha hb)
      (by
        intro h
        simp only [vYA, vYB, vYC, List.cons.injEq, and_true] at h
        omega)
    have hcl' := hcl
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at hcl'
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_S_mk (by omega) hper hne, ?_⟩, ?_⟩
    · unfold typN
      split_ifs <;> omega
    · simp only [Prod.mk.injEq]
      omega

theorem specYB {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ threeCyclePoints n) (ht : typN x = 2) :
    cl x = vYB (cnt 3 (Nat.digits 10 x)) (cnt 8 (Nat.digits 10 x)) (cnt 5 (Nat.digits 10 x) - 1) ∧ 1 ≤ cnt 3 (Nat.digits 10 x) ∧ 1 ≤ cnt 8 (Nat.digits 10 x) := by
  obtain ⟨hl, hper, hne⟩ := mem_S hx
  have hty : ¬ 1 ≤ cnt 9 (Nat.digits 10 x) ∧ cnt 0 (Nat.digits 10 x) ≠ 0 ∧ cnt 2 (Nat.digits 10 x) = 0 := by
    unfold typN at ht
    split_ifs at ht <;> omega
  have hx1 : 1 ≤ (Nat.digits 10 x).length := by omega
  rcases cycle_in_fam x hx1 hper hne with ⟨w, m, a, b, c, e, h, hw, ha, hb, hc, he⟩ |
    ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩
  all_goals
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    first
      | (exfalso; omega)
      | (refine ⟨?_, by omega, by omega⟩
         simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
         omega)

theorem fiberYB (n : ℕ) (hn : 1 ≤ n) :
    ((threeCyclePoints n).filter fun x => typN x = 2).card = (PYset n).card := by
  apply Finset.card_bij (fun x _ => (cnt 3 (Nat.digits 10 x), cnt 8 (Nat.digits 10 x), cnt 5 (Nat.digits 10 x) - 1))
  · intro x hx
    obtain ⟨hxS, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, _, _⟩ := mem_S hxS
    obtain ⟨h, s1, s2⟩ := specYB hn hxS ht
    have hsum := sum_cl x
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro x hx y hy hxy
    obtain ⟨hxS, htx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hty⟩ := Finset.mem_filter.mp hy
    have hcx := (specYB hn hxS htx).1
    have hcy := (specYB hn hyS hty).1
    have hv := congrArg (fun p : ℕ × ℕ × ℕ => vYB p.1 p.2.1 p.2.2) hxy
    simp only [] at hv
    exact eq_of_cl hxS hyS (by rw [hcx, hcy]; exact hv)
  · rintro ⟨a, b, g⟩ hp
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨_, ha, hb, hsum⟩ := hp
    obtain ⟨x0, hc0, hl0⟩ := exists_number 1 (b - 1) 0 a (g + 2) (g + 1) (a + 1) 0 b 0 (Or.inr ⟨rfl, by omega⟩)
    obtain ⟨x, hl, hper, hne, hcl⟩ := exists_cycle_point (vYB a b g) (vYC a b g)
      (vYA a b g) x0 (by omega) hc0
      (fun y hy h => famYB_stepN y a b g hy h ha hb)
      (fun y hy h => famYC_stepN y a b g hy h ha hb)
      (fun y hy h => famYA_stepN y a b g hy h ha hb)
      (by
        intro h
        simp only [vYA, vYB, vYC, List.cons.injEq, and_true] at h
        omega)
    have hcl' := hcl
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at hcl'
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_S_mk (by omega) hper hne, ?_⟩, ?_⟩
    · unfold typN
      split_ifs <;> omega
    · simp only [Prod.mk.injEq]
      omega

theorem specYC {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ threeCyclePoints n) (ht : typN x = 3) :
    cl x = vYC (cnt 3 (Nat.digits 10 x)) (cnt 7 (Nat.digits 10 x)) (cnt 1 (Nat.digits 10 x)) ∧ 1 ≤ cnt 3 (Nat.digits 10 x) ∧ 1 ≤ cnt 7 (Nat.digits 10 x) := by
  obtain ⟨hl, hper, hne⟩ := mem_S hx
  have hty : ¬ 1 ≤ cnt 9 (Nat.digits 10 x) ∧ cnt 0 (Nat.digits 10 x) ≠ 0 ∧ cnt 2 (Nat.digits 10 x) ≠ 0 := by
    unfold typN at ht
    split_ifs at ht <;> omega
  have hx1 : 1 ≤ (Nat.digits 10 x).length := by omega
  rcases cycle_in_fam x hx1 hper hne with ⟨w, m, a, b, c, e, h, hw, ha, hb, hc, he⟩ |
    ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩ | ⟨a, b, g, h, ha, hb⟩
  all_goals
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    first
      | (exfalso; omega)
      | (refine ⟨?_, by omega, by omega⟩
         simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true, true_and]
         omega)

theorem fiberYC (n : ℕ) (hn : 1 ≤ n) :
    ((threeCyclePoints n).filter fun x => typN x = 3).card = (PYset n).card := by
  apply Finset.card_bij (fun x _ => (cnt 3 (Nat.digits 10 x), cnt 7 (Nat.digits 10 x), cnt 1 (Nat.digits 10 x)))
  · intro x hx
    obtain ⟨hxS, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, _, _⟩ := mem_S hxS
    obtain ⟨h, s1, s2⟩ := specYC hn hxS ht
    have hsum := sum_cl x
    simp only [cl, vX, vYA, vYB, vYC, List.cons.injEq, and_true] at h
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro x hx y hy hxy
    obtain ⟨hxS, htx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hty⟩ := Finset.mem_filter.mp hy
    have hcx := (specYC hn hxS htx).1
    have hcy := (specYC hn hyS hty).1
    have hv := congrArg (fun p : ℕ × ℕ × ℕ => vYC p.1 p.2.1 p.2.2) hxy
    simp only [] at hv
    exact eq_of_cl hxS hyS (by rw [hcx, hcy]; exact hv)
  · rintro ⟨a, b, g⟩ hp
    simp only [PYset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨_, ha, hb, hsum⟩ := hp
    obtain ⟨x0, hc0, hl0⟩ := exists_number 1 g (b + 1) a 0 0 a b (g + 2) 0 (Or.inr ⟨rfl, by omega⟩)
    obtain ⟨x, hl, hper, hne, hcl⟩ := exists_cycle_point (vYC a b g) (vYA a b g)
      (vYB a b g) x0 (by omega) hc0
      (fun y hy h => famYC_stepN y a b g hy h ha hb)
      (fun y hy h => famYA_stepN y a b g hy h ha hb)
      (fun y hy h => famYB_stepN y a b g hy h ha hb)
      (by
        intro h
        simp only [vYA, vYB, vYC, List.cons.injEq, and_true] at h
        omega)
    have hcl' := hcl
    simp only [cl, vYA, vYB, vYC, List.cons.injEq, and_true] at hcl'
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_S_mk (by omega) hper hne, ?_⟩, ?_⟩
    · unfold typN
      split_ifs <;> omega
    · simp only [Prod.mk.injEq]
      omega

/-- **The number of n-digit numbers on 3-cycles, in terms of the family parameters.** -/
theorem card_cycle (n : ℕ) (hn : 1 ≤ n) :
    (threeCyclePoints n).card = (PXset n).card + 3 * (PYset n).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := typN) (t := Finset.range 4) (fun x _ => by
    apply Finset.mem_coe.mpr
    rw [Finset.mem_range]
    unfold typN
    split_ifs <;> norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [fiberX n hn, fiberYA n hn, fiberYB n hn, fiberYC n hn]
  omega

end Kap
