import Kaprekar.Cycle2

/-! # Every family member is realised by a number on a 3-cycle -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def mk9 (r0 r1 r2 r3 r4 r5 r6 r7 r8 t : ℕ) : List ℕ :=
  List.replicate r0 0 ++ List.replicate r1 1 ++ List.replicate r2 2 ++ List.replicate r3 3 ++ List.replicate r4 4 ++ List.replicate r5 5 ++ List.replicate r6 6 ++ List.replicate r7 7 ++ List.replicate r8 8 ++ List.replicate t 9 ++ [9]

def mk8 (r0 r1 r2 r3 r4 r5 r6 r7 t : ℕ) : List ℕ :=
  List.replicate r0 0 ++ List.replicate r1 1 ++ List.replicate r2 2 ++ List.replicate r3 3 ++ List.replicate r4 4 ++ List.replicate r5 5 ++ List.replicate r6 6 ++ List.replicate r7 7 ++ List.replicate t 8 ++ [8]

theorem digits_mk9 (r0 r1 r2 r3 r4 r5 r6 r7 r8 t : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (mk9 r0 r1 r2 r3 r4 r5 r6 r7 r8 t)) = mk9 r0 r1 r2 r3 r4 r5 r6 r7 r8 t := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [mk9, List.mem_append, List.mem_replicate, List.mem_singleton] at hl
    omega
  · intro h
    simp only [mk9, List.getLast_append_singleton]
    norm_num

theorem digits_mk8 (r0 r1 r2 r3 r4 r5 r6 r7 t : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (mk8 r0 r1 r2 r3 r4 r5 r6 r7 t)) = mk8 r0 r1 r2 r3 r4 r5 r6 r7 t := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [mk8, List.mem_append, List.mem_replicate, List.mem_singleton] at hl
    omega
  · intro h
    simp only [mk8, List.getLast_append_singleton]
    norm_num

/-- A number with prescribed digit counts, when the largest digit present is 9 or 8. -/
theorem exists_number (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : ℕ) (h : 1 ≤ r9 ∨ (r9 = 0 ∧ 1 ≤ r8)) :
    ∃ x0, cl x0 = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] ∧
      (Nat.digits 10 x0).length = r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 := by
  rcases h with h | h
  · refine ⟨Nat.ofDigits 10 (mk9 r0 r1 r2 r3 r4 r5 r6 r7 r8 (r9 - 1)), ?_, ?_⟩
    · simp only [cl, digits_mk9]
      simp [mk9, cnt_append, cnt_replicate, cnt]
      omega
    · rw [digits_mk9]
      simp only [mk9, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
  · refine ⟨Nat.ofDigits 10 (mk8 r0 r1 r2 r3 r4 r5 r6 r7 (r8 - 1)), ?_, ?_⟩
    · simp only [cl, digits_mk8]
      simp [mk8, cnt_append, cnt_replicate, cnt]
      omega
    · rw [digits_mk8]
      simp only [mk8, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega

theorem no_fix (x : ℕ) (hper : kaprekar (kaprekar (kaprekar x)) = x) (hne : kaprekar x ≠ x)
    (h : cl (kaprekar x) = cl x) : False := by
  have k1 := same_cl _ _ h
  have h3 : kaprekar (kaprekar (kaprekar x)) = kaprekar x := by rw [k1, k1]
  exact hne (h3.symm.trans hper)

theorem lt_pow_len (x : ℕ) : x < 10 ^ (Nat.digits 10 x).length := by
  have h9 : ∀ d ∈ Nat.digits 10 x, d ≤ 9 := fun d hd => by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
    omega
  have h := val_lt (Nat.digits 10 x) h9
  rw [← val_ofDigits, Nat.ofDigits_digits] at h
  exact_mod_cast h

/-- If three steps take digit counts `l → l1 → l2 → l` and `l1 ≠ l`, then some number with digit
counts `l` lies on a 3-cycle. -/
theorem exists_cycle_point (l l1 l2 : List ℕ) (x0 : ℕ) (hx0 : 1 ≤ (Nat.digits 10 x0).length)
    (h0 : cl x0 = l)
    (s1 : ∀ y, 1 ≤ (Nat.digits 10 y).length → cl y = l →
      (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = l1)
    (s2 : ∀ y, 1 ≤ (Nat.digits 10 y).length → cl y = l1 →
      (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = l2)
    (s3 : ∀ y, 1 ≤ (Nat.digits 10 y).length → cl y = l2 →
      (Nat.digits 10 (kaprekar y)).length = (Nat.digits 10 y).length ∧ cl (kaprekar y) = l)
    (hne : l1 ≠ l) :
    ∃ x, (Nat.digits 10 x).length = (Nat.digits 10 x0).length ∧
      kaprekar (kaprekar (kaprekar x)) = x ∧ kaprekar x ≠ x ∧ cl x = l := by
  obtain ⟨e1, c1⟩ := s1 x0 hx0 h0
  obtain ⟨e2, c2⟩ := s2 (kaprekar x0) (by omega) c1
  obtain ⟨e3, c3⟩ := s3 (kaprekar (kaprekar x0)) (by omega) c2
  have hK : kaprekar (kaprekar (kaprekar (kaprekar x0))) = kaprekar x0 :=
    same_cl _ _ (c3.trans h0.symm)
  refine ⟨kaprekar (kaprekar (kaprekar x0)), by omega, by rw [hK], ?_, c3⟩
  intro h
  have h' : cl (kaprekar (kaprekar (kaprekar (kaprekar x0)))) =
      cl (kaprekar (kaprekar (kaprekar x0))) := by rw [h]
  rw [hK, c1, c3] at h'
  exact hne h'

end Kap
