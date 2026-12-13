import Kaprekar.Spec
import Kaprekar.Link3

/-! # The step on digit counts is the Kaprekar map on numbers -/

namespace Kap

open PL

theorem nval_nonneg : ∀ (ds : List ℕ) (w : ℕ), 0 ≤ nval ds w
  | [], _ => by simp [nval]
  | d :: r, w => by
    have ih := nval_nonneg r (w - 2)
    have h1 : (1 : ℤ) ≤ 10 ^ (w - 1) := one_le_pow₀ (by norm_num)
    simp only [nval]
    have h2 : (0 : ℤ) ≤ (d : ℤ) * (10 ^ (w - 1) - 1) :=
      mul_nonneg (Int.natCast_nonneg d) (by omega)
    omega

/-- the ascending list of digits -/
def sortedDigits (x : ℕ) : List ℕ := (Nat.digits 10 x).insertionSort (· ≤ ·)

theorem sortedDigits_perm (x : ℕ) : (sortedDigits x).Perm (Nat.digits 10 x) :=
  List.perm_insertionSort _ _

theorem sortedDigits_pairwise (x : ℕ) : (sortedDigits x).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) _

theorem sortedDigits_le9 (x : ℕ) : ∀ d ∈ sortedDigits x, d ≤ 9 := by
  intro d hd
  have h := (sortedDigits_perm x).mem_iff.mp hd
  have := Nat.digits_lt_base (by norm_num : 1 < 10) h
  omega

theorem sortedDigits_length (x : ℕ) : (sortedDigits x).length = (Nat.digits 10 x).length :=
  (sortedDigits_perm x).length_eq

theorem cnt_sortedDigits (j x : ℕ) : cnt j (sortedDigits x) = cnt j (Nat.digits 10 x) := by
  rw [cnt_eq_count, cnt_eq_count]
  exact (sortedDigits_perm x).count_eq j

/-- State vector of a number. -/
def stateN (x : ℕ) : List ℤ := stateOf (Nat.digits 10 x)

theorem stateOf_sortedDigits (x : ℕ) : stateOf (sortedDigits x) = stateN x := by
  unfold stateN stateOf
  simp only [cnt_sortedDigits, sortedDigits_length]

/-- value of the Kaprekar image -/
theorem kaprekar_val (x : ℕ) :
    (kaprekar x : ℤ) = nval (nzf (diffs (sortedDigits x))) (Nat.digits 10 x).length := by
  have h := val_sub_reverse (sortedDigits x) (sortedDigits_pairwise x)
  rw [nval_nz _ _ (diffs_pairwise _ (sortedDigits_pairwise x)), sortedDigits_length] at h
  have hnn := nval_nonneg (nzf (diffs (sortedDigits x))) (Nat.digits 10 x).length
  rw [← h, ← val_ofDigits, ← val_ofDigits] at hnn
  unfold kaprekar
  rw [← h, ← val_ofDigits, ← val_ofDigits]
  have hle : Nat.ofDigits 10 (sortedDigits x).reverse ≤ Nat.ofDigits 10 (sortedDigits x) := by
    omega
  unfold sortedDigits at hle ⊢
  rw [Nat.cast_sub hle]

theorem len_digits_le : ∀ (l m : ℕ), m < 10 ^ l → (Nat.digits 10 m).length ≤ l
  | 0, m, h => by
    have : m = 0 := by simpa using h
    simp [this]
  | l + 1, m, h => by
    by_cases hm : m = 0
    · simp [hm]
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
      have h2 : m / 10 < 10 ^ l := by
        apply Nat.div_lt_of_lt_mul
        rw [pow_succ] at h
        linarith
      have := len_digits_le l (m / 10) h2
      simp only [List.length_cons]
      omega

/-- **The Kaprekar map on numbers is the step on state vectors.**  The image has as many digits as
`x` exactly when the step is alive, and then its state vector is the step of the state vector. -/
theorem kap_state (x : ℕ) (hx : 1 ≤ (Nat.digits 10 x).length) :
    ((Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length ↔ 1 ≤ aliveV (stateN x)) ∧
    ((Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length →
      stepV (stateN x) = stateN (kaprekar x)) := by
  have hp := sortedDigits_pairwise x
  have h9 := sortedDigits_le9 x
  obtain ⟨hA, hS⟩ := bridge (sortedDigits x) hp h9
  rw [stateOf_sortedDigits] at hA hS
  rw [sortedDigits_length] at hS
  have hv := kaprekar_val x
  have hd : ∀ d ∈ nzf (diffs (sortedDigits x)), 1 ≤ d ∧ d ≤ 9 := fun d hd => by
    have h1 := nzf_mem _ d hd
    have h2 := diffs_le 0 9 (sortedDigits x) (fun y hy => ⟨Nat.zero_le y, h9 y hy⟩) d h1.2
    exact ⟨h1.1, by omega⟩
  have hw : 2 * (nzf (diffs (sortedDigits x))).length ≤ (Nat.digits 10 x).length := by
    have h1 := length_nzf_le (diffs (sortedDigits x))
    have h2 := diffs_length (sortedDigits x)
    rw [sortedDigits_length] at h2
    omega
  by_cases hg : nzf (diffs (sortedDigits x)) ≠ [] ∧ nzf (diffs (sortedDigits x)) ≠ [1]
  · have hdig : Nat.digits 10 (kaprekar x) =
        el (nzf (diffs (sortedDigits x))) (Nat.digits 10 x).length :=
      digits_el _ _ _ hg.1 hw hd hg.2 hv
    have hlen : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length := by
      rw [hdig, el_length _ _ hg.1 hw]
    refine ⟨⟨fun _ => hA.mpr hg, fun _ => hlen⟩, fun _ => ?_⟩
    rw [hS hg.1 hg.2]
    unfold stateN stateOf
    rw [hlen, hdig]
  · have hcase : nzf (diffs (sortedDigits x)) = [] ∨ nzf (diffs (sortedDigits x)) = [1] := by
      by_contra hc
      exact hg (not_or.mp hc)
    have hlt : kaprekar x < 10 ^ ((Nat.digits 10 x).length - 1) := by
      rcases hcase with e | e
      · rw [e] at hv
        simp only [nval] at hv
        have h0 : kaprekar x = 0 := by exact_mod_cast hv
        rw [h0]
        positivity
      · rw [e] at hv
        simp only [nval, Nat.cast_one, one_mul, mul_zero, add_zero] at hv
        have h1 : (kaprekar x : ℤ) < 10 ^ ((Nat.digits 10 x).length - 1) := by
          rw [hv]
          linarith
        exact_mod_cast h1
    have hlen : (Nat.digits 10 (kaprekar x)).length ≤ (Nat.digits 10 x).length - 1 :=
      len_digits_le _ _ hlt
    refine ⟨⟨fun h => by omega, fun h => absurd (hA.mp h) hg⟩, fun h => by omega⟩

end Kap
