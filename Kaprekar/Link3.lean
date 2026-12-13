import Kaprekar.Link2

/-! # The step on digit counts is the Kaprekar map on ascending digit lists (partly generated) -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem cnt_pos_of_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) : 1 ≤ cnt x l := by
  rw [cnt_eq_cntp]
  exact cntp_pos_of_mem _ l x hx rfl

theorem cnt_zero_of (j : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≠ j) : cnt j l = 0 := by
  rw [cnt_eq_cntp]
  exact cntp_eq_zero _ l h

theorem length_nzf_le : ∀ (l : List ℕ), (nzf l).length ≤ l.length
  | [] => by simp [nzf]
  | a :: r => by
    have := length_nzf_le r
    simp only [nzf]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- State vector of a digit list: ten digit counts, half the length, and the flag `1`. -/
def stateOf (s : List ℕ) : List ℤ :=
  [(cnt 0 s : ℤ), (cnt 1 s : ℤ), (cnt 2 s : ℤ), (cnt 3 s : ℤ), (cnt 4 s : ℤ), (cnt 5 s : ℤ), (cnt 6 s : ℤ), (cnt 7 s : ℤ), (cnt 8 s : ℤ), (cnt 9 s : ℤ), ((s.length / 2 : ℕ) : ℤ), 1]

/-- **Bridge.** For an ascending list of digits `s`, the piecewise-linear step computes exactly the
digit counts of `el (nzf (diffs s)) s.length`, and it is alive exactly when the nonzero differences
are neither empty nor `[1]`. -/
theorem bridge (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    (1 ≤ aliveV (stateOf s) ↔ ((nzf (diffs s)) ≠ [] ∧ (nzf (diffs s)) ≠ [1])) ∧
    ((nzf (diffs s)) ≠ [] → (nzf (diffs s)) ≠ [1] →
      stepV (stateOf s) =
        [(cnt 0 (el (nzf (diffs s)) s.length) : ℤ), (cnt 1 (el (nzf (diffs s)) s.length) : ℤ), (cnt 2 (el (nzf (diffs s)) s.length) : ℤ), (cnt 3 (el (nzf (diffs s)) s.length) : ℤ), (cnt 4 (el (nzf (diffs s)) s.length) : ℤ), (cnt 5 (el (nzf (diffs s)) s.length) : ℤ), (cnt 6 (el (nzf (diffs s)) s.length) : ℤ), (cnt 7 (el (nzf (diffs s)) s.length) : ℤ), (cnt 8 (el (nzf (diffs s)) s.length) : ℤ), (cnt 9 (el (nzf (diffs s)) s.length) : ℤ), ((s.length / 2 : ℕ) : ℤ), 1]) := by
  have hdp : (diffs s).Pairwise (· ≥ ·) := diffs_pairwise s hs
  have hd9 : ∀ x ∈ (diffs s), x ≤ 9 := fun x hx => by
    have := diffs_le 0 9 s (fun y hy => ⟨Nat.zero_le y, h9 y hy⟩) x hx
    omega
  have hnzp := pairwise_nzf (diffs s) hdp
  have hnz1 : ∀ x ∈ (nzf (diffs s)), 1 ≤ x := fun x hx => (nzf_mem (diffs s) x hx).1
  have hnz9 : ∀ x ∈ (nzf (diffs s)), x ≤ 9 := fun x hx => hd9 x (nzf_mem (diffs s) x hx).2
  have hB : runL layerB (runL layerA (stateOf s)) =
      [((cntp (fun x => 1 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 2 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 3 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 4 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 5 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 6 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 7 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 8 ≤ x) (diffs s)) : ℤ), ((cntp (fun x => 9 ≤ x) (diffs s)) : ℤ), (s.length : ℤ),
        ((s.length / 2 : ℕ) : ℤ)] := by
    unfold stateOf
    rw [evalA, evalB, Dexp_1 s hs h9, Dexp_2 s hs h9, Dexp_3 s hs h9, Dexp_4 s hs h9, Dexp_5 s hs h9, Dexp_6 s hs h9, Dexp_7 s hs h9, Dexp_8 s hs h9, Dexp_9 s hs h9, nsum s h9]
  constructor
  · unfold aliveV
    rw [hB, evalC]
    simp only [nthI]
    rw [alive_iff, good_iff (nzf (diffs s)) hnz1, length_nzf, cntp_nzf 2 (by norm_num)]
  · intro hne hg1
    have rel : ∀ j, 1 ≤ j → cntp (fun x => j ≤ x) (diffs s) =
        cnt j (nzf (diffs s)) + cntp (fun x => j + 1 ≤ x) (diffs s) := fun j hj => by
      rw [cnt_nzf j hj]
      exact cntp_ge_succ j _
    have r9 : cntp (fun x => 9 ≤ x) (diffs s) = cnt 9 (nzf (diffs s)) := by
      have h := rel 9 (by norm_num)
      have z := cntp_eq_zero (fun x => 9 + 1 ≤ x) (diffs s) (fun x hx => by have := hd9 x hx; omega)
      omega
    have hc0 : cnt 0 (nzf (diffs s)) = 0 := cnt_zero_of 0 _ (fun x hx => by have := hnz1 x hx; omega)
    have hmemL : lastD (nzf (diffs s)) ∈ (nzf (diffs s)) := lastD_mem _ hne
    have hmemH : headD0 (nzf (diffs s)) ∈ (nzf (diffs s)) := headD0_mem _ hne
    have sm1 := hnz1 _ hmemL
    have sm9 := hnz9 _ hmemL
    have t1 := hnz1 _ hmemH
    have t9 := hnz9 _ hmemH
    have hsp : ∀ j, lastD (nzf (diffs s)) ≠ j ∨ 1 ≤ cnt j (nzf (diffs s)) := fun j => by
      by_cases e : lastD (nzf (diffs s)) = j
      · right
        rw [← e]
        exact cnt_pos_of_mem _ _ hmemL
      · left
        exact e
    have hsz : ∀ j, lastD (nzf (diffs s)) ≤ j ∨ cnt j (nzf (diffs s)) = 0 := fun j => by
      by_cases e : lastD (nzf (diffs s)) ≤ j
      · left
        exact e
      · right
        exact cnt_zero_of j _ (fun x hx => by have := lastD_le _ hnzp x hx; omega)
    have htp : ∀ j, 1 ≤ j → (1 ≤ cntp (fun x => j ≤ x) (diffs s) ∧ j ≤ headD0 (nzf (diffs s))) ∨
        (cntp (fun x => j ≤ x) (diffs s) = 0 ∧ headD0 (nzf (diffs s)) < j) := fun j hj => by
      rw [← cntp_nzf j hj (diffs s)]
      by_cases e : j ≤ headD0 (nzf (diffs s))
      · left
        exact ⟨cntp_pos_of_mem _ _ _ hmemH e, e⟩
      · right
        exact ⟨cntp_eq_zero _ _ (fun x hx => by have := le_headD0 _ hnzp x hx; omega), by omega⟩
    have hgood : 1 ≤ cntp (fun x => 1 ≤ x) (diffs s) ∧
        (1 ≤ cntp (fun x => 2 ≤ x) (diffs s) ∨ 2 ≤ cntp (fun x => 1 ≤ x) (diffs s)) := by
      have h := (good_iff (nzf (diffs s)) hnz1).mp ⟨hne, hg1⟩
      rw [length_nzf, cntp_nzf 2 (by norm_num)] at h
      exact h
    have hw : 2 * (nzf (diffs s)).length ≤ s.length := by
      have h1 := length_nzf_le (diffs s)
      have h2 := diffs_length s
      omega
    have hd : ∀ d ∈ (nzf (diffs s)), 1 ≤ d ∧ d ≤ 9 := fun d hd => ⟨hnz1 d hd, hnz9 d hd⟩
    unfold stepV
    rw [hB]
    exact core (cntp (fun x => 1 ≤ x) (diffs s)) (cntp (fun x => 2 ≤ x) (diffs s)) (cntp (fun x => 3 ≤ x) (diffs s)) (cntp (fun x => 4 ≤ x) (diffs s)) (cntp (fun x => 5 ≤ x) (diffs s)) (cntp (fun x => 6 ≤ x) (diffs s)) (cntp (fun x => 7 ≤ x) (diffs s)) (cntp (fun x => 8 ≤ x) (diffs s)) (cntp (fun x => 9 ≤ x) (diffs s))
      (cnt 0 (nzf (diffs s))) (cnt 1 (nzf (diffs s))) (cnt 2 (nzf (diffs s))) (cnt 3 (nzf (diffs s))) (cnt 4 (nzf (diffs s))) (cnt 5 (nzf (diffs s))) (cnt 6 (nzf (diffs s))) (cnt 7 (nzf (diffs s))) (cnt 8 (nzf (diffs s))) (cnt 9 (nzf (diffs s)))
      (cnt 0 (el (nzf (diffs s)) s.length)) (cnt 1 (el (nzf (diffs s)) s.length)) (cnt 2 (el (nzf (diffs s)) s.length)) (cnt 3 (el (nzf (diffs s)) s.length)) (cnt 4 (el (nzf (diffs s)) s.length)) (cnt 5 (el (nzf (diffs s)) s.length)) (cnt 6 (el (nzf (diffs s)) s.length)) (cnt 7 (el (nzf (diffs s)) s.length)) (cnt 8 (el (nzf (diffs s)) s.length)) (cnt 9 (el (nzf (diffs s)) s.length))
      s.length (s.length / 2) (lastD (nzf (diffs s))) (headD0 (nzf (diffs s))) (nzf (diffs s)).length
      (rel 1 (by norm_num)) (rel 2 (by norm_num)) (rel 3 (by norm_num)) (rel 4 (by norm_num)) (rel 5 (by norm_num)) (rel 6 (by norm_num)) (rel 7 (by norm_num)) (rel 8 (by norm_num)) r9 hc0 (length_nzf _) sm1 sm9 (hsp 1) (hsp 2) (hsp 3) (hsp 4) (hsp 5) (hsp 6) (hsp 7) (hsp 8) (hsp 9) (hsz 1) (hsz 2) (hsz 3) (hsz 4) (hsz 5) (hsz 6) (hsz 7) (hsz 8) t1 t9 (htp 1 (by norm_num)) (htp 2 (by norm_num)) (htp 3 (by norm_num)) (htp 4 (by norm_num)) (htp 5 (by norm_num)) (htp 6 (by norm_num)) (htp 7 (by norm_num)) (htp 8 (by norm_num)) (htp 9 (by norm_num)) hgood
      (cnt_el 0 (by norm_num) _ _ hne hw hd) (cnt_el 1 (by norm_num) _ _ hne hw hd) (cnt_el 2 (by norm_num) _ _ hne hw hd) (cnt_el 3 (by norm_num) _ _ hne hw hd) (cnt_el 4 (by norm_num) _ _ hne hw hd) (cnt_el 5 (by norm_num) _ _ hne hw hd) (cnt_el 6 (by norm_num) _ _ hne hw hd) (cnt_el 7 (by norm_num) _ _ hne hw hd) (cnt_el 8 (by norm_num) _ _ hne hw hd) (cnt_el 9 (by norm_num) _ _ hne hw hd)

end Kap
