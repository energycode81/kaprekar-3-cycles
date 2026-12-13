import Kaprekar.Pairing
import Kaprekar.FamSound

/-! # The difference counts in explicit form (generated) -/

namespace Kap

theorem cntp_pos_of_mem (p : ℕ → Prop) [DecidablePred p] :
    ∀ (l : List ℕ) (x : ℕ), x ∈ l → p x → 1 ≤ cntp p l
  | [], x, h, _ => by simp at h
  | a :: r, x, h, hp => by
    simp only [cntp]
    rcases List.mem_cons.mp h with rfl | h'
    · simp [hp]
    · have := cntp_pos_of_mem p r x h' hp
      omega

theorem cnt_eq_cntp (j : ℕ) : ∀ (l : List ℕ), cnt j l = cntp (fun x => x = j) l
  | [] => rfl
  | a :: r => by simp only [cnt, cntp, cnt_eq_cntp j r]

theorem wsum_one : ∀ (l : List ℕ), wsum (fun _ => 1) l = l.length
  | [] => rfl
  | a :: r => by simp only [wsum, wsum_one r, List.length_cons]; omega

set_option maxHeartbeats 1000000 in
theorem Dexp_1 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 1 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))))))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (max (min ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))) (max (min ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + 0)))))) (max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + 0))))))) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + 0)))))))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + 0))))))))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + 0))))))))))))))))) := by
  rw [L1 1 (by norm_num) s hs h9]
  have hr : List.range' 1 (10 - 1) = [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_2 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 2 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (max (min ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))) (max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + 0)))))) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + 0))))))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + 0)))))))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + 0))))))))))))))) := by
  rw [L1 2 (by norm_num) s hs h9]
  have hr : List.range' 2 (10 - 2) = [2, 3, 4, 5, 6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_3 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 3 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + 0)))))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + 0))))))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + 0))))))))))))) := by
  rw [L1 3 (by norm_num) s hs h9]
  have hr : List.range' 3 (10 - 3) = [3, 4, 5, 6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_4 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 4 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + 0)))))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + 0))))))))))) := by
  rw [L1 4 (by norm_num) s hs h9]
  have hr : List.range' 4 (10 - 4) = [4, 5, 6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_5 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 5 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + 0))))))))) := by
  rw [L1 5 (by norm_num) s hs h9]
  have hr : List.range' 5 (10 - 5) = [5, 6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_6 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 6 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0)))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + 0))))))) := by
  rw [L1 6 (by norm_num) s hs h9]
  have hr : List.range' 6 (10 - 6) = [6, 7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_7 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 7 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))) ((cnt 0 s : ℤ) + 0)) (max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + 0))))) := by
  rw [L1 7 (by norm_num) s hs h9]
  have hr : List.range' 7 (10 - 7) = [7, 8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_8 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 8 ≤ x) (diffs s) : ℕ) : ℤ) =
      max (min ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0)) ((cnt 0 s : ℤ) + 0)) (min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + 0))) := by
  rw [L1 8 (by norm_num) s hs h9]
  have hr : List.range' 8 (10 - 8) = [8, 9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

set_option maxHeartbeats 1000000 in
theorem Dexp_9 (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (h9 : ∀ x ∈ s, x ≤ 9) :
    ((cntp (fun x => 9 ≤ x) (diffs s) : ℕ) : ℤ) =
      min ((cnt 9 s : ℤ) + 0) ((cnt 0 s : ℤ) + 0) := by
  rw [L1 9 (by norm_num) s hs h9]
  have hr : List.range' 9 (10 - 9) = [9] := by decide
  simp only [Md, hr, List.map_cons, List.map_nil, maxl, fd]
  simp only [cntp_wsum]
  simp only [wsum_eq _ s h9]
  simp
  all_goals simp only [add_assoc]

theorem nsum (s : List ℕ) (h9 : ∀ x ∈ s, x ≤ 9) :
    (cnt 0 s : ℤ) + ((cnt 1 s : ℤ) + ((cnt 2 s : ℤ) + ((cnt 3 s : ℤ) + ((cnt 4 s : ℤ) + ((cnt 5 s : ℤ) + ((cnt 6 s : ℤ) + ((cnt 7 s : ℤ) + ((cnt 8 s : ℤ) + ((cnt 9 s : ℤ) + 0))))))))) = (s.length : ℤ) := by
  have h := wsum_eq (fun _ => 1) s h9
  rw [wsum_one] at h
  omega

end Kap
