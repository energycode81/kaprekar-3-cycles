import Kaprekar.Digits

/-!
# Counting the differences of an ascending list

`L1`: the number of pairs (i-th largest, i-th smallest) with difference `≥ d` equals
`max_j min (#elements ≥ j) (#elements ≤ j - d)`.
-/

namespace Kap

def cntp (p : ℕ → Prop) [DecidablePred p] : List ℕ → ℕ
  | [] => 0
  | x :: r => (if p x then 1 else 0) + cntp p r

theorem cntp_append (p : ℕ → Prop) [DecidablePred p] (l1 l2 : List ℕ) :
    cntp p (l1 ++ l2) = cntp p l1 + cntp p l2 := by
  induction l1 with
  | nil => simp [cntp]
  | cons x r ih => simp only [List.cons_append, cntp, ih]; omega

theorem cntp_eq_zero (p : ℕ → Prop) [DecidablePred p] (l : List ℕ) (h : ∀ x ∈ l, ¬ p x) :
    cntp p l = 0 := by
  induction l with
  | nil => simp [cntp]
  | cons x r ih =>
    have hx : ¬ p x := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [cntp, hr]
    simp [hx]

def maxl : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: r => max a (maxl (b :: r))

theorem le_maxl : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ maxl l
  | [], a, h => by simp at h
  | [b], a, h => by
    simp only [List.mem_singleton] at h
    simp [maxl, h]
  | b :: c :: r, a, h => by
    simp only [maxl]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (le_maxl (c :: r) a h') (le_max_right _ _)

theorem maxl_le : ∀ (l : List ℕ) (B : ℕ), (∀ a ∈ l, a ≤ B) → maxl l ≤ B
  | [], B, _ => by simp [maxl]
  | [b], B, h => by simpa [maxl] using h b (by simp)
  | b :: c :: r, B, h => by
    simp only [maxl]
    exact max_le (h b (by simp)) (maxl_le (c :: r) B (fun a ha => h a (by simp [ha])))

def fd (s : List ℕ) (d j : ℕ) : ℕ :=
  min (cntp (fun x => j ≤ x) s) (cntp (fun x => x ≤ j - d) s)

def Md (s : List ℕ) (d : ℕ) : ℕ := maxl ((List.range' d (10 - d)).map (fd s d))

theorem le_Md (s : List ℕ) (d j : ℕ) (hd : d ≤ j) (h9 : j ≤ 9) : fd s d j ≤ Md s d := by
  apply le_maxl
  apply List.mem_map.mpr
  refine ⟨j, ?_, rfl⟩
  rw [List.mem_range'_1]
  omega

theorem Md_le (s : List ℕ) (d B : ℕ) (h : ∀ j, d ≤ j → j ≤ 9 → fd s d j ≤ B) : Md s d ≤ B := by
  apply maxl_le
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range'_1] at hj
  exact h j hj.1 (by omega)

theorem fd_zero (s : List ℕ) (d j lo hi : ℕ) (hd1 : 1 ≤ d) (hdj : d ≤ j)
    (hb : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi) (hc : ¬(lo + d ≤ j ∧ j ≤ hi)) : fd s d j = 0 := by
  unfold fd
  by_cases h : hi < j
  · rw [cntp_eq_zero (fun x => j ≤ x) s (fun x hx => by have := hb x hx; omega)]
    simp
  · rw [cntp_eq_zero (fun x => x ≤ j - d) s (fun x hx => by have := hb x hx; omega)]
    simp

theorem L1 (d : ℕ) (hd1 : 1 ≤ d) (s : List ℕ) :
    s.Pairwise (· ≤ ·) → (∀ x ∈ s, x ≤ 9) → cntp (fun x => d ≤ x) (diffs s) = Md s d := by
  induction s using List.bidirectionalRec with
  | nil =>
    intro _ _
    have z : Md [] d = 0 := Nat.le_zero.mp (Md_le [] d 0 (fun j _ _ => by simp [fd, cntp]))
    simp [diffs, cntp, z]
  | singleton a =>
    intro _ _
    have z : Md [a] d = 0 := Nat.le_zero.mp (Md_le [a] d 0 (fun j hj _ => by
      rw [fd_zero [a] d j a a hd1 hj (by simp) (by omega)]))
    simp [diffs, cntp, z]
  | cons_append lo mid hi ih =>
    intro hs h9s
    obtain ⟨hmid, hle, hlo, hhi⟩ := pairwise_parts hs
    have ih' := ih hmid (fun x hx => h9s x (by simp [hx]))
    have h9 : hi ≤ 9 := h9s hi (by simp)
    have hbm : ∀ x ∈ mid, lo ≤ x ∧ x ≤ hi := fun x hx => ⟨hlo x hx, hhi x hx⟩
    have key : ∀ j, d ≤ j → lo + d ≤ j ∧ j ≤ hi →
        fd (lo :: (mid ++ [hi])) d j = fd mid d j + 1 := by
      intro j hj c
      unfold fd
      simp only [cntp, cntp_append]
      have e1 : ¬ j ≤ lo := by omega
      have e2 : j ≤ hi := c.2
      have e3 : lo ≤ j - d := by omega
      have e4 : ¬ hi ≤ j - d := by omega
      rw [if_neg e1, if_pos e2, if_pos e3, if_neg e4]
      omega
    have key0 : ∀ j, d ≤ j → ¬(lo + d ≤ j ∧ j ≤ hi) → fd (lo :: (mid ++ [hi])) d j = 0 := by
      intro j hj c
      refine fd_zero _ d j lo hi hd1 hj ?_ c
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · omega
      · exact hbm x hx
      · omega
    have keymid : ∀ j, d ≤ j → ¬(lo + d ≤ j ∧ j ≤ hi) → fd mid d j = 0 :=
      fun j hj c => fd_zero mid d j lo hi hd1 hj hbm c
    rw [diffs_cons_append]
    simp only [cntp]
    rw [ih']
    by_cases hD : d ≤ hi - lo
    · rw [if_pos hD]
      apply le_antisymm
      · have hin : lo + d ≤ hi ∧ hi ≤ hi := ⟨by omega, le_refl _⟩
        have h1 : 1 ≤ Md (lo :: (mid ++ [hi])) d := by
          have := le_Md (lo :: (mid ++ [hi])) d hi (by omega) h9
          rw [key hi (by omega) hin] at this
          omega
        have h2 : Md mid d ≤ Md (lo :: (mid ++ [hi])) d - 1 := by
          apply Md_le
          intro j hj hj9
          by_cases c : lo + d ≤ j ∧ j ≤ hi
          · have := le_Md (lo :: (mid ++ [hi])) d j hj hj9
            rw [key j hj c] at this
            omega
          · rw [keymid j hj c]
            omega
        omega
      · apply Md_le
        intro j hj hj9
        by_cases c : lo + d ≤ j ∧ j ≤ hi
        · rw [key j hj c]
          have := le_Md mid d j hj hj9
          omega
        · rw [key0 j hj c]
          omega
    · rw [if_neg hD]
      have z1 : Md (lo :: (mid ++ [hi])) d = 0 := Nat.le_zero.mp (Md_le _ d 0 (fun j hj _ => by
        rw [key0 j hj (by omega)]))
      have z2 : Md mid d = 0 := Nat.le_zero.mp (Md_le _ d 0 (fun j hj _ => by
        rw [keymid j hj (by omega)]))
      omega

theorem diffs_le (lo hi : ℕ) (l : List ℕ) :
    (∀ y ∈ l, lo ≤ y ∧ y ≤ hi) → ∀ x ∈ diffs l, x ≤ hi - lo := by
  induction l using List.bidirectionalRec with
  | nil => intro _ x hx; simp [diffs] at hx
  | singleton a => intro _ x hx; simp [diffs] at hx
  | cons_append a m b ih =>
    intro h x hx
    rw [diffs_cons_append] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · have ha := h a (by simp)
      have hb := h b (by simp)
      omega
    · exact ih (fun y hy => h y (by simp [hy])) x hx'

theorem diffs_pairwise (s : List ℕ) : s.Pairwise (· ≤ ·) → (diffs s).Pairwise (· ≥ ·) := by
  induction s using List.bidirectionalRec with
  | nil => intro _; simp [diffs]
  | singleton a => intro _; simp [diffs]
  | cons_append lo mid hi ih =>
    intro hs
    obtain ⟨hmid, hle, hlo, hhi⟩ := pairwise_parts hs
    rw [diffs_cons_append, List.pairwise_cons]
    exact ⟨fun x hx => diffs_le lo hi mid (fun y hy => ⟨hlo y hy, hhi y hy⟩) x hx, ih hmid⟩

theorem diffs_length (s : List ℕ) : (diffs s).length = s.length / 2 := by
  induction s using List.bidirectionalRec with
  | nil => simp [diffs]
  | singleton a => simp [diffs]
  | cons_append lo mid hi ih =>
    rw [diffs_cons_append]
    simp only [List.length_cons, List.length_append, List.length_nil, ih]
    omega

/-- the nonzero entries -/
def nzf : List ℕ → List ℕ
  | [] => []
  | x :: r => if 0 < x then x :: nzf r else nzf r

theorem nzf_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ nzf l → 1 ≤ x ∧ x ∈ l
  | [], x, h => by simp [nzf] at h
  | a :: r, x, h => by
    simp only [nzf] at h
    split_ifs at h with ha
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨ha, by simp⟩
      · have := nzf_mem r x h'
        exact ⟨this.1, by simp [this.2]⟩
    · have := nzf_mem r x h
      exact ⟨this.1, by simp [this.2]⟩

theorem nzf_nil_of_zero : ∀ (l : List ℕ), (∀ x ∈ l, x = 0) → nzf l = []
  | [], _ => rfl
  | a :: r, h => by
    have ha : ¬ 0 < a := by have := h a (by simp); omega
    simp only [nzf, ha, if_false]
    exact nzf_nil_of_zero r (fun x hx => h x (by simp [hx]))

theorem nval_nz : ∀ (ds : List ℕ) (w : ℕ), ds.Pairwise (· ≥ ·) → nval ds w = nval (nzf ds) w
  | [], w, _ => by simp [nzf]
  | d :: r, w, h => by
    rw [List.pairwise_cons] at h
    by_cases hd : 0 < d
    · simp only [nzf, hd, if_true, nval]
      rw [nval_nz r (w - 2) h.2]
    · have hz : ∀ x ∈ r, x = 0 := fun x hx => by have := h.1 x hx; omega
      have e : nzf r = [] := nzf_nil_of_zero r hz
      have hd0 : d = 0 := by omega
      simp only [nzf, hd, if_false, nval]
      rw [nval_nz r (w - 2) h.2, e, hd0]
      simp [nval]

theorem cnt_nzf (j : ℕ) (hj : 1 ≤ j) : ∀ (l : List ℕ), cnt j (nzf l) = cnt j l
  | [] => rfl
  | a :: r => by
    simp only [nzf, cnt]
    split_ifs with h1 h2 h2
    · simp only [cnt, if_pos h2, cnt_nzf j hj r]
    · simp only [cnt, if_neg h2, cnt_nzf j hj r]
    · omega
    · simp only [cnt_nzf j hj r]; omega

theorem cntp_nzf (j : ℕ) (hj : 1 ≤ j) :
    ∀ (l : List ℕ), cntp (fun x => j ≤ x) (nzf l) = cntp (fun x => j ≤ x) l
  | [] => rfl
  | a :: r => by
    simp only [nzf, cntp]
    split_ifs with h1 h2 h2
    · simp only [cntp, if_pos h2, cntp_nzf j hj r]
    · simp only [cntp, if_neg h2, cntp_nzf j hj r]
    · omega
    · simp only [cntp_nzf j hj r]; omega

theorem length_nzf : ∀ (l : List ℕ), (nzf l).length = cntp (fun x => 1 ≤ x) l
  | [] => rfl
  | a :: r => by
    simp only [nzf, cntp]
    split_ifs with h1 h2 h2
    · simp only [List.length_cons, length_nzf r]; omega
    · omega
    · omega
    · simp only [length_nzf r]; omega

theorem pairwise_nzf : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → (nzf l).Pairwise (· ≥ ·)
  | [], _ => by simp [nzf]
  | a :: r, h => by
    rw [List.pairwise_cons] at h
    simp only [nzf]
    split_ifs
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => h.1 x (nzf_mem r x hx).2, pairwise_nzf r h.2⟩
    · exact pairwise_nzf r h.2

theorem headD0_mem : ∀ (l : List ℕ), l ≠ [] → headD0 l ∈ l
  | [], h => absurd rfl h
  | a :: r, _ => by simp [headD0]

theorem le_headD0 : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ x ∈ l, x ≤ headD0 l
  | [], _, x, hx => by simp at hx
  | a :: r, h, x, hx => by
    rw [List.pairwise_cons] at h
    simp only [headD0]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_refl _
    · exact h.1 x hx'

theorem lastD_mem : ∀ (l : List ℕ), l ≠ [] → lastD l ∈ l
  | [], h => absurd rfl h
  | [d], _ => by simp [lastD]
  | d :: d' :: r, _ => by
    simp only [lastD]
    exact List.mem_cons_of_mem _ (lastD_mem (d' :: r) (List.cons_ne_nil _ _))

theorem lastD_le : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ x ∈ l, lastD l ≤ x
  | [], _, x, hx => by simp at hx
  | [d], _, x, hx => by
    simp only [List.mem_singleton] at hx
    simp [lastD, hx]
  | d :: d' :: r, h, x, hx => by
    rw [List.pairwise_cons] at h
    simp only [lastD]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1 _ (lastD_mem (d' :: r) (List.cons_ne_nil _ _))
    · exact lastD_le (d' :: r) h.2 x hx'

theorem cntp_ge_succ (j : ℕ) : ∀ (l : List ℕ),
    cntp (fun x => j ≤ x) l = cnt j l + cntp (fun x => j + 1 ≤ x) l
  | [] => rfl
  | a :: r => by
    simp only [cntp, cnt, cntp_ge_succ j r]
    split_ifs <;> omega

def wsum (w : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => w x + wsum w r

theorem cntp_wsum (p : ℕ → Prop) [DecidablePred p] :
    ∀ (l : List ℕ), cntp p l = wsum (fun x => if p x then 1 else 0) l
  | [] => rfl
  | a :: r => by simp only [cntp, wsum, cntp_wsum p r]

theorem wsum_eq (w : ℕ → ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 9) →
    wsum w l = w 0 * cnt 0 l + w 1 * cnt 1 l + w 2 * cnt 2 l + w 3 * cnt 3 l + w 4 * cnt 4 l + w 5 * cnt 5 l + w 6 * cnt 6 l + w 7 * cnt 7 l + w 8 * cnt 8 l + w 9 * cnt 9 l
  | [], _ => by simp [wsum, cnt]
  | a :: r, h => by
    have ha : a ≤ 9 := h a (by simp)
    have ih := wsum_eq w r (fun x hx => h x (by simp [hx]))
    simp only [wsum, cnt, ih]
    interval_cases a <;> simp <;> ring

end Kap
