import Mathlib

/-!
# The digits of a Kaprekar image

For an ascending list `s` of digits (least significant first, so `val s` is the number with digits in
descending order), `val s - val s.reverse` is the Kaprekar image.  We compute its digits from the
differences `diffs s` between the i-th largest and i-th smallest digit.
-/

namespace Kap

/-- value of a little-endian digit list -/
def val : List ℕ → ℤ
  | [] => 0
  | d :: r => (d : ℤ) + 10 * val r

theorem val_append (l1 l2 : List ℕ) : val (l1 ++ l2) = val l1 + 10 ^ l1.length * val l2 := by
  induction l1 with
  | nil => simp [val]
  | cons d r ih =>
    simp only [List.cons_append, val, ih, List.length_cons]
    ring

theorem val_ofDigits (l : List ℕ) : ((Nat.ofDigits 10 l : ℕ) : ℤ) = val l := by
  induction l with
  | nil => simp [val]
  | cons d r ih =>
    rw [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, ih]
    simp [val]

/-- differences (largest − smallest), (2nd largest − 2nd smallest), … of an ascending list -/
def diffs : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | lo :: b :: r => ((b :: r).getLast (List.cons_ne_nil b r) - lo) :: diffs (b :: r).dropLast
termination_by l => l.length
decreasing_by simp

theorem diffs_cons_append (lo hi : ℕ) (mid : List ℕ) :
    diffs (lo :: (mid ++ [hi])) = (hi - lo) :: diffs mid := by
  cases mid with
  | nil => simp [diffs]
  | cons b r =>
    have h : lo :: (b :: r ++ [hi]) = lo :: b :: (r ++ [hi]) := rfl
    rw [h, diffs]
    have h2 : b :: (r ++ [hi]) = (b :: r) ++ [hi] := rfl
    simp only [h2, List.getLast_append_singleton, List.dropLast_concat]

/-- value determined by the list of differences `ds` (outermost first) and the total width `w` -/
def nval : List ℕ → ℕ → ℤ
  | [], _ => 0
  | d :: ds, w => (d : ℤ) * (10 ^ (w - 1) - 1) + 10 * nval ds (w - 2)

theorem pairwise_parts {lo hi : ℕ} {mid : List ℕ}
    (hs : (lo :: (mid ++ [hi])).Pairwise (· ≤ ·)) :
    mid.Pairwise (· ≤ ·) ∧ lo ≤ hi ∧ (∀ x ∈ mid, lo ≤ x) ∧ (∀ x ∈ mid, x ≤ hi) := by
  rw [List.pairwise_cons, List.pairwise_append] at hs
  obtain ⟨h1, h2, _, h4⟩ := hs
  exact ⟨h2, h1 hi (by simp), fun x hx => h1 x (by simp [hx]), fun x hx => h4 x hx hi (by simp)⟩

theorem val_sub_reverse (s : List ℕ) :
    s.Pairwise (· ≤ ·) → val s - val s.reverse = nval (diffs s) s.length := by
  induction s using List.bidirectionalRec with
  | nil => intro _; simp [val, diffs, nval]
  | singleton a => intro _; simp [val, diffs, nval]
  | cons_append lo mid hi ih =>
    intro hs
    obtain ⟨hmid, hle, _, _⟩ := pairwise_parts hs
    have ih' := ih hmid
    rw [diffs_cons_append]
    have hr : (lo :: (mid ++ [hi])).reverse = hi :: (mid.reverse ++ [lo]) := by simp
    rw [hr]
    simp only [val, val_append, nval, List.length_cons, List.length_append, List.length_reverse,
      List.length_nil, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub hle]
    linear_combination 10 * ih'

theorem val_replicate9 (z : ℕ) : val (List.replicate z 9) = 10 ^ z - 1 := by
  induction z with
  | zero => simp [val]
  | succ n ih =>
    simp only [List.replicate_succ, val, ih]
    push_cast
    ring

/-- digits (least significant first) of `nval ds w - 1`, for nonempty `ds` with entries in `1..9` -/
def gl : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [d], w => (9 - d) :: (List.replicate (w - 2) 9 ++ [d - 1])
  | d :: d' :: r, w => (9 - d) :: (gl (d' :: r) (w - 2) ++ [d])

/-- digits (least significant first) of `nval ds w` -/
def el : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [d], w => (10 - d) :: (List.replicate (w - 2) 9 ++ [d - 1])
  | d :: d' :: r, w => (10 - d) :: (gl (d' :: r) (w - 2) ++ [d])

theorem gl_length : ∀ (ds : List ℕ) (w : ℕ), ds ≠ [] → 2 * ds.length ≤ w → (gl ds w).length = w
  | [], _, h, _ => absurd rfl h
  | [d], w, _, hw => by
    simp only [gl, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    simp only [List.length_cons, List.length_nil] at hw
    omega
  | d :: d' :: r, w, _, hw => by
    simp only [List.length_cons] at hw
    have ih := gl_length (d' :: r) (w - 2) (List.cons_ne_nil _ _)
      (by simp only [List.length_cons]; omega)
    simp only [gl, List.length_cons, List.length_append, List.length_nil, ih]
    omega

theorem gl_val : ∀ (ds : List ℕ) (w : ℕ), ds ≠ [] → 2 * ds.length ≤ w →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) → val (gl ds w) + 1 = nval ds w
  | [], _, h, _, _ => absurd rfl h
  | [d], w, _, hw, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [List.length_cons, List.length_nil] at hw
    obtain ⟨z, rfl⟩ : ∃ z, w = z + 2 := ⟨w - 2, by omega⟩
    simp only [gl, nval, val, val_append, val_replicate9, List.length_replicate,
      Nat.add_sub_cancel]
    have e : z + 2 - 1 = z + 1 := by omega
    rw [e]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h9]
    ring
  | d :: d' :: r, w, _, hw, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [List.length_cons] at hw
    obtain ⟨z, rfl⟩ : ∃ z, w = z + 2 := ⟨w - 2, by omega⟩
    have hw' : 2 * (d' :: r).length ≤ z := by simp only [List.length_cons]; omega
    have ih := gl_val (d' :: r) z (List.cons_ne_nil _ _) hw'
      (fun x hx => hd x (by simp only [List.mem_cons] at hx ⊢; exact Or.inr hx))
    have hl := gl_length (d' :: r) z (List.cons_ne_nil _ _) hw'
    simp only [gl, nval, val, val_append, Nat.add_sub_cancel, hl]
    have e : z + 2 - 1 = z + 1 := by omega
    rw [e]
    push_cast [Nat.cast_sub h9]
    simp only [nval] at ih
    linear_combination 10 * ih

theorem el_val_gl : ∀ (ds : List ℕ) (w : ℕ), ds ≠ [] → (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) →
    val (el ds w) = val (gl ds w) + 1
  | [], _, h, _ => absurd rfl h
  | [d], w, _, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [el, gl, val]
    push_cast [Nat.cast_sub h9, Nat.cast_sub (show d ≤ 10 by omega)]
    ring
  | d :: d' :: r, w, _, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [el, gl, val]
    push_cast [Nat.cast_sub h9, Nat.cast_sub (show d ≤ 10 by omega)]
    ring

theorem el_val (ds : List ℕ) (w : ℕ) (hne : ds ≠ []) (hw : 2 * ds.length ≤ w)
    (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) : val (el ds w) = nval ds w := by
  rw [el_val_gl ds w hne hd, gl_val ds w hne hw hd]

theorem el_length : ∀ (ds : List ℕ) (w : ℕ), ds ≠ [] → 2 * ds.length ≤ w → (el ds w).length = w
  | [], _, h, _ => absurd rfl h
  | [d], w, h, hw => by
    have := gl_length [d] w h hw
    simpa [el, gl] using this
  | d :: d' :: r, w, h, hw => by
    have := gl_length (d :: d' :: r) w h hw
    simpa [el, gl] using this

theorem gl_le9 : ∀ (ds : List ℕ) (w : ℕ), (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) → ∀ x ∈ gl ds w, x ≤ 9
  | [], _, _, x, hx => by simp [gl] at hx
  | [d], w, hd, x, hx => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [gl, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl <;> omega
  | d :: d' :: r, w, hd, x, hx => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    have ih := gl_le9 (d' :: r) (w - 2)
      (fun y hy => hd y (by simp only [List.mem_cons] at hy ⊢; exact Or.inr hy))
    simp only [gl, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact ih x hx
    · omega

theorem el_lt10 : ∀ (ds : List ℕ) (w : ℕ), (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) → ∀ x ∈ el ds w, x < 10
  | [], _, _, x, hx => by simp [el] at hx
  | [d], w, hd, x, hx => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [el, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl <;> omega
  | d :: d' :: r, w, hd, x, hx => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    have ih := gl_le9 (d' :: r) (w - 2)
      (fun y hy => hd y (by simp only [List.mem_cons] at hy ⊢; exact Or.inr hy))
    simp only [el, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · have := ih x hx
      omega
    · omega

theorem el_getLast : ∀ (ds : List ℕ) (w : ℕ), (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) → ds ≠ [1] →
    ∀ h : el ds w ≠ [], (el ds w).getLast h ≠ 0
  | [], _, _, _, h => absurd (by simp [el]) h
  | [d], w, hd, hg, h => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    have hd1 : d ≠ 1 := fun e => hg (by rw [e])
    have e : el [d] w = ((10 - d) :: List.replicate (w - 2) 9) ++ [d - 1] := by simp [el]
    simp only [e, List.getLast_append_singleton]
    omega
  | d :: d' :: r, w, hd, _, h => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    have e : el (d :: d' :: r) w = ((10 - d) :: gl (d' :: r) (w - 2)) ++ [d] := by simp [el]
    simp only [e, List.getLast_append_singleton]
    omega

/-- The digits of a natural number whose value is `nval ds w`. -/
theorem digits_el (N : ℕ) (ds : List ℕ) (w : ℕ) (hne : ds ≠ []) (hw : 2 * ds.length ≤ w)
    (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) (hg : ds ≠ [1]) (hN : (N : ℤ) = nval ds w) :
    Nat.digits 10 N = el ds w := by
  have h1 : N = Nat.ofDigits 10 (el ds w) := by
    have h2 : ((Nat.ofDigits 10 (el ds w) : ℕ) : ℤ) = (N : ℤ) := by
      rw [val_ofDigits, el_val ds w hne hw hd, hN]
    exact_mod_cast h2.symm
  rw [h1]
  exact Nat.digits_ofDigits 10 (by norm_num) _ (el_lt10 ds w hd) (el_getLast ds w hd hg)

/-! ## Counting digits -/

def cnt (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => (if x = j then 1 else 0) + cnt j r

theorem cnt_append (j : ℕ) (l1 l2 : List ℕ) : cnt j (l1 ++ l2) = cnt j l1 + cnt j l2 := by
  induction l1 with
  | nil => simp [cnt]
  | cons x r ih => simp only [List.cons_append, cnt, ih]; omega

theorem cnt_replicate (j a z : ℕ) : cnt j (List.replicate z a) = if a = j then z else 0 := by
  induction z with
  | zero => simp [cnt]
  | succ n ih =>
    simp only [List.replicate_succ, cnt, ih]
    split_ifs <;> omega

theorem cnt_eq_count (j : ℕ) (l : List ℕ) : cnt j l = l.count j := by
  induction l with
  | nil => simp [cnt]
  | cons x r ih =>
    simp only [cnt, ih, List.count_cons]
    by_cases h : x = j <;> simp [h] <;> omega

def lastD : List ℕ → ℕ
  | [] => 0
  | [d] => d
  | _ :: d' :: r => lastD (d' :: r)

def headD0 : List ℕ → ℕ
  | [] => 0
  | d :: _ => d

set_option maxHeartbeats 4000000 in
theorem cnt_gl (j : ℕ) (hj : j ≤ 9) : ∀ (ds : List ℕ) (w : ℕ), ds ≠ [] → 2 * ds.length ≤ w →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) →
    (cnt j (gl ds w) : ℤ) = cnt (9 - j) ds + cnt j ds +
      (if j = 9 then (w : ℤ) - 2 * ds.length else 0) - (if lastD ds = j then 1 else 0) +
        (if lastD ds = j + 1 then 1 else 0)
  | [], _, h, _, _ => absurd rfl h
  | [d], w, _, hw, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [List.length_cons, List.length_nil] at hw
    simp only [gl, cnt, cnt_append, cnt_replicate, lastD, List.length_cons, List.length_nil]
    split_ifs <;> push_cast <;> omega
  | d :: d' :: r, w, _, hw, hd => by
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [List.length_cons] at hw
    have ih := cnt_gl j hj (d' :: r) (w - 2) (List.cons_ne_nil _ _)
      (by simp only [List.length_cons]; omega)
      (fun y hy => hd y (by simp only [List.mem_cons] at hy ⊢; exact Or.inr hy))
    simp only [gl, cnt, cnt_append, lastD, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    rw [ih]
    split_ifs <;> push_cast <;> omega

set_option maxHeartbeats 4000000 in
/-- Digit counts of `el ds w` in terms of the counts of `ds`, its first and its last element. -/
theorem cnt_el (j : ℕ) (hj : j ≤ 9) (ds : List ℕ) (w : ℕ) (hne : ds ≠ [])
    (hw : 2 * ds.length ≤ w) (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9) :
    (cnt j (el ds w) : ℤ) = cnt (9 - j) ds + cnt j ds +
      (if j = 9 then (w : ℤ) - 2 * ds.length else 0) - (if lastD ds = j then 1 else 0) +
        (if lastD ds = j + 1 then 1 else 0) - (if headD0 ds + j = 9 then 1 else 0) +
        (if headD0 ds + j = 10 then 1 else 0) := by
  have h := cnt_gl j hj ds w hne hw hd
  rw [← h]
  match ds, hne, hd with
  | [d], _, hd =>
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [el, gl, cnt, headD0]
    split_ifs <;> push_cast <;> omega
  | d :: d' :: r, _, hd =>
    obtain ⟨h1, h9⟩ := hd d (by simp)
    simp only [el, gl, cnt, headD0]
    split_ifs <;> push_cast <;> omega

end Kap
