import Kaprekar.Card

/-!
# The two families in the notation of Kauers and Koutschan

The paper writes the families as explicit digit patterns `X_{m,a,b,c,d,e}` and `Y_{a,b,c}`.
This file defines those patterns as numbers and proves, about the numbers themselves:

* `numX_step`, `numX_cycle`: the Kaprekar map sends `X_{m,a,b,c,d,e}` to `X_{m,c-1,b,d,a+1,e}`,
  and three steps return to the start;
* `numY_cycle`: three steps return `Y_{a,b,c}` to itself;
* `paper_classification`: every number on a 3-cycle is some `X_{m,a,b,c,d,e}` that is not a
  fixed point, or some `Y_{a,b,c}`, or one of the two other members of the cycle of a `Y_{a,b,c}`.
-/

namespace Kap

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The patterns of the paper (most significant digit first) -/

/-- `X_{m,a,b,c,d,e}` as a list of digits, most significant first. -/
def patX (m a b c d e : ℕ) : List ℕ :=
  List.replicate e 9 ++ List.replicate m 8 ++ List.replicate d 7 ++ List.replicate m 6 ++
  List.replicate c 5 ++ List.replicate m 4 ++ List.replicate b 3 ++ List.replicate m 2 ++
  List.replicate a 1 ++ [0] ++ List.replicate m 9 ++ List.replicate (a + 1) 8 ++
  List.replicate m 7 ++ List.replicate b 6 ++ List.replicate m 5 ++ List.replicate c 4 ++
  List.replicate m 3 ++ List.replicate d 2 ++ List.replicate m 1 ++
  List.replicate (e - 1) 0 ++ [1]

/-- The number `X_{m,a,b,c,d,e}`. -/
def numX (m a b c d e : ℕ) : ℕ := Nat.ofDigits 10 (patX m a b c d e).reverse

/-- `Y_{a,b,c}` as a list of digits, most significant first. -/
def patY (a b c : ℕ) : List ℕ :=
  [6] ++ List.replicate c 5 ++ [4] ++ List.replicate b 3 ++ List.replicate a 1 ++ [0] ++
  List.replicate (a + 1) 8 ++ List.replicate b 6 ++ [5] ++ List.replicate (c + 1) 4

/-- The number `Y_{a,b,c}`. -/
def numY (a b c : ℕ) : ℕ := Nat.ofDigits 10 (patY a b c).reverse

/-! ## Lists made of nested blocks -/

/-- `p` copies of `lo`, then `mid`, then `p` copies of `hi`. -/
def blk (p lo hi : ℕ) (mid : List ℕ) : List ℕ :=
  List.replicate p lo ++ mid ++ List.replicate p hi

theorem diffs_blk (p lo hi : ℕ) (mid : List ℕ) :
    diffs (blk p lo hi mid) = List.replicate p (hi - lo) ++ diffs mid := by
  induction p with
  | zero => simp [blk]
  | succ p ih =>
    have e1 : List.replicate (p + 1) lo = lo :: List.replicate p lo := List.replicate_succ
    have e2 : List.replicate (p + 1) hi = List.replicate p hi ++ [hi] := List.replicate_succ'
    have h : blk (p + 1) lo hi mid = lo :: (blk p lo hi mid ++ [hi]) := by
      unfold blk
      rw [e1, e2]
      simp [List.append_assoc]
    rw [h, diffs_cons_append, ih]
    simp [List.replicate_succ]

theorem cnt_blk (j p lo hi : ℕ) (mid : List ℕ) :
    cnt j (blk p lo hi mid) = (if lo = j then p else 0) + cnt j mid + (if hi = j then p else 0) := by
  simp only [blk, cnt_append, cnt_replicate]

/-- sorted, with all entries between `lo` and `hi` -/
def Good (lo hi : ℕ) (l : List ℕ) : Prop := l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, lo ≤ x ∧ x ≤ hi

theorem good_nil (lo hi : ℕ) : Good lo hi [] := ⟨List.Pairwise.nil, fun x hx => by simp at hx⟩

theorem good_mono {lo hi lo' hi' : ℕ} {l : List ℕ} (h : Good lo hi l) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Good lo' hi' l :=
  ⟨h.1, fun x hx => by
    have := h.2 x hx
    omega⟩

theorem good_rep (q v : ℕ) : Good v v (List.replicate q v) := by
  constructor
  · induction q with
    | zero => simp
    | succ q ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      exact ⟨fun x hx => by rw [List.eq_of_mem_replicate hx], ih⟩
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact ⟨le_refl _, le_refl _⟩

theorem good_blk {lo' hi' : ℕ} {mid : List ℕ} (p lo hi : ℕ) (h : Good lo' hi' mid)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) (h3 : lo ≤ hi) : Good lo hi (blk p lo hi mid) := by
  obtain ⟨hp, hb⟩ := h
  constructor
  · unfold blk
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨(good_rep p lo).1, hp, ?_⟩, (good_rep p hi).1, ?_⟩
    · intro x hx y hy
      rw [List.eq_of_mem_replicate hx]
      have := (hb y hy).1
      omega
    · intro x hx y hy
      rw [List.eq_of_mem_replicate hy]
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]
        exact h3
      · have := (hb x hx).2
        omega
  · intro x hx
    unfold blk at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]
        exact ⟨le_refl _, h3⟩
      · have := hb x hx
        omega
    · rw [List.eq_of_mem_replicate hx]
      exact ⟨h3, le_refl _⟩

/-! ## Nonzero differences of block lists -/

theorem nzf_append : ∀ (l1 l2 : List ℕ), nzf (l1 ++ l2) = nzf l1 ++ nzf l2
  | [], l2 => by simp [nzf]
  | x :: r, l2 => by
    simp only [List.cons_append, nzf, nzf_append r l2]
    split_ifs <;> simp

theorem nzf_replicate_pos (p d : ℕ) (hd : 0 < d) :
    nzf (List.replicate p d) = List.replicate p d := by
  induction p with
  | zero => simp [nzf]
  | succ n ih => simp only [List.replicate_succ, nzf, ih, if_pos hd]

theorem nzf_replicate_zero (p : ℕ) : nzf (List.replicate p 0) = [] := by
  induction p with
  | zero => simp [nzf]
  | succ n ih => simp [List.replicate_succ, nzf, ih]

theorem rep_split (q r v : ℕ) (mid : List ℕ) (hlen : q = 2 * r + mid.length)
    (hm : ∀ x ∈ mid, x = v) :
    List.replicate q v = blk r v v mid := by
  symm
  rw [List.eq_replicate_iff]
  refine ⟨by simp [blk]; omega, ?_⟩
  intro x hx
  unfold blk at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.eq_of_mem_replicate hx
    · exact hm x hx
  · exact List.eq_of_mem_replicate hx

theorem nz_rep (q v : ℕ) : nzf (diffs (List.replicate q v)) = [] := by
  rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
  · rw [rep_split (2 * r) r v [] (by simp) (by simp), diffs_blk, Nat.sub_self, nzf_append,
      nzf_replicate_zero]
    simp [diffs, nzf]
  · rw [rep_split (2 * r + 1) r v [v] (by simp) (by simp), diffs_blk, Nat.sub_self, nzf_append,
      nzf_replicate_zero]
    simp [diffs, nzf]

theorem nz_blk (p lo hi : ℕ) (mid : List ℕ) (h : lo < hi) :
    nzf (diffs (blk p lo hi mid)) = List.replicate p (hi - lo) ++ nzf (diffs mid) := by
  rw [diffs_blk, nzf_append, nzf_replicate_pos _ _ (by omega)]

/-! ## The digits of an image, from its list of nonzero differences -/

theorem gl_snoc : ∀ (D : List ℕ) (s w : ℕ),
    gl (D ++ [s]) w =
      D.map (9 - ·) ++ (9 - s) :: (List.replicate (w - 2 * D.length - 2) 9 ++ (s - 1) :: D.reverse)
  | [], s, w => by simp [gl]
  | d :: D, s, w => by
    obtain ⟨d', r, h⟩ : ∃ d' r, D ++ [s] = d' :: r := by cases D <;> simp
    have hw : w - 2 - 2 * D.length - 2 = w - 2 * (D.length + 1) - 2 := by omega
    rw [List.cons_append, h, gl, ← h, gl_snoc D s (w - 2), hw]
    simp [List.append_assoc]

theorem el_cons_snoc (t s w : ℕ) (D : List ℕ) :
    el (t :: (D ++ [s])) w = (10 - t) :: (gl (D ++ [s]) (w - 2) ++ [t]) := by
  obtain ⟨d', r, h⟩ : ∃ d' r, D ++ [s] = d' :: r := by cases D <;> simp
  rw [h, el]

theorem cnt_reverse (j : ℕ) (l : List ℕ) : cnt j l.reverse = cnt j l := by
  rw [cnt_eq_count, cnt_eq_count, List.count_reverse]

/-- The sorted digits of a number are determined by its digit counts. -/
theorem sorted_of_cnt (x : ℕ) (S : List ℕ) (hS : Good 0 9 S)
    (hc : ∀ j, j ≤ 9 → cnt j S = cnt j (Nat.digits 10 x)) : sortedDigits x = S := by
  have hperm : (Nat.digits 10 x).Perm S := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a ≤ 9
    · rw [← cnt_eq_count, ← cnt_eq_count, hc a ha]
    · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
      · intro hm
        have := (hS.2 a hm).2
        omega
      · intro hm
        have := Nat.digits_lt_base (by norm_num : 1 < 10) hm
        omega
  exact sorted_perm_eq _ _ (sortedDigits_pairwise x) hS.1 ((sortedDigits_perm x).trans hperm)

/-- The digits (least significant first) of the image of `u`, when the nonzero differences of
its sorted digits are `t`, then the list `D`, then `s`. -/
theorem digits_kap (u : ℕ) (S D : List ℕ) (t s : ℕ) (hs : sortedDigits u = S)
    (hnz : nzf (diffs S) = t :: (D ++ [s])) :
    Nat.digits 10 (kaprekar u) =
      (10 - t) :: (D.map (9 - ·) ++ (9 - s) ::
        (List.replicate ((Nat.digits 10 u).length - 2 - 2 * D.length - 2) 9 ++
          (s - 1) :: D.reverse) ++ [t]) := by
  rw [← hs] at hnz
  have h9 := sortedDigits_le9 u
  have hv := kaprekar_val u
  have hd : ∀ d ∈ nzf (diffs (sortedDigits u)), 1 ≤ d ∧ d ≤ 9 := fun d hd => by
    have h1 := nzf_mem _ d hd
    have h2 := diffs_le 0 9 (sortedDigits u) (fun y hy => ⟨Nat.zero_le y, h9 y hy⟩) d h1.2
    exact ⟨h1.1, by omega⟩
  have hw : 2 * (nzf (diffs (sortedDigits u))).length ≤ (Nat.digits 10 u).length := by
    have h1 := length_nzf_le (diffs (sortedDigits u))
    have h2 := diffs_length (sortedDigits u)
    rw [sortedDigits_length] at h2
    omega
  have hne : nzf (diffs (sortedDigits u)) ≠ [] := by rw [hnz]; simp
  have hne1 : nzf (diffs (sortedDigits u)) ≠ [1] := by
    rw [hnz]
    intro hcon
    have := congrArg List.length hcon
    simp at this
  rw [digits_el _ _ _ hne hw hd hne1 hv, hnz, el_cons_snoc, gl_snoc]

/-! ## Family X -/

/-- sorted digits of a number with the digit counts of `X_{m,a,b,c,d,e}`, where `A = a + 1` -/
def sX (m A b c d e : ℕ) : List ℕ :=
  blk e 0 9 (blk m 1 9 (blk A 1 8 (blk m 2 8 (blk d 2 7 (blk m 3 7 (blk b 3 6 (blk m 4 6
    (blk c 4 5 (List.replicate m 5)))))))))

theorem good_sX (m A b c d e : ℕ) : Good 0 9 (sX m A b c d e) := by
  unfold sX
  exact good_blk _ _ _ (good_blk _ _ _ (good_blk _ _ _ (good_blk _ _ _ (good_blk _ _ _
    (good_blk _ _ _ (good_blk _ _ _ (good_blk _ _ _ (good_blk _ _ _ (good_rep m 5)
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

/-- nonzero differences for family X, without the first `9` and the last `1` -/
def dX (m A b c' d e' : ℕ) : List ℕ :=
  List.replicate e' 9 ++ List.replicate m 8 ++ List.replicate A 7 ++ List.replicate m 6 ++
  List.replicate d 5 ++ List.replicate m 4 ++ List.replicate b 3 ++ List.replicate m 2 ++
  List.replicate c' 1

theorem nz_sX (m A b c' d e' : ℕ) :
    nzf (diffs (sX m A b (c' + 1) d (e' + 1))) = 9 :: (dX m A b c' d e' ++ [1]) := by
  have e1 : List.replicate (e' + 1) (9 - 0) = 9 :: List.replicate e' 9 := by
    simp [List.replicate_succ]
  have e2 : List.replicate (c' + 1) (5 - 4) = List.replicate c' 1 ++ [1] := by
    simp [List.replicate_succ']
  unfold sX
  rw [nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num),
    nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num),
    nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num),
    nz_rep, e1, e2]
  simp [dX, List.append_assoc]

/-- the image pattern for family X, most significant digit first -/
def imgX (m A b c' d e' : ℕ) : List ℕ :=
  [9] ++ List.replicate e' 9 ++ List.replicate m 8 ++ List.replicate A 7 ++ List.replicate m 6 ++
  List.replicate d 5 ++ List.replicate m 4 ++ List.replicate b 3 ++ List.replicate m 2 ++
  List.replicate c' 1 ++ [0] ++ List.replicate m 9 ++ [8] ++ List.replicate c' 8 ++
  List.replicate m 7 ++ List.replicate b 6 ++ List.replicate m 5 ++ List.replicate d 4 ++
  List.replicate m 3 ++ List.replicate A 2 ++ List.replicate m 1 ++ List.replicate e' 0 ++ [1]

theorem patX_imgX (m A b c' d e' : ℕ) : patX m c' b d A (e' + 1) = imgX m A b c' d e' := by
  have e1 : List.replicate (e' + 1) 9 = [9] ++ List.replicate e' 9 := by
    simp [List.replicate_succ]
  have e2 : List.replicate (c' + 1) 8 = [8] ++ List.replicate c' 8 := by
    simp [List.replicate_succ]
  have e3 : e' + 1 - 1 = e' := by omega
  unfold patX imgX
  rw [e1, e2, e3]
  simp only [List.append_assoc]

theorem digitsX (u m A b c' d e' : ℕ)
    (h : cl u = vX (e' + 1) m (m + A) (m + d) (m + b) (m + (c' + 1))) :
    Nat.digits 10 (kaprekar u) = (imgX m A b c' d e').reverse := by
  have hsum := sum_cl u
  simp only [cl, vX, List.cons.injEq, and_true] at h
  have hlen : (Nat.digits 10 u).length = 9 * m + 2 * (e' + A + b + c' + d) + 4 := by omega
  have hs : sortedDigits u = sX m A b (c' + 1) d (e' + 1) := by
    apply sorted_of_cnt u _ (good_sX _ _ _ _ _ _)
    intro j hj
    interval_cases j <;> simp [sX, cnt_blk, cnt_replicate] <;> omega
  have hD : (dX m A b c' d e').length = 4 * m + e' + A + b + c' + d := by
    simp [dX]
    omega
  have hn : (Nat.digits 10 u).length - 2 - 2 * (dX m A b c' d e').length - 2 = m := by
    rw [hD, hlen]
    omega
  rw [digits_kap u _ _ 9 1 hs (nz_sX m A b c' d e'), hn]
  simp [imgX, dX, List.append_assoc]

/-- A number with the digit counts of `X_{m,a,b,c,d,e}` is sent to `X_{m,c-1,b,d,a+1,e}`. -/
theorem kap_clX (u m a b c d e : ℕ) (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : cl u = vX e m (m + a + 1) (m + d) (m + b) (m + c)) :
    kaprekar u = numX m (c - 1) b d (a + 1) e := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hdig := digitsX u m (a + 1) b c' d e' (by rw [h]; simp [vX, Nat.add_assoc])
  have h0 : kaprekar u = Nat.ofDigits 10 (Nat.digits 10 (kaprekar u)) :=
    (Nat.ofDigits_digits 10 _).symm
  rw [h0, hdig, ← patX_imgX]
  have e3 : c' + 1 - 1 = c' := by omega
  rw [e3]
  rfl

theorem patX_lt (m a b c d e : ℕ) : ∀ x ∈ (patX m a b c d e).reverse, x < 10 := by
  intro x hx
  simp [patX] at hx
  omega

theorem patX_head (m a b c d e' : ℕ) : ∃ r, patX m a b c d (e' + 1) = 9 :: r := by
  have e1 : List.replicate (e' + 1) 9 = 9 :: List.replicate e' 9 := List.replicate_succ
  unfold patX
  rw [e1]
  simp only [List.cons_append]
  exact ⟨_, rfl⟩

theorem digits_numX (m a b c d e : ℕ) (he : 1 ≤ e) :
    Nat.digits 10 (numX m a b c d e) = (patX m a b c d e).reverse := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨r, hr⟩ := patX_head m a b c d e'
  have hrev : (patX m a b c d (e' + 1)).reverse = r.reverse ++ [9] := by
    rw [hr, List.reverse_cons]
  have key : ∀ (L : List ℕ) (h : L ≠ []), L = r.reverse ++ [9] → L.getLast h ≠ 0 := by
    intro L h e
    subst e
    simp
  unfold numX
  apply Nat.digits_ofDigits 10 (by norm_num) _ (patX_lt _ _ _ _ _ _)
  intro hne
  exact key _ hne hrev

theorem cl_numX (m a b c d e : ℕ) (he : 1 ≤ e) :
    cl (numX m a b c d e) = vX e m (m + a + 1) (m + d) (m + b) (m + c) := by
  unfold cl
  rw [digits_numX m a b c d e he]
  simp only [cnt_reverse, vX, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [patX, cnt_append, cnt_replicate, cnt] <;> omega)

/-- **The first arrow of the paper**: `X_{m,a,b,c,d,e} ↦ X_{m,c-1,b,d,a+1,e}`. -/
theorem numX_step (m a b c d e : ℕ) (hc : 1 ≤ c) (he : 1 ≤ e) :
    kaprekar (numX m a b c d e) = numX m (c - 1) b d (a + 1) e :=
  kap_clX _ m a b c d e hc he (cl_numX m a b c d e he)

/-- Three steps return `X_{m,a,b,c,d,e}` to itself. -/
theorem numX_cycle (m a b c d e : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    kaprekar (kaprekar (kaprekar (numX m a b c d e))) = numX m a b c d e := by
  rw [numX_step m a b c d e hc he, numX_step m (c - 1) b d (a + 1) e hd he,
    numX_step m (d - 1) b (a + 1) (c - 1 + 1) e (by omega) he]
  have h1 : a + 1 - 1 = a := by omega
  have h2 : c - 1 + 1 = c := by omega
  have h3 : d - 1 + 1 = d := by omega
  rw [h1, h2, h3]

/-- `X_{m,a,b,c,d,e}` is a fixed point exactly when `a + 1 = c = d`. -/
theorem numX_fixed_iff (m a b c d e : ℕ) (hc : 1 ≤ c) (he : 1 ≤ e) :
    kaprekar (numX m a b c d e) = numX m a b c d e ↔ a + 1 = c ∧ c = d := by
  rw [numX_step m a b c d e hc he]
  constructor
  · intro h
    have h2 := congrArg cl h
    rw [cl_numX _ _ _ _ _ _ he, cl_numX _ _ _ _ _ _ he] at h2
    simp [vX] at h2
    omega
  · rintro ⟨h1, h2⟩
    have h3 : c - 1 = a := by omega
    have h4 : a + 1 = d := by omega
    rw [h3, h4, ← h2]

/-! ## Family Y -/

/-- sorted digits of the member of the cycle of `Y_{a,b,c}` that precedes `Y_{a,b,c}` -/
def sY (a b c : ℕ) : List ℕ :=
  blk 1 2 8 (blk c 2 7 (blk 1 2 6 (blk b 3 6 (blk (a + 1) 4 5 []))))

theorem good_sY (a b c : ℕ) : Good 0 9 (sY a b c) := by
  unfold sY
  have h1 : Good 4 5 (blk (a + 1) 4 5 []) :=
    good_blk (a + 1) 4 5 (good_nil 4 5) (le_refl _) (le_refl _) (by norm_num)
  have h2 : Good 3 6 (blk b 3 6 (blk (a + 1) 4 5 [])) :=
    good_blk b 3 6 h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : Good 2 6 (blk 1 2 6 (blk b 3 6 (blk (a + 1) 4 5 []))) :=
    good_blk 1 2 6 h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : Good 2 7 (blk c 2 7 (blk 1 2 6 (blk b 3 6 (blk (a + 1) 4 5 [])))) :=
    good_blk c 2 7 h3 (by norm_num) (by norm_num) (by norm_num)
  exact good_mono (good_blk 1 2 8 h4 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

def dY (a b c : ℕ) : List ℕ :=
  List.replicate c 5 ++ [4] ++ List.replicate b 3 ++ List.replicate a 1

theorem nz_sY (a b c : ℕ) : nzf (diffs (sY a b c)) = 6 :: (dY a b c ++ [1]) := by
  have e2 : List.replicate (a + 1) (5 - 4) = List.replicate a 1 ++ [1] := by
    simp [List.replicate_succ']
  unfold sY
  rw [nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num),
    nz_blk _ _ _ _ (by norm_num), nz_blk _ _ _ _ (by norm_num), e2]
  simp [dY, diffs, nzf, List.append_assoc]

/-- `Y_{a,b,c}` with the two blocks `8^(a+1)` and `4^(c+1)` split -/
def imgY (a b c : ℕ) : List ℕ :=
  [6] ++ List.replicate c 5 ++ [4] ++ List.replicate b 3 ++ List.replicate a 1 ++ [0] ++
  [8] ++ List.replicate a 8 ++ List.replicate b 6 ++ [5] ++ List.replicate c 4 ++ [4]

theorem patY_imgY (a b c : ℕ) : patY a b c = imgY a b c := by
  have e1 : List.replicate (a + 1) 8 = [8] ++ List.replicate a 8 := by
    simp [List.replicate_succ]
  have e2 : List.replicate (c + 1) 4 = List.replicate c 4 ++ [4] := List.replicate_succ'
  unfold patY imgY
  rw [e1, e2]
  simp [List.append_assoc]

/-- A number with the digit counts of the predecessor of `Y_{a,b,c}` is sent to `Y_{a,b,c}`. -/
theorem kap_clY (u a b c : ℕ) (h : cl u = vYA b (a + 1) c) : kaprekar u = numY a b c := by
  have hsum := sum_cl u
  simp only [cl, vYA, List.cons.injEq, and_true] at h
  have hlen : (Nat.digits 10 u).length = 2 * (a + b + c) + 6 := by omega
  have hs : sortedDigits u = sY a b c := by
    apply sorted_of_cnt u _ (good_sY _ _ _)
    intro j hj
    interval_cases j <;> simp [sY, cnt_blk, cnt] <;> omega
  have hD : (dY a b c).length = a + b + c + 1 := by
    simp [dY]
    omega
  have hn : (Nat.digits 10 u).length - 2 - 2 * (dY a b c).length - 2 = 0 := by
    rw [hD, hlen]
    omega
  have hdig : Nat.digits 10 (kaprekar u) = (imgY a b c).reverse := by
    rw [digits_kap u _ _ 6 1 hs (nz_sY a b c), hn]
    simp [imgY, dY, List.append_assoc]
  have h0 : kaprekar u = Nat.ofDigits 10 (Nat.digits 10 (kaprekar u)) :=
    (Nat.ofDigits_digits 10 _).symm
  rw [h0, hdig, ← patY_imgY]
  rfl

theorem patY_lt (a b c : ℕ) : ∀ x ∈ (patY a b c).reverse, x < 10 := by
  intro x hx
  simp [patY] at hx
  omega

theorem digits_numY (a b c : ℕ) : Nat.digits 10 (numY a b c) = (patY a b c).reverse := by
  unfold numY
  apply Nat.digits_ofDigits 10 (by norm_num) _ (patY_lt _ _ _)
  intro hne
  simp [patY]

theorem cl_numY (a b c : ℕ) : cl (numY a b c) = vYB b (a + 1) c := by
  unfold cl
  rw [digits_numY a b c]
  simp only [cnt_reverse]
  simp [patY, vYB, cnt_append, cnt_replicate, cnt]
  omega

theorem len_numY (a b c : ℕ) : 1 ≤ (Nat.digits 10 (numY a b c)).length := by
  rw [digits_numY]
  simp [patY]
  omega

/-- Three steps return `Y_{a,b,c}` to itself. -/
theorem numY_cycle (a b c : ℕ) (hb : 1 ≤ b) :
    kaprekar (kaprekar (kaprekar (numY a b c))) = numY a b c := by
  have h0 := cl_numY a b c
  have l0 := len_numY a b c
  obtain ⟨l1, h1⟩ := famYB_stepN (numY a b c) b (a + 1) c l0 h0 hb (by omega)
  obtain ⟨l2, h2⟩ := famYC_stepN (kaprekar (numY a b c)) b (a + 1) c (by omega) h1 hb (by omega)
  exact kap_clY _ a b c h2

/-- `Y_{a,b,c}` is not a fixed point. -/
theorem numY_ne (a b c : ℕ) (hb : 1 ≤ b) : kaprekar (numY a b c) ≠ numY a b c := by
  intro h
  have h0 := cl_numY a b c
  obtain ⟨l1, h1⟩ := famYB_stepN (numY a b c) b (a + 1) c (len_numY a b c) h0 hb (by omega)
  rw [h, h0] at h1
  simp [vYB, vYC] at h1

/-! ## The classification in the notation of the paper -/

/-- **Classification.** Every number on a 3-cycle of the Kaprekar map is a number
`X_{m,a,b,c,d,e}` that is not a fixed point, or a number `Y_{a,b,c}`, or one of the two other
members of the cycle of a `Y_{a,b,c}`. -/
theorem paper_classification (x : ℕ) (hx : 1 ≤ (Nat.digits 10 x).length)
    (hper : kaprekar (kaprekar (kaprekar x)) = x) (hne : kaprekar x ≠ x) :
    (∃ m a b c d e, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧ ¬(a + 1 = c ∧ c = d) ∧ x = numX m a b c d e) ∨
    (∃ a b c, 1 ≤ b ∧ (x = numY a b c ∨ x = kaprekar (numY a b c) ∨
      x = kaprekar (kaprekar (numY a b c)))) := by
  have hF := cycle_in_fam x hx hper hne
  obtain ⟨l1, hF1⟩ := fam_stepN x hx hF
  obtain ⟨l2, hF2⟩ := fam_stepN (kaprekar x) (by omega) hF1
  have hy : 1 ≤ (Nat.digits 10 (kaprekar x)).length := by omega
  have hz : 1 ≤ (Nat.digits 10 (kaprekar (kaprekar x))).length := by omega
  rcases hF2 with ⟨w, m, A, B, C, E, h, hw, hA, hB, hC, hE⟩ | ⟨a', b', g, h, ha, hb⟩ |
    ⟨a', b', g, h, ha, hb⟩ | ⟨a', b', g, h, ha, hb⟩
  · -- family X
    left
    have hcl : cl (kaprekar (kaprekar x)) =
        vX w m (m + (A - m - 1) + 1) (m + (B - m)) (m + (C - m)) (m + (E - m)) := by
      rw [h]
      have e1 : m + (A - m - 1) + 1 = A := by omega
      have e2 : m + (B - m) = B := by omega
      have e3 : m + (C - m) = C := by omega
      have e4 : m + (E - m) = E := by omega
      rw [e1, e2, e3, e4]
    have hk := kap_clX _ m (A - m - 1) (C - m) (E - m) (B - m) w (by omega) hw hcl
    rw [hper] at hk
    refine ⟨m, E - m - 1, C - m, B - m, A - m - 1 + 1, w, by omega, by omega, hw, ?_, hk⟩
    intro hfix
    apply hne
    rw [hk]
    exact (numX_fixed_iff m (E - m - 1) (C - m) (B - m) (A - m - 1 + 1) w (by omega)
      hw).mpr hfix
  · -- K²x has shape Y_A, so x is Y itself
    right
    have hk := kap_clY (kaprekar (kaprekar x)) (b' - 1) a' g (by
      rw [h]
      have e1 : b' - 1 + 1 = b' := by omega
      rw [e1])
    rw [hper] at hk
    exact ⟨b' - 1, a', g, ha, Or.inl hk⟩
  · -- K²x has shape Y_B: K²x is Y itself, and x is its image
    right
    obtain ⟨l3, h3⟩ := famYB_stepN _ a' b' g hz h ha hb
    rw [hper] at h3
    obtain ⟨l4, h4⟩ := famYC_stepN x a' b' g hx h3 ha hb
    have hk := kap_clY (kaprekar x) (b' - 1) a' g (by
      rw [h4]
      have e1 : b' - 1 + 1 = b' := by omega
      rw [e1])
    refine ⟨b' - 1, a', g, ha, Or.inr (Or.inl ?_)⟩
    rw [← hk, hper]
  · -- K²x has shape Y_C: Kx is Y itself, and x is its second image
    right
    obtain ⟨l3, h3⟩ := famYC_stepN _ a' b' g hz h ha hb
    rw [hper] at h3
    have hk := kap_clY x (b' - 1) a' g (by
      rw [h3]
      have e1 : b' - 1 + 1 = b' := by omega
      rw [e1])
    refine ⟨b' - 1, a', g, ha, Or.inr (Or.inr ?_)⟩
    rw [← hk, hper]

end Kap

/-! ## Checks -/

#eval Kap.numX 0 1 0 1 1 1   -- 9751088421
#eval Kap.numX 1 0 0 1 2 1   -- a 19-digit member of family X
#eval Kap.numY 0 1 0         -- 64308654
#eval Kap.numY 1 1 0         -- 6431088654

#print axioms Kap.numX_step
#print axioms Kap.numX_cycle
#print axioms Kap.numY_cycle
#print axioms Kap.paper_classification
