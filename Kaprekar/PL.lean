import Mathlib.Tactic
import KCore.Defs

namespace PL

namespace Form

@[simp] theorem eval_const (c : Int) (e : Env) : (const c).eval e = c := by
  simp [eval, const]

@[simp] theorem eval_add (f g : Form) (e : Env) : (add f g).eval e = f.eval e + g.eval e := by
  simp only [eval, add]; ring

@[simp] theorem eval_sub (f g : Form) (e : Env) : (sub f g).eval e = f.eval e - g.eval e := by
  simp only [eval, sub]; ring

@[simp] theorem eval_smul (y : Int) (f : Form) (e : Env) : (smul y f).eval e = y * f.eval e := by
  simp only [eval, smul]; ring

@[simp] theorem eval_addc (f : Form) (c : Int) (e : Env) : (addc f c).eval e = f.eval e + c := by
  simp only [eval, addc]; ring

@[simp] theorem eval_neg (f : Form) (e : Env) : (neg f).eval e = -f.eval e := by
  simp only [eval, neg]; ring

theorem eval_of_isConst {f : Form} (h : f.isConst = true) (e : Env) : f.eval e = f.k := by
  simp only [isConst, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp [eval, h0, h1, h2, h3, h4, h5]

end Form

theorem nth_nonneg {e : Env} {Γ : Ctx} (h : ∀ g ∈ Γ, 0 ≤ g.eval e) (i : Nat) :
    0 ≤ (nth Γ i).eval e := by
  induction Γ generalizing i with
  | nil => simp [nth]
  | cons g r ih =>
    cases i with
    | zero => simp only [nth]; exact h g (by simp)
    | succ n => simp only [nth]; exact ih (fun g' hg' => h g' (by simp [hg'])) n

theorem nth_map_eval (fs : List Form) (e : Env) (i : Nat) :
    (nth fs i).eval e = nthI (fs.map (·.eval e)) i := by
  induction fs generalizing i with
  | nil => simp [nth, nthI]
  | cons g r ih =>
    cases i with
    | zero => simp [nth, nthI]
    | succ n => simp only [nth, List.map_cons, nthI]; exact ih n

theorem combo_nonneg {e : Env} {Γ : Ctx} (h : ∀ g ∈ Γ, 0 ≤ g.eval e) (c : List (Nat × Int))
    (hc : c.all (fun p => decide (0 ≤ p.2)) = true) : 0 ≤ (combo Γ c).eval e := by
  induction c with
  | nil => simp [combo]
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [combo, Form.eval_add, Form.eval_smul]
    exact add_nonneg (mul_nonneg hc.1 (nth_nonneg h p.1)) (ih hc.2)

theorem negForm_neg {s : Form} {e : Env} (hs : negForm s = true) (he : e.Nonneg) : s.eval e < 0 := by
  simp only [negForm, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hk⟩ := hs
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := he
  simp only [Form.eval]
  nlinarith [mul_nonneg (neg_nonneg.mpr h0) x0, mul_nonneg (neg_nonneg.mpr h1) x1,
    mul_nonneg (neg_nonneg.mpr h2) x2, mul_nonneg (neg_nonneg.mpr h3) x3,
    mul_nonneg (neg_nonneg.mpr h4) x4, mul_nonneg (neg_nonneg.mpr h5) x5]

theorem certOK_sound {Γ : Ctx} {c : List (Nat × Int)} (h : certOK Γ c = true) (e : Env) :
    ¬ Sat e Γ := by
  rintro ⟨he, hΓ⟩
  simp only [certOK, Bool.and_eq_true] at h
  have h1 := combo_nonneg hΓ c h.1
  have h2 := negForm_neg h.2 he
  omega

end PL
