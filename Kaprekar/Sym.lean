import Kaprekar.PL

namespace PL

theorem infeasible_sound {Γ : Ctx} (h : infeasible Γ = true) (e : Env) : ¬ Sat e Γ := by
  unfold infeasible at h
  split at h
  · exact absurd h (by simp)
  · exact certOK_sound h e

theorem refute_sound {Γ : Ctx} {g : Form} (h : refute Γ g = true) {e : Env} (hs : Sat e Γ) :
    ¬ 0 ≤ g.eval e := by
  unfold refute at h
  split at h
  · rename_i hc
    rw [Form.eval_of_isConst hc]
    have := of_decide_eq_true h
    omega
  · intro hg
    refine infeasible_sound h e ⟨hs.1, ?_⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hm
    · exact hg
    · exact hs.2 g' hm

theorem split_elim {Γ : Ctx} {g : Form} {k : Ctx → Bool} {e : Env} (h : split Γ g k = true)
    (hs : Sat e Γ) (hg : 0 ≤ g.eval e) : Sat e (g :: Γ) ∧ k (g :: Γ) = true := by
  cases hr : refute Γ g with
  | true => exact absurd hg (refute_sound hr hs)
  | false =>
    simp [split, hr] at h
    refine ⟨⟨hs.1, ?_⟩, h⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hm
    · exact hg
    · exact hs.2 g' hm

theorem sym_sound (fs : List Form) (env : Env) :
    ∀ (e : E) (Γ : Ctx) (k : Ctx → Form → Bool), sym fs e Γ k = true → Sat env Γ →
      ∃ Γ' f, Sat env Γ' ∧ f.eval env = e.eval (fs.map (·.eval env)) ∧ k Γ' f = true := by
  intro e
  induction e with
  | inp i =>
    intro Γ k h hs
    exact ⟨Γ, nth fs i, hs, nth_map_eval fs env i, by simpa [sym] using h⟩
  | const c =>
    intro Γ k h hs
    exact ⟨Γ, Form.const c, hs, by simp [E.eval], by simpa [sym] using h⟩
  | add a b iha ihb =>
    intro Γ k h hs
    simp only [sym] at h
    obtain ⟨Γ1, fa, hs1, ea, h1⟩ := iha _ _ h hs
    obtain ⟨Γ2, fb, hs2, eb, h2⟩ := ihb _ _ h1 hs1
    exact ⟨Γ2, fa.add fb, hs2, by simp [E.eval, ea, eb], h2⟩
  | sub a b iha ihb =>
    intro Γ k h hs
    simp only [sym] at h
    obtain ⟨Γ1, fa, hs1, ea, h1⟩ := iha _ _ h hs
    obtain ⟨Γ2, fb, hs2, eb, h2⟩ := ihb _ _ h1 hs1
    exact ⟨Γ2, fa.sub fb, hs2, by simp [E.eval, ea, eb], h2⟩
  | min a b iha ihb =>
    intro Γ k h hs
    simp only [sym] at h
    obtain ⟨Γ1, fa, hs1, ea, h1⟩ := iha _ _ h hs
    obtain ⟨Γ2, fb, hs2, eb, h2⟩ := ihb _ _ h1 hs1
    simp only [Bool.and_eq_true] at h2
    by_cases hle : fa.eval env ≤ fb.eval env
    · obtain ⟨hs3, h3⟩ := split_elim h2.1 hs2 (by rw [Form.eval_sub]; omega)
      refine ⟨_, fa, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ea, ← eb]
      omega
    · obtain ⟨hs3, h3⟩ := split_elim h2.2 hs2 (by rw [Form.eval_addc, Form.eval_sub]; omega)
      refine ⟨_, fb, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ea, ← eb]
      omega
  | max a b iha ihb =>
    intro Γ k h hs
    simp only [sym] at h
    obtain ⟨Γ1, fa, hs1, ea, h1⟩ := iha _ _ h hs
    obtain ⟨Γ2, fb, hs2, eb, h2⟩ := ihb _ _ h1 hs1
    simp only [Bool.and_eq_true] at h2
    by_cases hle : fb.eval env ≤ fa.eval env
    · obtain ⟨hs3, h3⟩ := split_elim h2.1 hs2 (by rw [Form.eval_sub]; omega)
      refine ⟨_, fa, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ea, ← eb]
      omega
    · obtain ⟨hs3, h3⟩ := split_elim h2.2 hs2 (by rw [Form.eval_addc, Form.eval_sub]; omega)
      refine ⟨_, fb, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ea, ← eb]
      omega
  | ite c a b ihc iha ihb =>
    intro Γ k h hs
    simp only [sym] at h
    obtain ⟨Γ1, fc, hs1, ec, h1⟩ := ihc _ _ h hs
    simp only [Bool.and_eq_true] at h1
    by_cases hc : 1 ≤ fc.eval env
    · obtain ⟨hs2, h2⟩ := split_elim h1.1 hs1 (by rw [Form.eval_addc]; omega)
      obtain ⟨Γ3, f, hs3, ef, h3⟩ := iha _ _ h2 hs2
      refine ⟨Γ3, f, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ec, if_pos hc]
      exact ef
    · obtain ⟨hs2, h2⟩ := split_elim h1.2 hs1 (by rw [Form.eval_neg]; omega)
      obtain ⟨Γ3, f, hs3, ef, h3⟩ := ihb _ _ h2 hs2
      refine ⟨Γ3, f, hs3, ?_, h3⟩
      simp only [E.eval]
      rw [← ec, if_neg hc]
      exact ef

theorem symL_sound (fs : List Form) (env : Env) :
    ∀ (es : List E) (Γ : Ctx) (k : Ctx → List Form → Bool), symL fs es Γ k = true → Sat env Γ →
      ∃ Γ' r, Sat env Γ' ∧ r.map (·.eval env) = es.map (·.eval (fs.map (·.eval env))) ∧
        k Γ' r = true := by
  intro es
  induction es with
  | nil =>
    intro Γ k h hs
    exact ⟨Γ, [], hs, rfl, by simpa [symL] using h⟩
  | cons e es ih =>
    intro Γ k h hs
    simp only [symL] at h
    obtain ⟨Γ1, f, hs1, ef, h1⟩ := sym_sound fs env e _ _ h hs
    obtain ⟨Γ2, r, hs2, er, h2⟩ := ih _ _ h1 hs1
    exact ⟨Γ2, f :: r, hs2, by simp [ef, er], h2⟩

end PL
