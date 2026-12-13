import Kaprekar.Sym

/-!
# Soundness of the case-analysis checker `checkLabel`
-/

namespace PL

theorem entails_sound {Γ : Ctx} {g : Form} {env : Env} (h : entails Γ g = true)
    (hs : Sat env Γ) : 0 ≤ g.eval env := by
  have := refute_sound h hs
  rw [Form.eval_addc, Form.eval_neg] at this
  omega

theorem assumeL_sound {env : Env} :
    ∀ (gs : List Form) (Γ : Ctx) (k : Ctx → Bool), assumeL gs Γ k = true → Sat env Γ →
      (∀ g ∈ gs, 0 ≤ g.eval env) → ∃ Γ', Sat env Γ' ∧ k Γ' = true := by
  intro gs
  induction gs with
  | nil =>
    intro Γ k h hs _
    exact ⟨Γ, hs, by simpa [assumeL] using h⟩
  | cons g gs ih =>
    intro Γ k h hs hg
    simp only [assumeL] at h
    obtain ⟨hs1, h1⟩ := split_elim h hs (hg g (by simp))
    exact ih _ _ h1 hs1 (fun g' hg' => hg g' (by simp [hg']))

theorem stage_sound {v : List Form} {c0 : Form} {Γ : Ctx} {k : Ctx → List Form → Bool} {env : Env}
    (h : stage v c0 Γ k = true) (hs : Sat env Γ)
    (hk : c0.eval env ≤ kappa (v.map (·.eval env)))
    (ha : 1 ≤ aliveV (v.map (·.eval env))) :
    ∃ Γ' v', Sat env Γ' ∧ v'.map (·.eval env) = stepV (v.map (·.eval env)) ∧ k Γ' v' = true := by
  unfold stage at h
  obtain ⟨Γ1, va, hs1, ea, h1⟩ := symL_sound v env layerA _ _ h hs
  have hκ : 0 ≤ (((nth va 10).sub (nth va 11)).sub c0).eval env := by
    rw [Form.eval_sub, Form.eval_sub, nth_map_eval, nth_map_eval, ea]
    unfold kappa runL at hk
    omega
  obtain ⟨hs2, h2⟩ := split_elim h1 hs1 hκ
  obtain ⟨Γ3, vb, hs3, eb, h3⟩ := symL_sound va env layerB _ _ h2 hs2
  obtain ⟨Γ4, vc, hs4, ec, h4⟩ := symL_sound vb env layerC _ _ h3 hs3
  have hal : 0 ≤ ((nth vc 13).addc (-1)).eval env := by
    rw [Form.eval_addc, nth_map_eval, ec, eb, ea]
    unfold aliveV runL at ha
    omega
  obtain ⟨hs5, h5⟩ := split_elim h4 hs4 hal
  obtain ⟨Γ6, vd, hs6, ed, h6⟩ := symL_sound vc env layerD _ _ h5 hs5
  refine ⟨Γ6, vd, hs6, ?_, h6⟩
  rw [ed, ec, eb, ea]
  rfl

theorem goal_sound {Γ : Ctx} {v0 v1 : List Form} {env : Env} (h : goal Γ v0 v1 = true)
    (hs : Sat env Γ) : GoalI ((v0 ++ v1).map (·.eval env)) := by
  unfold goal at h
  rw [List.any_eq_true] at h
  obtain ⟨cs, hcs, h1⟩ := h
  obtain ⟨Γ', r, hs', er, h2⟩ := symL_sound (v0 ++ v1) env cs _ _ h1 hs
  refine ⟨cs, hcs, ?_⟩
  have hall : ∀ y ∈ r.map (·.eval env), 0 ≤ y := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    exact entails_sound (List.all_eq_true.mp h2 f hf) hs'
  rw [er] at hall
  intro e he
  exact hall _ (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem eqForms_sound {env : Env} :
    ∀ (as bs : List Form), as.map (·.eval env) = bs.map (·.eval env) →
      ∀ g ∈ eqForms as bs, 0 ≤ g.eval env := by
  intro as
  induction as with
  | nil => intro bs _ g hg; simp [eqForms] at hg
  | cons a as ih =>
    intro bs hab g hg
    cases bs with
    | nil => simp [eqForms] at hg
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hab
      simp only [eqForms, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · rw [Form.eval_sub]; omega
      · rw [Form.eval_sub]; omega
      · exact ih bs hab.2 g hg

theorem eval_var1 (env : Env) : (var 1).eval env = env.x1 := by
  simp [var, Form.eval]

/-- **Soundness of the checker.** If `checkLabel eps s t` returns `true`, then every image-form
state with labels `(s, t)` that returns to itself after three steps (with the symmetry-breaking
condition on `kappa`) satisfies one of the goal families. -/
theorem checkLabel_sound {eps : Int} {s t : Nat} (h : checkLabel eps s t = true) (env : Env)
    (hn : env.Nonneg)
    (h0 : ∀ x ∈ ((initState eps s t).map (·.eval env)).take 10, 0 ≤ x)
    (hk0 : env.x1 ≤ kappa ((initState eps s t).map (·.eval env)))
    (ha0 : 1 ≤ aliveV ((initState eps s t).map (·.eval env)))
    (hk1 : env.x1 ≤ kappa (stepV ((initState eps s t).map (·.eval env))))
    (ha1 : 1 ≤ aliveV (stepV ((initState eps s t).map (·.eval env))))
    (hk2 : env.x1 ≤ kappa (stepV (stepV ((initState eps s t).map (·.eval env)))))
    (ha2 : 1 ≤ aliveV (stepV (stepV ((initState eps s t).map (·.eval env)))))
    (hper : (stepV (stepV (stepV ((initState eps s t).map (·.eval env))))).take 10 =
      ((initState eps s t).map (·.eval env)).take 10) :
    GoalI ((initState eps s t).map (·.eval env) ++
      stepV ((initState eps s t).map (·.eval env))) := by
  unfold checkLabel at h
  simp only [] at h
  have hsat0 : Sat env [] := ⟨hn, by simp⟩
  obtain ⟨Γ0, hs0, h1⟩ := assumeL_sound _ _ _ h hsat0 (by
    intro g hg
    apply h0
    rw [← List.map_take]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩)
  obtain ⟨Γ1, v1, hs1, e1, h2⟩ := stage_sound h1 hs0 (by rw [eval_var1]; exact hk0) ha0
  obtain ⟨Γ2, v2, hs2, e2, h3⟩ :=
    stage_sound h2 hs1 (by rw [eval_var1, e1]; exact hk1) (by rw [e1]; exact ha1)
  obtain ⟨Γ3, v3, hs3, e3, h4⟩ :=
    stage_sound h3 hs2 (by rw [eval_var1, e2, e1]; exact hk2) (by rw [e2, e1]; exact ha2)
  obtain ⟨Γ4, hs4, h5⟩ := assumeL_sound _ _ _ h4 hs3 (by
    apply eqForms_sound
    rw [List.map_take, List.map_take, e3, e2, e1]
    exact hper)
  have hg := goal_sound h5 hs4
  rw [List.map_append, e1] at hg
  exact hg

end PL
