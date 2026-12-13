import Kaprekar.Glue
import Kaprekar.RunFam

namespace PL

theorem checkStep_sound {v exp : List Form} (h : checkStep v exp = true) (env : Env)
    (hn : env.Nonneg) :
    1 ≤ aliveV (v.map (·.eval env)) ∧
      ∀ j ∈ idx10, nthI (stepV (v.map (·.eval env))) j = nthI (exp.map (·.eval env)) j := by
  unfold checkStep at h
  have hsat0 : Sat env [] := ⟨hn, by simp⟩
  obtain ⟨Γ1, va, hs1, ea, h1⟩ := symL_sound v env layerA _ _ h hsat0
  obtain ⟨Γ2, vb, hs2, eb, h2⟩ := symL_sound va env layerB _ _ h1 hs1
  obtain ⟨Γ3, vc, hs3, ec, h3⟩ := symL_sound vb env layerC _ _ h2 hs2
  obtain ⟨Γ4, vd, hs4, ed, h4⟩ := symL_sound vc env layerD _ _ h3 hs3
  rw [Bool.and_eq_true, List.all_eq_true] at h4
  constructor
  · have := entails_sound h4.1 hs4
    rw [Form.eval_addc, nth_map_eval, ec, eb, ea] at this
    unfold aliveV runL
    omega
  · intro j hj
    have hj' := h4.2 j hj
    rw [Bool.and_eq_true] at hj'
    have e1 := entails_sound hj'.1 hs4
    have e2 := entails_sound hj'.2 hs4
    rw [Form.eval_sub, nth_map_eval, nth_map_eval, ed, ec, eb, ea] at e1 e2
    rw [← nth_map_eval]
    unfold stepV runL
    rw [nth_map_eval]
    omega

end PL
