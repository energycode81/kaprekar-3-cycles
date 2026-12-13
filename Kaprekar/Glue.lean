import Kaprekar.Eval
import Kaprekar.RunAll

/-! # From the checker to a statement about the Kaprekar step on digit counts -/

namespace PL

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem eval_var0 (env : Env) : (var 0).eval env = env.x0 := by simp [var, Form.eval]
theorem eval_var2 (env : Env) : (var 2).eval env = env.x2 := by simp [var, Form.eval]
theorem eval_var3 (env : Env) : (var 3).eval env = env.x3 := by simp [var, Form.eval]
theorem eval_var4 (env : Env) : (var 4).eval env = env.x4 := by simp [var, Form.eval]
theorem eval_var5 (env : Env) : (var 5).eval env = env.x5 := by simp [var, Form.eval]

theorem range10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide

theorem initR_eval0 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 0).eval env = env.x0 + corr s t 0 := by
  show ((var 0).addc (corr s t 0)).eval env = _
  rw [Form.eval_addc, eval_var0]

theorem initR_eval1 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 1).eval env = env.x2 + corr s t 1 := by
  show ((var 2).addc (corr s t 1)).eval env = _
  rw [Form.eval_addc, eval_var2]

theorem initR_eval2 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 2).eval env = env.x3 + corr s t 2 := by
  show ((var 3).addc (corr s t 2)).eval env = _
  rw [Form.eval_addc, eval_var3]

theorem initR_eval3 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 3).eval env = env.x4 + corr s t 3 := by
  show ((var 4).addc (corr s t 3)).eval env = _
  rw [Form.eval_addc, eval_var4]

theorem initR_eval4 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 4).eval env = env.x5 + corr s t 4 := by
  show ((var 5).addc (corr s t 4)).eval env = _
  rw [Form.eval_addc, eval_var5]

theorem initR_eval5 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 5).eval env = env.x5 + corr s t 5 := by
  show ((var 5).addc (corr s t 5)).eval env = _
  rw [Form.eval_addc, eval_var5]

theorem initR_eval6 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 6).eval env = env.x4 + corr s t 6 := by
  show ((var 4).addc (corr s t 6)).eval env = _
  rw [Form.eval_addc, eval_var4]

theorem initR_eval7 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 7).eval env = env.x3 + corr s t 7 := by
  show ((var 3).addc (corr s t 7)).eval env = _
  rw [Form.eval_addc, eval_var3]

theorem initR_eval8 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 8).eval env = env.x2 + corr s t 8 := by
  show ((var 2).addc (corr s t 8)).eval env = _
  rw [Form.eval_addc, eval_var2]

theorem initR_eval9 (eps : Int) (s t : Nat) (env : Env) :
    (initR eps s t 9).eval env = env.x0 + (env.x1 + (env.x1 + eps)) + corr s t 9 := by
  show (((var 0).add ((var 1).add ((var 1).addc eps))).addc (corr s t 9)).eval env = _
  rw [Form.eval_addc, Form.eval_add, Form.eval_add, Form.eval_addc, eval_var0, eval_var1]

theorem initState_eq (eps : Int) (s t : Nat) :
    initState eps s t = [initR eps s t 0, initR eps s t 1, initR eps s t 2, initR eps s t 3,
      initR eps s t 4, initR eps s t 5, initR eps s t 6, initR eps s t 7, initR eps s t 8,
      initR eps s t 9, initK, Form.const 1] := rfl

theorem initK_eval (env : Env) :
    initK.eval env = env.x0 + (env.x1 + (env.x2 + (env.x3 + (env.x4 + env.x5)))) := by
  simp only [initK, Form.eval_add, eval_var0, eval_var1, eval_var2, eval_var3, eval_var4,
    eval_var5]

/-- Explicit digit counts of a general image. -/
theorem initState_eval (eps : Int) (s t : Nat) (env : Env) :
    (initState eps s t).map (·.eval env) =
      [env.x0 + corr s t 0, env.x2 + corr s t 1, env.x3 + corr s t 2, env.x4 + corr s t 3,
        env.x5 + corr s t 4, env.x5 + corr s t 5, env.x4 + corr s t 6, env.x3 + corr s t 7,
        env.x2 + corr s t 8, env.x0 + (env.x1 + (env.x1 + eps)) + corr s t 9,
        env.x0 + (env.x1 + (env.x2 + (env.x3 + (env.x4 + env.x5)))), 1] := by
  rw [initState_eq]
  simp only [List.map_cons, List.map_nil, initR_eval0, initR_eval1, initR_eval2, initR_eval3,
    initR_eval4, initR_eval5, initR_eval6, initR_eval7, initR_eval8, initR_eval9, initK_eval,
    Form.eval_const]

/-- Facts about the difference counts `D_1 ≥ D_2 ≥ ... ≥ D_9 ≥ 0`. -/
theorem dfacts (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k : Int) (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3) (h4 : 0 ≤ r4) (h5 : 0 ≤ r5) (h6 : 0 ≤ r6) (h7 : 0 ≤ r7) (h8 : 0 ≤ r8) (h9 : 0 ≤ r9)
    (hn : r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 = 2 * k ∨ r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 = 2 * k + 1) :
    ∃ d1 d2 d3 d4 d5 d6 d7 d8 d9 : Int,
      runL layerB (runL layerA [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, 1]) =
        [d1, d2, d3, d4, d5, d6, d7, d8, d9, r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))))), k] ∧
      kappa [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, 1] = k - d1 ∧
      d1 ≤ k ∧ d2 ≤ d1 ∧ d3 ≤ d2 ∧ d4 ≤ d3 ∧ d5 ≤ d4 ∧ d6 ≤ d5 ∧ d7 ≤ d6 ∧ d8 ≤ d7 ∧ d9 ≤ d8 ∧
        0 ≤ d9 := by
  refine ⟨_, _, _, _, _, _, _, _, _, by rw [evalA, evalB], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kappa, evalA, nthI]
  · exact (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))))))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (max_le (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega))))) (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))))
  · exact (max_le (le_max_of_le_right (le_max_of_le_left (min_le_min le_rfl (by omega)))) (le_max_of_le_right (le_max_of_le_right (min_le_min le_rfl (by omega)))))
  · exact (le_max_of_le_right (min_le_min le_rfl (by omega)))
  · exact le_min (by omega) (by omega)

/-- Layer D on explicit labels: image form, nonnegativity and digit sum. -/
theorem step_facts_aux (d1 d2 d3 d4 d5 d6 d7 d8 d9 n k sv tv al : Int) (hk : d1 ≤ k) (m1 : d2 ≤ d1) (m2 : d3 ≤ d2) (m3 : d4 ≤ d3) (m4 : d5 ≤ d4) (m5 : d6 ≤ d5) (m6 : d7 ≤ d6) (m7 : d8 ≤ d7) (m8 : d9 ≤ d8) (m9 : 0 ≤ d9)
    (hn : n = 2 * k ∨ n = 2 * k + 1)
    (hs : sv = if 1 ≤ d1 - d2 then 1 else (if 1 ≤ d2 - d3 then 2 else (if 1 ≤ d3 - d4 then 3 else (if 1 ≤ d4 - d5 then 4 else (if 1 ≤ d5 - d6 then 5 else (if 1 ≤ d6 - d7 then 6 else (if 1 ≤ d7 - d8 then 7 else (if 1 ≤ d8 - d9 then 8 else (if 1 ≤ d9 then 9 else (0))))))))))
    (ht : tv = if 1 ≤ d9 then 9 else (if 1 ≤ d8 then 8 else (if 1 ≤ d7 then 7 else (if 1 ≤ d6 then 6 else (if 1 ≤ d5 then 5 else (if 1 ≤ d4 then 4 else (if 1 ≤ d3 then 3 else (if 1 ≤ d2 then 2 else (if 1 ≤ d1 then 1 else (0))))))))))
    (hal : al = if 1 ≤ d1 then (if 1 ≤ d2 then 1 else (if 1 ≤ d1 - 1 then 1 else 0)) else 0)
    (ha : 1 ≤ al) :
    ∃ s t : Nat, 1 ≤ s ∧ s ≤ t ∧ t ≤ 9 ∧
      runL layerD [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k, sv, tv, al] =
        (initState (n - 2 * k) s t).map (·.eval (⟨d9, k - d1, d1 - d2 + (d8 - d9), d2 - d3 + (d7 - d8), d3 - d4 + (d6 - d7), d4 - d5 + (d5 - d6)⟩ : Env)) ∧
      ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : Int, runL layerD [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k, sv, tv, al] = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k, 1] ∧
        0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3 ∧ 0 ≤ q4 ∧ 0 ≤ q5 ∧ 0 ≤ q6 ∧ 0 ≤ q7 ∧ 0 ≤ q8 ∧ 0 ≤ q9 ∧
        q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 = n := by
  rw [evalD]
  refine ⟨sv.toNat, tv.toNat, ?_⟩
  split_ifs at hs ht hal <;> subst hs ht hal <;>
  first
    | (exfalso; omega)
    | (refine ⟨by simp, by simp, by simp, ?_, _, _, _, _, _, _, _, _, _, _, rfl, ?_⟩
       · rw [initState_eval]
         simp [corr]
         try omega
       · simp
         try omega)

theorem step_facts (d1 d2 d3 d4 d5 d6 d7 d8 d9 n k : Int) (hk : d1 ≤ k) (m1 : d2 ≤ d1) (m2 : d3 ≤ d2) (m3 : d4 ≤ d3) (m4 : d5 ≤ d4) (m5 : d6 ≤ d5) (m6 : d7 ≤ d6) (m7 : d8 ≤ d7) (m8 : d9 ≤ d8) (m9 : 0 ≤ d9)
    (hn : n = 2 * k ∨ n = 2 * k + 1)
    (ha : 1 ≤ nthI (runL layerC [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k]) 13) :
    ∃ s t : Nat, 1 ≤ s ∧ s ≤ t ∧ t ≤ 9 ∧
      runL layerD (runL layerC [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k]) =
        (initState (n - 2 * k) s t).map (·.eval (⟨d9, k - d1, d1 - d2 + (d8 - d9), d2 - d3 + (d7 - d8), d3 - d4 + (d6 - d7), d4 - d5 + (d5 - d6)⟩ : Env)) ∧
      ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : Int, runL layerD (runL layerC [d1, d2, d3, d4, d5, d6, d7, d8, d9, n, k]) = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k, 1] ∧
        0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3 ∧ 0 ≤ q4 ∧ 0 ≤ q5 ∧ 0 ≤ q6 ∧ 0 ≤ q7 ∧ 0 ≤ q8 ∧ 0 ≤ q9 ∧
        q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 = n := by
  rw [evalC] at ha ⊢
  simp only [nthI] at ha
  exact step_facts_aux d1 d2 d3 d4 d5 d6 d7 d8 d9 n k _ _ _ hk m1 m2 m3 m4 m5 m6 m7 m8 m9 hn rfl rfl rfl ha

/-- A state vector: ten nonnegative digit counts, `k = ⌊n/2⌋`, and the flag `1`. -/
def ValidState (u : List Int) : Prop :=
  ∃ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k : Int, u = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, 1] ∧
    (0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ r2 ∧ 0 ≤ r3 ∧ 0 ≤ r4 ∧ 0 ≤ r5 ∧ 0 ≤ r6 ∧ 0 ≤ r7 ∧ 0 ≤ r8 ∧ 0 ≤ r9) ∧
    (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 = 2 * k ∨ r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 = 2 * k + 1)

/-- Every live step lands on a state of image form, and the result is again a valid state. -/
theorem image_form {u : List Int} (hu : ValidState u) (ha : 1 ≤ aliveV u) :
    ∃ (eps : Int) (s t : Nat) (env : Env), (eps = 0 ∨ eps = 1) ∧ 1 ≤ s ∧ s ≤ t ∧ t ≤ 9 ∧
      env.Nonneg ∧ stepV u = (initState eps s t).map (·.eval env) ∧ env.x1 = kappa u ∧
      ValidState (stepV u) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, rfl, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hn⟩ := hu
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, hB, hkap, hk, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ :=
    dfacts r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hn
  have ha' : 1 ≤ nthI (runL layerC [d1, d2, d3, d4, d5, d6, d7, d8, d9, r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))))), k]) 13 := by
    have h := ha
    unfold aliveV at h
    rw [hB] at h
    exact h
  obtain ⟨s, t, hs1, hst, ht9, heq, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, hq, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hsum⟩ :=
    step_facts d1 d2 d3 d4 d5 d6 d7 d8 d9 (r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0)))))))))) k hk m1 m2 m3 m4 m5 m6 m7 m8 m9 (by omega) ha'
  refine ⟨r0 + (r1 + (r2 + (r3 + (r4 + (r5 + (r6 + (r7 + (r8 + (r9 + 0))))))))) - 2 * k, s, t, ⟨d9, k - d1, d1 - d2 + (d8 - d9), d2 - d3 + (d7 - d8), d3 - d4 + (d6 - d7), d4 - d5 + (d5 - d6)⟩, by omega, hs1, hst, ht9, ?_, ?_, ?_, ?_⟩
  · simp only [Env.Nonneg]
    omega
  · unfold stepV
    rw [hB]
    exact heq
  · rw [hkap]
  · refine ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k, ?_, ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9⟩, by omega⟩
    unfold stepV
    rw [hB]
    exact hq

theorem validState_nonneg {u : List Int} (hu : ValidState u) : ∀ x ∈ u.take 10, 0 ≤ x := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, rfl, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, _⟩ := hu
  intro x hx
  simp at hx
  omega

/-- If a live 3-periodic orbit starts at a state `w` whose `kappa` is minimal on the orbit, then the
pair `(stepV w, stepV (stepV w))` satisfies the goal. -/
theorem rot {w : List Int} (hw : ValidState w) (a0 : 1 ≤ aliveV w) (a1 : 1 ≤ aliveV (stepV w))
    (a2 : 1 ≤ aliveV (stepV (stepV w))) (hper : stepV (stepV (stepV w)) = w)
    (hk1 : kappa w ≤ kappa (stepV w)) (hk2 : kappa w ≤ kappa (stepV (stepV w))) :
    GoalI (stepV w ++ stepV (stepV w)) := by
  obtain ⟨eps, s, t, env, he, hs1, hst, ht9, hnn, heq, hx1, hv⟩ := image_form hw a0
  have key := checkLabel_sound (checkAll eps s t he hs1 hst ht9) env hnn
  rw [← heq, hx1] at key
  refine key (validState_nonneg hv) hk1 a1 hk2 a2 ?_ ?_ ?_
  · rw [hper]
  · rw [hper]; exact a0
  · rw [hper]

/-- **Classification on digit counts.** Some member of a live 3-periodic orbit satisfies the goal
together with its successor. -/
theorem class3 {u : List Int} (hu : ValidState u) (a0 : 1 ≤ aliveV u)
    (a1 : 1 ≤ aliveV (stepV u)) (a2 : 1 ≤ aliveV (stepV (stepV u)))
    (hper : stepV (stepV (stepV u)) = u) :
    GoalI (u ++ stepV u) ∨ GoalI (stepV u ++ stepV (stepV u)) ∨
      GoalI (stepV (stepV u) ++ u) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv1⟩ := image_form hu a0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv2⟩ := image_form hv1 a1
  have hper1 : stepV (stepV (stepV (stepV u))) = stepV u := by rw [hper]
  have hper2 : stepV (stepV (stepV (stepV (stepV u)))) = stepV (stepV u) := by rw [hper]
  by_cases c1 : kappa u ≤ kappa (stepV u) ∧ kappa u ≤ kappa (stepV (stepV u))
  · exact Or.inr (Or.inl (rot hu a0 a1 a2 hper c1.1 c1.2))
  · by_cases c2 : kappa (stepV u) ≤ kappa (stepV (stepV u))
    · have h := rot hv1 a1 a2 (by rw [hper]; exact a0) hper1 c2 (by rw [hper]; omega)
      rw [hper] at h
      exact Or.inr (Or.inr h)
    · have h := rot hv2 a2 (by rw [hper]; exact a0) (by rw [hper1]; exact a1) hper2
        (by rw [hper]; omega) (by rw [hper1]; omega)
      rw [hper] at h
      exact Or.inl h

end PL
