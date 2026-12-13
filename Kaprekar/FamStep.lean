import Kaprekar.Num

/-! # Family step lemmas and a readable form of the classification (partly generated) -/

namespace Kap

open PL

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The step keeps the `k` entry and puts the alive flag last. -/
theorem stepV_shape (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a : ℤ) :
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ, stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k, aliveV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]] := by
  unfold stepV aliveV
  rw [evalA, evalB, evalC, evalD]
  simp only [nthI]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

theorem aliveV_le_one (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a : ℤ) : aliveV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] ≤ 1 := by
  unfold aliveV
  rw [evalA, evalB, evalC]
  simp only [nthI]
  split_ifs <;> omega

/-- If the step is alive and its first ten entries are known, the whole result is known. -/
theorem stepV_of_entries (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ) (ha : 1 ≤ aliveV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a])
    (h0 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 0 = q0) (h1 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 1 = q1) (h2 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 2 = q2) (h3 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 3 = q3) (h4 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 4 = q4) (h5 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 5 = q5) (h6 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 6 = q6) (h7 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 7 = q7) (h8 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 8 = q8) (h9 : nthI (stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a]) 9 = q9) :
    stepV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, k, 1] := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, hp⟩ := stepV_shape r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a
  have hle := aliveV_le_one r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 k a
  rw [hp] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  simp only [nthI] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have : aliveV [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, k, a] = 1 := by omega
  rw [this]

/-- State vector with digit counts `l` and half-length `k`. -/
def stL (l : List ℕ) (k : ℕ) : List ℤ := l.map (Nat.cast : ℕ → ℤ) ++ [(k : ℤ), 1]

def vX (w m a b c e : ℕ) : List ℕ := [w, a, b, c, e, e, c, b, a, w + m]
def vYA (a b g : ℕ) : List ℕ := [0, 0, g + 2, a, b, b, a + 1, g, 1, 0]
def vYB (a b g : ℕ) : List ℕ := [1, b - 1, 0, a, g + 2, g + 1, a + 1, 0, b, 0]
def vYC (a b g : ℕ) : List ℕ := [1, g, b + 1, a, 0, 0, a, b, g + 2, 0]

theorem stX_step_aux (eps : ℤ) (hrun : checkStep (famX eps) (famX' eps) = true)
    (w m a b c e k μ : ℕ) (hm : (m : ℤ) = 2 * μ + eps) (he01 : eps = 0 ∨ eps = 1)
    (hw : 1 ≤ w) (ha : m + 1 ≤ a) (hb : m + 1 ≤ b) (hc : m ≤ c) (he : m + 1 ≤ e)
    (hk : 2 * w + m + 2 * (a + b + c + e) = 2 * k ∨ 2 * w + m + 2 * (a + b + c + e) = 2 * k + 1) :
    1 ≤ aliveV (stL (vX w m a b c e) k) ∧
      stepV (stL (vX w m a b c e) k) = stL (vX w m e a c b) k := by
  have hs := checkStep_sound hrun
    ⟨(w : ℤ) - 1, (μ : ℤ), (a : ℤ) - m - 1, (b : ℤ) - m - 1, (c : ℤ) - m, (e : ℤ) - m - 1⟩
    (by simp only [Env.Nonneg]; omega)
  have hmap : (famX eps).map (·.eval
      (⟨(w : ℤ) - 1, (μ : ℤ), (a : ℤ) - m - 1, (b : ℤ) - m - 1, (c : ℤ) - m, (e : ℤ) - m - 1⟩ : Env)) =
      stL (vX w m a b c e) k := by
    simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, Form.eval, stL, vX, List.cons_append,
      List.nil_append]
    push_cast
    exact (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [hmap] at hs
  obtain ⟨hal, hent⟩ := hs
  refine ⟨hal, ?_⟩
  simp only [stL, vX, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    at hal hent ⊢
  exact stepV_of_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal
      (by have h := hent 0 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 1 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 2 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 3 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 4 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 5 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 6 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 7 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 8 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 9 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)

/-- Family X: one step rotates `(a, b, e) ↦ (e, a, b)`. -/
theorem stX_step (w m a b c e k : ℕ) (hw : 1 ≤ w) (ha : m + 1 ≤ a) (hb : m + 1 ≤ b)
    (hc : m ≤ c) (he : m + 1 ≤ e)
    (hk : 2 * w + m + 2 * (a + b + c + e) = 2 * k ∨ 2 * w + m + 2 * (a + b + c + e) = 2 * k + 1) :
    1 ≤ aliveV (stL (vX w m a b c e) k) ∧
      stepV (stL (vX w m a b c e) k) = stL (vX w m e a c b) k := by
  rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
  · exact stX_step_aux 0 runX0 w m a b c e k (m / 2) (by omega) (Or.inl rfl) hw ha hb hc he hk
  · exact stX_step_aux 1 runX1 w m a b c e k (m / 2) (by omega) (Or.inr rfl) hw ha hb hc he hk

theorem stYA_step (a b g k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k = a + b + g + 2) :
    1 ≤ aliveV (stL (vYA a b g) k) ∧ stepV (stL (vYA a b g) k) = stL (vYB a b g) k := by
  have hs := checkStep_sound runYA ⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩
    (by simp only [Env.Nonneg]; omega)
  have hmap : (famYA).map (·.eval (⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩ : Env)) =
      stL (vYA a b g) k := by
    simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, Form.eval, stL, vYA, vYB, vYC,
      List.cons_append, List.nil_append]
    push_cast
    exact (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [hmap] at hs
  obtain ⟨hal, hent⟩ := hs
  refine ⟨hal, ?_⟩
  simp only [stL, vYA, vYB, vYC, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    at hal hent ⊢
  exact stepV_of_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal
      (by have h := hent 0 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 1 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 2 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 3 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 4 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 5 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 6 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 7 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 8 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 9 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)

theorem stYB_step (a b g k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k = a + b + g + 2) :
    1 ≤ aliveV (stL (vYB a b g) k) ∧ stepV (stL (vYB a b g) k) = stL (vYC a b g) k := by
  have hs := checkStep_sound runYB ⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩
    (by simp only [Env.Nonneg]; omega)
  have hmap : (famYB).map (·.eval (⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩ : Env)) =
      stL (vYB a b g) k := by
    simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, Form.eval, stL, vYA, vYB, vYC,
      List.cons_append, List.nil_append]
    push_cast
    exact (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [hmap] at hs
  obtain ⟨hal, hent⟩ := hs
  refine ⟨hal, ?_⟩
  simp only [stL, vYA, vYB, vYC, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    at hal hent ⊢
  exact stepV_of_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal
      (by have h := hent 0 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 1 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 2 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 3 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 4 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 5 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 6 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 7 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 8 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 9 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)

theorem stYC_step (a b g k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k = a + b + g + 2) :
    1 ≤ aliveV (stL (vYC a b g) k) ∧ stepV (stL (vYC a b g) k) = stL (vYA a b g) k := by
  have hs := checkStep_sound runYC ⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩
    (by simp only [Env.Nonneg]; omega)
  have hmap : (famYC).map (·.eval (⟨(a : ℤ) - 1, (b : ℤ) - 1, (g : ℤ), 0, 0, 0⟩ : Env)) =
      stL (vYC a b g) k := by
    simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, Form.eval, stL, vYA, vYB, vYC,
      List.cons_append, List.nil_append]
    push_cast
    exact (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, (List.cons_eq_cons).2 ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [hmap] at hs
  obtain ⟨hal, hent⟩ := hs
  refine ⟨hal, ?_⟩
  simp only [stL, vYA, vYB, vYC, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    at hal hent ⊢
  exact stepV_of_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal
      (by have h := hent 0 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 1 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 2 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 3 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 4 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 5 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 6 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 7 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 8 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)
      (by have h := hent 9 (by simp [idx10]); simp only [famX, famX', fW, fA, fB, fC, fE, fWM, fK, famYA, famYB, famYC, yA, yA1, yB, yBm, yB1, yG, yG1, yG2, yK, c0, c1, Form.const, List.map_cons, List.map_nil, nthI, Form.eval] at h; rw [h]; push_cast; omega)

end Kap
