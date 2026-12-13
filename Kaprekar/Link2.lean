import Kaprekar.Link1

/-! # Linking the layers to the digits of the image (partly generated) -/

namespace Kap

open PL

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem alive_iff (D1 D2 : ℕ) :
    (1 ≤ (if 1 ≤ (D1 : ℤ) then (if 1 ≤ (D2 : ℤ) then (1 : ℤ) else (if 1 ≤ (D1 : ℤ) - 1 then 1 else 0)) else 0)) ↔
      (1 ≤ D1 ∧ (1 ≤ D2 ∨ 2 ≤ D1)) := by
  constructor
  · intro h
    split_ifs at h <;> omega
  · intro h
    split_ifs <;> omega

theorem good_iff : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) →
    ((l ≠ [] ∧ l ≠ [1]) ↔ (1 ≤ l.length ∧ (1 ≤ cntp (fun x => 2 ≤ x) l ∨ 2 ≤ l.length)))
  | [], _ => by simp
  | [a], h => by
    have ha := h a (by simp)
    by_cases h2 : 2 ≤ a
    · simp [cntp, h2]
      omega
    · have : a = 1 := by omega
      simp [cntp, this]
  | a :: b :: r, _ => by simp

theorem chain_s (D1 D2 D3 D4 D5 D6 D7 D8 D9 c1 c2 c3 c4 c5 c6 c7 c8 c9 sm : ℕ)
    (r1 : D1 = c1 + D2) (r2 : D2 = c2 + D3) (r3 : D3 = c3 + D4) (r4 : D4 = c4 + D5) (r5 : D5 = c5 + D6) (r6 : D6 = c6 + D7) (r7 : D7 = c7 + D8) (r8 : D8 = c8 + D9) (r9 : D9 = c9) (sm1 : 1 ≤ sm) (sm9 : sm ≤ 9) (sp1 : sm ≠ 1 ∨ 1 ≤ c1) (sp2 : sm ≠ 2 ∨ 1 ≤ c2) (sp3 : sm ≠ 3 ∨ 1 ≤ c3) (sp4 : sm ≠ 4 ∨ 1 ≤ c4) (sp5 : sm ≠ 5 ∨ 1 ≤ c5) (sp6 : sm ≠ 6 ∨ 1 ≤ c6) (sp7 : sm ≠ 7 ∨ 1 ≤ c7) (sp8 : sm ≠ 8 ∨ 1 ≤ c8) (sp9 : sm ≠ 9 ∨ 1 ≤ c9) (sz1 : sm ≤ 1 ∨ c1 = 0) (sz2 : sm ≤ 2 ∨ c2 = 0) (sz3 : sm ≤ 3 ∨ c3 = 0) (sz4 : sm ≤ 4 ∨ c4 = 0) (sz5 : sm ≤ 5 ∨ c5 = 0) (sz6 : sm ≤ 6 ∨ c6 = 0) (sz7 : sm ≤ 7 ∨ c7 = 0) (sz8 : sm ≤ 8 ∨ c8 = 0) :
    (if 1 ≤ (D1 : ℤ) - (D2 : ℤ) then 1 else (if 1 ≤ (D2 : ℤ) - (D3 : ℤ) then 2 else (if 1 ≤ (D3 : ℤ) - (D4 : ℤ) then 3 else (if 1 ≤ (D4 : ℤ) - (D5 : ℤ) then 4 else (if 1 ≤ (D5 : ℤ) - (D6 : ℤ) then 5 else (if 1 ≤ (D6 : ℤ) - (D7 : ℤ) then 6 else (if 1 ≤ (D7 : ℤ) - (D8 : ℤ) then 7 else (if 1 ≤ (D8 : ℤ) - (D9 : ℤ) then 8 else (if 1 ≤ (D9 : ℤ) then 9 else (0)))))))))) = (sm : ℤ) := by
  interval_cases sm <;> norm_num at sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sz1 sz2 sz3 sz4 sz5 sz6 sz7 sz8 <;> split_ifs <;> omega

theorem chain_t (D1 D2 D3 D4 D5 D6 D7 D8 D9 t : ℕ) (t1 : 1 ≤ t) (t9 : t ≤ 9) (tp1 : (1 ≤ D1 ∧ 1 ≤ t) ∨ (D1 = 0 ∧ t < 1)) (tp2 : (1 ≤ D2 ∧ 2 ≤ t) ∨ (D2 = 0 ∧ t < 2)) (tp3 : (1 ≤ D3 ∧ 3 ≤ t) ∨ (D3 = 0 ∧ t < 3)) (tp4 : (1 ≤ D4 ∧ 4 ≤ t) ∨ (D4 = 0 ∧ t < 4)) (tp5 : (1 ≤ D5 ∧ 5 ≤ t) ∨ (D5 = 0 ∧ t < 5)) (tp6 : (1 ≤ D6 ∧ 6 ≤ t) ∨ (D6 = 0 ∧ t < 6)) (tp7 : (1 ≤ D7 ∧ 7 ≤ t) ∨ (D7 = 0 ∧ t < 7)) (tp8 : (1 ≤ D8 ∧ 8 ≤ t) ∨ (D8 = 0 ∧ t < 8)) (tp9 : (1 ≤ D9 ∧ 9 ≤ t) ∨ (D9 = 0 ∧ t < 9)) :
    (if 1 ≤ (D9 : ℤ) then 9 else (if 1 ≤ (D8 : ℤ) then 8 else (if 1 ≤ (D7 : ℤ) then 7 else (if 1 ≤ (D6 : ℤ) then 6 else (if 1 ≤ (D5 : ℤ) then 5 else (if 1 ≤ (D4 : ℤ) then 4 else (if 1 ≤ (D3 : ℤ) then 3 else (if 1 ≤ (D2 : ℤ) then 2 else (if 1 ≤ (D1 : ℤ) then 1 else (0)))))))))) = (t : ℤ) := by
  interval_cases t <;> norm_num at tp1 tp2 tp3 tp4 tp5 tp6 tp7 tp8 tp9 <;> split_ifs <;> omega

theorem alive_one (D1 D2 : ℕ) (hg : 1 ≤ D1 ∧ (1 ≤ D2 ∨ 2 ≤ D1)) :
    (if 1 ≤ (D1 : ℤ) then (if 1 ≤ (D2 : ℤ) then 1 else (if 1 ≤ (D1 : ℤ) - 1 then 1 else 0)) else 0) = (1 : ℤ) := by
  split_ifs <;> omega

/-- Layers C and D on explicit difference counts, given the label facts. -/
theorem core (D1 D2 D3 D4 D5 D6 D7 D8 D9 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 n k sm t len : ℕ)
    (r1 : D1 = c1 + D2) (r2 : D2 = c2 + D3) (r3 : D3 = c3 + D4) (r4 : D4 = c4 + D5) (r5 : D5 = c5 + D6) (r6 : D6 = c6 + D7) (r7 : D7 = c7 + D8) (r8 : D8 = c8 + D9) (r9 : D9 = c9) (hc0 : c0 = 0) (hlen : len = D1)
    (sm1 : 1 ≤ sm) (sm9 : sm ≤ 9) (sp1 : sm ≠ 1 ∨ 1 ≤ c1) (sp2 : sm ≠ 2 ∨ 1 ≤ c2) (sp3 : sm ≠ 3 ∨ 1 ≤ c3) (sp4 : sm ≠ 4 ∨ 1 ≤ c4) (sp5 : sm ≠ 5 ∨ 1 ≤ c5) (sp6 : sm ≠ 6 ∨ 1 ≤ c6) (sp7 : sm ≠ 7 ∨ 1 ≤ c7) (sp8 : sm ≠ 8 ∨ 1 ≤ c8) (sp9 : sm ≠ 9 ∨ 1 ≤ c9) (sz1 : sm ≤ 1 ∨ c1 = 0) (sz2 : sm ≤ 2 ∨ c2 = 0) (sz3 : sm ≤ 3 ∨ c3 = 0) (sz4 : sm ≤ 4 ∨ c4 = 0) (sz5 : sm ≤ 5 ∨ c5 = 0) (sz6 : sm ≤ 6 ∨ c6 = 0) (sz7 : sm ≤ 7 ∨ c7 = 0) (sz8 : sm ≤ 8 ∨ c8 = 0)
    (t1 : 1 ≤ t) (t9 : t ≤ 9) (tp1 : (1 ≤ D1 ∧ 1 ≤ t) ∨ (D1 = 0 ∧ t < 1)) (tp2 : (1 ≤ D2 ∧ 2 ≤ t) ∨ (D2 = 0 ∧ t < 2)) (tp3 : (1 ≤ D3 ∧ 3 ≤ t) ∨ (D3 = 0 ∧ t < 3)) (tp4 : (1 ≤ D4 ∧ 4 ≤ t) ∨ (D4 = 0 ∧ t < 4)) (tp5 : (1 ≤ D5 ∧ 5 ≤ t) ∨ (D5 = 0 ∧ t < 5)) (tp6 : (1 ≤ D6 ∧ 6 ≤ t) ∨ (D6 = 0 ∧ t < 6)) (tp7 : (1 ≤ D7 ∧ 7 ≤ t) ∨ (D7 = 0 ∧ t < 7)) (tp8 : (1 ≤ D8 ∧ 8 ≤ t) ∨ (D8 = 0 ∧ t < 8)) (tp9 : (1 ≤ D9 ∧ 9 ≤ t) ∨ (D9 = 0 ∧ t < 9))
    (hg : 1 ≤ D1 ∧ (1 ≤ D2 ∨ 2 ≤ D1))
    (hT0 : (T0 : ℤ) = (c9 : ℤ) + (c0 : ℤ) + (if 0 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 0 then 1 else 0) + (if sm = 0 + 1 then 1 else 0) - (if t + 0 = 9 then 1 else 0) + (if t + 0 = 10 then 1 else 0))
    (hT1 : (T1 : ℤ) = (c8 : ℤ) + (c1 : ℤ) + (if 1 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 1 then 1 else 0) + (if sm = 1 + 1 then 1 else 0) - (if t + 1 = 9 then 1 else 0) + (if t + 1 = 10 then 1 else 0))
    (hT2 : (T2 : ℤ) = (c7 : ℤ) + (c2 : ℤ) + (if 2 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 2 then 1 else 0) + (if sm = 2 + 1 then 1 else 0) - (if t + 2 = 9 then 1 else 0) + (if t + 2 = 10 then 1 else 0))
    (hT3 : (T3 : ℤ) = (c6 : ℤ) + (c3 : ℤ) + (if 3 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 3 then 1 else 0) + (if sm = 3 + 1 then 1 else 0) - (if t + 3 = 9 then 1 else 0) + (if t + 3 = 10 then 1 else 0))
    (hT4 : (T4 : ℤ) = (c5 : ℤ) + (c4 : ℤ) + (if 4 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 4 then 1 else 0) + (if sm = 4 + 1 then 1 else 0) - (if t + 4 = 9 then 1 else 0) + (if t + 4 = 10 then 1 else 0))
    (hT5 : (T5 : ℤ) = (c4 : ℤ) + (c5 : ℤ) + (if 5 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 5 then 1 else 0) + (if sm = 5 + 1 then 1 else 0) - (if t + 5 = 9 then 1 else 0) + (if t + 5 = 10 then 1 else 0))
    (hT6 : (T6 : ℤ) = (c3 : ℤ) + (c6 : ℤ) + (if 6 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 6 then 1 else 0) + (if sm = 6 + 1 then 1 else 0) - (if t + 6 = 9 then 1 else 0) + (if t + 6 = 10 then 1 else 0))
    (hT7 : (T7 : ℤ) = (c2 : ℤ) + (c7 : ℤ) + (if 7 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 7 then 1 else 0) + (if sm = 7 + 1 then 1 else 0) - (if t + 7 = 9 then 1 else 0) + (if t + 7 = 10 then 1 else 0))
    (hT8 : (T8 : ℤ) = (c1 : ℤ) + (c8 : ℤ) + (if 8 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 8 then 1 else 0) + (if sm = 8 + 1 then 1 else 0) - (if t + 8 = 9 then 1 else 0) + (if t + 8 = 10 then 1 else 0))
    (hT9 : (T9 : ℤ) = (c0 : ℤ) + (c9 : ℤ) + (if 9 = 9 then (n : ℤ) - 2 * (len : ℤ) else 0) - (if sm = 9 then 1 else 0) + (if sm = 9 + 1 then 1 else 0) - (if t + 9 = 9 then 1 else 0) + (if t + 9 = 10 then 1 else 0)) :
    runL layerD (runL layerC [(D1 : ℤ), (D2 : ℤ), (D3 : ℤ), (D4 : ℤ), (D5 : ℤ), (D6 : ℤ), (D7 : ℤ), (D8 : ℤ), (D9 : ℤ), (n : ℤ), (k : ℤ)]) =
      [(T0 : ℤ), (T1 : ℤ), (T2 : ℤ), (T3 : ℤ), (T4 : ℤ), (T5 : ℤ), (T6 : ℤ), (T7 : ℤ), (T8 : ℤ), (T9 : ℤ), (k : ℤ), 1] := by
  rw [evalC, evalD]
  have hsv := chain_s D1 D2 D3 D4 D5 D6 D7 D8 D9 c1 c2 c3 c4 c5 c6 c7 c8 c9 sm r1 r2 r3 r4 r5 r6 r7 r8 r9 sm1 sm9 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sz1 sz2 sz3 sz4 sz5 sz6 sz7 sz8
  have htv := chain_t D1 D2 D3 D4 D5 D6 D7 D8 D9 t t1 t9 tp1 tp2 tp3 tp4 tp5 tp6 tp7 tp8 tp9
  have hal := alive_one D1 D2 hg
  rw [hsv, htv, hal, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9]
  clear hsv htv hal sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sz1 sz2 sz3 sz4 sz5 sz6 sz7 sz8 tp1 tp2 tp3 tp4 tp5 tp6 tp7 tp8 tp9 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9
  refine (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, (List.cons_eq_cons).2 ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (interval_cases sm <;> interval_cases t <;> simp <;> omega)

end Kap
