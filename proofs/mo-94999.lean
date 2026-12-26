import OMAStatements.S_mo_94999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_94999.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L _ _ ι v w e m hscale hme x
    rw [hscale x]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hme) _
  · intro m S
    by_cases hm : m = 0
    · exact ⟨0, Or.inl hm, by rw [hm], fun d _ ↦ by simp [hm]⟩
    · refine ⟨m, Or.inr (Nat.pos_of_ne_zero hm), dvd_refl m, fun d _ ↦ dvd_mul_right (m : ℤ) d⟩
  · intro α s e f n hpos hsum
    have hge1 : ∀ i ∈ s, 1 ≤ e i * f i := fun i hi ↦ Nat.mul_pos (hpos i hi).1 (hpos i hi).2
    have hcard : s.card ≤ n := by
      calc s.card = ∑ _i ∈ s, 1 := by simp
        _ ≤ ∑ i ∈ s, e i * f i := Finset.sum_le_sum hge1
        _ = n := hsum
    refine ⟨hcard, fun i hi ↦ ?_⟩
    have hle : e i * f i ≤ n := by
      rw [← hsum]; exact Finset.single_le_sum (f := fun j ↦ e j * f j) (fun j _ ↦ Nat.zero_le _) hi
    exact ⟨le_trans (Nat.le_mul_of_pos_right (e i) (hpos i hi).2) hle,
      le_trans (Nat.le_mul_of_pos_left (f i) (hpos i hi).1) hle⟩
