import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2
import Mathlib

namespace E101W

lemma par (x c : Fin 3 → ℝ) (h01 : x 0 * c 1 = x 1 * c 0) (h12 : x 1 * c 2 = x 2 * c 1)
    (h02 : x 0 * c 2 = x 2 * c 0) (k : Fin 3) (hk : c k ≠ 0) : x = (x k / c k) • c := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hk]
  fin_cases k <;> fin_cases i <;> simp <;> linarith

end E101W

open E101W in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H2 := by
  intro u v a b hv hb hu ha ⟨hau, hav, hbu, hbv⟩
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hc : ∃ k, c k ≠ 0 := by
    by_contra! h
    have hv' : ∃ i, v i ≠ 0 := by
      by_contra! e
      exact hv (funext e)
    obtain ⟨i, hi⟩ := hv'
    apply hu (u i / v i)
    apply par u v _ _ _ i hi
    · exact sub_eq_zero.mp (h 2)
    · exact sub_eq_zero.mp (h 0)
    · exact (sub_eq_zero.mp (h 1)).symm
  obtain ⟨k, hk⟩ := hc
  have hpar : ∀ x : Fin 3 → ℝ, x 0 * u 0 + x 1 * u 1 + x 2 * u 2 = 0 →
      x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0 → x = (x k / c k) • c := by
    intro x hxu hxv
    apply par x c _ _ _ k hk <;> simp [c]
    · linear_combination u 2 * hxv - v 2 * hxu
    · linear_combination u 0 * hxv - v 0 * hxu
    · linear_combination v 1 * hxu - u 1 * hxv
  have hA := hpar a hau hav
  have hB := hpar b hbu hbv
  have hbk : b k ≠ 0 := by
    intro h0
    apply hb
    rw [hB, h0, zero_div, zero_smul]
  apply ha (a k / b k)
  funext i
  have hai := congrFun hA i
  have hbi := congrFun hB i
  simp only [Pi.smul_apply, smul_eq_mul] at hai hbi ⊢
  rw [hai, hbi]
  field_simp
