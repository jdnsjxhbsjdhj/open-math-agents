import OMAStatements.S_mo_392128
import Mathlib

lemma mo392128_tele (n : ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∑ k : Fin n, (if i.1 ≤ k.castSucc.1 then x k.succ - x k.castSucc else 0) = x (Fin.last n) - x i := by
  let X (m : ℕ) := x (Fin.ofNat _ m)
  have h : ∀ j, x j = X j := fun j => by simp [X]
  simp only [h]
  erw [Fin.sum_univ_eq_sum_range (fun k => if i.1 ≤ k then X (k+1) - X k else 0), ← Finset.sum_filter,
    ← Finset.sum_Ico_sub X i.le_last]
  congr 1
  ext
  simp
  omega

open OMA.S_mo_392128 in
theorem OMA.solution : type_of% @OMA.S_mo_392128.main := by
  refine ⟨by intros; simp [discDiv, beckCost, abs_of_nonneg, *], ?weak,
    fun n μ ν x _ _ => ⟨by simp [cumFlux, Fin.is_le, *], ?hsum, fun hp w hw => ?_, fun hp w hw => ?_⟩,
    fun _ _ _ _ _ _ _ _ _ => by simp [*]; ring⟩
  · exact fun n μ ν φ d w h hw => Eq.trans_le
      (by simp_rw [← hw, discDiv, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_comm (φ _)]; congr 1; exact Finset.sum_comm)
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)))
  · exact by
      simp_rw [cumFlux, Finset.sum_mul, Finset.sum_filter, ← mul_ite_zero]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mo392128_tele]
      simp [mul_sub, sub_mul, ← Finset.sum_mul, *]
  · simp only [abs_of_nonneg, hp, ?hsum]
    exact Eq.trans_le (by congr 1; ext; ring)
      (?weak _ μ ν (fun i => -x i) _ w (fun i j => by rw [neg_sub_neg, abs_sub_comm]) hw)
  · simp_rw [abs_of_nonpos (hp _), neg_mul, Finset.sum_neg_distrib, ?hsum, ← Finset.sum_neg_distrib]
    exact Eq.trans_le (by congr 1; ext; ring) (?weak _ μ ν x _ w (fun _ _ => le_rfl) hw)
