import OMAStatements.S_mo_346787
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_346787

lemma dC_eq (n : ℕ) (x w : (Fin n → ℝ) × (Fin n → ℝ)) :
    dC n x w = ∑ k, 2 * x.2 k * w.1 k := by
  unfold dC phi J
  have h : HasDerivAt (fun t : ℝ => ∑ k, (x + t • ((-w.2, w.1) : (Fin n → ℝ) × (Fin n → ℝ))).2 k ^ 2)
      (∑ k, 2 * x.2 k * w.1 k) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    have h1 : HasDerivAt (fun t : ℝ => x.2 k + t * w.1 k) (w.1 k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.1 k)).const_add (x.2 k)
    have h2 := h1.fun_pow 2
    simpa using h2
  exact h.deriv

lemma deriv_dC (n : ℕ) (x v w : (Fin n → ℝ) × (Fin n → ℝ)) :
    deriv (fun t : ℝ => dC n (x + t • v) w) 0 = ∑ k, 2 * v.2 k * w.1 k := by
  simp only [dC_eq]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun t : ℝ => x.2 k + t * v.2 k) (v.2 k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 k)).const_add (x.2 k)
  simpa using (h1.const_mul 2).mul_const (w.1 k)

lemma omegaPhi_eq (n : ℕ) (x v w : (Fin n → ℝ) × (Fin n → ℝ)) :
    omegaPhi n x v w = 2 * omegaCan n v w := by
  unfold omegaPhi omegaCan
  rw [deriv_dC, deriv_dC, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma tame (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) (hv : v ≠ 0) :
    0 < omegaCan n v (J n v) := by
  have e : omegaCan n v (J n v) = ∑ k, (v.1 k ^ 2 + v.2 k ^ 2) := by
    unfold omegaCan J
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; ring
  rw [e]
  have h0 : ∀ k ∈ Finset.univ, 0 ≤ v.1 k ^ 2 + v.2 k ^ 2 := fun k _ => by positivity
  refine lt_of_le_of_ne (Finset.sum_nonneg h0) fun h => hv ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
  ext k
  · have := h1 k (Finset.mem_univ k)
    show v.1 k = 0
    nlinarith [sq_nonneg (v.1 k), sq_nonneg (v.2 k)]
  · have := h1 k (Finset.mem_univ k)
    show v.2 k = 0
    nlinarith [sq_nonneg (v.1 k), sq_nonneg (v.2 k)]

end OMA_Helpers

open OMA.S_mo_346787 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_346787.main := by
  intro n
  refine ⟨fun v => rfl, fun v => ?_, fun x m => ?_, fun c x h k => ?_, omegaPhi_eq n,
    fun v w => ?_, tame n, fun x v hv => ?_, fun x v w => ?_⟩
  · funext k
    simp only [toC, J, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
    linear_combination (-(v.2 k : ℂ)) * Complex.I_sq
  · simp [phi]
  · apply Real.abs_le_sqrt
    exact (Finset.single_le_sum (f := fun k => x.2 k ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)).trans h
  · unfold omegaCan J
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; ring
  · rw [omegaPhi_eq]
    linarith [tame n v hv]
  · rw [omegaPhi_eq]
    unfold omegaCan
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
