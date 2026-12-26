import OMAStatements.S_mo_200525
import Mathlib

namespace OMA_Helpers
open MvPolynomial ExteriorAlgebra OMA.S_mo_200525

variable (K : Type) [Field K] (r : ℕ)

lemma d_ι_mul (v : Fin r → P K r) (b : W K r) :
    d K r (ι (P K r) v * b) = (∑ a, X a * v a) • b - ι (P K r) v * d K r b := by
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm (P K r) (Fin r → P K r)))
    (d := ∑ a, (X a : P K r) • (LinearMap.proj a : (Fin r → P K r) →ₗ[P K r] P K r)) v b
  have e : (∑ a, (X a : P K r) • (LinearMap.proj a : (Fin r → P K r) →ₗ[P K r] P K r)) v
      = ∑ a, X a * v a := by simp [LinearMap.sum_apply]
  rw [← e]
  exact h

lemma d_one : d K r 1 = 0 := CliffordAlgebra.contractLeft_one _ _

lemma d_ι (v : Fin r → P K r) : d K r (ι (P K r) v) = (∑ a, X a * v a) • (1 : W K r) := by
  have h := d_ι_mul K r v 1
  rwa [d_one, mul_one, mul_zero, sub_zero] at h

lemma d_θ_mul (a : Fin r) (b : W K r) :
    d K r (θ K r a * b) = (X a : P K r) • b - θ K r a * d K r b := by
  unfold θ
  rw [d_ι_mul]
  simp [Pi.single_apply]

lemma d_θ (a : Fin r) : d K r (θ K r a) = (X a : P K r) • (1 : W K r) := by
  unfold θ
  rw [d_ι]
  simp [Pi.single_apply]

lemma sq (a : Fin r) : θ K r a * θ K r a = 0 := ι_sq_zero _

lemma sw (a b : Fin r) : θ K r a * θ K r b = - (θ K r b * θ K r a) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

end OMA_Helpers

open MvPolynomial ExteriorAlgebra OMA.S_mo_200525 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_200525.main := by
  intro K _
  refine ⟨fun r x => CliffordAlgebra.contractLeft_contractLeft _ _, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [d_θ, Ω, Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]
  · have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e2 : (1 : Fin 3) + 2 = 0 := rfl
    have e3 : (2 : Fin 3) + 1 = 0 := rfl
    have e4 : (2 : Fin 3) + 2 = 1 := rfl
    have s10 := sw K 3 1 0
    have s20 := sw K 3 2 0
    have s21 := sw K 3 2 1
    have q0 := sq K 3 0
    have q1 := sq K 3 1
    have q2 := sq K 3 2
    have t10 : ∀ x, θ K 3 1 * (θ K 3 0 * x) = -(θ K 3 0 * (θ K 3 1 * x)) := fun x => by
      rw [← mul_assoc, s10, neg_mul, mul_assoc]
    have t20 : ∀ x, θ K 3 2 * (θ K 3 0 * x) = -(θ K 3 0 * (θ K 3 2 * x)) := fun x => by
      rw [← mul_assoc, s20, neg_mul, mul_assoc]
    have t21 : ∀ x, θ K 3 2 * (θ K 3 1 * x) = -(θ K 3 1 * (θ K 3 2 * x)) := fun x => by
      rw [← mul_assoc, s21, neg_mul, mul_assoc]
    have u0 : ∀ x, θ K 3 0 * (θ K 3 0 * x) = 0 := fun x => by rw [← mul_assoc, q0, zero_mul]
    have u1 : ∀ x, θ K 3 1 * (θ K 3 1 * x) = 0 := fun x => by rw [← mul_assoc, q1, zero_mul]
    have u2 : ∀ x, θ K 3 2 * (θ K 3 2 * x) = 0 := fun x => by rw [← mul_assoc, q2, zero_mul]
    simp only [Fin.sum_univ_three, Ω, Algebra.algebraMap_eq_smul_one, zero_add, e1, e2, e3, e4,
      mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc,
      s10, s20, s21, q0, q1, q2, t10, t20, t21, u0, u1, u2, mul_neg, neg_mul, mul_zero, neg_zero,
      map_sub, map_add, map_neg, map_smul, d_θ_mul, d_θ, mul_sub, smul_neg, smul_sub, neg_neg]
    module
  · intro h
    have h2 := congrArg (fun x => MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (1 : K) else 0)
      (algebraMapInv x)) h
    have ht : ∀ a, algebraMapInv (θ K 3 a) = 0 := fun a => by simp [θ, algebraMapInv]
    have ha : ∀ p : P K 3, algebraMapInv (algebraMap (P K 3) (W K 3) p) = p :=
      algebraMap_leftInverse _
    simp only [Fin.sum_univ_three, Ω, map_add, map_mul, ht, ha] at h2
    simp at h2
  · intro v b c h
    have hb : d K 2 (algebraMap (P K 2) (W K 2) b) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one, smul_zero]
    rw [map_add, map_add, hb, add_zero, d_θ_mul, d_θ, d_ι, mul_smul_comm, mul_one,
      ← Algebra.algebraMap_eq_smul_one, ← eq_sub_iff_add_eq, ← map_sub] at h
    unfold θ at h
    rw [← map_smul, ← map_smul, ← map_sub, ι_eq_algebraMap_iff] at h
    have h1 := congrFun h.1 1
    simp at h1
