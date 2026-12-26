import OMAStatements.S_mo_254879

open OMA.S_mo_254879
open CategoryTheory MvPolynomial

namespace W_mo_254879

variable (p : ℕ) [Fact p.Prime]

theorem Q_x_mul (i : ℕ) (j : Fin 3) (b : H p) :
    Q p i (x p j * b) = ((X j : R p) ^ (p ^ i)) • b - x p j * Q p i b := by
  unfold Q x ExteriorAlgebra.ι
  rw [CliffordAlgebra.contractLeft_ι_mul]
  congr 2
  simp [LinearMap.sum_apply, Pi.single_apply]

theorem Q_x (i : ℕ) (j : Fin 3) :
    Q p i (x p j) = algebraMap (R p) (H p) ((X j : R p) ^ (p ^ i)) := by
  unfold Q x ExteriorAlgebra.ι
  rw [CliffordAlgebra.contractLeft_ι]
  congr 1
  simp [LinearMap.sum_apply, Pi.single_apply]

theorem z_eq : z p = (X 0 : R p) • (x p 1 * x p 2) - (X 1 : R p) • (x p 0 * x p 2)
    + (X 2 : R p) • (x p 0 * x p 1) := by
  unfold z
  rw [mul_assoc, Q_x_mul, Q_x_mul, Q_x]
  simp only [pow_zero, pow_one, mul_sub, mul_smul_comm, ← Algebra.commutes,
    ← Algebra.smul_def]
  abel

theorem Q_zz (i : ℕ) (w : H p) : Q p i (Q p i w) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem Q1z_ne : Q p 1 (z p) ≠ 0 := by
  intro h
  let d : Module.Dual (R p) (Fin 3 → R p) := LinearMap.proj 2
  have h2 := congrArg (CliffordAlgebra.contractLeft d) h
  rw [z_eq] at h2
  simp only [map_add, map_sub, map_smul, map_zero, Q_x_mul, Q_x, pow_one] at h2
  have hd : ∀ j : Fin 3, CliffordAlgebra.contractLeft d (x p j)
      = algebraMap (R p) (H p) (if j = 2 then 1 else 0) := by
    intro j
    unfold x ExteriorAlgebra.ι
    rw [CliffordAlgebra.contractLeft_ι]
    simp [d, Pi.single_apply, eq_comm]
  simp only [← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul, hd] at h2
  have e0 : ((0 : Fin 3) = 2) = False := by simp
  have e1 : ((1 : Fin 3) = 2) = False := by simp
  simp only [e0, e1, if_false, if_true, map_zero, map_one, smul_zero, sub_zero, zero_sub,
    add_zero, zero_add, smul_neg, sub_neg_eq_add] at h2
  have h3 : algebraMap (R p) (H p) ((X 0 : R p) * X 1 ^ p - X 1 * X 0 ^ p) = 0 := by
    rw [← h2]
    simp only [Algebra.algebraMap_eq_smul_one, sub_smul, mul_smul]
  have h3' : (X 0 : R p) * X 1 ^ p - X 1 * X 0 ^ p = 0 := by
    apply (ExteriorAlgebra.algebraMap_leftInverse (R := R p) (Fin 3 → R p)).injective
    rw [h3, map_zero]
  have h4 : (X 1 : R p) * X 0 ^ p - X 0 * X 1 ^ p = 0 := by
    linear_combination -h3'
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h5 := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 p)) h4
  have m1 : (X 1 : R p) * X 0 ^ p
      = monomial (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 p) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul, mul_one]
  have m2 : (X 0 : R p) * X 1 ^ p
      = monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 p) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul, mul_one]
  rw [m1, m2, coeff_sub, coeff_monomial, coeff_monomial, if_pos rfl, if_neg, coeff_zero,
    sub_zero] at h5
  · exact one_ne_zero h5
  · intro hc
    have := DFunLike.congr_fun hc 0
    simp at this
    omega

end W_mo_254879

open W_mo_254879 in
theorem OMA.solution : type_of% @OMA.S_mo_254879.main := by
  refine ⟨fun C _ _ MU E F mu theta h X a => ?_, fun p _ => ?_⟩
  · rw [Category.assoc, h (mu ≫ theta), Limits.comp_zero]
  · refine ⟨Q_zz p 0 _, Q1z_ne p, ?_⟩
    intro N _ _ QN f hQ hf w hw
    apply Q1z_ne p
    rw [← hw, ← hf w, hQ, LinearMap.zero_apply, map_zero]
