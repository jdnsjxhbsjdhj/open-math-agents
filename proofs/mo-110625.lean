import OMAStatements.S_mo_110625

namespace OMA.S_mo_110625

section Aux

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]

/-- Reidemeister II: sigma * sigma^(-1) = 1. -/
lemma aux_inv1 (a b : R) (hab : a * b = 1) (e : H)
    (he : e * e = algebraMap R H (-(a ^ 2 + b ^ 2)) * e) :
    (algebraMap R H a + algebraMap R H b * e) *
      (algebraMap R H b + algebraMap R H a * e) = 1 := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at he ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, he]
  match_scalars
  all_goals first
    | linear_combination
    | linear_combination hab
    | linear_combination (-1 : R) * hab
    | linear_combination (-(a ^ 2 + b ^ 2)) * hab

/-- Reidemeister II: sigma^(-1) * sigma = 1. -/
lemma aux_inv2 (a b : R) (hab : a * b = 1) (e : H)
    (he : e * e = algebraMap R H (-(a ^ 2 + b ^ 2)) * e) :
    (algebraMap R H b + algebraMap R H a * e) *
      (algebraMap R H a + algebraMap R H b * e) = 1 := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at he ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, he]
  match_scalars
  all_goals first
    | linear_combination
    | linear_combination hab
    | linear_combination (-1 : R) * hab
    | linear_combination (-(a ^ 2 + b ^ 2)) * hab

/-- Reidemeister III: the braid relation. -/
lemma aux_braid (a b : R) (hab : a * b = 1) (e₁ e₂ : H)
    (h1 : e₁ * e₁ = algebraMap R H (-(a ^ 2 + b ^ 2)) * e₁)
    (h2 : e₂ * e₂ = algebraMap R H (-(a ^ 2 + b ^ 2)) * e₂)
    (h3 : e₁ * e₂ * e₁ = e₁) (h4 : e₂ * e₁ * e₂ = e₂) :
    (algebraMap R H a + algebraMap R H b * e₁) * (algebraMap R H a + algebraMap R H b * e₂) *
        (algebraMap R H a + algebraMap R H b * e₁) =
      (algebraMap R H a + algebraMap R H b * e₂) * (algebraMap R H a + algebraMap R H b * e₁) *
        (algebraMap R H a + algebraMap R H b * e₂) := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1 h2 ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    h1, h2, h3, h4]
  match_scalars
  all_goals first
    | linear_combination
    | linear_combination (a ^ 2 * b + b ^ 3) * hab
    | linear_combination (-(a ^ 2 * b + b ^ 3)) * hab

/-- Conway-Jones skein relation. -/
lemma aux_skein (a b : R) (e : H) :
    algebraMap R H a * (algebraMap R H a + algebraMap R H b * e) -
      algebraMap R H b * (algebraMap R H b + algebraMap R H a * e) =
      algebraMap R H (a ^ 2 - b ^ 2) := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp only [smul_add, smul_smul]
  match_scalars
  all_goals linear_combination

/-- The cube of a positive generator. -/
lemma aux_cube (a b : R) (hab : a * b = 1) (e : H)
    (he : e * e = algebraMap R H (-(a ^ 2 + b ^ 2)) * e) :
    (algebraMap R H a + algebraMap R H b * e) * (algebraMap R H a + algebraMap R H b * e) *
        (algebraMap R H a + algebraMap R H b * e) =
      algebraMap R H (a ^ 3) + algebraMap R H (a - b ^ 3 + b ^ 7) * e := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at he ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, he]
  match_scalars
  all_goals first
    | linear_combination
    | linear_combination (a ^ 3 * b ^ 2 - 2 * a ^ 2 * b + 2 * a * b ^ 4 + a - b ^ 3) * hab

lemma aux_s5 (a b : R) (hab : a * b = 1) : a * (-(a ^ 2 + b ^ 2)) + b = -(a ^ 3) := by
  linear_combination (-b) * hab

lemma aux_s6 (a b : R) (hab : a * b = 1) : b * (-(a ^ 2 + b ^ 2)) + a = -(b ^ 3) := by
  linear_combination (-a) * hab

lemma aux_s7 (a b : R) (hab : a * b = 1) :
    a ^ 3 * (-(a ^ 2 + b ^ 2)) + (a - b ^ 3 + b ^ 7) = -(a ^ 5) - b ^ 3 + b ^ 7 := by
  linear_combination (-(a ^ 2 * b) - a) * hab

lemma aux_s8 (a b : R) (hab : a * b = 1) :
    (-(b ^ 3)) ^ 3 * (a ^ 3 * (-(a ^ 2 + b ^ 2)) + (a - b ^ 3 + b ^ 7)) =
      b ^ 4 + b ^ 12 - b ^ 16 := by
  linear_combination (a ^ 4 * b ^ 8 + a ^ 3 * b ^ 7 + a ^ 2 * b ^ 10 + a ^ 2 * b ^ 6 +
    a * b ^ 9 + a * b ^ 5 + b ^ 4) * hab

end Aux

end OMA.S_mo_110625

open OMA.S_mo_110625 in
theorem OMA.solution : type_of% @OMA.S_mo_110625.main := by
  intro R H iR iH iA A e₁ e₂ h1 h2 h3 h4
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  exact ⟨aux_inv1 (A : R) ((A⁻¹ : Rˣ) : R) hab e₁ h1,
    aux_inv2 (A : R) ((A⁻¹ : Rˣ) : R) hab e₁ h1,
    aux_braid (A : R) ((A⁻¹ : Rˣ) : R) hab e₁ e₂ h1 h2 h3 h4,
    aux_skein (A : R) ((A⁻¹ : Rˣ) : R) e₁,
    aux_s5 (A : R) ((A⁻¹ : Rˣ) : R) hab,
    aux_s6 (A : R) ((A⁻¹ : Rˣ) : R) hab,
    (A : R) ^ 3, (A : R) - ((A⁻¹ : Rˣ) : R) ^ 3 + ((A⁻¹ : Rˣ) : R) ^ 7,
    aux_cube (A : R) ((A⁻¹ : Rˣ) : R) hab e₁ h1, rfl, rfl,
    aux_s7 (A : R) ((A⁻¹ : Rˣ) : R) hab,
    aux_s8 (A : R) ((A⁻¹ : Rˣ) : R) hab⟩
