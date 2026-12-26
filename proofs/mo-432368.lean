import OMAStatements.S_mo_432368
import Mathlib

open OMA.S_mo_432368

theorem OMA.solution : type_of% @OMA.S_mo_432368.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Vanishing linear index under isomorphism V0 ≃ V1
    intro V0 V1 _ _ _ _ _ _ D ⟨e⟩
    have hdim : Module.finrank ℝ V0 = Module.finrank ℝ V1 := e.finrank_eq
    have hrn1 : Module.finrank ℝ (LinearMap.range D) + Module.finrank ℝ (LinearMap.ker D) =
        Module.finrank ℝ V0 := LinearMap.finrank_range_add_finrank_ker D
    have hrn2 : Module.finrank ℝ (V1 ⧸ LinearMap.range D) + Module.finrank ℝ (LinearMap.range D) =
        Module.finrank ℝ V1 := Submodule.finrank_quotient_add_finrank (LinearMap.range D)
    exact ⟨by omega, by omega⟩
  · -- (2) Coordinate reflection involution and determinant -1
    intro n i x
    dsimp only
    let τ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      LinearMap.id - (2 : ℝ) • (LinearMap.single ℝ (fun _ : Fin n => ℝ) i).comp (LinearMap.proj i)
    have hτ_apply : ∀ (v : Fin n → ℝ) (j : Fin n), τ v j = if j = i then -v i else v j := fun v j => by
      simp only [τ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]; ring
      · simp [hji]
    have hinv : τ (τ x) = x := funext fun j => by
      rw [hτ_apply]
      by_cases hji : j = i
      · subst hji; simp [hτ_apply]
      · simp [hji, hτ_apply]
    have hdet : LinearMap.det τ = -1 := by
      have hmat : LinearMap.toMatrix' τ = Matrix.diagonal (fun j : Fin n => if j = i then (-1 : ℝ) else 1) := by
        ext a b
        rw [LinearMap.toMatrix'_apply, hτ_apply, Matrix.diagonal_apply]
        by_cases hai : a = i
        · subst hai; by_cases hbi : b = a
          · subst hbi; simp [Pi.single_eq_same]
          · simp [hbi, Ne.symm hbi]
        · by_cases hab : a = b
          · subst hab; simp [hai, Pi.single_eq_same]
          · simp [hai, hab]
      rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact ⟨hinv, hdet⟩
  · -- (3) Odd integral vanishes on [-a, a]
    intro f a hf hodd
    have hcomp : (∫ x in (-a)..a, f (-x)) = ∫ x in (-a)..a, f x := by
      have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
      simp [h]
    have hneg : (∫ x in (-a)..a, f (-x)) = -(∫ x in (-a)..a, f x) := by
      have : (fun x : ℝ => f (-x)) = fun x : ℝ => -f x := funext hodd
      rw [this, intervalIntegral.integral_neg]
    linarith
  · -- (4) Additivity with orientation-reversal negation gives 0
    intro Ip Im h; omega
  · -- (5) Anticommuting odd endomorphisms decouple and orthogonal kernel splitting
    intro V _ _ D1 D2 hanti
    refine ⟨?_, ?_⟩
    · rw [sq, sq, sq, add_mul, mul_add, mul_add]
      have : D1 * D2 + D2 * D1 = 0 := hanti
      calc D1 * D1 + D1 * D2 + (D2 * D1 + D2 * D2)
          = D1 * D1 + (D1 * D2 + D2 * D1) + D2 * D2 := by abel
        _ = D1 * D1 + D2 * D2 := by rw [this, add_zero]
    · intro E _ _ S1 S2 u horth
      have hpyth : ‖S1 u + S2 u‖ ^ 2 = ‖S1 u‖ ^ 2 + ‖S2 u‖ ^ 2 := by
        rw [norm_add_sq_real, horth]; ring
      refine ⟨hpyth, ?_, ?_⟩
      · intro h0
        rw [h0, norm_zero, zero_pow (by norm_num)] at hpyth
        have h1 : ‖S1 u‖ = 0 := by nlinarith [norm_nonneg (S1 u), norm_nonneg (S2 u)]
        have h2 : ‖S2 u‖ = 0 := by nlinarith [norm_nonneg (S1 u), norm_nonneg (S2 u)]
        exact ⟨norm_eq_zero.mp h1, norm_eq_zero.mp h2⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]
