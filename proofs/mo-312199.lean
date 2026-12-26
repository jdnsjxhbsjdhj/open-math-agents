import OMAStatements.S_mo_312199
import Mathlib

open OMA.S_mo_312199

theorem OMA.solution : type_of% @OMA.S_mo_312199.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Almost product complementary projectors
    intro K _ V _ _ J h2 hJ2
    dsimp only
    have hJv : ∀ v : V, J (J v) = v := fun v => LinearMap.congr_fun hJ2 v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hJv v]
      rw [← smul_add, smul_smul,
        show v + J v + (J v + v) = (2 : K) • (v + J v) by rw [two_smul]; abel,
        smul_smul, show (2 : K)⁻¹ * (2 : K)⁻¹ * (2 : K) = (2 : K)⁻¹ by field_simp [h2]]
    · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, map_sub, hJv v]
      rw [← smul_sub, smul_smul,
        show v - J v - (J v - v) = (2 : K) • (v - J v) by rw [two_smul]; abel,
        smul_smul, show (2 : K)⁻¹ * (2 : K)⁻¹ * (2 : K) = (2 : K)⁻¹ by field_simp [h2]]
    · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_sub, hJv v]
      rw [← smul_sub, smul_smul, show v + J v - (J v + v) = 0 by abel, smul_zero]
    · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_add, hJv v]
      rw [← smul_add, smul_smul, show v - J v + (J v - v) = 0 by abel, smul_zero]
    · ext v; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, ← smul_add]
      rw [show v + J v + (v - J v) = (2 : K) • v by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    · ext v; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, ← smul_sub]
      rw [show v + J v - (v - J v) = (2 : K) • J v by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
  · -- (2) Almost dual-number range <= ker and dimension bounds
    intro K _ V _ _ _ J hJ2
    have hle : LinearMap.range J ≤ LinearMap.ker J := by
      rintro _ ⟨v, rfl⟩
      exact LinearMap.congr_fun hJ2 v
    have hrn := LinearMap.finrank_range_add_finrank_ker J
    have hmono := Submodule.finrank_mono hle
    exact ⟨hle, by omega, fun heq => by rw [heq] at hrn; omega⟩
  · -- (3) Dual-number multiplication algebra and 1-parameter group
    intro K _ V _ _ J a b c d hJ2
    have hJv : ∀ v : V, J (J v) = 0 := fun v => LinearMap.congr_fun hJ2 v
    refine ⟨?_, ?_⟩
    · ext v
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_add, map_smul, hJv v, smul_zero, add_zero, smul_add, smul_smul,
        add_smul, mul_comm c a, mul_comm c b, mul_comm d a]
      abel
    · ext v
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.neg_apply, map_add, map_smul, map_neg, hJv v,
        smul_zero, neg_zero, add_zero, neg_smul, smul_neg]
      abel
  · -- (4) Mutual exclusion on nontrivial spaces
    intro K _ V _ _ _ J ⟨h1, h0⟩
    have hid : (LinearMap.id : V →ₗ[K] V) = 0 := h1.symm.trans h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (LinearMap.congr_fun hid v)
  · -- (5) Concrete 2x2 realizations
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [prodJ]
    · intro h
      have := congr_fun (congr_fun h 1) 1
      norm_num [prodJ] at this
    · intro h
      have := congr_fun (congr_fun h 0) 0
      norm_num [prodJ] at this
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [dualJ]
    · intro h
      have := congr_fun (congr_fun h 0) 1
      norm_num [dualJ] at this
