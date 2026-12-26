import OMAStatements.S_mo_244737
import Mathlib

namespace OMA.P_mo_244737

open OMA.S_mo_244737

end OMA.P_mo_244737

open OMA.P_mo_244737 OMA.S_mo_244737 in
theorem OMA.solution : type_of% @OMA.S_mo_244737.main := by
  intro K _ _ n ϖ x y a p _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx hy
    refine ⟨?_, ?_, ?_⟩
    · show ‖x + y‖ ≤ 1
      exact le_trans (IsUltrametricDist.norm_add_le_max x y) (max_le hx hy)
    · show ‖-x‖ ≤ 1; rwa [norm_neg]
    · show ‖x * y‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg y) hy
  · intro hn hϖ hlt
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq => ?_⟩
    have hmem : (fun _ : Fin n => ϖ⁻¹) ∈ unitDisc K n := by rw [heq]; trivial
    have hle : ‖ϖ⁻¹‖ ≤ 1 := hmem ⟨0, by omega⟩
    rw [norm_inv] at hle
    have hpos : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
    have hgt : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
    linarith
  · intro ht hx
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) ht
    rw [norm_mul, norm_pow]
    have hpow : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    nlinarith [norm_nonneg (a k)]
  · by_cases h : ‖x‖ ≤ 1
    · exact Or.inl h
    · push_neg at h
      have hne : x ≠ 0 := by intro hx0; subst hx0; simp at h; linarith
      right; refine ⟨hne, ?_⟩
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ (le_of_lt h))
  · constructor
    · rintro ⟨hle, hne, hinv⟩
      rw [norm_inv] at hinv
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hge : 1 ≤ ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
        rwa [mul_inv_cancel₀ (ne_of_gt hpos), mul_one] at this
      exact le_antisymm hle hge
    · intro h1
      have hne : x ≠ 0 := by intro hx0; subst hx0; simp [unitCircle] at h1
      refine ⟨le_of_eq h1, hne, ?_⟩
      rw [norm_inv, h1, inv_one]
  · intro hx hy
    simp only [unitCircle, Set.mem_ofPred_eq] at hx hy ⊢
    exact ⟨by rw [norm_mul, hx, hy, mul_one], by rw [norm_inv, hx, inv_one]⟩
  · have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    refine ⟨by rw [hp_norm]; positivity,
      by rw [hp_norm]; exact inv_lt_one_of_one_lt₀ hp_gt1, ?_, ?_⟩
    · intro hmem
      have hle : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := hmem 0
      rw [norm_inv, hp_norm, inv_inv] at hle
      linarith
    · intro _; rw [hp_norm]; exact le_of_lt (inv_lt_one_of_one_lt₀ hp_gt1)
