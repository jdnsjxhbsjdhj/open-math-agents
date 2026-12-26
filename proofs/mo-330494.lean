import OMAStatements.S_mo_330494
import Mathlib
-- Credit: @pankajarm


open OMA.S_mo_330494 in
theorem OMA.S_mo_330494_avg_apply {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : Γ →* (V →ₗ[ℝ] V)) (v : V) :
    groupAverage ρ v = ((Fintype.card Γ : ℝ)⁻¹) • ∑ g : Γ, ρ g v := by
  simp [groupAverage, LinearMap.sum_apply]

open OMA.S_mo_330494 in
theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro Γ _ _ V _ _ ρ Δ hΔ
  have hc : ∀ g v, Δ (ρ g v) = ρ g (Δ v) := fun g v => LinearMap.congr_fun (hΔ g) v
  have hinv : ∀ v : V, groupAverage ρ v ∈ invariantSubspace ρ := by
    intro v g
    rw [OMA.S_mo_330494_avg_apply, map_smul, map_sum]
    congr 1
    have : ∀ h, ρ g (ρ h v) = ρ (g * h) v := fun h => by rw [map_mul]; rfl
    simp only [this]
    exact Fintype.sum_bijective _ (Equiv.mulLeft g).bijective _ _ (fun _ => rfl)
  have hfix : ∀ v : V, v ∈ invariantSubspace ρ → groupAverage ρ v = v := by
    intro v hv
    rw [OMA.S_mo_330494_avg_apply]
    have : ∀ g, ρ g v = v := hv
    simp only [this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  have hcomm : ∀ v : V, Δ (groupAverage ρ v) = groupAverage ρ (Δ v) := by
    intro v
    rw [OMA.S_mo_330494_avg_apply, OMA.S_mo_330494_avg_apply, map_smul, map_sum]
    simp only [hc]
  refine ⟨hinv, hfix, hcomm, ?_, ?_⟩
  · intro lam
    constructor
    · rintro ⟨h, hm, hne, he⟩
      exact ⟨h, he, by rw [hfix h hm]; exact hne⟩
    · rintro ⟨h, he, hne⟩
      refine ⟨groupAverage ρ h, hinv h, hne, ?_⟩
      rw [hcomm, ← map_smul, ← map_add, he, map_zero]
  · intro H lam ⟨h, _, hne, he⟩
    exact H lam ⟨h, hne, he⟩
