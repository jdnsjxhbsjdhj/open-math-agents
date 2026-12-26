import OMAStatements.S_mo_92495
import Mathlib

-- ID: mo-92495
-- UTC: 2026-12-25T16:30:02Z
-- SHA: b05838bc158c5b6d442c66d5dc165b9769bd2f4e
-- Model: GPT-6

open OMA.S_mo_92495

theorem OMA.solution : type_of% @OMA.S_mo_92495.main := by
  intro K V _ _ _ R ψ L γ f u hγ hL
  have hs (x y : V) : scaled f ψ (γ x) (γ y) = ((u : R) : K) * ψ x y := by
    change (↑f⁻¹ : K) * ψ (γ x) (γ y) = _
    rw [hγ, mul_assoc (f : K), ← mul_assoc, Units.inv_mul, one_mul]
  have hi (z : K) : ((u : R) : K) * z ∈ R ↔ z ∈ R := by
    refine ⟨fun h => ?_, R.mul_mem (u : R).property⟩
    have hu : ((↑u⁻¹ : R) : K) * ((u : R) : K) = 1 := by
      exact congrArg (fun a : R => (a : K)) (Units.inv_mul u)
    have h' := R.mul_mem (↑u⁻¹ : R).property h
    rwa [← mul_assoc, hu, one_mul] at h'
  have hd : dualFor R (scaled f ψ) (img γ L) = img γ (dualFor R ψ L) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := γ.surjective z
      refine ⟨x, ?_, rfl⟩
      intro y hy
      exact (hi _).mp ((hs x y) ▸ (show scaled f ψ (γ x) (γ y) ∈ R from
        hz (γ y) ⟨y, hy, rfl⟩))
    · rintro ⟨x, hx, rfl⟩ y ⟨w, hw, rfl⟩
      change scaled f ψ (γ x) (γ w) ∈ R
      rw [hs, hi]
      exact hx w hw
  refine ⟨?_, hs, hd, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change scaled f ψ (γ x) (γ y) ∈ R
    rw [hs, hi]
    exact hL x hx y hy
  · rw [hd]
    exact AddSubgroup.relIndex_map_map_of_injective
      (f := γ.toLinearMap.toAddMonoidHom) _ _ γ.injective
  · intro h
    rw [hd, h]
  · intro m x
    change (∀ y ∈ img γ L, ((m : K) • scaled f ψ) x y ∈ R) ↔
      ∀ y ∈ img γ L, scaled f ψ (m • x) y ∈ R
    simp only [← Nat.cast_smul_eq_nsmul K, map_smul, LinearMap.smul_apply]
  · intro m hsub hm
    refine ⟨fun _ hφ x hx => hφ x (hsub hx), ?_⟩
    intro φ hφ x hx
    simpa only [map_nsmul, LinearMap.smul_apply] using hφ _ (hm x hx)
