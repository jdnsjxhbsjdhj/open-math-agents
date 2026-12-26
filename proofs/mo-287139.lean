import OMAStatements.S_mo_287139
import Mathlib

open OMA.S_mo_287139 in
theorem OMA.solution : type_of% @OMA.S_mo_287139.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ N _ _ χ
    have hc : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hχ : ∀ n : N, (χ n : ℂ) * (χ n⁻¹ : ℂ) = 1 := by
      intro n
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have hu : ∀ n : N, unitWhit N χ (n : G) = (Fintype.card N : ℂ)⁻¹ * (χ n : ℂ) := by
      intro n
      simp [unitWhit]
    have hu0 : ∀ g : G, g ∉ N → unitWhit N χ g = 0 := by
      intro g hg
      simp [unitWhit, hg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n₁ n₂ g
      by_cases hg : g ∈ N
      · have h1 := hu (n₁ * ⟨g, hg⟩ * n₂)
        have h2 := hu ⟨g, hg⟩
        simp only [Subgroup.coe_mul, map_mul, Units.val_mul] at h1 h2
        rw [h1, h2]
        ring
      · have h : (n₁ : G) * g * (n₂ : G) ∉ N := by
          rw [Subgroup.mul_mem_cancel_right _ n₂.2, Subgroup.mul_mem_cancel_left _ n₁.2]
          exact hg
        rw [hu0 _ h, hu0 _ hg]
        ring
    · intro f₁ f₂ h₁ h₂ n₁ n₂ g
      unfold conv
      rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft (n₁ : G))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e1 := h₁ n₁ 1 x
      have e2 := h₂ 1 n₂ (x⁻¹ * g)
      simp only [Subgroup.coe_one, mul_one, one_mul, map_one, Units.val_one] at e1 e2
      have e3 : ((n₁ : G) * x)⁻¹ * ((n₁ : G) * g * (n₂ : G)) = x⁻¹ * g * (n₂ : G) := by group
      rw [Equiv.coe_mulLeft, e3, e1, e2]
      ring
    · intro f hf
      funext g
      unfold conv
      rw [← Fintype.sum_of_injective (fun n : N => (n : G)) Subtype.val_injective
        (fun _ => (Fintype.card N : ℂ)⁻¹ * f g)]
      · simp [hc]
      · intro x hx
        rw [hu0 x (fun h => hx ⟨⟨x, h⟩, rfl⟩), zero_mul]
      · intro n
        have e := hf n⁻¹ 1 g
        simp only [Subgroup.coe_one, mul_one, map_one, Units.val_one, Subgroup.coe_inv] at e
        rw [hu, e]
        linear_combination (-(Fintype.card N : ℂ)⁻¹ * f g) * hχ n
    · intro f hf
      funext g
      unfold conv
      rw [← Fintype.sum_of_injective (fun n : N => g * (n : G))
        (fun a b h => Subtype.ext (mul_left_cancel h))
        (fun _ => (Fintype.card N : ℂ)⁻¹ * f g)]
      · simp [hc]
      · intro x hx
        rw [hu0 (x⁻¹ * g), mul_zero]
        intro h
        exact hx ⟨⟨x⁻¹ * g, h⟩⁻¹, by simp⟩
      · intro n
        have e := hf 1 n g
        simp only [Subgroup.coe_one, one_mul, map_one, Units.val_one] at e
        have e2 : (g * (n : G))⁻¹ * g = ((n⁻¹ : N) : G) := by simp
        rw [e2, hu, e]
        linear_combination (-(Fintype.card N : ℂ)⁻¹ * f g) * hχ n
    · intro f₁ f₂ f₃
      funext g
      unfold conv
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulLeft x)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [mul_assoc]
  · intro Γ H _ _ gens S F hF k ρ
    induction hF using Algebra.adjoin_induction with
    | mem F h =>
      obtain ⟨g, f, hf, rfl⟩ := h
      exact hf (ρ g) k
    | algebraMap r => rfl
    | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
    | mul a b _ _ ha hb => simp only [Pi.mul_apply, ha, hb]
