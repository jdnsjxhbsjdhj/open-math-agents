import OMAStatements.S_mo_254151
import Mathlib

namespace OMA.P_mo_254151

open OMA.S_mo_254151

end OMA.P_mo_254151

open OMA.P_mo_254151 OMA.S_mo_254151 in
theorem OMA.solution : type_of% @OMA.S_mo_254151.main := by
  intro H _ x₁ x₂ y₁ y₂ A _ a₁ a₂ b₁ b₂ σ G _ p q r s
  have hmul_eq : ∀ u v : Wreath2 H,
      u * v = if u.swap then ⟨u.fst * v.snd, u.snd * v.fst, !v.swap⟩
        else ⟨u.fst * v.fst, u.snd * v.snd, v.swap⟩ := fun _ _ => rfl
  have hinv_eq : ∀ u : Wreath2 H,
      u⁻¹ = if u.swap then ⟨u.snd⁻¹, u.fst⁻¹, true⟩
        else ⟨u.fst⁻¹, u.snd⁻¹, false⟩ := fun _ => rfl
  have hone_eq : (1 : Wreath2 H) = ⟨1, 1, false⟩ := rfl
  have hR2 : ∀ x : H,
      (sigW H)⁻¹ * emb1 x * (sigW H)⁻¹ * emb1 x =
        emb1 x * (sigW H)⁻¹ * emb1 x * (sigW H)⁻¹ := fun x => by
    simp [sigW, emb1, hmul_eq, hinv_eq]
  have hR3 : ∀ x y : H,
      (sigW H)⁻¹ * emb1 x * sigW H * emb1 y =
        emb1 y * (sigW H)⁻¹ * emb1 x * sigW H := fun x y => by
    simp [sigW, emb1, hmul_eq, hinv_eq]
  have hR4 : ∀ x y : H,
      (sigW H)⁻¹ * emb1 x * (sigW H)⁻¹ * emb1 y =
        emb1 y * (sigW H)⁻¹ * emb1 x * sigW H := fun x y => by
    simp [sigW, emb1, hmul_eq, hinv_eq]
  have ht2 : (sigW H) ^ 2 = 1 := by
    rw [sq]; simp [sigW, hmul_eq, hone_eq]
  refine ⟨⟨hR2 x₁, hR2 x₂, hR2 y₁, hR2 y₂, hR3 x₁ x₂, hR3 y₁ y₂, hR3 x₁ y₂, hR3 y₁ x₂,
      hR4 x₁ y₁, hR4 x₂ y₂, ht2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [ht2]
    have hgc : ∀ x y : H, gcomm (emb1 x) (emb1 y) = emb1 (gcomm x y) := fun x y => by
      simp [gcomm, emb1, hmul_eq, hinv_eq]
    have hm : ∀ x y : H, emb1 x * emb1 y = emb1 (x * y) := fun x y => by
      simp [emb1, hmul_eq]
    rw [hgc, hgc, hm]
    simp [emb1, hone_eq]
  · refine ⟨by decide, ?_, ?_⟩
    · intro h
      have h1 : gcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) = 1 := by
        have := congrArg Wreath2.fst h
        simpa [gcomm, emb1, show ∀ u v : Wreath2 (Equiv.Perm (Fin 3)), u * v = mulW u v from fun _ _ => rfl,
          show ∀ u : Wreath2 (Equiv.Perm (Fin 3)), u⁻¹ = invW u from fun _ => rfl,
          show (1 : Wreath2 (Equiv.Perm (Fin 3))) = oneW from rfl, mulW, invW, oneW] using this
      exact (by decide : gcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) ≠ 1) h1
    · intro h
      have h1 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := by
        have := congrArg Wreath2.fst h
        simpa [sigW, emb1, show ∀ u v : Wreath2 (Equiv.Perm (Fin 3)), u * v = mulW u v from fun _ _ => rfl,
          mulW] using this
      exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) h1
  · constructor
    · intro h
      have h1 : (σ⁻¹) ^ 2 = 1 := by
        have h' : a₁ * b₁ * (σ⁻¹) ^ 2 = a₁ * b₁ * 1 := by
          calc a₁ * b₁ * (σ⁻¹) ^ 2 = σ⁻¹ * a₁ * σ⁻¹ * b₁ := by rw [sq]; ac_rfl
            _ = b₁ * σ⁻¹ * a₁ * σ := h
            _ = a₁ * b₁ * 1 := by simp [mul_comm, mul_left_comm, mul_assoc]
        exact mul_left_cancel h'
      rw [inv_pow] at h1
      exact inv_eq_one.mp h1
    · intro h
      calc σ⁻¹ * a₁ * σ⁻¹ * b₁ = a₁ * b₁ * (σ ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; ac_rfl
        _ = a₁ * b₁ * 1 := by rw [h, inv_one]
        _ = b₁ * σ⁻¹ * a₁ * σ := by simp [mul_comm, mul_left_comm, mul_assoc]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · calc σ⁻¹ * a₁ * σ⁻¹ * a₁ = a₁ * a₁ * (σ ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; ac_rfl
        _ = a₁ * σ⁻¹ * a₁ * σ⁻¹ := by rw [sq, mul_inv_rev]; ac_rfl
    · simp [mul_comm, mul_left_comm, mul_assoc]
    · simp [mul_comm, mul_left_comm, mul_assoc]
  · constructor
    · intro h
      calc p⁻¹ * q⁻¹ * r⁻¹ * s⁻¹ * p * q * r * s
          = (p * q * r * s)⁻¹ * (p * q * r * s * p⁻¹ * q⁻¹ * r⁻¹ * s⁻¹) * (p * q * r * s) := by
              group
        _ = (p * q * r * s)⁻¹ * 1 * (p * q * r * s) := by rw [h]
        _ = 1 := by group
    · intro h
      calc p * q * r * s * p⁻¹ * q⁻¹ * r⁻¹ * s⁻¹
          = (p * q * r * s) * (p⁻¹ * q⁻¹ * r⁻¹ * s⁻¹ * p * q * r * s) * (p * q * r * s)⁻¹ := by
              group
        _ = (p * q * r * s) * 1 * (p * q * r * s)⁻¹ := by rw [h]
        _ = 1 := by group
