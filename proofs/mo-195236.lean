import OMAStatements.S_mo_195236
import Mathlib

namespace OMA_Helpers

theorem zpow_comb {G : Type} [Group G] {g h : G} (H : Commute g h) (a b c d x y : ℤ) :
    g ^ (a * x + b * y) * h ^ (c * x + d * y) =
      (g ^ a * h ^ c) ^ x * (g ^ b * h ^ d) ^ y := by
  have h1 : Commute (g ^ a) (h ^ c) := (H.zpow_left a).zpow_right c
  have h2 : Commute (g ^ b) (h ^ d) := (H.zpow_left b).zpow_right d
  have h3 : Commute (g ^ (b * y)) (h ^ (c * x)) := (H.zpow_left _).zpow_right _
  rw [h1.mul_zpow, h2.mul_zpow, zpow_add, zpow_add, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, mul_assoc, mul_assoc, ← mul_assoc (g ^ (b * y)), h3.eq, mul_assoc]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_195236.main := by
  intro G _ CommPair rightAct leftAct
  have R1 : ∀ p : CommPair, rightAct 1 p = p := by
    rintro ⟨⟨g, h⟩, H⟩
    apply Subtype.ext
    simp [rightAct]
  have R2 : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
      rightAct (M * N) p = rightAct N (rightAct M p) := by
    rintro M N ⟨⟨g, h⟩, H⟩
    apply Subtype.ext
    have e : ∀ i j, (M * N).1 i j = M.1 i 0 * N.1 0 j + M.1 i 1 * N.1 1 j := by
      intro i j
      change (M.1 * N.1) i j = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine Prod.ext ?_ ?_
    · change g ^ ((M * N).1 0 0) * h ^ ((M * N).1 1 0) = _
      rw [e, e]
      exact OMA_Helpers.zpow_comb H _ _ _ _ _ _
    · change g ^ ((M * N).1 0 1) * h ^ ((M * N).1 1 1) = _
      rw [e, e]
      exact OMA_Helpers.zpow_comb H _ _ _ _ _ _
  refine ⟨R1, R2, ?_, ?_, ?_⟩
  · intro p
    change rightAct (1⁻¹) p = p
    rw [inv_one]
    exact R1 p
  · intro M N p
    change rightAct (M * N)⁻¹ p = rightAct M⁻¹ (rightAct N⁻¹ p)
    rw [mul_inv_rev]
    exact R2 _ _ _
  clear_value leftAct
  intro X actX j hj isCocycle Form
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ε hε M N p x
    rw [hε M N p, hj, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _
  · intro k ε
    refine ⟨?_, ?_, ?_⟩
    · intro M p x
      simp
    · intro f hf g hg M p x
      have h1 := hf M p x
      have h2 := hg M p x
      simp only [Pi.add_apply]
      rw [h1, h2, mul_add]
    · intro c f hf M p x
      have h1 := hf M p x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1]
      ring
  · intro k1 k2 ε1 ε2 f1 f2 h1 h2 M p x
    have h1 := h1 M p x
    have h2 := h2 M p x
    dsimp only
    rw [h1, h2, zpow_add]
    simp only [Units.val_mul]
    ring
  · intro k ε u ε'
    refine ⟨fun f q => (u q.1 : ℂ) * f q, fun f q => ((u q.1)⁻¹ : ℂˣ) * f q, ?_, ?_, ?_, ?_⟩
    · intro f
      funext q
      simp
    · intro f
      funext q
      simp
    · intro f hf M p x
      have h1 := hf M p x
      have h2 : (((u p)⁻¹ : ℂˣ) : ℂ) * (u p : ℂ) = 1 := Units.inv_mul _
      dsimp only [ε']
      rw [h1]
      simp only [Units.val_mul]
      linear_combination (-(u (leftAct M p) : ℂ) * (ε M p : ℂ) * ((j M x ^ k : ℂˣ) : ℂ) * f (p, x)) * h2
    · intro f hf M p x
      have h1 := hf M p x
      have h2 : (((u (leftAct M p))⁻¹ : ℂˣ) : ℂ) * (u (leftAct M p) : ℂ) = 1 := Units.inv_mul _
      dsimp only [ε'] at h1 ⊢
      rw [h1]
      simp only [Units.val_mul]
      linear_combination ((((u p)⁻¹ : ℂˣ) : ℂ) * (ε M p : ℂ) * ((j M x ^ k : ℂˣ) : ℂ) * f (p, x)) * h2
