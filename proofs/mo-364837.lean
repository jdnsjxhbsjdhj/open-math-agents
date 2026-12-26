import OMAStatements.S_mo_364837
import Mathlib

open OMA.S_mo_364837

theorem OMA.solution : type_of% @OMA.S_mo_364837.main := by
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · -- (1) Chern-Pontryagin relations
    intro c1 c2; dsimp only
    exact ⟨by ring, fun h => by subst h; ring⟩
  · -- (2) SO(3) quantization Z/4, Z/2 (spin), Z (SU(2) lift)
    intro p1
    refine ⟨⟨p1, rfl⟩, ?_, ?_⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  · -- (3) Even lattice Pontryagin square parity
    intro p1 q ⟨k, hk⟩ hmod
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨t, ht⟩ := hmod
    exact ⟨k - 2 * t, by linarith⟩
  · -- (4) Yang-Mills BPS inequality and (anti-)self-duality equality
    intro m F starF hnorm
    have hdot_sq : ∀ u v : Fin m → ℝ, (u - v) ⬝ᵥ (u - v) =
        u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := fun u v => by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]; ring
    have hdot_add : ∀ u v : Fin m → ℝ, (u + v) ⬝ᵥ (u + v) =
        u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := fun u v => by
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
    have hnn : ∀ u : Fin m → ℝ, 0 ≤ u ⬝ᵥ u := fun u =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hzero : ∀ u : Fin m → ℝ, u ⬝ᵥ u = 0 ↔ u = 0 := fun u => by
      constructor
      · intro h0
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp h0
          i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      · intro h0; subst h0; simp
    have hsub_eq := hdot_sq F starF
    have hadd_eq := hdot_add F starF
    rw [hnorm] at hsub_eq hadd_eq
    refine ⟨abs_le.mpr ⟨by linarith [hnn (F + starF)], by linarith [hnn (F - starF)]⟩, ?_, ?_⟩
    · constructor
      · intro heq
        have : (F - starF) ⬝ᵥ (F - starF) = 0 := by linarith
        exact sub_eq_zero.mp ((hzero _).mp this)
      · intro heq; subst heq; linarith
    · constructor
      · intro heq
        have : (F + starF) ⬝ᵥ (F + starF) = 0 := by linarith
        exact eq_neg_of_add_eq_zero_left ((hzero _).mp this)
      · intro heq; subst heq
        simp only [neg_dotProduct, dotProduct_neg, neg_neg] at hnorm ⊢
