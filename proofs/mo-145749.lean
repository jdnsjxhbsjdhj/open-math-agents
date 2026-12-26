import OMAStatements.S_mo_145749
import Mathlib

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OMA_Helpers

lemma tmul_inv_natCast (R : Type) [Ring R] (n : ℕ) (hn : 0 < n) :
    ((n : ℚ)⁻¹ ⊗ₜ[ℤ] (n : R) : ℚ ⊗[ℤ] R) = 1 := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : R) = (n : ℤ) • (1 : R) := by simp
  rw [h1, ← TensorProduct.smul_tmul]
  have h2 : (n : ℤ) • (n : ℚ)⁻¹ = 1 := by
    simp [h0]
  rw [h2]
  rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_145749.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H₁ H₂ _ _ φ hφ
    exact (LinearEquiv.lTensor ℚ (LinearEquiv.ofBijective φ.toIntLinearMap hφ)).bijective
  · intro R _ f g n hn hfg hgf
    constructor
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hfg]
      exact OMA_Helpers.tmul_inv_natCast R n hn
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hgf]
      exact OMA_Helpers.tmul_inv_natCast R n hn
  · intro B _ _ _ _ hK hC P hP
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h X e hX he
      have hs : kernel.ι (𝟙 X - e) ≫ e = kernel.ι (𝟙 X - e) := by
        have := kernel.condition (𝟙 X - e)
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at this
        exact this.symm
      refine ⟨kernel (𝟙 X - e), kernel.ι _, kernel.lift _ e (by simp [he]), h _ hX hX, ?_, ?_⟩
      · rw [← cancel_mono (kernel.ι (𝟙 X - e))]
        simp [hs]
      · simp
    · intro h X Y f hX _
      obtain ⟨⟨r, hr⟩⟩ := hK f
      obtain ⟨K, s, t, hPK, hst, hts⟩ := h (r ≫ kernel.ι f) hX (by
        rw [Category.assoc, reassoc_of% hr])
      refine hP ⟨s ≫ r, kernel.ι f ≫ t, ?_, ?_⟩ hPK
      · calc (s ≫ r) ≫ kernel.ι f ≫ t = s ≫ (r ≫ kernel.ι f) ≫ t := by simp
          _ = (s ≫ t) ≫ (s ≫ t) := by rw [← hts]; simp
          _ = 𝟙 K := by rw [hst, Category.comp_id]
      · calc (kernel.ι f ≫ t) ≫ s ≫ r = kernel.ι f ≫ (t ≫ s) ≫ r := by simp
          _ = (kernel.ι f ≫ r) ≫ (kernel.ι f ≫ r) := by rw [hts]; simp
          _ = 𝟙 _ := by rw [hr, Category.comp_id]
    · intro h X e hX he
      have hs : e ≫ cokernel.π (𝟙 X - e) = cokernel.π (𝟙 X - e) := by
        have := cokernel.condition (𝟙 X - e)
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at this
        exact this.symm
      refine ⟨cokernel (𝟙 X - e), cokernel.desc _ e (by simp [he]), cokernel.π _,
        h _ hX hX, ?_, ?_⟩
      · rw [← cancel_epi (cokernel.π (𝟙 X - e))]
        simp [hs]
      · simp
    · intro h X Y f _ hY
      obtain ⟨⟨r, hr⟩⟩ := hC f
      obtain ⟨K, s, t, hPK, hst, hts⟩ := h (cokernel.π f ≫ r) hY (by
        rw [Category.assoc, reassoc_of% hr])
      refine hP ⟨s ≫ cokernel.π f, r ≫ t, ?_, ?_⟩ hPK
      · calc (s ≫ cokernel.π f) ≫ r ≫ t = s ≫ (cokernel.π f ≫ r) ≫ t := by simp
          _ = (s ≫ t) ≫ (s ≫ t) := by rw [← hts]; simp
          _ = 𝟙 K := by rw [hst, Category.comp_id]
      · calc (r ≫ t) ≫ s ≫ cokernel.π f = r ≫ (t ≫ s) ≫ cokernel.π f := by simp
          _ = (r ≫ cokernel.π f) ≫ (r ≫ cokernel.π f) := by rw [hts]; simp
          _ = 𝟙 _ := by rw [hr, Category.comp_id]
