import OMAReductions.R_mo_511383_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_511383 (IsLeftIntegral IsLeftCoideal)
open scoped TensorProduct

section

open MonoidAlgebra

variable {G : Type} [Group G]

theorem oma511383_integral {φ : Module.Dual ℂ ℂ[G]} (hφ : IsLeftIntegral φ) :
    ∃ c : ℂ, φ = c • (basis G ℂ).coord 1 := by
  use φ 1
  ext m
  have := congr(($(hφ (single m 1))).coeff 1).symm
  by_cases m = 1 <;> simp_all [one_def, basis]

theorem oma511383_key [Finite G] {L : Subalgebra ℂ ℂ[G]} (hL : IsLeftCoideal L) {a}
    (ha : a ∈ L) (g) (hg : a.coeff g ≠ 0) : single g⁻¹ 1 ∈ L := by
  classical
  have h1 (b : ℂ[G]) :
      TensorProduct.lid ℂ _ (((basis G ℂ).coord g).rTensor _ (Coalgebra.comul b)) =
        b.coeff g • single g 1 := by
    induction b using induction_linear <;> simp_all [basis, Finsupp.single_apply]
  obtain ⟨t, ht⟩ := hL a ha
  have h2 : a.coeff g • single g (1 : ℂ) ∈ L := by
    rw [← h1, ← ht]
    clear ht
    induction t using TensorProduct.induction_on <;> simp_all [L.smul_mem, add_mem]
  simpa [pow_sub g (n := 1) (orderOf_pos g), hg] using
    L.pow_mem (L.smul_mem h2 (a.coeff g)⁻¹) (orderOf g - 1)

theorem OMA.solution : OMA.R_mo_511383_R1.H1 := by
  intro G _ _ φ hφ hI L K hL hK x hx hz
  obtain ⟨c, rfl⟩ := oma511383_integral hI
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  simp [basis] at *
  ext g
  have := fun h => hz _ (oma511383_key hL ha g h) _ K.zero_mem
  have := fun h => hz _ L.zero_mem _ (oma511383_key hK hb g h)
  by_contra
  simp_all

end
