import OMAStatements.S_mo_264829

open OMA.S_mo_264829
open scoped TensorProduct nonZeroDivisors

namespace OMA.P_mo_264829

def tensorOne (M : Type) [AddCommGroup M] : M →ₗ[ℤ] M ⊗[ℤ] ℚ :=
  (TensorProduct.comm ℤ ℚ M).toLinearMap.comp (TensorProduct.mk ℤ ℚ M 1)

instance (M : Type) [AddCommGroup M] :
    IsLocalizedModule (nonZeroDivisors ℤ) (tensorOne M) :=
  IsLocalizedModule.of_linearEquiv (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)
    (TensorProduct.comm ℤ ℚ M)

theorem tensorOne_natural {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (a : A) :
    f.rTensor ℚ (tensorOne A a) = tensorOne B (f a) := by
  change f.rTensor ℚ (a ⊗ₜ[ℤ] (1 : ℚ)) = f a ⊗ₜ[ℤ] (1 : ℚ)
  rw [LinearMap.rTensor_tmul]

end OMA.P_mo_264829

open OMA.P_mo_264829

theorem OMA.solution : type_of% @OMA.S_mo_264829.main := by
  intro A B _ _ f hf
  constructor
  · rintro ⟨hinj, hsurj⟩
    exact ⟨fun a _ ha => hinj (ha.trans (map_zero f).symm), fun b _ => hsurj b⟩
  · rintro ⟨hker, hrange⟩
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro a ha
      have hz : tensorOne A a = tensorOne A 0 := hf.1 (by
        simp only [tensorOne_natural, ha, map_zero])
      obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ) hz
      have hs0 : (s : ℤ) • a = 0 := by
        simpa only [Submonoid.smul_def, smul_zero] using hs
      apply hker a ⟨(s : ℤ).natAbs, ?_, ?_⟩ ha
      · exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
          (Int.natAbs_eq_zero.mp h)
      · obtain h | h := Int.natAbs_eq (s : ℤ)
        · rwa [← natCast_zsmul, ← h]
        · have hp := congrArg Neg.neg h
          simp only [neg_neg] at hp
          rw [← natCast_zsmul, ← hp, neg_smul, hs0, neg_zero]
    · intro b
      apply hrange b
      let S := nonZeroDivisors ℤ
      obtain ⟨x, hx⟩ := hf.2 (tensorOne B b)
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj S (tensorOne A) x
      have he : tensorOne B ((s : ℤ) • b) = tensorOne B (f a) := by
        rw [map_smul, ← hx, ← map_smul]
        rw [← tensorOne_natural]
        exact congrArg (f.rTensor ℚ) (by simpa only [Submonoid.smul_def] using hs)
      obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) he
      let z : ℤ := (t : ℤ) * (s : ℤ)
      have hz : z ≠ 0 :=
        mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
          (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
      have hfa : f ((t : ℤ) • a) = z • b := by
        rw [map_smul, mul_smul]
        exact ht.symm
      refine ⟨z.natAbs, fun h => hz (Int.natAbs_eq_zero.mp h), ?_⟩
      obtain h | h := Int.natAbs_eq z
      · exact ⟨(t : ℤ) • a, by rwa [← natCast_zsmul, ← h]⟩
      · have hp := congrArg Neg.neg h
        simp only [neg_neg] at hp
        exact ⟨-((t : ℤ) • a), by rw [map_neg, hfa, ← natCast_zsmul, ← hp, neg_smul]⟩
