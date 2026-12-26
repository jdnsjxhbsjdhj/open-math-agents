import OMAStatements.S_mo_450961
import Mathlib

open OMA.S_mo_450961

theorem OMA.solution : type_of% @OMA.S_mo_450961.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exterior algebra dimension 2^{2g} = 4^g and multiplicativity
    intro g a b
    exact ⟨by rw [pow_mul]; norm_num, pow_add 2 a b⟩
  · -- (2) Associativity and diagonal identity for linear relation composition
    intro V0 V1 V2 V3 _ _ _ _ _ _ _ _ K1 K2 K3
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨v0, v3⟩
      constructor
      · rintro ⟨v2, ⟨v1, h1, h2⟩, h3⟩; exact ⟨v1, h1, v2, h2, h3⟩
      · rintro ⟨v1, h1, v2, h2, h3⟩; exact ⟨v2, ⟨v1, h1, h2⟩, h3⟩
    · ext ⟨v0, v1⟩
      constructor
      · rintro ⟨w, hw, hK⟩
        have h : v0 = w := by simpa [LinearMap.mem_graph_iff] using hw.symm
        rwa [h]
      · intro hK
        exact ⟨v0, by simp [LinearMap.mem_graph_iff], hK⟩
    · ext ⟨v0, v1⟩
      constructor
      · rintro ⟨w, hK, hw⟩
        have h : w = v1 := by simpa [LinearMap.mem_graph_iff] using hw.symm
        rwa [← h]
      · intro hK
        exact ⟨v1, hK, by simp [LinearMap.mem_graph_iff]⟩
  · -- (3) Mayer-Vietoris kernel identification ker(glueMap) = relComp K K'
    intro V0 V1 V2 A B _ _ _ _ _ _ _ _ _ _ i0 i1 j1 j2
    ext ⟨v0, v2⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, LinearMap.prod_apply,
      LinearMap.prodMap_apply, relComp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, sub_eq_zero]
    constructor
    · rintro ⟨v1, hv⟩; exact ⟨v1, (congr_arg Prod.fst hv).symm, congr_arg Prod.snd hv⟩
    · rintro ⟨v1, h1, h2⟩; exact ⟨v1, Prod.ext h1.symm h2⟩
  · -- (4) GL_k(Z) determinant is +1 or -1
    intro k P hP
    exact Int.isUnit_iff.mp hP
