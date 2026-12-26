import OMAStatements.S_mo_341814

namespace OMA.S_mo_341814


lemma realStructure (L : LineBundleData ℂ) : HasRealStructure L := by
  refine ⟨⟨L.aWeight, L.bWeight, 1, L.aPower, L.bPower, L.equivariant⟩, L.transition, 1, 0, 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [complexify]
  · simp [complexify]
  · simp [complexify]
  · simp [complexify]
  · simp [complexify]

theorem main_proof :
    (∀ L : LineBundleData ℂ, HasRealStructure L) ∧ HasRealStructure hodgeLine :=
  ⟨realStructure, realStructure _⟩

end OMA.S_mo_341814

theorem OMA.solution : type_of% @OMA.S_mo_341814.main := OMA.S_mo_341814.main_proof
