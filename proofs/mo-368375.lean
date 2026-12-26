import OMAStatements.S_mo_368375

open OMA.S_mo_368375

theorem OMA.solution : type_of% @OMA.S_mo_368375.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G Q _ _ N _ ρ
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      ext g
      change ψ (QuotientGroup.mk g) = 1 ↔ g ∈ N
      rw [← ψ.map_one, hψ.eq_iff, QuotientGroup.eq_one_iff]
    · intro h
      subst N
      refine ⟨(ρ.range.subtype).comp (QuotientGroup.quotientKerEquivRange ρ).toMonoidHom, ?_, ?_⟩
      · exact Subtype.val_injective.comp (QuotientGroup.quotientKerEquivRange ρ).injective
      · ext g
        rfl
  · intro G Q₁ Q₂ _ _ _ ρ₁ ρ₂ h
    exact ⟨(QuotientGroup.quotientKerEquivRange ρ₁).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange ρ₂))⟩
  · intro m h hh
    have hm : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    constructor
    · exact Finset.sum_eq_single_of_mem m hm (fun i _ hi => by simp [hh i hi])
    · calc
        _ = ((m : ℤ) - (m : ℤ)) * (h m : ℤ) :=
          Finset.sum_eq_single_of_mem m hm (fun i _ hi => by simp [hh i hi])
        _ = 0 := by simp
