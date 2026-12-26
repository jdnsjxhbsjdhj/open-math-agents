import OMAStatements.S_mo_138533

open OMA.S_mo_138533 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_138533.main := by
  intro K G V _ _ _ _ _ I hI ρ
  have hGinv : ∀ g : G, ∀ v ∈ inertiaInvariants I ρ, ρ g v ∈ inertiaInvariants I ρ := by
    intro g v hv h hh
    have hconj : g⁻¹ * h * g ∈ I := by
      have := hI.conj_mem h hh g⁻¹
      simpa [mul_assoc] using this
    have hv' := hv (g⁻¹ * h * g) hconj
    have := congrArg (ρ g) hv'
    simpa [map_mul] using this
  refine ⟨hGinv, ?_, ?_⟩
  · intro hsimple ⟨g, hg, v, hne⟩
    rcases hsimple (inertiaInvariants I ρ) hGinv with hbot | htop
    · exact hbot
    · exfalso
      have hv : v ∈ inertiaInvariants I ρ := by rw [htop]; trivial
      exact hne (hv g hg)
  · intro F _ hbot F'
    have hsub : Subsingleton (inertiaInvariants I ρ) := by
      rw [hbot]
      infer_instance
    have hfin : Module.finrank K (inertiaInvariants I ρ) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hmonic : F'.charpoly.Monic := LinearMap.charpoly_monic F'
    have hdeg : F'.charpoly.natDegree = 0 := by
      rw [LinearMap.charpoly_natDegree, hfin]
    exact Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
