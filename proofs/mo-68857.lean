import OMAStatements.S_mo_68857

open OMA.S_mo_68857

theorem OMA.solution : type_of% @OMA.S_mo_68857.main := by
  refine ⟨?_, ?_⟩
  · intro G V0 V1 V2 _ _ _ _ _ _ _ _ _ _ _ ρ0 ρ1 ρ2
    have key : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V),
        (Fintype.card G : ℂ) * (Module.finrank ℂ ρ.invariants : ℂ)
          = ∑ g : G, LinearMap.trace ℂ V (ρ g) := by
      intro V _ _ _ ρ
      have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hc
      have h := (ρ.isProj_averageMap).trace
      rw [← h]
      unfold Representation.averageMap GroupAlgebra.average
      rw [map_smul, map_sum, map_smul, map_sum, smul_eq_mul, ← mul_assoc, mul_invOf_self, one_mul]
      exact Finset.sum_congr rfl (fun g _ => by rw [Representation.asAlgebraHom_of])
    unfold chiInv lef
    push_cast
    rw [mul_add, mul_sub, key V0 ρ0, key V1 ρ1, key V2 ρ2,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · intro n hn G ρ0 ρ
    have h0 : ρ0.invariants = ⊤ := by
      refine eq_top_iff.2 (fun v _ g => ?_)
      simp [ρ0]
    have hz : ∀ W : Submodule ℂ (Fin 0 → ℂ), Module.finrank ℂ W = 0 := by
      intro W
      have := Submodule.finrank_le W
      simpa using this
    have hchi : chiInv ρ0 ρ ρ = 1 := by
      unfold chiInv
      rw [h0, finrank_top, Module.finrank_self, hz]
      simp
    refine ⟨hchi, by simp, ?_⟩
    rw [hchi]
    omega
