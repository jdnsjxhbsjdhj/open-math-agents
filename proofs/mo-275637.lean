import OMAStatements.S_mo_275637

open IsLocalRing Module

theorem OMA.solution : type_of% @OMA.S_mo_275637.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ _ _
    have : Fintype G := Fintype.ofFinite G
    have : Fintype X := Fintype.ofFinite X
    classical
    have hG : (Nat.card G : ℚ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    have hs : ∀ o : MulAction.orbitRel.Quotient G X,
        (1 : ℚ) / Nat.card (MulAction.stabilizer G o.out) =
          Nat.card (MulAction.orbit G o.out) / Nat.card G := by
      intro o
      have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G o.out)
      rw [Nat.card_prod] at h
      have hS : (Nat.card (MulAction.stabilizer G o.out) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.card_pos.ne'
      rw [div_eq_div_iff hS hG, one_mul]
      exact_mod_cast h.symm
    rw [Finset.sum_congr rfl fun o _ => hs o, ← Finset.sum_div]
    congr 1
    have h := Nat.card_congr (MulAction.selfEquivSigmaOrbits G X)
    rw [Nat.card_sigma] at h
    exact_mod_cast h.symm
  · intro K V W _ _ _ _ _ _ _ _ d
    have hq : (Nat.card K : ℚ) ≠ 0 := by
      have : Nonempty K := ⟨0⟩
      exact_mod_cast Nat.card_pos.ne'
    have : Finite V := Module.finite_of_finite K
    have : Finite W := Module.finite_of_finite K
    rw [Module.natCard_eq_pow_finrank (K := K) (V := V), Module.natCard_eq_pow_finrank (K := K) (V := W)]
    have a := LinearMap.finrank_range_add_finrank_ker d
    have b := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
    have e : ((finrank K (W ⧸ LinearMap.range d) : ℤ) - finrank K (LinearMap.ker d)) =
        (finrank K W : ℤ) - (finrank K V : ℤ) := by omega
    rw [e, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
    push_cast
    rfl
  · intro P _ _ _ J hJ h1 h2 hP hJ2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hP]
      refine le_trans (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
        (by rw [ringJacobson_eq_maximalIdeal]; exact hJ)) (add_le_add le_rfl ?_)
      exact_mod_cast hJ2
    · rw [← hP]
      exact ringKrullDim_quotient_le J
    · rintro rfl
      rw [← hP]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot P)
