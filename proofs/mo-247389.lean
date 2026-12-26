import OMAStatements.S_mo_247389

open OMA.S_mo_247389 IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hI : thick R n ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        (Ideal.pow_le_self (Nat.succ_ne_zero n))
    have : Nontrivial (R ⧸ thick R n) := Ideal.Quotient.nontrivial_iff.mpr hI
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (thick R n))
      Ideal.Quotient.mk_surjective
    have := isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (thick R n))
      Ideal.Quotient.mk_surjective
    refine ⟨(isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr ?_, inferInstance⟩
    refine ⟨n + 1, ?_⟩
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (thick R n))
      Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.zero_eq_bot,
      Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  · intro A _ _ _
    obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
    exact ⟨n, by rw [thick, pow_succ, hn, zero_mul, Ideal.zero_eq_bot]⟩
  · intro A _ _ _ n hn f
    constructor
    · intro hf
      have hk : thick R n ≤ RingHom.ker f := by
        rw [← Ideal.map_eq_bot_iff_le_ker, thick, Ideal.map_pow]
        exact le_bot_iff.mp ((Ideal.pow_right_mono hf _).trans hn.le)
      refine ⟨Ideal.Quotient.liftₐ _ f (fun a ha => show f a = 0 from hk ha), ?_, ?_⟩
      · exact Ideal.Quotient.liftₐ_comp _ _ _
      · intro g hg
        apply Ideal.Quotient.algHom_ext k
        rw [hg]
        exact (Ideal.Quotient.liftₐ_comp _ _ _).symm
    · rintro ⟨g, rfl, _⟩
      let f := g.comp (Ideal.Quotient.mkₐ k (thick R n))
      have hk : thick R n ≤ RingHom.ker f := by
        intro x hx
        change g (Ideal.Quotient.mk _ x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      rw [← Ideal.map_eq_bot_iff_le_ker, thick, Ideal.map_pow] at hk
      apply le_maximalIdeal
      intro ht
      change Ideal.map f (maximalIdeal R) = ⊤ at ht
      rw [ht, Ideal.top_pow] at hk
      exact top_ne_bot hk
  · intros
    rfl
