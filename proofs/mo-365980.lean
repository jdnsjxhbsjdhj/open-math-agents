import OMAStatements.S_mo_365980

theorem OMA.solution : type_of% @OMA.S_mo_365980.main := by
  intro N E G _ _ _ i p hi hp hex
  -- Mathlib's conjugation action `E →* MulAut N` of the extension, pushed to the abelianization
  let S : GroupExtension N E G := ⟨i, p, hi, hex, hp⟩
  let φ := (⟨⟨(·.abelianizationCongr), abelianizationCongr_refl⟩,
    fun a b => (abelianizationCongr_trans b a).symm⟩ :
      MulAut N →* MulAut (Abelianization N)).comp S.conjAct
  -- an automorphism with the conjugation property of `e` is `φ e`
  have key : ∀ e (σ : MulAut (Abelianization N)),
      (∀ n n', i n' = e * i n * e⁻¹ → σ (.of n) = .of n') → σ = φ e :=
    fun e σ h => MulEquiv.ext (QuotientGroup.induction_on · (h · _ S.inl_conjAct_comm))
  -- inner automorphisms act trivially on the abelianization, so `φ` descends along `p`
  exact ⟨p.liftOfSurjective hp ⟨φ, hex ▸ by
      rintro _ ⟨m, rfl⟩
      exact (key (i m) 1 fun n n' h => by simp [hi (h.trans (by simp) : _ = i (m * n * m⁻¹))]).symm⟩,
    fun e n n' h => by simp [φ, hi (S.inl_conjAct_comm.trans h.symm)],
    fun ρ hρ => p.eq_liftOfRightInverse _ _ _ _ _ (MonoidHom.ext fun e => key e _ (hρ e))⟩
