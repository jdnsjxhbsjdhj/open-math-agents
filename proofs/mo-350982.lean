import OMAStatements.S_mo_350982

open OMA.S_mo_350982

theorem OMA.solution : type_of% @OMA.S_mo_350982.main := by
  classical
  have rank (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
      Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  refine ⟨rank, ?_, ?_, ?_, ?_⟩
  · intro T0 T1 _ _ _ _ _ _
    rw [rank T0, rank T1]
    push_cast
    unfold vdim2
    constructor
    · ring
    · refine ⟨(Module.finrank ℂ T0 : ℤ) - (Module.finrank ℂ T1 : ℤ), ?_⟩
      ring
  · intro V _ _ _ σ hinv hconj
    let F := fixedSub σ
    have hfixed (a : F) : σ (a : V) = (a : V) := a.property
    have hI (v : V) : σ (Complex.I • v) = -(Complex.I • σ v) := by
      rw [hconj, Complex.conj_I, neg_smul]
    let f : F × F →ₗ[ℝ] V :=
      { toFun := fun p => (p.1 : V) + Complex.I • (p.2 : V)
        map_add' := by
          intro p q
          change (p.1 : V) + (q.1 : V) + Complex.I • ((p.2 : V) + (q.2 : V)) =
            ((p.1 : V) + Complex.I • (p.2 : V)) + ((q.1 : V) + Complex.I • (q.2 : V))
          rw [smul_add]
          abel
        map_smul' := by
          intro r p
          change r • (p.1 : V) + Complex.I • (r • (p.2 : V)) =
            r • ((p.1 : V) + Complex.I • (p.2 : V))
          rw [smul_add, smul_comm Complex.I r] }
    have hmul (v : V) : Complex.I • (Complex.I • v) = -v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hf : Function.Bijective f := by
      constructor
      · intro p q hpq
        change (p.1 : V) + Complex.I • (p.2 : V) =
          (q.1 : V) + Complex.I • (q.2 : V) at hpq
        have hs := congrArg σ hpq
        simp only [map_add, hI, hfixed] at hs
        have hfirst : (2 : ℝ) • (p.1 : V) = (2 : ℝ) • (q.1 : V) := by
          rw [two_smul, two_smul]
          calc
            _ = ((p.1 : V) + Complex.I • (p.2 : V)) +
                ((p.1 : V) + -(Complex.I • (p.2 : V))) := by abel
            _ = _ := by rw [hpq, hs]; abel
        have h1 : (p.1 : V) = (q.1 : V) := by
          have h := congrArg ((1 / 2 : ℝ) • ·) hfirst
          simpa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h
        rw [h1] at hpq
        have h2 := congrArg (Complex.I • ·) (add_left_cancel hpq)
        exact Prod.ext (Subtype.ext h1)
          (Subtype.ext (by simpa only [hmul, neg_inj] using h2))
      · intro v
        have ha : σ (v + σ v) = v + σ v := by rw [map_add, hinv, add_comm]
        have hb : σ (-(Complex.I • (v - σ v))) = -(Complex.I • (v - σ v)) := by
          rw [map_neg, hI, map_sub, hinv, neg_neg, ← neg_sub v (σ v), smul_neg]
        let a : F := ⟨v + σ v, ha⟩
        let b : F := ⟨-(Complex.I • (v - σ v)), hb⟩
        refine ⟨((1 / 2 : ℝ) • a, (1 / 2 : ℝ) • b), ?_⟩
        change (1 / 2 : ℝ) • (v + σ v) +
          Complex.I • ((1 / 2 : ℝ) • -(Complex.I • (v - σ v))) = v
        rw [smul_comm Complex.I, smul_neg, hmul, neg_neg, ← smul_add]
        rw [show v + σ v + (v - σ v) = v + v by abel, ← two_smul ℝ v, smul_smul]
        norm_num
    haveI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
    have hr := (LinearEquiv.ofBijective f hf).finrank_eq
    rw [Module.finrank_prod] at hr
    change Module.finrank ℝ F + Module.finrank ℝ F = Module.finrank ℝ V at hr
    have he := rank V
    change 2 * Module.finrank ℝ F = Module.finrank ℝ V ∧
      Module.finrank ℝ F = Module.finrank ℂ V
    omega
  · intro t e he
    obtain ⟨k, hk⟩ := he
    have hd : e / 2 = k := by omega
    constructor
    · rw [hd, hk]
      push_cast
      ring
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num, ⟨0, by norm_num⟩⟩
  · intro d k
    omega
