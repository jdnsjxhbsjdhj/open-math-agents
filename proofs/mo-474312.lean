import OMAStatements.S_mo_474312

/-!
# Triple comparison automorphism over C tensor_Q B_dR and non-identity obstruction

Source: https://mathoverflow.net/questions/474312
Credit: @Kay0k1

Proof of compatibility of the triple comparison composition, exact rank-1 identity criterion
in C tensor_Q B, and the non-identity obstruction for irrational periods.
-/

open scoped TensorProduct

private lemma exists_dual_sep {C : Type} [Field C] [Algebra ℚ C] {ω : C}
    (hω : ω ∉ Set.range (algebraMap ℚ C)) :
    ∃ φ : C →ₗ[ℚ] ℚ, φ 1 = 1 ∧ φ ω = 0 := by
  have hli : LinearIndependent ℚ ![ (1 : C), ω ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (1 : C) + g 1 • ω = 0 := by
      simpa [Fin.sum_univ_two] using hg
    by_cases hg1 : g 1 = 0
    · intro i
      fin_cases i
      · simp [hg1] at hsum
        exact hsum
      · exact hg1
    · exfalso
      apply hω
      refine ⟨- (g 0 / g 1), ?_⟩
      have h1 : g 1 • ω = -(g 0 • (1 : C)) := eq_neg_of_add_eq_zero_right hsum
      have h2 : ω = (g 1)⁻¹ • (-(g 0 • (1 : C))) := by
        calc ω = (g 1)⁻¹ • (g 1 • ω) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
          _ = (g 1)⁻¹ • (-(g 0 • (1 : C))) := by rw [h1]
      rw [h2]
      have hsm : ∀ (q : ℚ) (x : C), q • x = algebraMap ℚ C q * x := Algebra.smul_def
      rw [hsm, hsm, mul_one, map_neg, map_div₀, div_eq_mul_inv, mul_neg, mul_comm,
        ← map_inv₀]
  have hsub : LinearMap.ker (0 : C →ₗ[ℚ] ℚ) = ⊤ := by simp
  let S : Submodule ℚ C := Submodule.span ℚ (Set.range ![ (1 : C), ω ])
  let bS : Module.Basis (Fin 2) ℚ S := Module.Basis.span hli
  let fS : S →ₗ[ℚ] ℚ := bS.constr ℚ ![ (1 : ℚ), 0 ]
  rcases fS.exists_extend with ⟨φ, hφ⟩
  refine ⟨φ, ?_, ?_⟩
  · have h0 : φ (bS 0 : C) = fS (bS 0) := by
      change (φ.comp S.subtype) (bS 0) = fS (bS 0)
      rw [hφ]
    have h0' : (bS 0 : C) = 1 := by
      change ((Module.Basis.span hli 0) : C) = 1
      rw [Module.Basis.span_apply]
      rfl
    rw [← h0', h0, bS.constr_basis]
    rfl
  · have h1 : φ (bS 1 : C) = fS (bS 1) := by
      change (φ.comp S.subtype) (bS 1) = fS (bS 1)
      rw [hφ]
    have h1' : (bS 1 : C) = ω := by
      change ((Module.Basis.span hli 1) : C) = ω
      rw [Module.Basis.span_apply]
      rfl
    rw [← h1', h1, bS.constr_basis]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_474312.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C B _ _ _ _ VB Vet VdR VB' Vet' VdR' _ _ _ _ _ _ _ _ _ _ _ _
      a b c a' b' c' fB fet fdR ha hb hc
    dsimp only
    intro x
    dsimp only [LinearEquiv.trans_apply]
    change LinearMap.lTensor B fdR (b (LinearEquiv.lTensor B a x)) =
      b' (LinearEquiv.lTensor B a' (LinearMap.lTensor B fB x))
    rw [hb (LinearEquiv.lTensor B a x)]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul r v =>
      change LinearMap.lTensor B fet (r ⊗ₜ[ℚ] a v) =
        (LinearEquiv.lTensor B a') (LinearMap.lTensor B fB (r ⊗ₜ[ℚ] v))
      simp [ha v]
  · intro C B _ _ _ _ _ ωinf ωp
    constructor
    · intro heq
      by_cases hrat : (ωinf : C) ∈ Set.range (algebraMap ℚ C)
      · rcases hrat with ⟨q, hq⟩
        have hqne : q ≠ 0 := by
          intro hz
          rw [hz, map_zero] at hq
          exact ωinf.ne_zero hq.symm
        let qu : ℚˣ := Units.mk0 q hqne
        refine ⟨qu, hq.symm, ?_⟩
        have hmul : (algebraMap ℚ C q) ⊗ₜ[ℚ] (ωp : B) = (1 : C) ⊗ₜ[ℚ] (1 : B) := by
          rwa [hq]
        have hsmul : (1 : C) ⊗ₜ[ℚ] (q • (ωp : B)) = (1 : C) ⊗ₜ[ℚ] (1 : B) := by
          rw [← TensorProduct.smul_tmul]
          simpa [Algebra.smul_def] using hmul
        have h1 : q • (ωp : B) = 1 := by
          have hfin : (1 : C) ≠ 0 := one_ne_zero
          have hli : LinearIndependent ℚ (fun _ : Unit => (1 : C)) :=
            Fintype.linearIndependent_iff.mpr (fun g hg i => by
              cases i
              have h0 : g () • (1 : C) = 0 := by simpa using hg
              exact (smul_eq_zero.mp h0).resolve_right hfin)
          let S : Submodule ℚ C := Submodule.span ℚ (Set.range fun _ : Unit => (1 : C))
          let bS : Module.Basis Unit ℚ S := Module.Basis.span hli
          let fS : S →ₗ[ℚ] ℚ := bS.constr ℚ (fun _ => 1)
          rcases fS.exists_extend with ⟨φ, hφ⟩
          have hφ1 : φ 1 = 1 := by
            have : φ (bS () : C) = fS (bS ()) := by
              change (φ.comp S.subtype) (bS ()) = fS (bS ())
              rw [hφ]
            have hval : (bS () : C) = 1 := by
              change ((Module.Basis.span hli ()) : C) = 1
              rw [Module.Basis.span_apply]
            rw [← hval, this, bS.constr_basis]
          let ψ : C ⊗[ℚ] B →ₗ[ℚ] B :=
            (TensorProduct.lid ℚ B).toLinearMap.comp (LinearMap.rTensor B φ)
          have := congrArg ψ hsmul
          simpa [ψ, hφ1] using this
        have h2 : (ωp : B) = q⁻¹ • (1 : B) := by
          calc (ωp : B) = q⁻¹ • (q • (ωp : B)) := by
                rw [smul_smul, inv_mul_cancel₀ hqne, one_smul]
            _ = q⁻¹ • (1 : B) := by rw [h1]
        simpa [Algebra.smul_def, qu] using h2
      · exfalso
        rcases exists_dual_sep hrat with ⟨φ, hφ1, hφω⟩
        let ψ : C ⊗[ℚ] B →ₗ[ℚ] B :=
          (TensorProduct.lid ℚ B).toLinearMap.comp (LinearMap.rTensor B φ)
        have h := congrArg ψ heq
        simp only [ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, hφω, hφ1,
          TensorProduct.zero_tmul, map_zero, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
          one_smul] at h
        exact zero_ne_one h
    · rintro ⟨q, hinf, hp⟩
      rw [hinf, hp]
      have h1 : algebraMap ℚ C (q : ℚ) = (q : ℚ) • (1 : C) := by simp [Algebra.smul_def]
      have h2 : algebraMap ℚ B ((q⁻¹ : ℚˣ) : ℚ) = (q : ℚ)⁻¹ • (1 : B) := by
        simp [Algebra.smul_def]
      rw [h1, h2, TensorProduct.smul_tmul, smul_smul,
        mul_inv_cancel₀ q.ne_zero, one_smul]
  · intro C B _ _ _ _ _ ωinf ωp hrat heq
    rcases exists_dual_sep hrat with ⟨φ, hφ1, hφω⟩
    let ψ : C ⊗[ℚ] B →ₗ[ℚ] B :=
      (TensorProduct.lid ℚ B).toLinearMap.comp (LinearMap.rTensor B φ)
    have h := congrArg ψ heq
    simp only [ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, hφω, hφ1,
      TensorProduct.zero_tmul, map_zero, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      one_smul] at h
    exact zero_ne_one h
