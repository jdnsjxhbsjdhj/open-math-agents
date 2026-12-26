import OMAStatements.S_mo_370841
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_370841

theorem OMA.solution : type_of% @OMA.S_mo_370841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ SF OF adj H₁ H₂ K₁ K₂ ⟨e₁⟩ ⟨e₂⟩
    have hy : SF.op ⋙ yoneda.obj K₁ ≅ yoneda.obj (OF.obj K₁) :=
      NatIso.ofComponents (fun X => (adj.homEquiv (unop X) K₁).toIso) (fun {X Y} f => by
        ext g
        exact adj.homEquiv_naturality_left f.unop g)
    have h1 : SF.op ⋙ yoneda.obj K₁ ≅ SF.op ⋙ H₁ := Functor.isoWhiskerLeft SF.op e₁
    constructor
    · rintro ⟨hsusp⟩
      have hcomp : yoneda.obj (OF.obj K₁) ≅ yoneda.obj K₂ :=
        hy.symm ≪≫ h1 ≪≫ hsusp ≪≫ e₂.symm
      exact ⟨yoneda.preimageIso hcomp⟩
    · rintro ⟨hiso⟩
      exact ⟨h1.symm ≪≫ hy ≪≫ yoneda.mapIso hiso ≪≫ e₂⟩
  · intro C _ _ SF OF adj X Y
    have : PreservesLimitsOfSize OF := adj.rightAdjoint_preservesLimits
    exact ⟨PreservesLimitPair.iso OF X Y⟩
  · intro X Y _ _ x₀ y₀
    let mkPair : Path x₀ x₀ × Path y₀ y₀ → Path (x₀, y₀) (x₀, y₀) := fun ⟨p, q⟩ =>
      { toFun := fun t => (p t, q t)
        continuous_toFun := p.continuous.prodMk q.continuous
        source' := Prod.ext p.source q.source
        target' := Prod.ext p.target q.target }
    refine ⟨{
      toFun := fun p => (p.map continuous_fst, p.map continuous_snd)
      invFun := mkPair
      left_inv := fun p => by ext t <;> rfl
      right_inv := fun ⟨p, q⟩ => by apply Prod.ext <;> ext t <;> rfl
      continuous_toFun := by
        apply Continuous.prodMk
        · exact continuous_induced_rng.mpr
            ((ContinuousMap.continuous_postcomp ⟨Prod.fst, continuous_fst⟩).comp continuous_induced_dom)
        · exact continuous_induced_rng.mpr
            ((ContinuousMap.continuous_postcomp ⟨Prod.snd, continuous_snd⟩).comp continuous_induced_dom)
      continuous_invFun := by
        refine continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
        refine Continuous.prodMk ?_ ?_
        · exact continuous_eval.comp
            (((continuous_induced_dom.comp (continuous_fst.comp continuous_fst) :
                Continuous fun z : (Path x₀ x₀ × Path y₀ y₀) × unitInterval =>
                  z.1.1.toContinuousMap)).prodMk continuous_snd)
        · exact continuous_eval.comp
            (((continuous_induced_dom.comp (continuous_snd.comp continuous_fst) :
                Continuous fun z : (Path x₀ x₀ × Path y₀ y₀) × unitInterval =>
                  z.1.2.toContinuousMap)).prodMk continuous_snd) }⟩
  · intro X _ x₀ γ₁ γ₂ γ₃
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Path.Homotopy.transAssoc γ₁ γ₂ γ₃⟩
    · exact ⟨Path.Homotopy.reflTrans γ₁⟩
    · exact ⟨Path.Homotopy.transRefl γ₁⟩
    · exact Path.Homotopic.trans_symm γ₁
    · exact Path.Homotopic.symm_trans γ₁
