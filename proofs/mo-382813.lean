import OMAStatements.S_mo_382813
import Mathlib

open OMA.S_mo_382813 unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_382813.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F _ _ _
    let toB : C(B × F, B) := ⟨Prod.fst, continuous_fst⟩
    let ofB : C(B, B × F) := ⟨fun b => (b, 0), continuous_id.prodMk continuous_const⟩
    refine ⟨{
      toFun := toB
      invFun := ofB
      left_inv :=
        ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) • p.2.2)
           continuous_toFun :=
             (continuous_fst.comp continuous_snd).prodMk
               ((continuous_subtype_val.comp continuous_fst).smul
                 (continuous_snd.comp continuous_snd))
           map_zero_left := fun p => by
             dsimp [ofB, toB]; ext <;> simp
           map_one_left := fun p => by
             dsimp [ofB, toB]; ext <;> simp }⟩
      right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id B)
    }⟩
  · intro B F _ _ _ x y
    let toBP : C(FiberPath B F x y, BasePath B x y) :=
      ⟨fun γ => ⟨⟨fun s => (γ.1 s).1, continuous_fst.comp γ.1.continuous⟩, γ.2.1, γ.2.2⟩,
       Continuous.subtype_mk
         (ContinuousMap.continuous_postcomp ⟨Prod.fst, continuous_fst⟩ |>.comp continuous_subtype_val)
         _⟩
    let ofBP : C(BasePath B x y, FiberPath B F x y) :=
      ⟨fun α => ⟨⟨fun s => (α.1 s, (0 : F)), α.1.continuous.prodMk continuous_const⟩, α.2.1, α.2.2⟩,
       Continuous.subtype_mk
         (ContinuousMap.continuous_postcomp
           ⟨fun b => (b, (0 : F)), continuous_id.prodMk continuous_const⟩
           |>.comp continuous_subtype_val)
         _⟩
    have hcont : Continuous (fun p : I × FiberPath B F x y =>
        (⟨fun s => ((p.2.1 s).1, (p.1 : ℝ) • (p.2.1 s).2),
          (continuous_fst.comp p.2.1.continuous).prodMk
            (continuous_const.smul (continuous_snd.comp p.2.1.continuous))⟩ : C(I, B × F))) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_fst.comp (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul
            (continuous_snd.comp (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))))
    refine ⟨{
      toFun := toBP
      invFun := ofBP
      left_inv :=
        ⟨{ toFun := fun p =>
             ⟨⟨fun s => ((p.2.1 s).1, (p.1 : ℝ) • (p.2.1 s).2),
               (continuous_fst.comp p.2.1.continuous).prodMk
                 (continuous_const.smul (continuous_snd.comp p.2.1.continuous))⟩,
              p.2.2.1, p.2.2.2⟩
           continuous_toFun := Continuous.subtype_mk hcont _
           map_zero_left := fun γ => by
             apply Subtype.ext; apply ContinuousMap.ext; intro s
             dsimp [ofBP, toBP]; ext <;> simp
           map_one_left := fun γ => by
             apply Subtype.ext; apply ContinuousMap.ext; intro s
             dsimp [ofBP, toBP]; ext <;> simp }⟩
      right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id (BasePath B x y))
    }⟩
  · intro B F _ _ _ x y
    let toP : C(Path ((x, (0 : F)) : B × F) (y, (0 : F)), Path x y) :=
      ⟨fun γ => γ.map continuous_fst,
       continuous_induced_rng.mpr
         (ContinuousMap.continuous_of_continuous_uncurry
           (fun γ : Path ((x, (0 : F)) : B × F) (y, (0 : F)) => (γ.map continuous_fst).toContinuousMap)
           (continuous_fst.comp (((continuous_induced_dom : Continuous fun γ : Path ((x, (0 : F)) : B × F) (y, (0 : F)) => γ.toContinuousMap).comp continuous_fst).eval continuous_snd)))⟩
    let ofP : C(Path x y, Path ((x, (0 : F)) : B × F) (y, (0 : F))) :=
      ⟨fun α => α.map (continuous_id.prodMk continuous_const),
       continuous_induced_rng.mpr
         (ContinuousMap.continuous_of_continuous_uncurry
           (fun α : Path x y => (α.map (continuous_id.prodMk continuous_const)).toContinuousMap)
           ((((continuous_induced_dom : Continuous fun α : Path x y => α.toContinuousMap).comp continuous_fst).eval continuous_snd).prodMk
             (continuous_const (y := (0 : F)))))⟩
    have hcont : Continuous (fun p : I × Path ((x, (0 : F)) : B × F) (y, (0 : F)) =>
        (⟨fun s => ((p.2 s).1, (p.1 : ℝ) • (p.2 s).2),
          (continuous_fst.comp p.2.continuous).prodMk
            (continuous_const.smul (continuous_snd.comp p.2.continuous))⟩ : C(I, B × F))) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_fst.comp (((continuous_induced_dom : Continuous fun γ : Path ((x, (0 : F)) : B × F) (y, (0 : F)) => γ.toContinuousMap).comp (continuous_snd.comp continuous_fst)).eval continuous_snd)).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul
            (continuous_snd.comp (((continuous_induced_dom : Continuous fun γ : Path ((x, (0 : F)) : B × F) (y, (0 : F)) => γ.toContinuousMap).comp (continuous_snd.comp continuous_fst)).eval continuous_snd))))
    refine ⟨{
      toFun := toP
      invFun := ofP
      left_inv :=
        ⟨{ toFun := fun p =>
             { toFun := fun s => ((p.2 s).1, (p.1 : ℝ) • (p.2 s).2)
               continuous_toFun :=
                 (continuous_fst.comp p.2.continuous).prodMk
                   (continuous_const.smul (continuous_snd.comp p.2.continuous))
               source' := by
                 have hs := p.2.source
                 simp [hs]
               target' := by
                 have ht := p.2.target
                 simp [ht] }
           continuous_toFun := continuous_induced_rng.mpr hcont
           map_zero_left := fun γ => by
             ext s <;> simp [ofP, toP]
           map_one_left := fun γ => by
             ext s <;> simp [ofP, toP] }⟩
      right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id (Path x y))
    }⟩
  · intro B F _ _ _ x y
    let toBP : C(FiberPath B F x y, BasePath B x y) :=
      ⟨fun γ => ⟨⟨fun s => (γ.1 s).1, continuous_fst.comp γ.1.continuous⟩, γ.2.1, γ.2.2⟩,
       Continuous.subtype_mk
         (ContinuousMap.continuous_postcomp ⟨Prod.fst, continuous_fst⟩ |>.comp continuous_subtype_val)
         _⟩
    let ofBP : C(BasePath B x y, FiberPath B F x y) :=
      ⟨fun α => ⟨⟨fun s => (α.1 s, (0 : F)), α.1.continuous.prodMk continuous_const⟩, α.2.1, α.2.2⟩,
       Continuous.subtype_mk
         (ContinuousMap.continuous_postcomp
           ⟨fun b => (b, (0 : F)), continuous_id.prodMk continuous_const⟩
           |>.comp continuous_subtype_val)
         _⟩
    have hcont : Continuous (fun p : I × FiberPath B F x y =>
        (⟨fun s => ((p.2.1 s).1, (p.1 : ℝ) • (p.2.1 s).2),
          (continuous_fst.comp p.2.1.continuous).prodMk
            (continuous_const.smul (continuous_snd.comp p.2.1.continuous))⟩ : C(I, B × F))) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_fst.comp (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul
            (continuous_snd.comp (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))))
    let hl : (ofBP.comp toBP).Homotopy (ContinuousMap.id (FiberPath B F x y)) :=
      { toFun := fun p =>
          ⟨⟨fun s => ((p.2.1 s).1, (p.1 : ℝ) • (p.2.1 s).2),
            (continuous_fst.comp p.2.1.continuous).prodMk
              (continuous_const.smul (continuous_snd.comp p.2.1.continuous))⟩,
           p.2.2.1, p.2.2.2⟩
        continuous_toFun := Continuous.subtype_mk hcont _
        map_zero_left := fun γ => by
          apply Subtype.ext; apply ContinuousMap.ext; intro s
          dsimp [ofBP, toBP]; ext <;> simp
        map_one_left := fun γ => by
          apply Subtype.ext; apply ContinuousMap.ext; intro s
          dsimp [ofBP, toBP]; ext <;> simp }
    have hinv_join : ∀ γ : FiberPath B F x y, Joined (ofBP (toBP γ)) γ := by
      intro γ
      refine ⟨{
        toFun := fun t => hl (t, γ)
        continuous_toFun := hl.continuous.comp (continuous_id.prodMk continuous_const)
        source' := hl.map_zero_left γ
        target' := hl.map_one_left γ }⟩
    exact ⟨{
      toFun := Quotient.map' toBP (fun _ _ ⟨p⟩ => ⟨p.map toBP.continuous⟩)
      invFun := Quotient.map' ofBP (fun _ _ ⟨p⟩ => ⟨p.map ofBP.continuous⟩)
      left_inv := fun q => Quotient.inductionOn' q (fun γ => Quotient.sound' (hinv_join γ))
      right_inv := fun q => Quotient.inductionOn' q (fun α => by
        have : toBP (ofBP α) = α := rfl
        exact congrArg Quotient.mk'' this)
    }⟩
