import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
(Strict Morita equivalence, McConnell-Robson 3.5 / 7.1):
If `ModuleCat.{0} A ≌ ModuleCat.{0} Rᵐᵒᵖ` for a ring `A` with `leftGlobalDim A < ⊤`,
then every left `Rᵐᵒᵖ`-module has finite projective dimension bounded by `leftGlobalDim A`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

lemma hasProjectiveDimensionLE_equivalence {A T : Type} [Ring A] [Ring T]
    (e : ModuleCat.{0} A ≌ ModuleCat.{0} T)
    (d : ℕ) (X : ModuleCat.{0} A) [HasProjectiveDimensionLE X d] :
    HasProjectiveDimensionLE (e.functor.obj X) d := by
  have : e.functor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint e.functor
  induction d generalizing X with
  | zero =>
    have hP : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    have hEP : Projective (e.functor.obj X) := e.toAdjunction.map_projective X hP
    exact projective_iff_hasProjectiveDimensionLT_one.mp hEP
  | succ d ih =>
    let C := X.projectiveShortComplex
    have hC : C.ShortExact := X.shortExact_projectiveShortComplex
    have hX₁ : HasProjectiveDimensionLE C.X₁ d :=
      (hC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    have hEX₁ : HasProjectiveDimensionLE (e.functor.obj C.X₁) d := ih C.X₁
    have hEX₂ : Projective (e.functor.obj C.X₂) :=
      e.toAdjunction.map_projective C.X₂ inferInstance
    have hEC : (C.map e.functor).ShortExact := hC.map_of_exact e.functor
    exact (hEC.hasProjectiveDimensionLT_X₃_iff d hEX₂).mpr hEX₁

lemma morita_cyclic_pd_lt_top {A T : Type} [Ring A] [Ring T]
    (e : ModuleCat.{0} A ≌ ModuleCat.{0} T) (hgd : leftGlobalDim A < ⊤) (J : Ideal T) :
    projDim T (ModuleCat.of T (T ⧸ J)) < ⊤ := by
  rcases (WithTop.ne_top_iff_exists.mp hgd.ne) with ⟨d, hd⟩
  have hgd_le : leftGlobalDim A ≤ (d : ℕ∞) := le_of_eq hd.symm
  let M : ModuleCat.{0} T := ModuleCat.of T (T ⧸ J)
  let M' : ModuleCat.{0} A := e.inverse.obj M
  have : HasProjectiveDimensionLE M' d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le A d hgd_le M'
  have : HasProjectiveDimensionLT ((e.inverse ⋙ e.functor).obj M) (d + 1) :=
    hasProjectiveDimensionLE_equivalence e d M'
  have hM : HasProjectiveDimensionLE M d :=
    hasProjectiveDimensionLT_of_iso (e.counitIso.app M) (d + 1)
  have hle : projDim T M ≤ (d : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T M d).mp hM
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top d)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro R _ _ _ hmorita J
  rcases hmorita with ⟨A, _, _, ⟨e⟩, hgd⟩
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.morita_cyclic_pd_lt_top
    e hgd J
