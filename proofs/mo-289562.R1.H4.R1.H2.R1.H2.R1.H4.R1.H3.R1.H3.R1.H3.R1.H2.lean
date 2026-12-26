import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2`
(Silver 1967 / Hirata-Sugano 1966 / McConnell-Robson Theorems 7.4.3 and 7.5.6):
If `f : A →+* T` is a ring homomorphism whose restriction-of-scalars functor admits an exact left
adjoint `E` (representing `T ⊗_A -` with `T` flat as a right `A`-module), and every left `T`-module
`M` is a retract of `E (M|_A)`, then `leftGlobalDim T ≤ leftGlobalDim A`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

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

lemma restrictScalars_preservesEpimorphisms {A T : Type} [Ring A] [Ring T] (f : A →+* T) :
    (ModuleCat.restrictScalars.{0} f).PreservesEpimorphisms where
  preserves {X Y} g hg := by
    rw [ModuleCat.epi_iff_surjective] at hg ⊢
    exact hg

lemma hasProjectiveDimensionLE_map {A T : Type} [Ring A] [Ring T] (f : A →+* T)
    (E : ModuleCat.{0} A ⥤ ModuleCat.{0} T) [E.PreservesZeroMorphisms]
    (adj : E ⊣ ModuleCat.restrictScalars.{0} f)
    (hexact : ∀ C : ShortComplex (ModuleCat.{0} A), C.ShortExact → (C.map E).ShortExact)
    (d : ℕ) (X : ModuleCat.{0} A) [HasProjectiveDimensionLE X d] :
    HasProjectiveDimensionLE (E.obj X) d := by
  have : (ModuleCat.restrictScalars.{0} f).PreservesEpimorphisms :=
    restrictScalars_preservesEpimorphisms f
  induction d generalizing X with
  | zero =>
    have hP : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    have hEP : Projective (E.obj X) := adj.map_projective X hP
    exact projective_iff_hasProjectiveDimensionLT_one.mp hEP
  | succ d ih =>
    let C := X.projectiveShortComplex
    have hC : C.ShortExact := X.shortExact_projectiveShortComplex
    have hX₁ : HasProjectiveDimensionLE C.X₁ d :=
      (hC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    have hEX₁ : HasProjectiveDimensionLE (E.obj C.X₁) d := ih C.X₁
    have hEX₂ : Projective (E.obj C.X₂) := adj.map_projective C.X₂ inferInstance
    have hEC : (C.map E).ShortExact := hexact C hC
    exact (hEC.hasProjectiveDimensionLT_X₃_iff d hEX₂).mpr hEX₁

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro R _ _ _ hsplit J
  rcases hsplit with ⟨A, _, f, E, _, _, ⟨adj⟩, hexact, hret, hgd⟩
  rcases (WithTop.ne_top_iff_exists.mp hgd.ne) with ⟨d, hd⟩
  have hgd_le : OMA.S_mo_289562.leftGlobalDim A ≤ (d : ℕ∞) := le_of_eq hd.symm
  let M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)
  let M' : ModuleCat.{0} A := (ModuleCat.restrictScalars.{0} f).obj M
  have : CategoryTheory.HasProjectiveDimensionLE M' d :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.hasProjectiveDimensionLE_of_leftGlobalDim_le
      A d hgd_le M'
  have : CategoryTheory.HasProjectiveDimensionLE (E.obj M') d :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.hasProjectiveDimensionLE_map
      f E adj hexact d M'
  rcases hret M with ⟨r⟩
  have hM : CategoryTheory.HasProjectiveDimensionLE M d :=
    r.hasProjectiveDimensionLT (d + 1)
  have hle : OMA.S_mo_289562.projDim Rᵐᵒᵖ M ≤ (d : ℕ∞) :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.hasProjectiveDimensionLE_iff_projDim_le
      Rᵐᵒᵖ M d).mp hM
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top d)
