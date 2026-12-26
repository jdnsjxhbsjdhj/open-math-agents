import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

-- Credit: @bigdegenenergy

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet SSet.modelCategoryQuillen
open scoped Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

noncomputable section

-- ============================================================================
-- Section 1: Anodyne lifting helpers
-- ============================================================================

private def liftUnionProd {X Y E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex) (T : Y.Subcomplex) (hT : anodyneExtensions T.ι)
    (f₁ : X ⊗ (T : SSet) ⟶ E) (f₂ : (S : SSet) ⊗ Y ⟶ E)
    (hcompat : (S.ι ▷ (T : SSet)) ≫ f₁ = ((S : SSet) ◁ T.ι) ≫ f₂)
    (b : X ⊗ Y ⟶ B)
    (hb₁ : f₁ ≫ p = (X ◁ T.ι) ≫ b)
    (hb₂ : f₂ ≫ p = (S.ι ▷ Y) ≫ b) :
    { H : X ⊗ Y ⟶ E //
      (X ◁ T.ι) ≫ H = f₁ ∧ (S.ι ▷ Y) ≫ H = f₂ ∧ H ≫ p = b } := by
  have han : anodyneExtensions (S.unionProd T).ι := anodyneExtensions_unionProd_ι S T hT
  have : HasLiftingProperty (S.unionProd T).ι p := han p hp
  let f : (S.unionProd T : SSet) ⟶ E := (Subcomplex.unionProd.isPushout S T).desc f₁ f₂ hcompat
  have hf₁ : Subcomplex.unionProd.ι₁ S T ≫ f = f₁ :=
    (Subcomplex.unionProd.isPushout S T).inl_desc f₁ f₂ hcompat
  have hf₂ : Subcomplex.unionProd.ι₂ S T ≫ f = f₂ :=
    (Subcomplex.unionProd.isPushout S T).inr_desc f₁ f₂ hcompat
  have hsq : CommSq f (S.unionProd T).ι p b := by
    refine ⟨(Subcomplex.unionProd.isPushout S T).hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hf₁, hb₁, ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
    · rw [← Category.assoc, hf₂, hb₂, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hsq.fac_left, hf₁]
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hsq.fac_left, hf₂]

private def horn10Iso : (Δ[0] : SSet.{0}) ≅ Λ[1, 0] where
  hom := horn.ι (n := 0) 0 1 (by decide)
  inv := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  hom_inv_id := stdSimplex.ext₀
  inv_hom_id := by
    rw [← cancel_mono (Λ[1, 0].ι), Category.id_comp, Category.assoc, horn.ι_ι]
    ext ⟨m⟩ ⟨x, hx⟩
    rw [mem_horn_iff_notMem_range] at hx
    obtain ⟨j, hj, hjn⟩ := hx
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (0 : Fin 2) = stdSimplex.asOrderHom x k
    have hne : stdSimplex.asOrderHom x k ≠ 1 := fun h => hjn ⟨k, h⟩
    generalize hv : stdSimplex.asOrderHom x k = v at hne ⊢
    fin_cases v <;> simp_all

private def horn11Iso : (Δ[0] : SSet.{0}) ≅ Λ[1, 1] where
  hom := horn.ι (n := 0) 1 0 (by decide)
  inv := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  hom_inv_id := stdSimplex.ext₀
  inv_hom_id := by
    rw [← cancel_mono (Λ[1, 1].ι), Category.id_comp, Category.assoc, horn.ι_ι]
    ext ⟨m⟩ ⟨x, hx⟩
    rw [mem_horn_iff_notMem_range] at hx
    obtain ⟨j, hj, hjn⟩ := hx
    have hj0 : j = 0 := by fin_cases j <;> simp_all
    subst hj0
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (1 : Fin 2) = stdSimplex.asOrderHom x k
    have hne : stdSimplex.asOrderHom x k ≠ 0 := fun h => hjn ⟨k, h⟩
    generalize hv : stdSimplex.asOrderHom x k = v at hne ⊢
    fin_cases v <;> simp_all

private def tensorHorn10Iso (X : SSet.{0}) : X ≅ X ⊗ (Λ[1, 0] : SSet) :=
  (ρ_ X).symm ≪≫ whiskerLeftIso X ((stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm ≪≫ horn10Iso)

private def tensorHorn11Iso (X : SSet.{0}) : X ≅ X ⊗ (Λ[1, 1] : SSet) :=
  (ρ_ X).symm ≪≫ whiskerLeftIso X ((stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm ≪≫ horn11Iso)

private lemma tensorHorn10Iso_hom_comp (X : SSet.{0}) :
    (tensorHorn10Iso X).hom ≫ (X ◁ Λ[1, 0].ι) = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext ⟨m⟩ x; rfl
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rfl

private lemma tensorHorn11Iso_hom_comp (X : SSet.{0}) :
    (tensorHorn11Iso X).hom ≫ (X ◁ Λ[1, 1].ι) = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext ⟨m⟩ x; rfl
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rfl

private lemma whiskerLeft_δ1_eq (X : SSet.{0}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext ⟨m⟩ x; rfl
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x.2 k) = 0
    have h0 : stdSimplex.asOrderHom x.2 k = 0 := Fin.ext (by omega)
    rw [h0]
    rfl

private lemma whiskerLeft_δ0_eq (X : SSet.{0}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext ⟨m⟩ x; rfl
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x.2 k) = 1
    have h0 : stdSimplex.asOrderHom x.2 k = 0 := Fin.ext (by omega)
    rw [h0]
    rfl

private def liftCyl0 {X E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex)
    (f₀ : X ⟶ E) (fS : (S : SSet) ⊗ Δ[1] ⟶ E)
    (hcompat : ι₀ ≫ fS = S.ι ≫ f₀)
    (b : X ⊗ Δ[1] ⟶ B)
    (hb₀ : f₀ ≫ p = ι₀ ≫ b)
    (hbS : fS ≫ p = (S.ι ▷ Δ[1]) ≫ b) :
    { H : X ⊗ Δ[1] ⟶ E // ι₀ ≫ H = f₀ ∧ (S.ι ▷ Δ[1]) ≫ H = fS ∧ H ≫ p = b } := by
  let f₁ : X ⊗ (Λ[1, 0] : SSet) ⟶ E := (tensorHorn10Iso X).inv ≫ f₀
  have h10 : S.ι ▷ (Λ[1, 0] : SSet) ≫ (tensorHorn10Iso X).inv = (tensorHorn10Iso S).inv ≫ S.ι := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    apply CartesianMonoidalCategory.hom_ext
    · ext ⟨m⟩ x; rfl
    · ext ⟨m⟩ x; rfl
  have hcomm : (S.ι ▷ (Λ[1, 0] : SSet)) ≫ f₁ = ((S : SSet) ◁ Λ[1, 0].ι) ≫ fS := by
    rw [← Iso.cancel_iso_hom_left (tensorHorn10Iso S)]
    have hL : (tensorHorn10Iso S).hom ≫ (S.ι ▷ (Λ[1, 0] : SSet)) ≫ f₁ = S.ι ≫ f₀ := by
      dsimp only [f₁]
      rw [← Category.assoc, ← Category.assoc, Category.assoc ((tensorHorn10Iso S).hom),
        h10, Iso.hom_inv_id_assoc]
    have hR : (tensorHorn10Iso S).hom ≫ ((S : SSet) ◁ Λ[1, 0].ι) ≫ fS = S.ι ≫ f₀ := by
      rw [← Category.assoc, tensorHorn10Iso_hom_comp, hcompat]
    exact hL.trans hR.symm
  have hb₁ : f₁ ≫ p = (X ◁ Λ[1, 0].ι) ≫ b := by
    rw [← Iso.cancel_iso_hom_left (tensorHorn10Iso X)]
    have hL : (tensorHorn10Iso X).hom ≫ f₁ ≫ p = f₀ ≫ p := by
      dsimp only [f₁]
      rw [← Category.assoc, Iso.hom_inv_id_assoc]
    have hR : (tensorHorn10Iso X).hom ≫ (X ◁ Λ[1, 0].ι) ≫ b = ι₀ ≫ b := by
      rw [← Category.assoc, tensorHorn10Iso_hom_comp]
    rw [hL, hR, hb₀]
  obtain ⟨H, hH₁, hH₂, hHp⟩ := liftUnionProd hp S Λ[1, 0] (anodyneExtensions.horn_ι 0) f₁ fS hcomm b hb₁ hbS
  refine ⟨H, ?_, hH₂, hHp⟩
  rw [← tensorHorn10Iso_hom_comp, Category.assoc, hH₁]
  dsimp only [f₁]
  rw [Iso.hom_inv_id_assoc]

private def liftCyl1 {X E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex)
    (f₁ : X ⟶ E) (fS : (S : SSet) ⊗ Δ[1] ⟶ E)
    (hcompat : ι₁ ≫ fS = S.ι ≫ f₁)
    (b : X ⊗ Δ[1] ⟶ B)
    (hb₁ : f₁ ≫ p = ι₁ ≫ b)
    (hbS : fS ≫ p = (S.ι ▷ Δ[1]) ≫ b) :
    { H : X ⊗ Δ[1] ⟶ E // ι₁ ≫ H = f₁ ∧ (S.ι ▷ Δ[1]) ≫ H = fS ∧ H ≫ p = b } := by
  let g₁ : X ⊗ (Λ[1, 1] : SSet) ⟶ E := (tensorHorn11Iso X).inv ≫ f₁
  have h11 : S.ι ▷ (Λ[1, 1] : SSet) ≫ (tensorHorn11Iso X).inv = (tensorHorn11Iso S).inv ≫ S.ι := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    apply CartesianMonoidalCategory.hom_ext
    · ext ⟨m⟩ x; rfl
    · ext ⟨m⟩ x; rfl
  have hcomm : (S.ι ▷ (Λ[1, 1] : SSet)) ≫ g₁ = ((S : SSet) ◁ Λ[1, 1].ι) ≫ fS := by
    rw [← Iso.cancel_iso_hom_left (tensorHorn11Iso S)]
    have hL : (tensorHorn11Iso S).hom ≫ (S.ι ▷ (Λ[1, 1] : SSet)) ≫ g₁ = S.ι ≫ f₁ := by
      dsimp only [g₁]
      rw [← Category.assoc, ← Category.assoc, Category.assoc ((tensorHorn11Iso S).hom),
        h11, Iso.hom_inv_id_assoc]
    have hR : (tensorHorn11Iso S).hom ≫ ((S : SSet) ◁ Λ[1, 1].ι) ≫ fS = S.ι ≫ f₁ := by
      rw [← Category.assoc, tensorHorn11Iso_hom_comp, hcompat]
    exact hL.trans hR.symm
  have hbg : g₁ ≫ p = (X ◁ Λ[1, 1].ι) ≫ b := by
    rw [← Iso.cancel_iso_hom_left (tensorHorn11Iso X)]
    have hL : (tensorHorn11Iso X).hom ≫ g₁ ≫ p = f₁ ≫ p := by
      dsimp only [g₁]
      rw [← Category.assoc, Iso.hom_inv_id_assoc]
    have hR : (tensorHorn11Iso X).hom ≫ (X ◁ Λ[1, 1].ι) ≫ b = ι₁ ≫ b := by
      rw [← Category.assoc, tensorHorn11Iso_hom_comp]
    rw [hL, hR, hb₁]
  obtain ⟨H, hH₁, hH₂, hHp⟩ := liftUnionProd hp S Λ[1, 1] (anodyneExtensions.horn_ι 1) g₁ fS hcomm b hbg hbS
  refine ⟨H, ?_, hH₂, hHp⟩
  rw [← tensorHorn11Iso_hom_comp, Category.assoc, hH₁]
  dsimp only [g₁]
  rw [Iso.hom_inv_id_assoc]

private def liftTri0 {X E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex)
    (f₀₁ f₀₂ : X ⊗ Δ[1] ⟶ E) (fS : (S : SSet) ⊗ Δ[2] ⟶ E)
    (h0 : ι₀ ≫ f₀₁ = ι₀ ≫ f₀₂)
    (hS₀₁ : (S.ι ▷ Δ[1]) ≫ f₀₁ = ((S : SSet) ◁ stdSimplex.δ 2) ≫ fS)
    (hS₀₂ : (S.ι ▷ Δ[1]) ≫ f₀₂ = ((S : SSet) ◁ stdSimplex.δ 1) ≫ fS)
    (b : X ⊗ Δ[2] ⟶ B)
    (hb₀₁ : f₀₁ ≫ p = (X ◁ stdSimplex.δ 2) ≫ b)
    (hb₀₂ : f₀₂ ≫ p = (X ◁ stdSimplex.δ 1) ≫ b)
    (hbS : fS ≫ p = (S.ι ▷ Δ[2]) ≫ b) :
    { H : X ⊗ Δ[2] ⟶ E //
      (X ◁ stdSimplex.δ 2) ≫ H = f₀₁ ∧
      (X ◁ stdSimplex.δ 1) ≫ H = f₀₂ ∧
      (S.ι ▷ Δ[2]) ≫ H = fS ∧ H ≫ p = b } := by
  have hpo := horn₂₀.isPushout.map (MonoidalCategory.tensorLeft X)
  have hpoS := horn₂₀.isPushout.map (MonoidalCategory.tensorLeft (S : SSet))
  have h0' : (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (1 : Fin 2)) ≫ f₀₁ =
      (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (1 : Fin 2)) ≫ f₀₂ := by
    change (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ f₀₁ = (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ f₀₂
    rw [whiskerLeft_δ1_eq, Category.assoc, Category.assoc, h0]
  let fHorn : X ⊗ (Λ[2, 0] : SSet) ⟶ E := hpo.desc f₀₁ f₀₂ h0'
  have hf₀₁ : (X ◁ horn₂₀.ι₀₁) ≫ fHorn = f₀₁ := hpo.inl_desc f₀₁ f₀₂ h0'
  have hf₀₂ : (X ◁ horn₂₀.ι₀₂) ≫ fHorn = f₀₂ := hpo.inr_desc f₀₁ f₀₂ h0'
  have hcomm : (S.ι ▷ (Λ[2, 0] : SSet)) ≫ fHorn = ((S : SSet) ◁ Λ[2, 0].ι) ≫ fS := by
    refine hpoS.hom_ext ?_ ?_
    · change ((S : SSet) ◁ horn₂₀.ι₀₁) ≫ (S.ι ▷ (Λ[2, 0] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₀.ι₀₁) ≫ ((S : SSet) ◁ Λ[2, 0].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₀₁, hS₀₁,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change ((S : SSet) ◁ horn₂₀.ι₀₂) ≫ (S.ι ▷ (Λ[2, 0] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₀.ι₀₂) ≫ ((S : SSet) ◁ Λ[2, 0].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₀₂, hS₀₂,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  have hbf : fHorn ≫ p = (X ◁ Λ[2, 0].ι) ≫ b := by
    refine hpo.hom_ext ?_ ?_
    · change (X ◁ horn₂₀.ι₀₁) ≫ fHorn ≫ p = (X ◁ horn₂₀.ι₀₁) ≫ (X ◁ Λ[2, 0].ι) ≫ b
      rw [← Category.assoc, hf₀₁, hb₀₁, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change (X ◁ horn₂₀.ι₀₂) ≫ fHorn ≫ p = (X ◁ horn₂₀.ι₀₂) ≫ (X ◁ Λ[2, 0].ι) ≫ b
      rw [← Category.assoc, hf₀₂, hb₀₂, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  obtain ⟨H, hH₁, hH₂, hHp⟩ := liftUnionProd hp S Λ[2, 0] (anodyneExtensions.horn_ι 0) fHorn fS hcomm b hbf hbS
  refine ⟨H, ?_, ?_, hH₂, hHp⟩
  · rw [← horn.ι_ι (i := (0 : Fin 3)) 2 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₀₁]
  · rw [← horn.ι_ι (i := (0 : Fin 3)) 1 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₀₂]

private def liftTri1 {X E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex)
    (f₀₁ f₁₂ : X ⊗ Δ[1] ⟶ E) (fS : (S : SSet) ⊗ Δ[2] ⟶ E)
    (h1 : ι₁ ≫ f₀₁ = ι₀ ≫ f₁₂)
    (hS₀₁ : (S.ι ▷ Δ[1]) ≫ f₀₁ = ((S : SSet) ◁ stdSimplex.δ 2) ≫ fS)
    (hS₁₂ : (S.ι ▷ Δ[1]) ≫ f₁₂ = ((S : SSet) ◁ stdSimplex.δ 0) ≫ fS)
    (b : X ⊗ Δ[2] ⟶ B)
    (hb₀₁ : f₀₁ ≫ p = (X ◁ stdSimplex.δ 2) ≫ b)
    (hb₁₂ : f₁₂ ≫ p = (X ◁ stdSimplex.δ 0) ≫ b)
    (hbS : fS ≫ p = (S.ι ▷ Δ[2]) ≫ b) :
    { H : X ⊗ Δ[2] ⟶ E //
      (X ◁ stdSimplex.δ 2) ≫ H = f₀₁ ∧
      (X ◁ stdSimplex.δ 0) ≫ H = f₁₂ ∧
      (S.ι ▷ Δ[2]) ≫ H = fS ∧ H ≫ p = b } := by
  have hpo := horn₂₁.isPushout.map (MonoidalCategory.tensorLeft X)
  have hpoS := horn₂₁.isPushout.map (MonoidalCategory.tensorLeft (S : SSet))
  have h1' : (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (0 : Fin 2)) ≫ f₀₁ =
      (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (1 : Fin 2)) ≫ f₁₂ := by
    change (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ f₀₁ = (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ f₁₂
    rw [whiskerLeft_δ0_eq, whiskerLeft_δ1_eq, Category.assoc, Category.assoc, h1]
  let fHorn : X ⊗ (Λ[2, 1] : SSet) ⟶ E := hpo.desc f₀₁ f₁₂ h1'
  have hf₀₁ : (X ◁ horn₂₁.ι₀₁) ≫ fHorn = f₀₁ := hpo.inl_desc f₀₁ f₁₂ h1'
  have hf₁₂ : (X ◁ horn₂₁.ι₁₂) ≫ fHorn = f₁₂ := hpo.inr_desc f₀₁ f₁₂ h1'
  have hcomm : (S.ι ▷ (Λ[2, 1] : SSet)) ≫ fHorn = ((S : SSet) ◁ Λ[2, 1].ι) ≫ fS := by
    refine hpoS.hom_ext ?_ ?_
    · change ((S : SSet) ◁ horn₂₁.ι₀₁) ≫ (S.ι ▷ (Λ[2, 1] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₁.ι₀₁) ≫ ((S : SSet) ◁ Λ[2, 1].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₀₁, hS₀₁,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change ((S : SSet) ◁ horn₂₁.ι₁₂) ≫ (S.ι ▷ (Λ[2, 1] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₁.ι₁₂) ≫ ((S : SSet) ◁ Λ[2, 1].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₁₂, hS₁₂,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  have hbf : fHorn ≫ p = (X ◁ Λ[2, 1].ι) ≫ b := by
    refine hpo.hom_ext ?_ ?_
    · change (X ◁ horn₂₁.ι₀₁) ≫ fHorn ≫ p = (X ◁ horn₂₁.ι₀₁) ≫ (X ◁ Λ[2, 1].ι) ≫ b
      rw [← Category.assoc, hf₀₁, hb₀₁, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change (X ◁ horn₂₁.ι₁₂) ≫ fHorn ≫ p = (X ◁ horn₂₁.ι₁₂) ≫ (X ◁ Λ[2, 1].ι) ≫ b
      rw [← Category.assoc, hf₁₂, hb₁₂, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  obtain ⟨H, hH₁, hH₂, hHp⟩ := liftUnionProd hp S Λ[2, 1] (anodyneExtensions.horn_ι 1) fHorn fS hcomm b hbf hbS
  refine ⟨H, ?_, ?_, hH₂, hHp⟩
  · rw [← horn.ι_ι (i := (1 : Fin 3)) 2 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₀₁]
  · rw [← horn.ι_ι (i := (1 : Fin 3)) 0 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₁₂]

private def liftTri2 {X E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    (S : X.Subcomplex)
    (f₀₂ f₁₂ : X ⊗ Δ[1] ⟶ E) (fS : (S : SSet) ⊗ Δ[2] ⟶ E)
    (h2 : ι₁ ≫ f₀₂ = ι₁ ≫ f₁₂)
    (hS₀₂ : (S.ι ▷ Δ[1]) ≫ f₀₂ = ((S : SSet) ◁ stdSimplex.δ 1) ≫ fS)
    (hS₁₂ : (S.ι ▷ Δ[1]) ≫ f₁₂ = ((S : SSet) ◁ stdSimplex.δ 0) ≫ fS)
    (b : X ⊗ Δ[2] ⟶ B)
    (hb₀₂ : f₀₂ ≫ p = (X ◁ stdSimplex.δ 1) ≫ b)
    (hb₁₂ : f₁₂ ≫ p = (X ◁ stdSimplex.δ 0) ≫ b)
    (hbS : fS ≫ p = (S.ι ▷ Δ[2]) ≫ b) :
    { H : X ⊗ Δ[2] ⟶ E //
      (X ◁ stdSimplex.δ 1) ≫ H = f₀₂ ∧
      (X ◁ stdSimplex.δ 0) ≫ H = f₁₂ ∧
      (S.ι ▷ Δ[2]) ≫ H = fS ∧ H ≫ p = b } := by
  have hpo := horn₂₂.isPushout.map (MonoidalCategory.tensorLeft X)
  have hpoS := horn₂₂.isPushout.map (MonoidalCategory.tensorLeft (S : SSet))
  have h2' : (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (0 : Fin 2)) ≫ f₀₂ =
      (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (0 : Fin 2)) ≫ f₁₂ := by
    change (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ f₀₂ = (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ f₁₂
    rw [whiskerLeft_δ0_eq, Category.assoc, Category.assoc, h2]
  let fHorn : X ⊗ (Λ[2, 2] : SSet) ⟶ E := hpo.desc f₀₂ f₁₂ h2'
  have hf₀₂ : (X ◁ horn₂₂.ι₀₂) ≫ fHorn = f₀₂ := hpo.inl_desc f₀₂ f₁₂ h2'
  have hf₁₂ : (X ◁ horn₂₂.ι₁₂) ≫ fHorn = f₁₂ := hpo.inr_desc f₀₂ f₁₂ h2'
  have hcomm : (S.ι ▷ (Λ[2, 2] : SSet)) ≫ fHorn = ((S : SSet) ◁ Λ[2, 2].ι) ≫ fS := by
    refine hpoS.hom_ext ?_ ?_
    · change ((S : SSet) ◁ horn₂₂.ι₀₂) ≫ (S.ι ▷ (Λ[2, 2] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₂.ι₀₂) ≫ ((S : SSet) ◁ Λ[2, 2].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₀₂, hS₀₂,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change ((S : SSet) ◁ horn₂₂.ι₁₂) ≫ (S.ι ▷ (Λ[2, 2] : SSet)) ≫ fHorn =
        ((S : SSet) ◁ horn₂₂.ι₁₂) ≫ ((S : SSet) ◁ Λ[2, 2].ι) ≫ fS
      rw [← Category.assoc, whisker_exchange, Category.assoc, hf₁₂, hS₁₂,
        ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  have hbf : fHorn ≫ p = (X ◁ Λ[2, 2].ι) ≫ b := by
    refine hpo.hom_ext ?_ ?_
    · change (X ◁ horn₂₂.ι₀₂) ≫ fHorn ≫ p = (X ◁ horn₂₂.ι₀₂) ≫ (X ◁ Λ[2, 2].ι) ≫ b
      rw [← Category.assoc, hf₀₂, hb₀₂, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
    · change (X ◁ horn₂₂.ι₁₂) ≫ fHorn ≫ p = (X ◁ horn₂₂.ι₁₂) ≫ (X ◁ Λ[2, 2].ι) ≫ b
      rw [← Category.assoc, hf₁₂, hb₁₂, ← Category.assoc, ← whiskerLeft_comp, horn.ι_ι]
  obtain ⟨H, hH₁, hH₂, hHp⟩ := liftUnionProd hp S Λ[2, 2] (anodyneExtensions.horn_ι 2) fHorn fS hcomm b hbf hbS
  refine ⟨H, ?_, ?_, hH₂, hHp⟩
  · rw [← horn.ι_ι (i := (2 : Fin 3)) 1 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₀₂]
  · rw [← horn.ι_ι (i := (2 : Fin 3)) 0 (by decide), whiskerLeft_comp, Category.assoc, hH₁, hf₁₂]

private lemma ι₀_comp_δ2 (X : SSet.{0}) :
    ι₀ ≫ (X ◁ stdSimplex.δ (2 : Fin 3)) = ι₀ ≫ (X ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.δ (2 : Fin 3)).toOrderHom (0 : Fin 2) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 2)
    decide

private lemma ι₁_comp_δ2 (X : SSet.{0}) :
    ι₁ ≫ (X ◁ stdSimplex.δ (2 : Fin 3)) = ι₀ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Fin 2) =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom (0 : Fin 2)
    decide

private lemma ι₁_comp_δ1 (X : SSet.{0}) :
    ι₁ ≫ (X ◁ stdSimplex.δ (1 : Fin 3)) = ι₁ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Fin 2) =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom (1 : Fin 2)
    decide

private lemma δ0_comp_σ0 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  ext ⟨m⟩ x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x k)) =
    stdSimplex.asOrderHom x k
  generalize hv : stdSimplex.asOrderHom x k = v
  fin_cases v <;> decide

private lemma δ1_comp_σ0 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  ext ⟨m⟩ x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x k)) =
    stdSimplex.asOrderHom x k
  generalize hv : stdSimplex.asOrderHom x k = v
  fin_cases v <;> decide

private lemma δ2_comp_σ0 (X : SSet.{0}) :
    (X ◁ stdSimplex.δ (2 : Fin 3)) ≫ (X ◁ stdSimplex.σ (0 : Fin 2)) = fst X Δ[1] ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x.2 k)) = 0
    generalize hv : stdSimplex.asOrderHom x.2 k = v
    fin_cases v <;> decide

private lemma δ1_comp_σ1 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  ext ⟨m⟩ x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x k)) =
    stdSimplex.asOrderHom x k
  generalize hv : stdSimplex.asOrderHom x k = v
  fin_cases v <;> decide

private lemma δ2_comp_σ1 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  ext ⟨m⟩ x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x k)) =
    stdSimplex.asOrderHom x k
  generalize hv : stdSimplex.asOrderHom x k = v
  fin_cases v <;> decide

private lemma δ0_comp_σ1 (X : SSet.{0}) :
    (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ (X ◁ stdSimplex.σ (1 : Fin 2)) = fst X Δ[1] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext ⟨m⟩ x
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom x.2 k)) = 1
    generalize hv : stdSimplex.asOrderHom x.2 k = v
    fin_cases v <;> decide

private lemma hom_app_eq {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) : f.app m x = g.app m x := by
  rw [h]

private def isInitialBotTensor (X Y : SSet.{0}) :
    IsInitial (((⊥ : X.Subcomplex) : SSet) ⊗ Y) :=
  IsInitial.ofUniqueHom
    (fun Z =>
      { app := fun _ => ↾fun z => False.elim z.1.2
        naturality := fun _ _ _ => by ext z; exact False.elim z.1.2 })
    (fun _ _ => by ext _ z; exact False.elim z.1.2)

private lemma yonedaEquiv_δ_comp {E : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (f : Δ[n + 1] ⟶ E) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ f) = E.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  have harg : (Δ[n + 1].map (SimplexCategory.δ i).op) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
      SSet.yonedaEquiv (stdSimplex.δ i) := by
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rfl
  change f.app (op ⦋n⦌) (SSet.yonedaEquiv (stdSimplex.δ i)) =
    E.map (SimplexCategory.δ i).op (f.app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
  rw [← harg]
  exact hnat

-- ============================================================================
-- Section 2: Fiberwise homotopy relation and minimal subcomplex
-- ============================================================================

private def SimplexEquiv {E B : SSet.{0}} (p : E ⟶ B) {n : ℕ} (x y : E _⦋n⦌) : Prop :=
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ E,
    ι₀ ≫ H = SSet.yonedaEquiv.symm x ∧
    ι₁ ≫ H = SSet.yonedaEquiv.symm y ∧
    (∂Δ[n].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x ∧
    H ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ p

private def IsMinimal {Q B : SSet.{0}} (π : Q ⟶ B) : Prop :=
  ∀ (n : ℕ) (x y : Q _⦋n⦌), SimplexEquiv π x y → x = y

private lemma SimplexEquiv.proj_eq {E B : SSet.{0}} {p : E ⟶ B} {n : ℕ} {x y : E _⦋n⦌}
    (h : SimplexEquiv p x y) : p.app _ x = p.app _ y := by
  obtain ⟨H, _, h1, _, hp⟩ := h
  have hpy : SSet.yonedaEquiv.symm y ≫ p = SSet.yonedaEquiv.symm x ≫ p := by
    rw [← h1, Category.assoc, hp, ← Category.assoc, ι₁_fst, Category.id_comp]
  have := congr_arg SSet.yonedaEquiv hpy
  simpa [SSet.yonedaEquiv_comp] using this.symm

private lemma SimplexEquiv.boundary_eq {E B : SSet.{0}} {p : E ⟶ B} {n : ℕ} {x y : E _⦋n⦌}
    (h : SimplexEquiv p x y) :
    ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm y := by
  obtain ⟨H, _, h1, hbd, _⟩ := h
  rw [← h1, ← ι₁_comp_assoc, hbd, ← Category.assoc, ι₁_fst, Category.id_comp]

private lemma SimplexEquiv.δ_eq {E B : SSet.{0}} {p : E ⟶ B} {n : ℕ} {x y : E _⦋n + 1⦌}
    (h : SimplexEquiv p x y) (i : Fin (n + 2)) : E.δ i x = E.δ i y := by
  have hb := h.boundary_eq
  have hi : boundary.ι i ≫ ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm x =
      boundary.ι i ≫ ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm y := congrArg (boundary.ι i ≫ ·) hb
  simp only [boundary.ι_ι_assoc] at hi
  have := congr_arg SSet.yonedaEquiv hi
  simpa [yonedaEquiv_δ_comp] using this

private lemma SimplexEquiv.refl {E B : SSet.{0}} (p : E ⟶ B) {n : ℕ} (x : E _⦋n⦌) :
    SimplexEquiv p x x :=
  ⟨fst _ _ ≫ SSet.yonedaEquiv.symm x, by simp, by simp, by simp [whiskerRight_fst_assoc], by simp⟩

private lemma SimplexEquiv.symm_trans {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    {n : ℕ} {x y z : E _⦋n⦌} (hxy : SimplexEquiv p x y) (hxz : SimplexEquiv p x z) :
    SimplexEquiv p y z := by
  obtain ⟨H₁, h₁0, h₁1, h₁bd, h₁p⟩ := hxy
  obtain ⟨H₂, h₂0, h₂1, h₂bd, h₂p⟩ := hxz
  let fS : (∂Δ[n] : SSet) ⊗ Δ[2] ⟶ E := fst _ _ ≫ ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x
  let b : Δ[n] ⊗ Δ[2] ⟶ B := fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ p
  obtain ⟨T, hT01, hT02, hTS, hTp⟩ := liftTri0 hp ∂Δ[n] H₁ H₂ fS
    (by rw [h₁0, h₂0])
    (by rw [h₁bd]; dsimp only [fS]; rw [← Category.assoc ((∂Δ[n] : SSet) ◁ _), whiskerLeft_fst])
    (by rw [h₂bd]; dsimp only [fS]; rw [← Category.assoc ((∂Δ[n] : SSet) ◁ _), whiskerLeft_fst])
    b
    (by rw [h₁p]; dsimp only [b]; rw [← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
    (by rw [h₂p]; dsimp only [b]; rw [← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
    (by dsimp only [fS, b]; rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc])
  refine ⟨(Δ[n] ◁ stdSimplex.δ (0 : Fin 3)) ≫ T, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← ι₁_comp_δ2, Category.assoc, hT01, h₁1]
  · rw [← Category.assoc, ← ι₁_comp_δ1, Category.assoc, hT02, h₂1]
  · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hTS]
    dsimp only [fS]
    rw [← Category.assoc, whiskerLeft_fst, SimplexEquiv.boundary_eq ⟨H₁, h₁0, h₁1, h₁bd, h₁p⟩]
  · rw [Category.assoc, hTp]
    dsimp only [b]
    rw [← Category.assoc, whiskerLeft_fst]
    have hpx : SSet.yonedaEquiv.symm x ≫ p = SSet.yonedaEquiv.symm y ≫ p := by
      rw [← h₁1, Category.assoc, h₁p, ← Category.assoc, ι₁_fst, Category.id_comp]
    rw [hpx]

private lemma SimplexEquiv.symm {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    {n : ℕ} {x y : E _⦋n⦌} (hxy : SimplexEquiv p x y) : SimplexEquiv p y x :=
  hxy.symm_trans hp (SimplexEquiv.refl p x)

private lemma SimplexEquiv.trans {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    {n : ℕ} {x y z : E _⦋n⦌} (hxy : SimplexEquiv p x y) (hyz : SimplexEquiv p y z) :
    SimplexEquiv p x z :=
  (hxy.symm hp).symm_trans hp hyz

private def SimplexEquiv.setoid {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (n : ℕ) :
    Setoid (E _⦋n⦌) where
  r := SimplexEquiv p
  iseqv := ⟨SimplexEquiv.refl p, SimplexEquiv.symm hp, SimplexEquiv.trans hp⟩

private lemma sset_δ_σ_self {E : SSet.{0}} {n : ℕ} (i : Fin (n + 1)) (u : E _⦋n⦌) :
    E.δ i.castSucc (E.σ i u) = u := by
  change (E.map (SimplexCategory.σ i).op ≫ E.map (SimplexCategory.δ i.castSucc).op) u = u
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id,
    CategoryTheory.Functor.map_id]
  rfl

private lemma sset_δ_σ_succ {E : SSet.{0}} {n : ℕ} (i : Fin (n + 1)) (u : E _⦋n⦌) :
    E.δ i.succ (E.σ i u) = u := by
  change (E.map (SimplexCategory.σ i).op ≫ E.map (SimplexCategory.δ i.succ).op) u = u
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id,
    CategoryTheory.Functor.map_id]
  rfl

private lemma sset_δ_σ_of_le {E : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (H : i ≤ j.castSucc) (u : E _⦋n + 1⦌) :
    E.δ i.castSucc (E.σ j.succ u) = E.σ j (E.δ i u) := by
  change (E.map (SimplexCategory.σ j.succ).op ≫ E.map (SimplexCategory.δ i.castSucc).op) u =
    (E.map (SimplexCategory.δ i).op ≫ E.map (SimplexCategory.σ j).op) u
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_le H, op_comp,
    CategoryTheory.Functor.map_comp]

private lemma sset_δ_σ_of_gt {E : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (H : j.castSucc < i) (u : E _⦋n + 1⦌) :
    E.δ i.succ (E.σ j.castSucc u) = E.σ j (E.δ i u) := by
  change (E.map (SimplexCategory.σ j.castSucc).op ≫ E.map (SimplexCategory.δ i.succ).op) u =
    (E.map (SimplexCategory.δ i).op ≫ E.map (SimplexCategory.σ j).op) u
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt H, op_comp,
    CategoryTheory.Functor.map_comp]

private lemma sset_σ_σ {E : SSet.{0}} {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) (u : E _⦋n⦌) :
    E.σ i.castSucc (E.σ j u) = E.σ j.succ (E.σ i u) := by
  change (E.map (SimplexCategory.σ j).op ≫ E.map (SimplexCategory.σ i.castSucc).op) u =
    (E.map (SimplexCategory.σ i).op ≫ E.map (SimplexCategory.σ j.succ).op) u
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.σ_comp_σ H, op_comp,
    CategoryTheory.Functor.map_comp]

private lemma eq_of_σ_boundary_eq {E : SSet.{0}} {n : ℕ} {i j : Fin (n + 1)} {u v : E _⦋n⦌}
    (hij : i ≤ j) (hbd : ∀ k : Fin (n + 2), E.δ k (E.σ i u) = E.δ k (E.σ j v)) :
    E.σ i u = E.σ j v := by
  obtain rfl | hlt := hij.eq_or_lt
  · have hu : u = v := by
      have h1 := hbd i.castSucc
      rwa [sset_δ_σ_self, sset_δ_σ_self] at h1
    rw [hu]
  · cases n with
    | zero => exact (hlt.ne (Fin.ext (by omega))).elim
    | succ m =>
      let j' : Fin (m + 1) := j.pred (Fin.ne_zero_of_lt hlt)
      have hj_eq : j = j'.succ := (Fin.succ_pred j _).symm
      let i' : Fin (m + 1) := i.castPred (Fin.ne_last_of_lt hlt)
      have hi_eq : i = i'.castSucc := (Fin.castSucc_castPred i _).symm
      have hi'j' : i' ≤ j' := by
        rw [← Fin.succ_le_succ_iff, ← hj_eq]
        exact hlt
      have hu : u = E.σ j' (E.δ i'.castSucc v) := by
        have h1 := hbd i'.castSucc.castSucc
        rw [← hi_eq, sset_δ_σ_self, hj_eq, hi_eq] at h1
        rw [h1]
        exact sset_δ_σ_of_le (Fin.castSucc_le_castSucc_iff.mpr hi'j') v
      have hv : v = E.σ i' (E.δ j'.succ u) := by
        have h1 := (hbd j'.succ.succ).symm
        rw [← hj_eq, sset_δ_σ_succ, hi_eq, hj_eq] at h1
        rw [h1]
        exact sset_δ_σ_of_gt (by simpa [Fin.castSucc_lt_succ_iff] using hi'j') u
      have hv2 : E.σ i' (E.δ i'.castSucc v) = v := by
        conv_lhs => rw [hv]
        rw [sset_δ_σ_self, ← hv]
      rw [hi_eq, hj_eq, hu, sset_σ_σ hi'j', hv2]

private lemma eq_of_degenerate_boundary_eq {E : SSet.{0}} {n : ℕ} {x y : E _⦋n + 1⦌}
    (hx : x ∈ E.degenerate (n + 1)) (hy : y ∈ E.degenerate (n + 1))
    (hbd : ∀ k : Fin (n + 2), E.δ k x = E.δ k y) : x = y := by
  rw [degenerate_eq_iUnion_range_σ] at hx hy
  simp only [Set.mem_iUnion, Set.mem_range] at hx hy
  obtain ⟨i, u, rfl⟩ := hx
  obtain ⟨j, v, rfl⟩ := hy
  rcases le_total i j with hij | hji
  · exact eq_of_σ_boundary_eq hij hbd
  · exact (eq_of_σ_boundary_eq hji fun k => (hbd k).symm).symm

private def minRep {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (n : ℕ) :
    Quotient (SimplexEquiv.setoid hp n) → E _⦋n⦌ :=
  Nat.rec (motive := fun k => Quotient (SimplexEquiv.setoid hp k) → E _⦋k⦌)
    (fun c => Quotient.out c)
    (fun m _ c =>
      if h : ∃ d ∈ E.degenerate (m + 1), Quotient.mk (SimplexEquiv.setoid hp (m + 1)) d = c
      then Classical.choose h
      else Quotient.out c)
    n

private lemma minRep_mk {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (n : ℕ)
    (c : Quotient (SimplexEquiv.setoid hp n)) :
    Quotient.mk (SimplexEquiv.setoid hp n) (minRep hp n c) = c := by
  cases n with
  | zero => exact Quotient.out_eq c
  | succ n =>
    dsimp only [minRep]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · exact Quotient.out_eq c

private lemma minRep_eq_of_degenerate {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) {n : ℕ}
    {x : E _⦋n + 1⦌} (hx : x ∈ E.degenerate (n + 1)) :
    minRep hp (n + 1) (Quotient.mk (SimplexEquiv.setoid hp (n + 1)) x) = x := by
  have hex : ∃ d ∈ E.degenerate (n + 1),
      Quotient.mk (SimplexEquiv.setoid hp (n + 1)) d =
      Quotient.mk (SimplexEquiv.setoid hp (n + 1)) x := ⟨x, hx, rfl⟩
  dsimp only [minRep]
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have heq : SimplexEquiv p (Classical.choose hex) x := Quotient.exact hspec.2
  exact eq_of_degenerate_boundary_eq hspec.1 hx (fun k => heq.δ_eq k)

private def minLevel {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    (n : ℕ) → Set (E _⦋n⦌) :=
  Nat.rec (motive := fun k => Set (E _⦋k⦌))
    {x | x = minRep hp 0 (Quotient.mk (SimplexEquiv.setoid hp 0) x)}
    (fun n prev =>
      {x | (∀ i : Fin (n + 2), E.δ i x ∈ prev) ∧
        x = minRep hp (n + 1) (Quotient.mk (SimplexEquiv.setoid hp (n + 1)) x)})

private lemma minLevel_δ {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) {n : ℕ}
    {x : E _⦋n + 1⦌} (hx : x ∈ minLevel hp (n + 1)) (i : Fin (n + 2)) :
    E.δ i x ∈ minLevel hp n := hx.1 i

private lemma minLevel_minimal {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) {n : ℕ}
    {x y : E _⦋n⦌} (hx : x ∈ minLevel hp n) (hy : y ∈ minLevel hp n)
    (hxy : SimplexEquiv p x y) : x = y := by
  have hq : Quotient.mk (SimplexEquiv.setoid hp n) x =
      Quotient.mk (SimplexEquiv.setoid hp n) y := Quotient.sound hxy
  cases n with
  | zero =>
    rw [show x = minRep hp 0 _ from hx, show y = minRep hp 0 _ from hy, hq]
  | succ n =>
    rw [hx.2, hy.2, hq]

private def minBoundaryCond {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (n : ℕ) :
    E _⦋n⦌ → Prop :=
  Nat.rec (motive := fun k => E _⦋k⦌ → Prop)
    (fun _ => True)
    (fun m _ x => ∀ i : Fin (m + 2), E.δ i x ∈ minLevel hp m)
    n

private lemma minLevel_complete {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p)
    {n : ℕ} {x : E _⦋n⦌} (hbd : minBoundaryCond hp n x) :
    ∃ y ∈ minLevel hp n, SimplexEquiv p x y := by
  cases n with
  | zero =>
    let y := minRep hp 0 (Quotient.mk (SimplexEquiv.setoid hp 0) x)
    have hq : Quotient.mk (SimplexEquiv.setoid hp 0) y =
        Quotient.mk (SimplexEquiv.setoid hp 0) x := minRep_mk hp 0 _
    refine ⟨y, ?_, (Quotient.exact hq).symm hp⟩
    show y = minRep hp 0 (Quotient.mk (SimplexEquiv.setoid hp 0) y)
    rw [hq]
  | succ n =>
    let y := minRep hp (n + 1) (Quotient.mk (SimplexEquiv.setoid hp (n + 1)) x)
    have hq : Quotient.mk (SimplexEquiv.setoid hp (n + 1)) y =
        Quotient.mk (SimplexEquiv.setoid hp (n + 1)) x := minRep_mk hp (n + 1) _
    have hxy : SimplexEquiv p x y := (Quotient.exact hq).symm hp
    refine ⟨y, ⟨fun i => ?_, ?_⟩, hxy⟩
    · rw [← hxy.δ_eq i]; exact hbd i
    · rw [hq]

private lemma minLevel_σ {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    ∀ {n : ℕ} {z : E _⦋n⦌}, z ∈ minLevel hp n → ∀ (j : Fin (n + 1)),
      E.σ j z ∈ minLevel hp (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro z hz j
    refine ⟨fun i => ?_, (minRep_eq_of_degenerate hp (E.σ_mem_degenerate j z)).symm⟩
    fin_cases j
    fin_cases i
    · exact (sset_δ_σ_self (0 : Fin 1) z).symm ▸ hz
    · exact (sset_δ_σ_succ (0 : Fin 1) z).symm ▸ hz
  | succ m ih =>
    intro z hz j
    refine ⟨fun i => ?_, (minRep_eq_of_degenerate hp (E.σ_mem_degenerate j z)).symm⟩
    by_cases h1 : i = j.castSucc
    · rw [h1, sset_δ_σ_self]; exact hz
    · by_cases h2 : i = j.succ
      · rw [h2, sset_δ_σ_succ]; exact hz
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hj0 : j ≠ 0 := by
            intro hj0
            subst hj0
            exact absurd hlt (by simp)
          let j' := j.pred hj0
          have hj_eq : j = j'.succ := (Fin.succ_pred j hj0).symm
          let i' := i.castPred (Fin.ne_last_of_lt hlt)
          have hi_eq : i = i'.castSucc := (Fin.castSucc_castPred i _).symm
          have hle : i' ≤ j'.castSucc := by
            rw [← Fin.castSucc_le_castSucc_iff, ← hi_eq]
            have : i.val < j.val := hlt
            have : j'.val + 1 = j.val := by
              have := congrArg Fin.val hj_eq
              simpa using this.symm
            change i.val ≤ j'.val
            omega
          rw [hi_eq, hj_eq, sset_δ_σ_of_le hle]
          exact ih (minLevel_δ hp hz i') j'
        · have hgt' : j.succ < i := by
            have : j.val < i.val := hgt
            have : i.val ≠ j.val + 1 := fun h => h2 (Fin.ext h)
            change j.val + 1 < i.val
            omega
          let i' := i.pred (Fin.ne_zero_of_lt hgt')
          have hi_eq : i = i'.succ := (Fin.succ_pred i _).symm
          let j' := j.castPred (by
            intro hjlast
            have : j.val = m + 1 := by simpa [Fin.last] using congrArg Fin.val hjlast
            have : j.val + 1 < i.val := hgt'
            have : i.val < m + 3 := i.isLt
            omega)
          have hj_eq : j = j'.castSucc := (Fin.castSucc_castPred j _).symm
          have hlt' : j'.castSucc < i' := by
            rw [← hj_eq]
            have : j.val + 1 < i.val := hgt'
            have : i'.val + 1 = i.val := by
              have := congrArg Fin.val hi_eq
              simpa using this.symm
            change j.val < i'.val
            omega
          rw [hi_eq, hj_eq, sset_δ_σ_of_gt hlt']
          exact ih (minLevel_δ hp hz i') j'

private def minSubcomplex {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) : E.Subcomplex where
  obj m := minLevel hp m.unop.len
  map {m n} φ := by
    let W : MorphismProperty SimplexCategory :=
      fun a b f => ∀ x ∈ minLevel hp b.len, E.map f.op x ∈ minLevel hp a.len
    have : W.IsMultiplicative :=
      { id_mem := fun a x hx => by simpa using hx
        comp_mem := fun f g hf hg x hx => by
          rw [op_comp, Functor.map_comp]
          exact hf _ (hg x hx) }
    have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
      (fun i x hx => minLevel_δ hp hx i)
      (fun i x hx => minLevel_σ hp hx i)
    intro x hx
    have hmem : W φ.unop := by rw [hW]; trivial
    exact hmem x hx

private lemma minSubcomplex_isMinimal {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    IsMinimal ((minSubcomplex hp).ι ≫ p) := by
  intro n x y ⟨H, hH0, hH1, hHBd, hHp⟩
  have hxy_sub : ∀ (z : (minSubcomplex hp : SSet) _⦋n⦌),
      SSet.yonedaEquiv.symm z ≫ (minSubcomplex hp).ι = SSet.yonedaEquiv.symm z.1 := fun z => by
    apply SSet.yonedaEquiv.injective; simp
  apply Subtype.ext
  refine minLevel_minimal hp x.2 y.2 ⟨H ≫ (minSubcomplex hp).ι, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hH0, hxy_sub]
  · rw [← Category.assoc, hH1, hxy_sub]
  · rw [← Category.assoc, hHBd, Category.assoc, Category.assoc, hxy_sub]
  · rw [Category.assoc, hHp]
    rw [← Category.assoc (SSet.yonedaEquiv.symm x), hxy_sub]

-- ============================================================================
-- Section 3: q = (minSubcomplex hp).ι ≫ p is a Kan fibration
-- ============================================================================

private lemma boundary_eq_horn_sup_face (n : ℕ) (k : Fin (n + 2)) :
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) = Λ[n + 1, k] ⊔ stdSimplex.face {k}ᶜ := by
  apply le_antisymm
  · rw [boundary_eq_iSup, iSup_le_iff]
    intro i
    by_cases hik : i = k
    · subst hik; exact le_sup_right
    · exact (face_le_horn i k hik).trans le_sup_left
  · refine sup_le ?_ (face_singleton_compl_le_boundary k)
    rw [horn_eq_iSup, iSup_le_iff]
    intro j
    exact face_singleton_compl_le_boundary j.1

private def glueHornFace {n : ℕ} (k : Fin (n + 2)) {E : SSet.{0}}
    (fHorn : (Λ[n + 1, k] : SSet) ⟶ E)
    (Hface : Δ[n] ⊗ Δ[1] ⟶ E)
    (invMap : (stdSimplex.face ({k}ᶜ : Finset (Fin (n + 2))) : SSet) ⟶ Δ[n])
    (hcompat : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m)
      (ha : s ∈ Λ[n + 1, k].obj m) (hc : s ∈ (stdSimplex.face {k}ᶜ).obj m) (t : Δ[1].obj m),
      fHorn.app m ⟨s, ha⟩ = Hface.app m (invMap.app m ⟨s, hc⟩, t)) :
    (∂Δ[n + 1] : SSet) ⊗ Δ[1] ⟶ E := by
  have hbd_or : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m),
      s ∈ ∂Δ[n + 1].obj m → s ∈ Λ[n + 1, k].obj m ∨ s ∈ (stdSimplex.face {k}ᶜ).obj m := fun m s hs =>
    (congr_arg (fun S : (Δ[n + 1] : SSet.{0}).Subcomplex => s ∈ S.obj m)
      (boundary_eq_horn_sup_face n k)).mp hs
  exact
    { app := fun m => ↾fun z =>
        if ha : z.1.1 ∈ Λ[n + 1, k].obj m then fHorn.app m ⟨z.1.1, ha⟩
        else Hface.app m (invMap.app m ⟨z.1.1, Or.resolve_left (hbd_or m z.1.1 z.1.2) ha⟩, z.2)
      naturality := fun m₁ m₂ φ => by
        ext ⟨⟨s, hs⟩, t⟩
        change (if ha : Δ[n + 1].map φ s ∈ Λ[n + 1, k].obj m₂ then
            fHorn.app m₂ ⟨Δ[n + 1].map φ s, ha⟩
          else Hface.app m₂ (invMap.app m₂ ⟨Δ[n + 1].map φ s,
            Or.resolve_left (hbd_or m₂ (Δ[n + 1].map φ s) (∂Δ[n + 1].map φ hs)) ha⟩, Δ[1].map φ t)) =
          E.map φ (if ha : s ∈ Λ[n + 1, k].obj m₁ then fHorn.app m₁ ⟨s, ha⟩
          else Hface.app m₁ (invMap.app m₁ ⟨s, Or.resolve_left (hbd_or m₁ s hs) ha⟩, t))
        split_ifs with h1 h2 h3
        · exact NatTrans.naturality_apply fHorn φ ⟨s, h2⟩
        · have hc : s ∈ (stdSimplex.face {k}ᶜ).obj m₁ := Or.resolve_left (hbd_or m₁ s hs) h2
          have hc2 : Δ[n + 1].map φ s ∈ (stdSimplex.face {k}ᶜ).obj m₂ := (stdSimplex.face {k}ᶜ).map φ hc
          rw [hcompat m₂ (Δ[n + 1].map φ s) h1 hc2 (Δ[1].map φ t)]
          have hnat1 : invMap.app m₂ ⟨Δ[n + 1].map φ s, hc2⟩ = Δ[n].map φ (invMap.app m₁ ⟨s, hc⟩) :=
            NatTrans.naturality_apply invMap φ ⟨s, hc⟩
          rw [hnat1]
          exact NatTrans.naturality_apply Hface φ ((invMap.app m₁ ⟨s, hc⟩, t) : (Δ[n] ⊗ Δ[1]).obj m₁)
        · exact (h1 (Λ[n + 1, k].map φ h3)).elim
        · have hc : s ∈ (stdSimplex.face {k}ᶜ).obj m₁ := Or.resolve_left (hbd_or m₁ s hs) h3
          have hc2 : Δ[n + 1].map φ s ∈ (stdSimplex.face {k}ᶜ).obj m₂ := (stdSimplex.face {k}ᶜ).map φ hc
          have hnat1 : invMap.app m₂ ⟨Δ[n + 1].map φ s, hc2⟩ = Δ[n].map φ (invMap.app m₁ ⟨s, hc⟩) :=
            NatTrans.naturality_apply invMap φ ⟨s, hc⟩
          rw [hnat1]
          exact NatTrans.naturality_apply Hface φ ((invMap.app m₁ ⟨s, hc⟩, t) : (Δ[n] ⊗ Δ[1]).obj m₁) }

private lemma glueHornFace_app_horn {n : ℕ} (k : Fin (n + 2)) {E : SSet.{0}}
    (fHorn : (Λ[n + 1, k] : SSet) ⟶ E) (Hface : Δ[n] ⊗ Δ[1] ⟶ E)
    (invMap : (stdSimplex.face ({k}ᶜ : Finset (Fin (n + 2))) : SSet) ⟶ Δ[n])
    (hcompat : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m)
      (ha : s ∈ Λ[n + 1, k].obj m) (hc : s ∈ (stdSimplex.face {k}ᶜ).obj m) (t : Δ[1].obj m),
      fHorn.app m ⟨s, ha⟩ = Hface.app m (invMap.app m ⟨s, hc⟩, t))
    (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m) (hs : s ∈ ∂Δ[n + 1].obj m)
    (ha : s ∈ Λ[n + 1, k].obj m) (t : Δ[1].obj m) :
    (glueHornFace k fHorn Hface invMap hcompat).app m (⟨s, hs⟩, t) = fHorn.app m ⟨s, ha⟩ := by
  change (if ha' : s ∈ Λ[n + 1, k].obj m then _ else _) = _
  rw [dif_pos ha]

private lemma glueHornFace_app_face {n : ℕ} (k : Fin (n + 2)) {E : SSet.{0}}
    (fHorn : (Λ[n + 1, k] : SSet) ⟶ E) (Hface : Δ[n] ⊗ Δ[1] ⟶ E)
    (invMap : (stdSimplex.face ({k}ᶜ : Finset (Fin (n + 2))) : SSet) ⟶ Δ[n])
    (hcompat : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m)
      (ha : s ∈ Λ[n + 1, k].obj m) (hc : s ∈ (stdSimplex.face {k}ᶜ).obj m) (t : Δ[1].obj m),
      fHorn.app m ⟨s, ha⟩ = Hface.app m (invMap.app m ⟨s, hc⟩, t))
    (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m) (hs : s ∈ ∂Δ[n + 1].obj m)
    (hc : s ∈ (stdSimplex.face {k}ᶜ).obj m) (t : Δ[1].obj m) :
    (glueHornFace k fHorn Hface invMap hcompat).app m (⟨s, hs⟩, t) =
      Hface.app m (invMap.app m ⟨s, hc⟩, t) := by
  change (if ha' : s ∈ Λ[n + 1, k].obj m then _ else _) = _
  split_ifs with ha
  · exact hcompat m s ha hc t
  · rfl

private lemma minSubcomplex_kanFib {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    J.rlp ((minSubcomplex hp).ι ≫ p) := by
  let M := minSubcomplex hp
  intro _ _ _ hJ
  simp only [J, MorphismProperty.iSup_iff] at hJ
  obtain ⟨n, ⟨k⟩⟩ := hJ
  refine ⟨fun {f b} hsq => ⟨?_⟩⟩
  have : HasLiftingProperty Λ[n + 1, k].ι p := hp _ (horn_ι_mem_J (n + 1) k)
  have hsqE : CommSq (f ≫ M.ι) Λ[n + 1, k].ι p b := ⟨by rw [Category.assoc, hsq.w]⟩
  let w₀ : Δ[n + 1] ⟶ E := hsqE.lift
  have hw₀_horn : Λ[n + 1, k].ι ≫ w₀ = f ≫ M.ι := hsqE.fac_left
  have hw₀_p : w₀ ≫ p = b := hsqE.fac_right
  let x₀ : E _⦋n + 1⦌ := SSet.yonedaEquiv w₀
  have hface_mem : ∀ (j : Fin (n + 2)), j ≠ k → E.δ j x₀ ∈ minLevel hp n := by
    intro j hj
    have h1 : stdSimplex.δ j ≫ w₀ = horn.ι k j hj ≫ f ≫ M.ι := by
      rw [← horn.ι_ι k j hj, Category.assoc, hw₀_horn]
    have h2 : E.δ j x₀ = (M.ι.app (op ⦋n⦌)) (SSet.yonedaEquiv (horn.ι k j hj ≫ f)) := by
      rw [← yonedaEquiv_δ_comp j w₀, h1, ← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h2]
    exact (SSet.yonedaEquiv (horn.ι k j hj ≫ f)).2
  have hmissing_bd : minBoundaryCond hp n (E.δ k x₀) := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i
      by_cases hik : i.castSucc < k
      · have hcomm : SimplexCategory.δ i ≫ SimplexCategory.δ k =
            SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hik)) ≫ SimplexCategory.δ i.castSucc :=
          SimplexCategory.δ_comp_δ' hik
        have heq : E.δ i (E.δ k x₀) = E.δ (k.pred (Fin.ne_zero_of_lt hik)) (E.δ i.castSucc x₀) := by
          change (E.map (SimplexCategory.δ k).op ≫ E.map (SimplexCategory.δ i).op) x₀ =
            (E.map (SimplexCategory.δ i.castSucc).op ≫ E.map (SimplexCategory.δ _).op) x₀
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, hcomm, op_comp,
            CategoryTheory.Functor.map_comp]
        rw [heq]
        exact minLevel_δ hp (hface_mem i.castSucc (ne_of_lt hik)) _
      · have hle : k ≤ i.castSucc := not_lt.mp hik
        let k' : Fin (m + 2) := k.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt hle i.castSucc_lt_succ))
        have hk'_eq : k'.castSucc = k := Fin.castSucc_castPred k _
        have hcomm : SimplexCategory.δ i ≫ SimplexCategory.δ k =
            SimplexCategory.δ k' ≫ SimplexCategory.δ i.succ := by
          have := SimplexCategory.δ_comp_δ (n := m) (i := k') (j := i) (by
            rw [← Fin.castSucc_le_castSucc_iff, hk'_eq]; exact hle)
          rw [hk'_eq] at this
          exact this.symm
        have heq : E.δ i (E.δ k x₀) = E.δ k' (E.δ i.succ x₀) := by
          change (E.map (SimplexCategory.δ k).op ≫ E.map (SimplexCategory.δ i).op) x₀ =
            (E.map (SimplexCategory.δ i.succ).op ≫ E.map (SimplexCategory.δ k').op) x₀
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, hcomm, op_comp,
            CategoryTheory.Functor.map_comp]
        rw [heq]
        have hne : i.succ ≠ k := ne_of_gt (lt_of_le_of_lt hle i.castSucc_lt_succ)
        exact minLevel_δ hp (hface_mem i.succ hne) _
  obtain ⟨mFace, hmFace_mem, ⟨Hface, hHface0, hHface1, hHfaceBd, hHfaceP⟩⟩ :=
    minLevel_complete hp hmissing_bd
  let faceIso := stdSimplex.faceSingletonComplIso (n := n) k
  have hfaceComp : faceIso.inv ≫ stdSimplex.δ k = (stdSimplex.face {k}ᶜ).ι := by
    rw [← boundary.ι_ι k, ← Category.assoc, boundary.faceSingletonComplIso_inv_ι,
      boundary.faceι_ι]
  have hye_k : SSet.yonedaEquiv.symm (E.δ k x₀) = stdSimplex.δ k ≫ w₀ := by
    apply SSet.yonedaEquiv.injective
    simp [x₀, yonedaEquiv_δ_comp]
  have hbd_or : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m),
      s ∈ ∂Δ[n + 1].obj m → s ∈ Λ[n + 1, k].obj m ∨ s ∈ (stdSimplex.face {k}ᶜ).obj m := by
    intro m s hs
    have h := congr_arg (fun S : (Δ[n + 1] : SSet.{0}).Subcomplex => s ∈ S.obj m)
      (boundary_eq_horn_sup_face n k)
    exact h.mp hs
  have hcompat_eval : ∀ (m : SimplexCategoryᵒᵖ) (s : Δ[n + 1].obj m)
      (ha : s ∈ Λ[n + 1, k].obj m) (hc : s ∈ (stdSimplex.face {k}ᶜ).obj m) (t : Δ[1].obj m),
      (f ≫ M.ι).app m ⟨s, ha⟩ = Hface.app m (faceIso.inv.app m ⟨s, hc⟩, t) := by
    intro m s ha hc t
    let s' : Δ[n].obj m := faceIso.inv.app m ⟨s, hc⟩
    have hδs : (stdSimplex.δ k).app m s' = s := hom_app_eq hfaceComp m ⟨s, hc⟩
    have hs'_mem : s' ∈ ∂Δ[n].obj m := by
      rcases m with ⟨m'⟩
      induction m' using SimplexCategory.rec with | _ d
      rw [mem_horn_iff_notMem_range] at ha
      obtain ⟨j, hjk, hjn⟩ := ha
      rw [mem_boundary_iff_notMem_range]
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      refine ⟨j', fun ⟨a, ha'⟩ => hjn ⟨a, ?_⟩⟩
      rw [← hδs]
      change k.succAbove (s' a) = k.succAbove j'
      rw [ha']
    have hbd_eval : Hface.app m (s', t) = (SSet.yonedaEquiv.symm (E.δ k x₀)).app m s' :=
      hom_app_eq hHfaceBd m (⟨s', hs'_mem⟩, t)
    have hδ_eval : (SSet.yonedaEquiv.symm (E.δ k x₀)).app m s' = w₀.app m s := by
      rw [hye_k]
      change w₀.app m ((stdSimplex.δ k).app m s') = w₀.app m s
      rw [hδs]
    have hw₀_eval : (f ≫ M.ι).app m ⟨s, ha⟩ = w₀.app m s :=
      (hom_app_eq hw₀_horn m ⟨s, ha⟩).symm
    rw [hbd_eval, hδ_eval, hw₀_eval]
  let fBd : (∂Δ[n + 1] : SSet) ⊗ Δ[1] ⟶ E := glueHornFace k (f ≫ M.ι) Hface faceIso.inv hcompat_eval
  have hfBd0 : ι₀ ≫ fBd = ∂Δ[n + 1].ι ≫ w₀ := by
    ext m ⟨s, hs⟩
    change fBd.app m (⟨s, hs⟩, (ι₀ (X := (∂Δ[n + 1] : SSet)).app m ⟨s, hs⟩).2) = w₀.app m s
    rcases hbd_or m s hs with ha | hc
    · rw [glueHornFace_app_horn k _ _ _ _ m s hs ha]
      exact (hom_app_eq hw₀_horn m ⟨s, ha⟩).symm
    · rw [glueHornFace_app_face k _ _ _ _ m s hs hc]
      let s' : Δ[n].obj m := faceIso.inv.app m ⟨s, hc⟩
      have hδs : (stdSimplex.δ k).app m s' = s := hom_app_eq hfaceComp m ⟨s, hc⟩
      have h0 : Hface.app m (s', (ι₀.app m s').2) = (SSet.yonedaEquiv.symm (E.δ k x₀)).app m s' :=
        hom_app_eq hHface0 m s'
      have h0' : (ι₀ (X := (∂Δ[n + 1] : SSet)).app m ⟨s, hs⟩).2 = (ι₀.app m s').2 := rfl
      rw [h0', h0, hye_k]
      change w₀.app m ((stdSimplex.δ k).app m s') = w₀.app m s
      rw [hδs]
  have hfBdP : fBd ≫ p = (∂Δ[n + 1].ι ▷ Δ[1]) ≫ (fst _ _ ≫ b) := by
    ext m ⟨⟨s, hs⟩, t⟩
    change p.app m (fBd.app m (⟨s, hs⟩, t)) = b.app m s
    rcases hbd_or m s hs with ha | hc
    · rw [glueHornFace_app_horn k _ _ _ _ m s hs ha]
      have h1 : (f ≫ M.ι).app m ⟨s, ha⟩ = w₀.app m s := (hom_app_eq hw₀_horn m ⟨s, ha⟩).symm
      rw [h1]
      exact hom_app_eq hw₀_p m s
    · rw [glueHornFace_app_face k _ _ _ _ m s hs hc]
      let s' : Δ[n].obj m := faceIso.inv.app m ⟨s, hc⟩
      have hδs : (stdSimplex.δ k).app m s' = s := hom_app_eq hfaceComp m ⟨s, hc⟩
      have hp1 : p.app m (Hface.app m (s', t)) = (SSet.yonedaEquiv.symm (E.δ k x₀) ≫ p).app m s' :=
        hom_app_eq hHfaceP m (s', t)
      rw [hp1, hye_k, Category.assoc, hw₀_p]
      change b.app m ((stdSimplex.δ k).app m s') = b.app m s
      rw [hδs]
  obtain ⟨K, _, hKBd, hKp⟩ := liftCyl0 hp ∂Δ[n + 1] w₀ fBd hfBd0 (fst _ _ ≫ b)
    (by rw [hw₀_p, ← Category.assoc, ι₀_fst, Category.id_comp]) hfBdP
  let w₁ : Δ[n + 1] ⟶ E := ι₁ ≫ K
  let x₁ : E _⦋n + 1⦌ := SSet.yonedaEquiv w₁
  have hδ_mem_face : ∀ (j : Fin (n + 2)) (m : SimplexCategoryᵒᵖ) (s' : Δ[n].obj m),
      (stdSimplex.δ j).app m s' ∈ (stdSimplex.face {j}ᶜ).obj m := by
    intro j m s'
    rw [stdSimplex.face_singleton_compl, Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨stdSimplex.objEquiv s', by apply stdSimplex.objEquiv.injective; ext a : 3; rfl⟩
  have hx₁_bd : ∀ j : Fin (n + 2), E.δ j x₁ ∈ minLevel hp n := by
    intro j
    have hδj : E.δ j x₁ = SSet.yonedaEquiv (boundary.ι j ≫ ι₁ ≫ fBd) := by
      have h1 : stdSimplex.δ j ≫ w₁ = boundary.ι j ≫ ι₁ ≫ fBd := by
        dsimp only [w₁]
        rw [← boundary.ι_ι j, Category.assoc, ← ι₁_comp_assoc, hKBd]
      rw [← yonedaEquiv_δ_comp j w₁, h1]
    rw [hδj]
    by_cases hjk : j = k
    · subst hjk
      have heq : boundary.ι j ≫ ι₁ ≫ fBd = SSet.yonedaEquiv.symm mFace := by
        ext m s'
        have hc : (stdSimplex.δ j).app m s' ∈ (stdSimplex.face {j}ᶜ).obj m := hδ_mem_face j m s'
        have hinv : faceIso.inv.app m ⟨(stdSimplex.δ j).app m s', hc⟩ = s' := by
          have := hom_app_eq hfaceComp m ⟨(stdSimplex.δ j).app m s', hc⟩
          exact (injective_of_mono ((stdSimplex.δ j).app m)) this
        have hs_bd : (stdSimplex.δ j).app m s' ∈ ∂Δ[n + 1].obj m :=
          face_singleton_compl_le_boundary j m hc
        change fBd.app m (⟨(stdSimplex.δ j).app m s', hs_bd⟩, (ι₁.app m s').2) = _
        rw [glueHornFace_app_face j _ _ _ _ m _ hs_bd hc, hinv]
        exact hom_app_eq hHface1 m s'
      rw [heq, Equiv.apply_symm_apply]
      exact hmFace_mem
    · have heq : boundary.ι j ≫ ι₁ ≫ fBd = horn.ι k j hjk ≫ f ≫ M.ι := by
        ext m s'
        have hc : (stdSimplex.δ j).app m s' ∈ (stdSimplex.face {j}ᶜ).obj m := hδ_mem_face j m s'
        have ha : (stdSimplex.δ j).app m s' ∈ Λ[n + 1, k].obj m := face_le_horn j k hjk m hc
        have hs_bd : (stdSimplex.δ j).app m s' ∈ ∂Δ[n + 1].obj m :=
          face_singleton_compl_le_boundary j m hc
        change fBd.app m (⟨(stdSimplex.δ j).app m s', hs_bd⟩, (ι₁.app m s').2) = _
        rw [glueHornFace_app_horn k _ _ _ _ m _ hs_bd ha]
        rfl
      rw [heq, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (horn.ι k j hjk ≫ f)).2
  obtain ⟨x, hx_mem, hx₁x⟩ := minLevel_complete hp (n := n + 1) hx₁_bd
  let w : Δ[n + 1] ⟶ (M : SSet) := Subcomplex.lift (SSet.yonedaEquiv.symm x) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
    exact hx_mem)
  refine ⟨⟨w, ?_, ?_⟩⟩
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι]
    refine horn.hom_ext' fun j hjk => ?_
    rw [← Category.assoc, horn.ι_ι]
    have h1 : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm x = stdSimplex.δ j ≫ w₁ := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (hx₁x.δ_eq j).symm
    rw [h1]
    have h2 : stdSimplex.δ j ≫ w₁ = boundary.ι j ≫ ι₁ ≫ fBd := by
      dsimp only [w₁]
      rw [← boundary.ι_ι j, Category.assoc, ← ι₁_comp_assoc, hKBd]
    rw [h2]
    ext m s'
    have hc : (stdSimplex.δ j).app m s' ∈ (stdSimplex.face {j}ᶜ).obj m := hδ_mem_face j m s'
    have ha : (stdSimplex.δ j).app m s' ∈ Λ[n + 1, k].obj m := face_le_horn j k hjk m hc
    have hs_bd : (stdSimplex.δ j).app m s' ∈ ∂Δ[n + 1].obj m :=
      face_singleton_compl_le_boundary j m hc
    change fBd.app m (⟨(stdSimplex.δ j).app m s', hs_bd⟩, (ι₁.app m s').2) = _
    rw [glueHornFace_app_horn k _ _ _ _ m _ hs_bd ha]
    rfl
  · change (w ≫ M.ι) ≫ p = b
    rw [Subcomplex.lift_ι]
    have hp1 : SSet.yonedaEquiv.symm x ≫ p = w₁ ≫ p := by
      apply SSet.yonedaEquiv.injective
      simpa [x₁, SSet.yonedaEquiv_comp] using hx₁x.proj_eq.symm
    rw [hp1]
    dsimp only [w₁]
    rw [Category.assoc, hKp, ← Category.assoc, ι₁_fst, Category.id_comp]

-- ============================================================================
-- Section 4: Fiberwise strong deformation retraction H and r
-- ============================================================================

private def sigmaTensorDesc {ι : Type} {F : ι → SSet.{0}} {Y Z : SSet.{0}}
    (g : ∀ i, F i ⊗ Y ⟶ Z) : (∐ F) ⊗ Y ⟶ Z :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight Y) (coproductIsCoproduct F)).desc
    (Cocone.mk Z (Discrete.natTrans fun j => g j.as))

private lemma ι_sigmaTensorDesc {ι : Type} {F : ι → SSet.{0}} {Y Z : SSet.{0}}
    (g : ∀ i, F i ⊗ Y ⟶ Z) (i : ι) :
    (Sigma.ι F i ▷ Y) ≫ sigmaTensorDesc g = g i :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight Y) (coproductIsCoproduct F)).fac
    (Cocone.mk Z (Discrete.natTrans fun j => g j.as)) ⟨i⟩

private lemma sigmaTensor_hom_ext {ι : Type} {F : ι → SSet.{0}} {Y Z : SSet.{0}}
    {f g : (∐ F) ⊗ Y ⟶ Z}
    (h : ∀ i, (Sigma.ι F i ▷ Y) ≫ f = (Sigma.ι F i ▷ Y) ≫ g) : f = g :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight Y) (coproductIsCoproduct F)).hom_ext
    fun ⟨i⟩ => h i

private structure RetractStage {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (d : ℕ) where
  H : (skeletonOfMono (minSubcomplex hp).ι d : SSet) ⊗ Δ[1] ⟶ E
  h₀ : ι₀ ≫ H = (skeletonOfMono (minSubcomplex hp).ι d).ι
  h₁_mem : Subcomplex.range (ι₁ ≫ H) ≤ minSubcomplex hp
  hp_eq : H ≫ p = fst _ _ ≫ (skeletonOfMono (minSubcomplex hp).ι d).ι ≫ p

private def retractStageZero {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    RetractStage hp 0 where
  H := fst _ _ ≫ (skeletonOfMono (minSubcomplex hp).ι 0).ι
  h₀ := by simp
  h₁_mem := by
    rw [← Category.assoc, ι₁_fst, Category.id_comp]
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    rw [skeletonOfMono_zero] at hx
    rcases hx with ⟨y, rfl⟩
    exact y.2
  hp_eq := by simp

private def retractStageStep {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) (d : ℕ)
    (st : RetractStage hp d) :
    { st' : RetractStage hp (d + 1) //
      (relativeCellComplexOfMono.r (minSubcomplex hp).ι d ▷ Δ[1]) ≫ st'.H = st.H } := by
  let M := minSubcomplex hp
  let i := M.ι
  let S := skeletonOfMono i
  let buildCell : ∀ c : relativeCellComplexOfMono.Cell i d,
      { Hc : Δ[d] ⊗ Δ[1] ⟶ E //
        ι₀ ≫ Hc = c.map ∧
        (∂Δ[d].ι ▷ Δ[1]) ≫ Hc = ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i d) ▷ Δ[1]) ≫ st.H ∧
        Hc ≫ p = fst _ _ ≫ c.map ≫ p ∧
        Subcomplex.range (ι₁ ≫ Hc) ≤ M } := fun c => by
    let uc : (∂Δ[d] : SSet) ⟶ (S d : SSet) := c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i d
    have huc_ι : uc ≫ (S d).ι = ∂Δ[d].ι ≫ c.map := by
      dsimp only [uc]
      rw [Category.assoc, relativeCellComplexOfMono.Cell.ι_t_ι_eq_ι_l_b_ι,
        relativeCellComplexOfMono.Cell.ι_b_ι]
    let fS : (∂Δ[d] : SSet) ⊗ Δ[1] ⟶ E := (uc ▷ Δ[1]) ≫ st.H
    have hfS0 : ι₀ ≫ fS = ∂Δ[d].ι ≫ c.map := by
      dsimp only [fS]
      rw [ι₀_comp_assoc, st.h₀, huc_ι]
    have hfSp : fS ≫ p = (∂Δ[d].ι ▷ Δ[1]) ≫ (fst _ _ ≫ c.map ≫ p) := by
      dsimp only [fS]
      rw [Category.assoc, st.hp_eq, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        ← Category.assoc uc, huc_ι, Category.assoc]
    obtain ⟨Kc, hKc0, hKcBd, hKcp⟩ := liftCyl0 hp ∂Δ[d] c.map fS hfS0 (fst _ _ ≫ c.map ≫ p)
      (by rw [← Category.assoc, ι₀_fst, Category.id_comp]) hfSp
    let yc : E _⦋d⦌ := SSet.yonedaEquiv (ι₁ ≫ Kc)
    have hyc_bd : minBoundaryCond hp d yc := by
      cases d with
      | zero => trivial
      | succ d' =>
        intro j
        have h1 : stdSimplex.δ j ≫ ι₁ ≫ Kc = boundary.ι j ≫ uc ≫ ι₁ ≫ st.H := by
          rw [← boundary.ι_ι j, Category.assoc, ← ι₁_comp_assoc, hKcBd]
          dsimp only [fS]
          rw [ι₁_comp_assoc]
        have h2 : E.δ j yc = (ι₁ ≫ st.H).app (op ⦋d'⦌) (SSet.yonedaEquiv (boundary.ι j ≫ uc)) := by
          rw [← yonedaEquiv_δ_comp j (ι₁ ≫ Kc), h1, ← Category.assoc, SSet.yonedaEquiv_comp]
        rw [h2]
        exact st.h₁_mem (op ⦋d'⦌) ⟨SSet.yonedaEquiv (boundary.ι j ≫ uc), rfl⟩
    have hex := minLevel_complete hp hyc_bd
    let mc : E _⦋d⦌ := Classical.choose hex
    have hmc_spec := Classical.choose_spec hex
    have hmc_mem : mc ∈ minLevel hp d := hmc_spec.1
    let Gc : Δ[d] ⊗ Δ[1] ⟶ E := Classical.choose hmc_spec.2
    have hGc_spec := Classical.choose_spec hmc_spec.2
    have hGc0 : ι₀ ≫ Gc = ι₁ ≫ Kc := by
      change ι₀ ≫ Classical.choose hmc_spec.2 = _
      simpa [yc] using hGc_spec.1
    have hGc1 : ι₁ ≫ Gc = SSet.yonedaEquiv.symm mc := hGc_spec.2.1
    have hGcBd : (∂Δ[d].ι ▷ Δ[1]) ≫ Gc = fst _ _ ≫ ∂Δ[d].ι ≫ ι₁ ≫ Kc := by
      change (∂Δ[d].ι ▷ Δ[1]) ≫ Classical.choose hmc_spec.2 = _
      simpa [yc] using hGc_spec.2.2.1
    have hGcp : Gc ≫ p = fst _ _ ≫ (ι₁ ≫ Kc) ≫ p := by
      change Classical.choose hmc_spec.2 ≫ p = _
      simpa [yc, Category.assoc] using hGc_spec.2.2.2
    have hKcp1 : (ι₁ ≫ Kc) ≫ p = c.map ≫ p := by
      rw [Category.assoc, hKcp, ← Category.assoc, ι₁_fst, Category.id_comp]
    let fS2 : (∂Δ[d] : SSet) ⊗ Δ[2] ⟶ E := ((∂Δ[d] : SSet) ◁ stdSimplex.σ (1 : Fin 2)) ≫ fS
    have hS01 : (∂Δ[d].ι ▷ Δ[1]) ≫ Kc = ((∂Δ[d] : SSet) ◁ stdSimplex.δ (2 : Fin 3)) ≫ fS2 := by
      dsimp only [fS2]
      rw [hKcBd, ← Category.assoc, ← whiskerLeft_comp, δ2_comp_σ1, whiskerLeft_id, Category.id_comp]
    have hS12 : (∂Δ[d].ι ▷ Δ[1]) ≫ Gc = ((∂Δ[d] : SSet) ◁ stdSimplex.δ (0 : Fin 3)) ≫ fS2 := by
      dsimp only [fS2]
      rw [hGcBd, ← Category.assoc ((∂Δ[d] : SSet) ◁ _), δ0_comp_σ1, Category.assoc, ← hKcBd,
        ι₁_comp_assoc]
    obtain ⟨Tc, hTc01, hTc12, hTcS, hTcp⟩ := liftTri1 hp ∂Δ[d] Kc Gc fS2
      hGc0.symm hS01 hS12 (fst _ _ ≫ c.map ≫ p)
      (by rw [hKcp, ← Category.assoc (Δ[d] ◁ _), whiskerLeft_fst])
      (by rw [hGcp, hKcp1, ← Category.assoc (Δ[d] ◁ _), whiskerLeft_fst])
      (by
        dsimp only [fS2]
        rw [Category.assoc, hfSp, ← Category.assoc ((∂Δ[d] : SSet) ◁ _), whisker_exchange,
          Category.assoc, whiskerRight_fst_assoc, ← Category.assoc (Δ[d] ◁ _), whiskerLeft_fst,
          whiskerRight_fst_assoc])
    refine ⟨(Δ[d] ◁ stdSimplex.δ (1 : Fin 3)) ≫ Tc, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, ← ι₀_comp_δ2, Category.assoc, hTc01, hKc0]
    · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hTcS]
      dsimp only [fS2]
      rw [← Category.assoc, ← whiskerLeft_comp, δ1_comp_σ1, whiskerLeft_id, Category.id_comp]
    · rw [Category.assoc, hTcp, ← Category.assoc, whiskerLeft_fst]
    · have h1 : ι₁ ≫ (Δ[d] ◁ stdSimplex.δ (1 : Fin 3)) ≫ Tc = SSet.yonedaEquiv.symm mc := by
        rw [← Category.assoc, ι₁_comp_δ1, Category.assoc, hTc12, hGc1]
      rw [h1, Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact hmc_mem
  let Hcells : relativeCellComplexOfMono.sigmaStdSimplex i d ⊗ Δ[1] ⟶ E :=
    sigmaTensorDesc (fun c => (buildCell c).1)
  have hpo := (relativeCellComplexOfMono.isPushout i d).map (MonoidalCategory.tensorRight Δ[1])
  have hpo_compat : (MonoidalCategory.tensorRight Δ[1]).map (relativeCellComplexOfMono.t i d) ≫ st.H =
      (MonoidalCategory.tensorRight Δ[1]).map (relativeCellComplexOfMono.l i d) ≫ Hcells := by
    change (relativeCellComplexOfMono.t i d ▷ Δ[1]) ≫ st.H =
      (relativeCellComplexOfMono.l i d ▷ Δ[1]) ≫ Hcells
    apply sigmaTensor_hom_ext
    intro c
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    change (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i d) ▷ Δ[1] ≫ st.H =
      (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l i d) ▷ Δ[1] ≫ Hcells
    rw [relativeCellComplexOfMono.Cell.ι_l, comp_whiskerRight_assoc]
    dsimp only [Hcells, relativeCellComplexOfMono.Cell.ιSigmaStdSimplex]
    rw [comp_whiskerRight_assoc, ι_sigmaTensorDesc]
    exact (buildCell c).2.2.1.symm
  let H' : (S (d + 1) : SSet) ⊗ Δ[1] ⟶ E := hpo.desc st.H Hcells hpo_compat
  have hH'r : (relativeCellComplexOfMono.r i d ▷ Δ[1]) ≫ H' = st.H :=
    hpo.inl_desc st.H Hcells hpo_compat
  have hH'b : (relativeCellComplexOfMono.b i d ▷ Δ[1]) ≫ H' = Hcells :=
    hpo.inr_desc st.H Hcells hpo_compat
  have hH'0 : ι₀ ≫ H' = (S (d + 1)).ι := by
    refine (relativeCellComplexOfMono.isPushout i d).hom_ext ?_ ?_
    · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hH'r, st.h₀, Subcomplex.homOfLE_ι]
    · apply Limits.Sigma.hom_ext
      intro c
      have h1 : c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫ ι₀ ≫ H' =
          ι₀ ≫ (buildCell c).1 := by
        rw [← ι₀_comp_assoc, hH'b, ← ι₀_comp_assoc, ι_sigmaTensorDesc]
      change c.ιSigmaStdSimplex ≫ (relativeCellComplexOfMono.b i d ≫ ι₀ ≫ H') =
        c.ιSigmaStdSimplex ≫ (relativeCellComplexOfMono.b i d ≫ (S (d + 1)).ι)
      rw [h1, (buildCell c).2.1, relativeCellComplexOfMono.Cell.ι_b_ι]
  have hH'p : H' ≫ p = fst _ _ ≫ (S (d + 1)).ι ≫ p := by
    refine hpo.hom_ext ?_ ?_
    · change (relativeCellComplexOfMono.r i d ▷ Δ[1]) ≫ H' ≫ p =
        (relativeCellComplexOfMono.r i d ▷ Δ[1]) ≫ fst _ _ ≫ (S (d + 1)).ι ≫ p
      rw [← Category.assoc, hH'r, st.hp_eq, whiskerRight_fst_assoc, Subcomplex.homOfLE_ι_assoc]
    · change (relativeCellComplexOfMono.b i d ▷ Δ[1]) ≫ H' ≫ p =
        (relativeCellComplexOfMono.b i d ▷ Δ[1]) ≫ fst _ _ ≫ (S (d + 1)).ι ≫ p
      rw [← Category.assoc, hH'b]
      apply sigmaTensor_hom_ext
      intro c
      rw [← Category.assoc, ι_sigmaTensorDesc, (buildCell c).2.2.2.1,
        ← comp_whiskerRight_assoc, whiskerRight_fst_assoc, Category.assoc,
        relativeCellComplexOfMono.Cell.ι_b_ι_assoc]
  have hH'1_mem : Subcomplex.range (ι₁ ≫ H') ≤ M := by
    rintro m _ ⟨x, rfl⟩
    have hx : x ∈ Set.range ((relativeCellComplexOfMono.r i d).app m) ∪
        Set.range ((relativeCellComplexOfMono.b i d).app m) := by
      rw [relativeCellComplexOfMono.range_r_app_union_range_b_app]; trivial
    rcases hx with ⟨x₀, rfl⟩ | ⟨y, rfl⟩
    · have h1 : (ι₁ ≫ H').app m ((relativeCellComplexOfMono.r i d).app m x₀) =
          (ι₁ ≫ st.H).app m x₀ := by
        have hcomp : relativeCellComplexOfMono.r i d ≫ ι₁ ≫ H' = ι₁ ≫ st.H := by
          rw [← ι₁_comp_assoc, hH'r]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp m) x₀
      rw [h1]
      exact st.h₁_mem m ⟨x₀, rfl⟩
    · rcases m with ⟨m'⟩
      induction m' using SimplexCategory.rec with | _ k
      obtain ⟨c, s, rfl⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective y
      have h1 : (ι₁ ≫ H').app (op ⦋k⦌)
          ((relativeCellComplexOfMono.b i d).app (op ⦋k⦌) (c.ιSigmaStdSimplex.app (op ⦋k⦌) s)) =
          (ι₁ ≫ (buildCell c).1).app (op ⦋k⦌) s := by
        have hcomp : c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫ ι₁ ≫ H' =
            ι₁ ≫ (buildCell c).1 := by
          rw [← ι₁_comp_assoc, hH'b, ← ι₁_comp_assoc, ι_sigmaTensorDesc]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋k⦌)) s
      rw [h1]
      exact (buildCell c).2.2.2.2 (op ⦋k⦌) ⟨s, rfl⟩
  exact ⟨⟨H', hH'0, hH'1_mem, hH'p⟩, hH'r⟩

private def retractTower {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    (d : ℕ) → RetractStage hp d :=
  Nat.rec (motive := fun d => RetractStage hp d)
    (retractStageZero hp)
    (fun d prev => (retractStageStep hp d prev).1)

private lemma retractTower_compat {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    ∀ {a b : ℕ} (hab : a ≤ b),
      (Subcomplex.homOfLE ((skeletonOfMono (minSubcomplex hp).ι).monotone hab) ▷ Δ[1]) ≫
        (retractTower hp b).H = (retractTower hp a).H := by
  intro a b hab
  induction hab with
  | refl =>
    have h1 : Subcomplex.homOfLE ((skeletonOfMono (minSubcomplex hp).ι).monotone (le_refl a)) =
        𝟙 ((skeletonOfMono (minSubcomplex hp).ι a : SSet)) := rfl
    rw [h1, id_whiskerRight, Category.id_comp]
  | @step m h ih =>
    have hfac : Subcomplex.homOfLE ((skeletonOfMono (minSubcomplex hp).ι).monotone (Nat.le_succ_of_le h)) =
        Subcomplex.homOfLE ((skeletonOfMono (minSubcomplex hp).ι).monotone h) ≫
        relativeCellComplexOfMono.r (minSubcomplex hp).ι m := rfl
    rw [hfac, comp_whiskerRight_assoc]
    have hstep : (relativeCellComplexOfMono.r (minSubcomplex hp).ι m ▷ Δ[1]) ≫
        (retractTower hp (m + 1)).H = (retractTower hp m).H :=
      (retractStageStep hp m (retractTower hp m)).2
    rw [hstep, ih]

private def minRetractData {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    { r : E ⟶ (minSubcomplex hp : SSet) //
      (minSubcomplex hp).ι ≫ r = 𝟙 _ ∧
      r ≫ (minSubcomplex hp).ι ≫ p = p ∧
      ∃ H : E ⊗ Δ[1] ⟶ E,
        ι₀ ≫ H = 𝟙 E ∧
        ι₁ ≫ H = r ≫ (minSubcomplex hp).ι ∧
        H ≫ p = fst _ _ ≫ p } := by
  let M := minSubcomplex hp
  let S := skeletonOfMono M.ι
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (e : E.obj m), e ∈ (S (m.unop.len + 1)).obj m := by
    intro m e
    rcases m with ⟨m'⟩
    induction m' using SimplexCategory.rec with | _ k
    rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self k)]
    trivial
  have hcompat_app : ∀ {a b : ℕ} (hab : a ≤ b) (m : SimplexCategoryᵒᵖ) (e : E.obj m)
      (ha : e ∈ (S a).obj m) (t : Δ[1].obj m),
      (retractTower hp b).H.app m (Prod.mk (⟨e, (S.monotone hab) m ha⟩ : (S b).obj m) t) =
      (retractTower hp a).H.app m (Prod.mk (⟨e, ha⟩ : (S a).obj m) t) := by
    intro a b hab m e ha t
    exact hom_app_eq (retractTower_compat hp hab) m ((⟨e, ha⟩, t) : ((S a : SSet) ⊗ Δ[1]).obj m)
  let H : E ⊗ Δ[1] ⟶ E :=
    { app := fun m => ↾fun z =>
        (retractTower hp (m.unop.len + 1)).H.app m
          (Prod.mk (⟨z.1, hmem m z.1⟩ : (S (m.unop.len + 1)).obj m) z.2)
      naturality := fun m n φ => by
        ext ⟨e, t⟩
        let N := max (m.unop.len + 1) (n.unop.len + 1)
        have hmN : m.unop.len + 1 ≤ N := le_max_left _ _
        have hnN : n.unop.len + 1 ≤ N := le_max_right _ _
        change (retractTower hp (n.unop.len + 1)).H.app n
            (Prod.mk (⟨E.map φ e, hmem n (E.map φ e)⟩ : (S (n.unop.len + 1)).obj n) (Δ[1].map φ t)) =
          E.map φ ((retractTower hp (m.unop.len + 1)).H.app m
            (Prod.mk (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m) t))
        rw [← hcompat_app hnN n (E.map φ e) (hmem n (E.map φ e)) (Δ[1].map φ t)]
        rw [← hcompat_app hmN m e (hmem m e) t]
        exact NatTrans.naturality_apply (retractTower hp N).H φ
          ((⟨e, S.monotone hmN m (hmem m e)⟩, t) : ((S N : SSet) ⊗ Δ[1]).obj m) }
  have hH0 : ι₀ ≫ H = 𝟙 E := by
    ext m e
    change (retractTower hp (m.unop.len + 1)).H.app m
      (Prod.mk (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m) (ι₀.app m e).2) = e
    exact hom_app_eq (retractTower hp (m.unop.len + 1)).h₀ m
      (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m)
  have hHp : H ≫ p = fst _ _ ≫ p := by
    ext m ⟨e, t⟩
    change p.app m ((retractTower hp (m.unop.len + 1)).H.app m
      (Prod.mk (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m) t)) = p.app m e
    exact hom_app_eq (retractTower hp (m.unop.len + 1)).hp_eq m
      ((⟨e, hmem m e⟩, t) : ((S (m.unop.len + 1) : SSet) ⊗ Δ[1]).obj m)
  have hH1_mem : Subcomplex.range (ι₁ ≫ H) ≤ M := by
    rintro m _ ⟨e, rfl⟩
    change (retractTower hp (m.unop.len + 1)).H.app m
      (Prod.mk (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m) (ι₁.app m e).2) ∈ M.obj m
    exact (retractTower hp (m.unop.len + 1)).h₁_mem m
      ⟨(⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m), rfl⟩
  let r : E ⟶ (M : SSet) := Subcomplex.lift (ι₁ ≫ H) hH1_mem
  have hr_ι : r ≫ M.ι = ι₁ ≫ H := Subcomplex.lift_ι _ _
  have hι_r : M.ι ≫ r = 𝟙 (M : SSet) := by
    rw [← cancel_mono M.ι, Category.assoc, hr_ι, Category.id_comp]
    ext m ⟨e, he⟩
    have he0 : e ∈ (S 0).obj m := by
      rw [skeletonOfMono_zero]
      exact ⟨⟨e, he⟩, rfl⟩
    change (retractTower hp (m.unop.len + 1)).H.app m
      (Prod.mk (⟨e, hmem m e⟩ : (S (m.unop.len + 1)).obj m) (ι₁.app m e).2) = e
    rw [hcompat_app (Nat.zero_le _) m e he0]
    rfl
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [← Category.assoc, hr_ι, Category.assoc, hHp, ← Category.assoc, ι₁_fst, Category.id_comp]
  exact ⟨r, hι_r, hrp, H, hH0, hr_ι.symm, hHp⟩

-- ============================================================================
-- Section 5: r is a trivial Kan fibration (I.rlp r)
-- ============================================================================

private lemma minRetract_trivFib {E B : SSet.{0}} {p : E ⟶ B} (hp : J.rlp p) :
    I.rlp (minRetractData hp).1 := by
  let M := minSubcomplex hp
  let q : (M : SSet) ⟶ B := M.ι ≫ p
  have hq : J.rlp q := minSubcomplex_kanFib hp
  let r : E ⟶ (M : SSet) := (minRetractData hp).1
  have hιr : M.ι ≫ r = 𝟙 (M : SSet) := (minRetractData hp).2.1
  have hrq : r ≫ q = p := (minRetractData hp).2.2.1
  obtain ⟨H, hH0, hH1, hHp⟩ := (minRetractData hp).2.2.2
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} hsq => ⟨?_⟩⟩
  let b : Δ[n] ⟶ B := v ≫ q
  have hu_r : u ≫ r = ∂Δ[n].ι ≫ v := hsq.w
  have hu_p : u ≫ p = ∂Δ[n].ι ≫ b := by
    rw [← hrq, ← Category.assoc, hu_r, Category.assoc]
  let fS_M : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ (M : SSet) := (u ▷ Δ[1]) ≫ H ≫ r
  obtain ⟨L, hL0, hLBd, hLq⟩ := liftCyl0 hq ∂Δ[n] v fS_M
    (by
      dsimp only [fS_M]
      rw [ι₀_comp_assoc, ← Category.assoc ι₀ H r, hH0, Category.id_comp, hu_r])
    (fst _ _ ≫ b)
    (by dsimp only [b, q]; rw [← Category.assoc ι₀, ι₀_fst, Category.id_comp])
    (by
      dsimp only [fS_M]
      rw [Category.assoc, Category.assoc, hrq, hHp, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        hu_p])
  let v' : Δ[n] ⟶ (M : SSet) := ι₁ ≫ L
  have hv'_bd : ∂Δ[n].ι ≫ v' = u ≫ r := by
    dsimp only [v']
    rw [← ι₁_comp_assoc, hLBd]
    dsimp only [fS_M]
    rw [ι₁_comp_assoc, ← Category.assoc ι₁ H r, hH1, Category.assoc, hιr, Category.comp_id]
  have hv'_q : v' ≫ q = b := by
    dsimp only [v']
    rw [Category.assoc, hLq, ← Category.assoc, ι₁_fst, Category.id_comp]
  let fS_E : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ E := (u ▷ Δ[1]) ≫ H
  obtain ⟨K, hK1, hKBd, hKp⟩ := liftCyl1 hp ∂Δ[n] (v' ≫ M.ι) fS_E
    (by dsimp only [fS_E]; rw [ι₁_comp_assoc, hH1, ← Category.assoc u, ← hv'_bd, Category.assoc])
    (fst _ _ ≫ b)
    (by rw [Category.assoc, hv'_q, ← Category.assoc ι₁, ι₁_fst, Category.id_comp])
    (by dsimp only [fS_E]; rw [Category.assoc, hHp, whiskerRight_fst_assoc,
          whiskerRight_fst_assoc, hu_p])
  let w : Δ[n] ⟶ E := ι₀ ≫ K
  have hw_bd : ∂Δ[n].ι ≫ w = u := by
    dsimp only [w]
    rw [← ι₀_comp_assoc, hKBd]
    dsimp only [fS_E]
    rw [ι₀_comp_assoc, hH0, Category.comp_id]
  let fS2 : (∂Δ[n] : SSet) ⊗ Δ[2] ⟶ (M : SSet) := ((∂Δ[n] : SSet) ◁ stdSimplex.σ (0 : Fin 2)) ≫ fS_M
  have h2_match : ι₁ ≫ (K ≫ r) = ι₁ ≫ L := by
    rw [← Category.assoc, hK1, Category.assoc, hιr, Category.comp_id]
  have hS02 : (∂Δ[n].ι ▷ Δ[1]) ≫ (K ≫ r) = ((∂Δ[n] : SSet) ◁ stdSimplex.δ (1 : Fin 3)) ≫ fS2 := by
    dsimp only [fS2]
    rw [← Category.assoc, hKBd, ← Category.assoc, ← whiskerLeft_comp, δ1_comp_σ0,
      whiskerLeft_id, Category.id_comp]
    rfl
  have hS12 : (∂Δ[n].ι ▷ Δ[1]) ≫ L = ((∂Δ[n] : SSet) ◁ stdSimplex.δ (0 : Fin 3)) ≫ fS2 := by
    dsimp only [fS2]
    rw [hLBd, ← Category.assoc, ← whiskerLeft_comp, δ0_comp_σ0, whiskerLeft_id, Category.id_comp]
  obtain ⟨T, hT02, hT12, hTS, hTq⟩ := liftTri2 hq ∂Δ[n] (K ≫ r) L fS2
    h2_match hS02 hS12 (fst _ _ ≫ b)
    (by rw [Category.assoc, hrq, hKp, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
    (by rw [hLq, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
    (by
      dsimp only [fS2, fS_M]
      rw [Category.assoc, Category.assoc, Category.assoc, hrq, hHp,
        whiskerRight_fst_assoc, whiskerRight_fst_assoc, hu_p, ← Category.assoc ((∂Δ[n] : SSet) ◁ _),
        whiskerLeft_fst])
  let G : Δ[n] ⊗ Δ[1] ⟶ E := (Δ[n] ◁ stdSimplex.δ (2 : Fin 3)) ≫ T ≫ M.ι
  have hG0 : ι₀ ≫ G = w ≫ r ≫ M.ι := by
    dsimp only [G, w]
    rw [← Category.assoc, ι₀_comp_δ2, Category.assoc, ← Category.assoc (Δ[n] ◁ stdSimplex.δ 1) T M.ι,
      hT02, Category.assoc, Category.assoc]
  have hG1 : ι₁ ≫ G = v ≫ M.ι := by
    dsimp only [G]
    rw [← Category.assoc, ι₁_comp_δ2, Category.assoc, ← Category.assoc (Δ[n] ◁ stdSimplex.δ 0) T M.ι,
      hT12, ← Category.assoc, hL0]
  have hGBd : (∂Δ[n].ι ▷ Δ[1]) ≫ G = fst _ _ ≫ ∂Δ[n].ι ≫ w ≫ r ≫ M.ι := by
    dsimp only [G]
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc (∂Δ[n].ι ▷ Δ[2]) T M.ι, hTS]
    dsimp only [fS2]
    rw [← Category.assoc, ← Category.assoc, δ2_comp_σ0, Category.assoc, Category.assoc]
    dsimp only [fS_M]
    congr 1
    rw [← Category.assoc ι₀, ι₀_comp_assoc, ← Category.assoc ι₀ H r, hH0, Category.id_comp,
      ← hw_bd, Category.assoc, Category.assoc]
  have hGp : G ≫ p = fst _ _ ≫ (w ≫ r ≫ M.ι) ≫ p := by
    dsimp only [G]
    rw [Category.assoc, Category.assoc, hTq, ← Category.assoc, whiskerLeft_fst]
    have hwp : (w ≫ r ≫ M.ι) ≫ p = b := by
      dsimp only [w]
      rw [Category.assoc, Category.assoc, Category.assoc, hrq, hKp, ← Category.assoc, ι₀_fst,
        Category.id_comp]
    rw [hwp]
  have heq_x : SSet.yonedaEquiv (w ≫ r ≫ M.ι) = SSet.yonedaEquiv (v ≫ M.ι) := by
    refine minLevel_minimal hp ?_ ?_ ⟨G, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (w ≫ r)).2
    · rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv v).2
    · simpa using hG0
    · simpa using hG1
    · simpa using hGBd
    · simpa using hGp
  have hwr : w ≫ r = v := by
    rw [← cancel_mono M.ι]
    exact SSet.yonedaEquiv.injective (by simpa [Category.assoc] using heq_x)
  exact ⟨⟨w, hw_bd, hwr⟩⟩

-- ============================================================================
-- Section 6: Local triviality of minimal Kan fibrations
-- ============================================================================

private lemma isIso_of_homotopic_id {Q B : SSet.{0}} {π : Q ⟶ B} (hπ : J.rlp π)
    (hmin : IsMinimal π) (f : Q ⟶ Q) (hfπ : f ≫ π = π)
    (H : Q ⊗ Δ[1] ⟶ Q) (hH0 : ι₀ ≫ H = 𝟙 Q) (hH1 : ι₁ ≫ H = f)
    (hHπ : H ≫ π = fst _ _ ≫ π) : IsIso f := by
  have hbij : ∀ n : ℕ, Function.Bijective (f.app (op ⦋n⦌)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      -- Step A: Injectivity at dimension n
      have hinj : Function.Injective (f.app (op ⦋n⦌)) := by
        intro x y hxy
        have hbd : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm y := by
          cases n with
          | zero =>
            ext
          | succ m =>
            refine boundary.hom_ext fun j => ?_
            rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            apply (ih m (Nat.lt_succ_self m)).1
            have hnatx := NatTrans.naturality_apply f (SimplexCategory.δ j).op x
            have hnaty := NatTrans.naturality_apply f (SimplexCategory.δ j).op y
            change f.app (op ⦋m⦌) (Q.map (SimplexCategory.δ j).op x) =
              f.app (op ⦋m⦌) (Q.map (SimplexCategory.δ j).op y)
            rw [hnatx, hnaty, hxy]
        let Hx : Δ[n] ⊗ Δ[1] ⟶ Q := (SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ H
        let Hy : Δ[n] ⊗ Δ[1] ⟶ Q := (SSet.yonedaEquiv.symm y ▷ Δ[1]) ≫ H
        have hfx : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm y ≫ f := by
          apply SSet.yonedaEquiv.injective
          simpa [SSet.yonedaEquiv_comp] using hxy
        have hπxy : SSet.yonedaEquiv.symm x ≫ π = SSet.yonedaEquiv.symm y ≫ π := by
          rw [← hfπ, ← Category.assoc, hfx, Category.assoc]
        let fS : (∂Δ[n] : SSet) ⊗ Δ[2] ⟶ Q :=
          ((∂Δ[n] : SSet) ◁ stdSimplex.σ (0 : Fin 2)) ≫ ((∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ▷ Δ[1]) ≫ H
        obtain ⟨T, hT02, hT12, hTS, hTπ⟩ := liftTri2 hπ ∂Δ[n] Hx Hy fS
          (by dsimp only [Hx, Hy]; rw [ι₁_comp_assoc, ι₁_comp_assoc, hH1, hfx])
          (by
            dsimp only [Hx, fS]
            rw [← comp_whiskerRight_assoc, ← Category.assoc, ← whiskerLeft_comp, δ1_comp_σ0,
              whiskerLeft_id, Category.id_comp])
          (by
            dsimp only [Hy, fS]
            rw [← comp_whiskerRight_assoc, ← hbd, ← Category.assoc, ← whiskerLeft_comp, δ0_comp_σ0,
              whiskerLeft_id, Category.id_comp])
          (fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ π)
          (by dsimp only [Hx]; rw [Category.assoc, hHπ, whiskerRight_fst_assoc, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
          (by dsimp only [Hy]; rw [Category.assoc, hHπ, whiskerRight_fst_assoc, ← hπxy, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
          (by
            dsimp only [fS]
            rw [Category.assoc, Category.assoc, hHπ, whiskerRight_fst_assoc, ← Category.assoc,
              whiskerLeft_fst, whiskerRight_fst_assoc, Category.assoc])
        refine hmin n x y ⟨(Δ[n] ◁ stdSimplex.δ (2 : Fin 3)) ≫ T, ?_, ?_, ?_, ?_⟩
        · rw [← Category.assoc, ι₀_comp_δ2, Category.assoc, hT02]
          dsimp only [Hx]
          rw [ι₀_comp_assoc, hH0, Category.comp_id]
        · rw [← Category.assoc, ι₁_comp_δ2, Category.assoc, hT12]
          dsimp only [Hy]
          rw [ι₀_comp_assoc, hH0, Category.comp_id]
        · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hTS]
          dsimp only [fS]
          rw [← Category.assoc, δ2_comp_σ0, Category.assoc, ι₀_comp_assoc, hH0, Category.comp_id]
        · rw [Category.assoc, hTπ, ← Category.assoc, whiskerLeft_fst]
      -- Step B: Surjectivity at dimension n
      have hsurj : Function.Surjective (f.app (op ⦋n⦌)) := by
        intro z
        -- First show f restricts to an iso on Q.skeleton n
        have hf_sk_le : Subcomplex.range ((Q.skeleton n).ι ≫ f) ≤ Q.skeleton n := by
          rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
          rw [Subcomplex.le_iff_contains_nonDegenerate]
          intro d ⟨a, ha⟩ hmem
          have hd : d < n := (Q.mem_skeleton_obj_iff_of_nonDegenerate ⟨a, ha⟩ n).mp hmem
          change f.app (op ⦋d⦌) a ∈ (Q.skeleton n).obj (op ⦋d⦌)
          rw [Q.skeleton_obj_eq_top hd]
          trivial
        let fSk : (Q.skeleton n : SSet) ⟶ (Q.skeleton n : SSet) :=
          Subcomplex.lift ((Q.skeleton n).ι ≫ f) hf_sk_le
        have hnondeg : ∀ {d : ℕ} (hd : d < n) (a : Q _⦋d⦌),
            a ∈ Q.nonDegenerate d → f.app (op ⦋d⦌) a ∈ Q.nonDegenerate d := by
          intro d hd a ha hdeg
          rw [mem_nonDegenerate_iff_notMem_degenerate] at ha
          rw [mem_degenerate_iff] at hdeg
          obtain ⟨m, hm, g, _, y, hy⟩ := hdeg
          obtain ⟨y', hy'⟩ := (ih m (lt_trans hm hd)).2 y
          have hfy : f.app (op ⦋d⦌) (Q.map g.op y') = f.app (op ⦋d⦌) a := by
            rw [NatTrans.naturality_apply f g.op y', hy', hy]
          have ha_eq : Q.map g.op y' = a := (ih d hd).1 hfy
          exact ha ⟨m, hm, g, y', ha_eq⟩
        have hfSk_iso : IsIso fSk := by
          rw [NatTrans.isIso_iff_isIso_app]
          intro m
          rcases m with ⟨m'⟩
          induction m' using SimplexCategory.rec with | _ k
          rw [isIso_iff_bijective]
          constructor
          · intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
            have hfeq : f.app (op ⦋k⦌) a₁ = f.app (op ⦋k⦌) a₂ := congrArg Subtype.val heq
            obtain ⟨d₁, g₁, _, y₁, rfl⟩ := Q.exists_nonDegenerate a₁
            obtain ⟨d₂, g₂, _, y₂, rfl⟩ := Q.exists_nonDegenerate a₂
            have hd₁ : d₁ < n := by
              rw [← Q.mem_skeleton_obj_iff_of_nonDegenerate y₁ n]
              have := isSplitEpi_of_epi g₁
              have hsec : Q.map (section_ g₁).op (Q.map g₁.op y₁.1) = y₁.1 := by
                change (Q.map g₁.op ≫ Q.map (section_ g₁).op) y₁.1 = y₁.1
                rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsSplitEpi.id, op_id,
                  CategoryTheory.Functor.map_id]; rfl
              rw [← hsec]
              exact (Q.skeleton n).map (section_ g₁).op ha₁
            have hd₂ : d₂ < n := by
              rw [← Q.mem_skeleton_obj_iff_of_nonDegenerate y₂ n]
              have := isSplitEpi_of_epi g₂
              have hsec : Q.map (section_ g₂).op (Q.map g₂.op y₂.1) = y₂.1 := by
                change (Q.map g₂.op ≫ Q.map (section_ g₂).op) y₂.1 = y₂.1
                rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsSplitEpi.id, op_id,
                  CategoryTheory.Functor.map_id]; rfl
              rw [← hsec]
              exact (Q.skeleton n).map (section_ g₂).op ha₂
            have hnat1 : f.app (op ⦋k⦌) (Q.map g₁.op y₁.1) = Q.map g₁.op (f.app (op ⦋d₁⦌) y₁.1) :=
              ConcreteCategory.congr_hom (f.naturality g₁.op) y₁.1
            have hnat2 : f.app (op ⦋k⦌) (Q.map g₂.op y₂.1) = Q.map g₂.op (f.app (op ⦋d₂⦌) y₂.1) :=
              ConcreteCategory.congr_hom (f.naturality g₂.op) y₂.1
            rw [hnat1, hnat2] at hfeq
            let fy₁ : Q.nonDegenerate d₁ := ⟨f.app (op ⦋d₁⦌) y₁.1, hnondeg hd₁ y₁.1 y₁.2⟩
            let fy₂ : Q.nonDegenerate d₂ := ⟨f.app (op ⦋d₂⦌) y₂.1, hnondeg hd₂ y₂.1 y₂.2⟩
            have hd_eq : d₁ = d₂ :=
              Q.unique_nonDegenerate_dim (Q.map g₁.op fy₁.1) g₁ fy₁ rfl g₂ fy₂ hfeq
            subst hd_eq
            have hfy_eq : fy₁ = fy₂ :=
              Q.unique_nonDegenerate_simplex (Q.map g₁.op fy₁.1) g₁ fy₁ rfl g₂ fy₂ hfeq
            have hy_eq : y₁ = y₂ := Subtype.ext ((ih d₁ hd₁).1 (congrArg Subtype.val hfy_eq))
            subst hy_eq
            have hg_eq : g₁ = g₂ :=
              Q.unique_nonDegenerate_map (Q.map g₁.op fy₁.1) g₁ fy₁ rfl g₂ fy₁ hfeq
            subst hg_eq
            rfl
          · intro ⟨a, ha⟩
            obtain ⟨d, g, _, y, rfl⟩ := Q.exists_nonDegenerate a
            have hd : d < n := by
              rw [← Q.mem_skeleton_obj_iff_of_nonDegenerate y n]
              have := isSplitEpi_of_epi g
              have hsec : Q.map (section_ g).op (Q.map g.op y.1) = y.1 := by
                change (Q.map g.op ≫ Q.map (section_ g).op) y.1 = y.1
                rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsSplitEpi.id, op_id,
                  CategoryTheory.Functor.map_id]; rfl
              rw [← hsec]
              exact (Q.skeleton n).map (section_ g).op ha
            obtain ⟨y', hy'⟩ := (ih d hd).2 y.1
            have hy'_mem : y' ∈ (Q.skeleton n).obj (op ⦋d⦌) := by
              rw [Q.skeleton_obj_eq_top hd]; trivial
            refine ⟨⟨Q.map g.op y', (Q.skeleton n).map g.op hy'_mem⟩, ?_⟩
            apply Subtype.ext
            change f.app (op ⦋k⦌) (Q.map g.op y') = Q.map g.op y.1
            rw [NatTrans.naturality_apply f g.op y', hy']
        -- Lift boundary of z through fSk⁻¹ to get u : ∂Δ[n] ⟶ Q with u ≫ f = ∂Δ[n].ι ≫ z
        have hz_bd_le : Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z) ≤ Q.skeleton n := by
          rintro m _ ⟨s, rfl⟩
          rcases m with ⟨m'⟩
          induction m' using SimplexCategory.rec with | _ k
          obtain ⟨d, g, _, y, hy⟩ := (∂Δ[n] : SSet).exists_nonDegenerate s
          have hd : d < n := dim_lt_of_nonDegenerate (X := (∂Δ[n] : SSet)) y n
          have h1 : (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z).app (op ⦋k⦌) s =
              Q.map g.op ((∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z).app (op ⦋d⦌) y.1) := by
            rw [hy]
            exact NatTrans.naturality_apply (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z) g.op y.1
          rw [h1]
          exact (Q.skeleton n).map g.op (by rw [Q.skeleton_obj_eq_top hd]; trivial)
        let u : (∂Δ[n] : SSet) ⟶ Q :=
          Subcomplex.lift (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z) hz_bd_le ≫ inv fSk ≫ (Q.skeleton n).ι
        have huf : u ≫ f = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z := by
          dsimp only [u]
          rw [Category.assoc, Category.assoc]
          have hfk : (Q.skeleton n).ι ≫ f = fSk ≫ (Q.skeleton n).ι := (Subcomplex.lift_ι _ _).symm
          rw [hfk, ← Category.assoc (inv fSk), IsIso.inv_hom_id, Category.id_comp, Subcomplex.lift_ι]
        have huπ : u ≫ π = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z ≫ π := by
          calc u ≫ π = u ≫ f ≫ π := by rw [hfπ]
            _ = (u ≫ f) ≫ π := (Category.assoc _ _ _).symm
            _ = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z ≫ π := by rw [huf, Category.assoc]
        -- Lift cylinder K : Δ[n] ⊗ Δ[1] ⟶ Q from z at t = 1 and (u ▷ Δ[1]) ≫ H on ∂Δ[n] ⊗ Δ[1]
        obtain ⟨K, hK1, hKBd, hKπ⟩ := liftCyl1 hπ ∂Δ[n] (SSet.yonedaEquiv.symm z) ((u ▷ Δ[1]) ≫ H)
          (by rw [ι₁_comp_assoc, hH1, huf])
          (fst _ _ ≫ SSet.yonedaEquiv.symm z ≫ π)
          (by rw [← Category.assoc, ι₁_fst, Category.id_comp])
          (by rw [Category.assoc, hHπ, whiskerRight_fst_assoc, whiskerRight_fst_assoc, huπ])
        let x : Q _⦋n⦌ := SSet.yonedaEquiv (ι₀ ≫ K)
        have hx_bd : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = u := by
          have : SSet.yonedaEquiv.symm x = ι₀ ≫ K := by simp [x]
          rw [this, ← ι₀_comp_assoc, hKBd, ι₀_comp_assoc, hH0, Category.comp_id]
        -- Compare K and (x ▷ Δ[1]) ≫ H via Λ[2, 0]
        let Hx : Δ[n] ⊗ Δ[1] ⟶ Q := (SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ H
        let fS2 : (∂Δ[n] : SSet) ⊗ Δ[2] ⟶ Q :=
          ((∂Δ[n] : SSet) ◁ stdSimplex.σ (1 : Fin 2)) ≫ (u ▷ Δ[1]) ≫ H
        have hx_eq : SSet.yonedaEquiv.symm x = ι₀ ≫ K := by simp [x]
        have hxπ : SSet.yonedaEquiv.symm x ≫ π = SSet.yonedaEquiv.symm z ≫ π := by
          rw [hx_eq, Category.assoc, hKπ, ← Category.assoc, ι₀_fst, Category.id_comp]
        obtain ⟨T, hT01, hT02, hTS, hTπ⟩ := liftTri0 hπ ∂Δ[n] K Hx fS2
          (by dsimp only [Hx]; rw [ι₀_comp_assoc, hH0, Category.comp_id, hx_eq])
          (by
            dsimp only [fS2]
            rw [hKBd, ← Category.assoc, ← whiskerLeft_comp, δ2_comp_σ1, whiskerLeft_id, Category.id_comp])
          (by
            dsimp only [Hx, fS2]
            rw [← comp_whiskerRight_assoc, hx_bd, ← Category.assoc, ← whiskerLeft_comp, δ1_comp_σ1,
              whiskerLeft_id, Category.id_comp])
          (fst _ _ ≫ SSet.yonedaEquiv.symm z ≫ π)
          (by rw [hKπ, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
          (by dsimp only [Hx]; rw [Category.assoc, hHπ, whiskerRight_fst_assoc, hxπ, ← Category.assoc (Δ[n] ◁ _), whiskerLeft_fst])
          (by
            dsimp only [fS2]
            rw [Category.assoc, Category.assoc, hHπ, whiskerRight_fst_assoc, ← Category.assoc,
              whiskerLeft_fst, whiskerRight_fst_assoc, huπ])
        -- Restrict T to edge 1 -> 2 (δ 0) to get SimplexEquiv π z (f x)
        have hzf : z = f.app (op ⦋n⦌) x := by
          refine hmin n z (f.app (op ⦋n⦌) x) ⟨(Δ[n] ◁ stdSimplex.δ (0 : Fin 3)) ≫ T, ?_, ?_, ?_, ?_⟩
          · rw [← Category.assoc, ← ι₁_comp_δ2, Category.assoc, hT01, hK1]
          · rw [← Category.assoc, ← ι₁_comp_δ1, Category.assoc, hT02]
            dsimp only [Hx]
            rw [ι₁_comp_assoc, hH1]
            apply SSet.yonedaEquiv.injective
            simp
          · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hTS]
            dsimp only [fS2]
            rw [← Category.assoc, δ0_comp_σ1, Category.assoc, ι₁_comp_assoc, hH1, huf]
          · rw [Category.assoc, hTπ, ← Category.assoc, whiskerLeft_fst]
        exact ⟨x, hzf.symm⟩
      exact ⟨hinj, hsurj⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rcases m with ⟨m'⟩
  induction m' using SimplexCategory.rec with | _ n
  rw [isIso_iff_bijective]
  exact hbij n

private def simplexContraction (k : ℕ) : (Δ[k] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[k] where
  app m := ↾fun z =>
    stdSimplex.objMk
      { toFun := fun j => if stdSimplex.asOrderHom z.2 j = 0 then 0 else stdSimplex.asOrderHom z.1 j
        monotone' := fun j₁ j₂ h => by
          dsimp
          split_ifs with h1 h2 h3
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            have hle : stdSimplex.asOrderHom z.2 j₁ ≤ stdSimplex.asOrderHom z.2 j₂ :=
              (stdSimplex.asOrderHom z.2).monotone h
            rw [h3] at hle
            exact h1 (Fin.le_zero_iff.mp hle)
          · exact (stdSimplex.asOrderHom z.1).monotone h }
  naturality m₁ m₂ φ := by
    ext ⟨a, t⟩
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (if stdSimplex.asOrderHom t (φ.unop.toOrderHom j) = 0 then (0 : Fin (k + 1))
      else stdSimplex.asOrderHom a (φ.unop.toOrderHom j)) = _
    rfl

private lemma simplexContraction_ι₀ (k : ℕ) :
    ι₀ ≫ simplexContraction k = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1))) := by
  ext ⟨m⟩ a
  apply stdSimplex.objEquiv.injective
  ext j : 3
  change (if (0 : Fin 2) = 0 then (0 : Fin (k + 1)) else stdSimplex.asOrderHom a j) = 0
  rfl

private lemma simplexContraction_ι₁ (k : ℕ) :
    ι₁ ≫ simplexContraction k = 𝟙 (Δ[k] : SSet.{0}) := by
  ext ⟨m⟩ a
  apply stdSimplex.objEquiv.injective
  ext j : 3
  change (if (1 : Fin 2) = 0 then (0 : Fin (k + 1)) else stdSimplex.asOrderHom a j) =
    stdSimplex.asOrderHom a j
  rfl

private lemma pullback_kanFib {M B X : SSet.{0}} {q : M ⟶ B} (hq : J.rlp q) (s : X ⟶ B) :
    J.rlp (pullback.snd q s) := by
  intro _ _ i hi
  refine ⟨fun {u v} hsq => ⟨?_⟩⟩
  have : HasLiftingProperty i q := hq i hi
  have hsqM : CommSq (u ≫ pullback.fst q s) i q (v ≫ s) := by
    refine ⟨?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hsq.w, Category.assoc]
  let lM := hsqM.lift
  let l : _ ⟶ pullback q s := pullback.lift lM v hsqM.fac_right
  refine ⟨⟨l, ?_, pullback.lift_snd _ _ _⟩⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, hsqM.fac_left]
  · rw [Category.assoc, pullback.lift_snd, hsq.w]

private lemma pullback_isMinimal {M B X : SSet.{0}} {q : M ⟶ B} (hmin : IsMinimal q) (s : X ⟶ B) :
    IsMinimal (pullback.snd q s) := by
  intro n x y ⟨H, hH0, hH1, hHBd, hHπ⟩
  have hM : (pullback.fst q s).app (op ⦋n⦌) x = (pullback.fst q s).app (op ⦋n⦌) y := by
    refine hmin n _ _ ⟨H ≫ pullback.fst q s, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hH0]
      apply SSet.yonedaEquiv.injective; simp
    · rw [← Category.assoc, hH1]
      apply SSet.yonedaEquiv.injective; simp
    · rw [← Category.assoc, hHBd, Category.assoc, Category.assoc]
      congr 2
      apply SSet.yonedaEquiv.injective; simp
    · rw [Category.assoc, pullback.condition, ← Category.assoc H, hHπ, Category.assoc, Category.assoc,
        ← pullback.condition]
      congr 1
      rw [← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; simp
  have hX : (pullback.snd q s).app (op ⦋n⦌) x = (pullback.snd q s).app (op ⦋n⦌) y :=
    SimplexEquiv.proj_eq ⟨H, hH0, hH1, hHBd, hHπ⟩
  apply SSet.yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · apply SSet.yonedaEquiv.injective
    simpa [SSet.yonedaEquiv_comp] using hM
  · apply SSet.yonedaEquiv.injective
    simpa [SSet.yonedaEquiv_comp] using hX

private lemma minimal_simplex_trivial {M B : SSet.{0}} {q : M ⟶ B}
    (hq : J.rlp q) (hmin : IsMinimal q) (k : ℕ) (s : Δ[k] ⟶ B) :
    ∃ (F : SSet.{0}) (e : pullback q s ≅ Δ[k] ⨯ F),
      e.hom ≫ prod.fst = pullback.snd q s := by
  let P : SSet.{0} := pullback q s
  let π : P ⟶ Δ[k] := pullback.snd q s
  have hπ : J.rlp π := pullback_kanFib hq s
  have hminP : IsMinimal π := pullback_isMinimal hmin s
  let v0 : (Δ[k] : SSet.{0}).Subcomplex := Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1)))
  let FSub : P.Subcomplex := v0.preimage π
  let F : SSet.{0} := FSub
  let iF : F ⟶ P := FSub.ι
  have hv0_const : ∀ (m : SimplexCategoryᵒᵖ) (a : Δ[k].obj m),
      a ∈ v0.obj m ↔ ∀ j, stdSimplex.asOrderHom a j = 0 := by
    intro m a
    rw [Subcomplex.mem_ofSimplex_obj_iff]
    constructor
    · rintro ⟨f, rfl⟩ j
      have : f.toOrderHom j = 0 := Fin.ext (Nat.lt_one_iff.mp (f.toOrderHom j).isLt)
      change (stdSimplex.obj₀Equiv.{0}.symm (0 : Fin (k + 1))) (f.toOrderHom j) = 0
      rw [this]; rfl
    · intro ha
      refine ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩
      apply stdSimplex.objEquiv.injective
      ext j : 3
      exact (ha j).symm
  have hiF_π : iF ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1))) := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext j : 3
    exact (hv0_const m (π.app m x.1)).mp x.2 j
  have hconst_le_F : ∀ {Z : SSet.{0}} (g : Z ⟶ P),
      g ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1))) →
      Subcomplex.range g ≤ FSub := by
    rintro Z g hg m _ ⟨z, rfl⟩
    change π.app m (g.app m z) ∈ v0.obj m
    rw [hv0_const]
    intro j
    have h1 : π.app m (g.app m z) = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1)))).app m z :=
      hom_app_eq hg m z
    rw [h1]
    rfl
  -- Show fst : Δ[k] ⊗ F ⟶ Δ[k] is a minimal Kan fibration
  have hfst_kan : J.rlp (fst Δ[k] F) := by
    intro _ _ i hi
    refine ⟨fun {u b} hsq => ⟨?_⟩⟩
    have : HasLiftingProperty i π := hπ i hi
    have hsqP : CommSq (u ≫ snd Δ[k] F ≫ iF) i π
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1)))) := by
      refine ⟨?_⟩
      rw [Category.assoc, Category.assoc, hiF_π]
      ext m z
      apply stdSimplex.objEquiv.injective
      ext j : 3; rfl
    let lP := hsqP.lift
    let lF : _ ⟶ F := Subcomplex.lift lP (hconst_le_F lP hsqP.fac_right)
    let l : _ ⟶ Δ[k] ⊗ F := CartesianMonoidalCategory.lift b lF
    refine ⟨⟨l, ?_, by simp [l]⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, hsq.w]
    · rw [← cancel_mono iF, Category.assoc, Category.assoc, lift_snd_assoc, Subcomplex.lift_ι,
        hsqP.fac_left, Category.assoc]
  have hfst_min : IsMinimal (fst Δ[k] F) := by
    intro n x y ⟨H, hH0, hH1, hHBd, hHπ⟩
    have hx1 : x.1 = y.1 := SimplexEquiv.proj_eq ⟨H, hH0, hH1, hHBd, hHπ⟩
    have hxz : ∀ (z : (Δ[k] ⊗ F) _⦋n⦌),
        SSet.yonedaEquiv.symm z ≫ snd Δ[k] F ≫ iF = SSet.yonedaEquiv.symm z.2.1 := fun z => by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hx2 : x.2.1 = y.2.1 := by
      refine hminP n x.2.1 y.2.1 ⟨H ≫ snd Δ[k] F ≫ iF, ?_, ?_, ?_, ?_⟩
      · rw [← Category.assoc, hH0, hxz]
      · rw [← Category.assoc, hH1, hxz]
      · rw [← Category.assoc, hHBd, Category.assoc, Category.assoc, hxz]
      · rw [Category.assoc, Category.assoc, hiF_π]
        ext m z
        apply stdSimplex.objEquiv.injective
        ext j : 3
        have h1 : (SSet.yonedaEquiv.symm x.2.1 ≫ π).app m z.1 =
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1)))).app m z.1 := by
          have h2 : SSet.yonedaEquiv.symm x.2.1 = SSet.yonedaEquiv.symm x.2 ≫ iF := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp]
            rfl
          rw [h2, Category.assoc, hiF_π]
          rfl
        change (0 : Fin (k + 1)) = stdSimplex.asOrderHom ((SSet.yonedaEquiv.symm x.2.1 ≫ π).app m z.1) j
        rw [h1]
        rfl
    exact Prod.ext hx1 (Subtype.ext hx2)
  -- Contraction c : Δ[k] ⊗ Δ[1] ⟶ Δ[k]
  let c := simplexContraction k
  -- Lift L : (Δ[k] ⊗ F) ⊗ Δ[1] ⟶ P from snd ≫ iF at t = 0
  obtain ⟨L, hL0, _, hLπ⟩ := liftCyl0 hπ (⊥ : (Δ[k] ⊗ F).Subcomplex)
    (snd Δ[k] F ≫ iF) ((isInitialBotTensor (Δ[k] ⊗ F) Δ[1]).to _)
    (Subcomplex.isInitialBot.hom_ext _ _)
    ((fst Δ[k] F ▷ Δ[1]) ≫ c)
    (by
      rw [Category.assoc, hiF_π, ← Category.assoc, ι₀_comp, Category.assoc, simplexContraction_ι₀]
      ext m z; apply stdSimplex.objEquiv.injective; ext j : 3; rfl)
    ((isInitialBotTensor (Δ[k] ⊗ F) Δ[1]).hom_ext _ _)
  let Φ : Δ[k] ⊗ F ⟶ P := ι₁ ≫ L
  have hΦπ : Φ ≫ π = fst Δ[k] F := by
    dsimp only [Φ]
    rw [Category.assoc, hLπ, ← Category.assoc, ι₁_comp, Category.assoc, simplexContraction_ι₁, Category.comp_id]
  -- Lift R : P ⊗ Δ[1] ⟶ P from 𝟙 P at t = 1
  obtain ⟨R, hR1, _, hRπ⟩ := liftCyl1 hπ (⊥ : P.Subcomplex)
    (𝟙 P) ((isInitialBotTensor P Δ[1]).to _)
    (Subcomplex.isInitialBot.hom_ext _ _)
    ((π ▷ Δ[1]) ≫ c)
    (by rw [Category.id_comp, ← Category.assoc, ι₁_comp, Category.assoc, simplexContraction_ι₁, Category.comp_id])
    ((isInitialBotTensor P Δ[1]).hom_ext _ _)
  have hR0π : (ι₀ ≫ R) ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1))) := by
    rw [Category.assoc, hRπ, ← Category.assoc, ι₀_comp, Category.assoc, simplexContraction_ι₀]
    ext m z; apply stdSimplex.objEquiv.injective; ext j : 3; rfl
  let R₀ : P ⟶ F := Subcomplex.lift (ι₀ ≫ R) (hconst_le_F (ι₀ ≫ R) hR0π)
  let Ψ : P ⟶ Δ[k] ⊗ F := CartesianMonoidalCategory.lift π R₀
  have hΨfst : Ψ ≫ fst Δ[k] F = π := lift_fst _ _
  have hΨsnd : Ψ ≫ snd Δ[k] F = R₀ := lift_snd _ _
  -- Homotopy 𝟙 P ≃ Ψ ≫ Φ over Δ[k] using liftTri0 on R and (Ψ ▷ Δ[1]) ≫ L
  let bP2 : P ⊗ Δ[2] ⟶ Δ[k] := (π ▷ Δ[2]) ≫ (Δ[k] ◁ stdSimplex.σ (1 : Fin 2)) ≫ c
  obtain ⟨TP, hTP01, hTP02, _, hTPπ⟩ := liftTri0 hπ (⊥ : P.Subcomplex)
    R ((Ψ ▷ Δ[1]) ≫ L) ((isInitialBotTensor P Δ[2]).to _)
    (by rw [ι₀_comp_assoc, hL0, ← Category.assoc, hΨsnd, Subcomplex.lift_ι])
    ((isInitialBotTensor P Δ[1]).hom_ext _ _)
    ((isInitialBotTensor P Δ[1]).hom_ext _ _)
    bP2
    (by
      dsimp only [bP2]
      rw [hRπ, ← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
        ← whiskerLeft_comp, δ2_comp_σ1, whiskerLeft_id, Category.id_comp])
    (by
      dsimp only [bP2]
      rw [Category.assoc, hLπ, ← comp_whiskerRight_assoc, hΨfst, ← Category.assoc,
        whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
        ← whiskerLeft_comp, δ1_comp_σ1, whiskerLeft_id, Category.id_comp])
    ((isInitialBotTensor P Δ[2]).hom_ext _ _)
  let HP : P ⊗ Δ[1] ⟶ P := (P ◁ stdSimplex.δ (0 : Fin 3)) ≫ TP
  have hHP0 : ι₀ ≫ HP = 𝟙 P := by
    dsimp only [HP]
    rw [← Category.assoc, ← ι₁_comp_δ2, Category.assoc, hTP01, hR1]
  have hHP1 : ι₁ ≫ HP = Ψ ≫ Φ := by
    dsimp only [HP, Φ]
    rw [← Category.assoc, ← ι₁_comp_δ1, Category.assoc, hTP02, ι₁_comp_assoc]
  have hHPπ : HP ≫ π = fst P Δ[1] ≫ π := by
    dsimp only [HP]
    rw [Category.assoc, hTPπ]
    dsimp only [bP2]
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
      δ0_comp_σ1, Category.assoc, simplexContraction_ι₁, Category.comp_id, whiskerRight_fst]
  have hiso_ΨΦ : IsIso (Ψ ≫ Φ) :=
    isIso_of_homotopic_id hπ hminP (Ψ ≫ Φ) (by rw [Category.assoc, hΦπ, hΨfst]) HP hHP0 hHP1 hHPπ
  -- Homotopy 𝟙 (Δ[k] ⊗ F) ≃ Φ ≫ Ψ over Δ[k] using liftTri2 on L and (Φ ▷ Δ[1]) ≫ R
  let bF2 : (Δ[k] ⊗ F) ⊗ Δ[2] ⟶ Δ[k] :=
    (fst Δ[k] F ▷ Δ[2]) ≫ (Δ[k] ◁ stdSimplex.σ (0 : Fin 2)) ≫ c
  obtain ⟨TF, hTF02, hTF12, _, hTFπ⟩ := liftTri2 hπ (⊥ : (Δ[k] ⊗ F).Subcomplex)
    L ((Φ ▷ Δ[1]) ≫ R) ((isInitialBotTensor (Δ[k] ⊗ F) Δ[2]).to _)
    (by rw [ι₁_comp_assoc, hR1, Category.comp_id])
    ((isInitialBotTensor (Δ[k] ⊗ F) Δ[1]).hom_ext _ _)
    ((isInitialBotTensor (Δ[k] ⊗ F) Δ[1]).hom_ext _ _)
    bF2
    (by
      dsimp only [bF2]
      rw [hLπ, ← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
        ← whiskerLeft_comp, δ1_comp_σ0, whiskerLeft_id, Category.id_comp])
    (by
      dsimp only [bF2]
      rw [Category.assoc, hRπ, ← comp_whiskerRight_assoc, hΦπ, ← Category.assoc,
        whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
        ← whiskerLeft_comp, δ0_comp_σ0, whiskerLeft_id, Category.id_comp])
    ((isInitialBotTensor (Δ[k] ⊗ F) Δ[2]).hom_ext _ _)
  let GP : (Δ[k] ⊗ F) ⊗ Δ[1] ⟶ P := ((Δ[k] ⊗ F) ◁ stdSimplex.δ (2 : Fin 3)) ≫ TF
  have hGPπ : GP ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (k + 1))) := by
    dsimp only [GP]
    rw [Category.assoc, hTFπ]
    dsimp only [bF2]
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (Δ[k] ◁ _),
      δ2_comp_σ0, Category.assoc, simplexContraction_ι₀]
    ext m z; apply stdSimplex.objEquiv.injective; ext j : 3; rfl
  let GF : (Δ[k] ⊗ F) ⊗ Δ[1] ⟶ F := Subcomplex.lift GP (hconst_le_F GP hGPπ)
  let HF : (Δ[k] ⊗ F) ⊗ Δ[1] ⟶ Δ[k] ⊗ F :=
    CartesianMonoidalCategory.lift (fst (Δ[k] ⊗ F) Δ[1] ≫ fst Δ[k] F) GF
  have hHF0 : ι₀ ≫ HF = 𝟙 (Δ[k] ⊗ F) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, ι₀_fst, Category.id_comp]
    · rw [← cancel_mono iF, Category.assoc, Category.assoc, lift_snd_assoc, Subcomplex.lift_ι,
        Category.id_comp]
      dsimp only [GP]
      rw [← Category.assoc, ι₀_comp_δ2, Category.assoc, hTF02, hL0]
  have hHF1 : ι₁ ≫ HF = Φ ≫ Ψ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, ι₁_fst, Category.id_comp,
        Category.assoc, hΨfst, hΦπ]
    · rw [← cancel_mono iF, Category.assoc, Category.assoc, lift_snd_assoc, Subcomplex.lift_ι,
        Category.assoc, Category.assoc, ← Category.assoc Ψ, hΨsnd, Subcomplex.lift_ι]
      dsimp only [GP]
      rw [← Category.assoc, ι₁_comp_δ2, Category.assoc, hTF12, ι₀_comp_assoc]
  have hHFπ : HF ≫ fst Δ[k] F = fst (Δ[k] ⊗ F) Δ[1] ≫ fst Δ[k] F := lift_fst _ _
  have hiso_ΦΨ : IsIso (Φ ≫ Ψ) :=
    isIso_of_homotopic_id hfst_kan hfst_min (Φ ≫ Ψ) (by rw [Category.assoc, hΨfst, hΦπ]) HF
      hHF0 hHF1 hHFπ
  -- Since Φ ≫ Ψ and Ψ ≫ Φ are isos, Φ is an iso!
  let Φinv : P ⟶ Δ[k] ⊗ F := Ψ ≫ inv (Φ ≫ Ψ)
  have hΦ_right : Φ ≫ Φinv = 𝟙 (Δ[k] ⊗ F) := by
    dsimp only [Φinv]
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hΦ_left : Φinv ≫ Φ = 𝟙 P := by
    have h1 : (Ψ ≫ Φ) ≫ (Φinv ≫ Φ) = Ψ ≫ Φ := by
      rw [Category.assoc, ← Category.assoc Φ Φinv Φ, hΦ_right, Category.id_comp]
    rw [← cancel_epi (Ψ ≫ Φ), h1, Category.comp_id]
  let eTen : P ≅ Δ[k] ⊗ F :=
    { hom := Φinv
      inv := Φ
      hom_inv_id := hΦ_left
      inv_hom_id := hΦ_right }
  let eProd : Δ[k] ⊗ F ≅ Δ[k] ⨯ F :=
    { hom := prod.lift (fst Δ[k] F) (snd Δ[k] F)
      inv := CartesianMonoidalCategory.lift prod.fst prod.snd
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, prod.lift_fst, Category.id_comp]
        · rw [Category.assoc, lift_snd, prod.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply prod.hom_ext <;> simp }
  refine ⟨F, eTen ≪≫ eProd, ?_⟩
  change Φinv ≫ prod.lift (fst Δ[k] F) (snd Δ[k] F) ≫ prod.fst = π
  rw [prod.lift_fst, ← hΦπ, ← Category.assoc, hΦ_left, Category.id_comp]

theorem solution_main : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro E B p hp
  let M : SSet.{0} := minSubcomplex hp
  let r : E ⟶ M := (minRetractData hp).1
  let q : M ⟶ B := (minSubcomplex hp).ι ≫ p
  exact ⟨M, r, q, (minRetractData hp).2.2.1, minRetract_trivFib hp,
    minimal_simplex_trivial (minSubcomplex_kanFib hp) (minSubcomplex_isMinimal hp)⟩

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 :=
  OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1.solution_main
