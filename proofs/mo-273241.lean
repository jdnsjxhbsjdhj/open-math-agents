import OMAStatements.S_mo_273241
import Mathlib

namespace OMA_H_S
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal OMA.S_mo_273241

variable {D C : Type 1} [Category.{0} D] [MonoidalCategory D] [Category.{0} C] [MonoidalCategory C]
  (Fu : D ⥤ C) [Fu.Monoidal] {L R : C ⥤ D} (adjL : L ⊣ Fu) (adjR : Fu ⊣ R)

def pl (A : D) : Fu.obj A ⟶ Fu.obj (L.obj (𝟙_ C) ⊗ A) :=
  (λ_ (Fu.obj A)).inv ≫ un Fu adjL ▷ Fu.obj A ≫ μ Fu (L.obj (𝟙_ C)) A

def pr (B : D) : Fu.obj (R.obj (𝟙_ C) ⊗ B) ⟶ Fu.obj B :=
  δ Fu (R.obj (𝟙_ C)) B ≫ co Fu adjR ▷ Fu.obj B ≫ (λ_ (Fu.obj B)).hom

lemma pl_eq (A : D) : adjL.homEquiv _ _ (projL Fu adjL A) = pl Fu adjL A := by
  simp [projL, pl]

lemma pr_eq (B : D) : (adjR.homEquiv _ _).symm (projR Fu adjR B) = pr Fu adjR B := by
  simp [projR, pr]

lemma pl_nat {A B : D} (f : A ⟶ B) : pl Fu adjL A ≫ Fu.map (L.obj (𝟙_ C) ◁ f) = Fu.map f ≫ pl Fu adjL B := by
  unfold pl
  rw [Category.assoc, Category.assoc, ← μ_natural_right, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

lemma pr_nat {A B : D} (f : A ⟶ B) : Fu.map (R.obj (𝟙_ C) ◁ f) ≫ pr Fu adjR B = pr Fu adjR A ≫ Fu.map f := by
  unfold pr
  rw [← δ_natural_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

lemma pl_tensor (A B : D) : pl Fu adjL (A ⊗ B) ≫ Fu.map (α_ _ A B).inv =
    δ Fu A B ≫ pl Fu adjL A ▷ Fu.obj B ≫ μ Fu _ B := by
  unfold pl
  rw [← cancel_epi (μ Fu A B)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    Functor.LaxMonoidal.associativity_inv]
  simp only [comp_whiskerRight, Category.assoc, leftUnitor_tensor_inv, Iso.hom_inv_id_assoc]
  rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

lemma pr_tensor (A B : D) : Fu.map (α_ _ A B).hom ≫ pr Fu adjR (A ⊗ B) =
    δ Fu _ B ≫ pr Fu adjR A ▷ Fu.obj B ≫ μ Fu A B := by
  unfold pr
  rw [← cancel_mono (δ Fu A B)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
    ← Functor.OplaxMonoidal.associativity_assoc]
  simp only [comp_whiskerRight, Category.assoc, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

lemma pairing (hL : ∀ A, IsIso (projL Fu adjL A)) (hR : ∀ B, IsIso (projR Fu adjR B)) :
    ∃ E : ExactPairing (R.obj (𝟙_ C)) (L.obj (𝟙_ C)),
      projL Fu adjL (R.obj (𝟙_ C)) ≫ E.evaluation' = preEval Fu adjL adjR := by
  have := hL (R.obj (𝟙_ C))
  have := hL (𝟙_ D)
  have := hR (L.obj (𝟙_ C))
  have := hR (𝟙_ D)
  let e : L.obj (𝟙_ C) ⊗ R.obj (𝟙_ C) ⟶ 𝟙_ D := inv (projL Fu adjL (R.obj (𝟙_ C))) ≫ preEval Fu adjL adjR
  let c : 𝟙_ D ⟶ R.obj (𝟙_ C) ⊗ L.obj (𝟙_ C) :=
    adjR.homEquiv _ _ (η Fu ≫ un Fu adjL) ≫ inv (projR Fu adjR (L.obj (𝟙_ C)))
  have he : projL Fu adjL (R.obj (𝟙_ C)) ≫ e = preEval Fu adjL adjR := by simp [e]
  have E1 : pl Fu adjL (R.obj (𝟙_ C)) ≫ Fu.map e = co Fu adjR ≫ ε Fu := by
    rw [← pl_eq, ← Adjunction.homEquiv_naturality_right, he]
    simp [preEval]
  have C1 : Fu.map c ≫ pr Fu adjR (L.obj (𝟙_ C)) = η Fu ≫ un Fu adjL := by
    rw [← pr_eq, ← Adjunction.homEquiv_naturality_left_symm]
    simp [c]
  have T1 : L.obj (𝟙_ C) ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ L.obj (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi (projL Fu adjL (𝟙_ D))]
    apply (adjL.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, pl_eq]
    have lhs : pl Fu adjL (𝟙_ D) ≫ Fu.map (L.obj (𝟙_ C) ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ L.obj (𝟙_ C)) =
        η Fu ≫ un Fu adjL ≫ Fu.map (λ_ (L.obj (𝟙_ C))).inv := by
      rw [Fu.map_comp, Fu.map_comp, reassoc_of% (pl_nat Fu adjL c), reassoc_of% (pl_tensor Fu adjL (R.obj (𝟙_ C)) (L.obj (𝟙_ C))),
        ← μ_natural_left, ← comp_whiskerRight_assoc, E1, comp_whiskerRight, Category.assoc]
      have u1 : ε Fu ▷ Fu.obj (L.obj (𝟙_ C)) ≫ μ Fu (𝟙_ D) (L.obj (𝟙_ C)) =
          (λ_ _).hom ≫ Fu.map (λ_ (L.obj (𝟙_ C))).inv := by
        rw [← cancel_mono (Fu.map (λ_ (L.obj (𝟙_ C))).hom)]
        simp [← Fu.map_comp]
      rw [u1]
      have C2 := C1
      unfold pr at C2
      rw [reassoc_of% C2]
    have rhs : pl Fu adjL (𝟙_ D) ≫ Fu.map ((ρ_ (L.obj (𝟙_ C))).hom ≫ (λ_ _).inv) =
        η Fu ≫ un Fu adjL ≫ Fu.map (λ_ (L.obj (𝟙_ C))).inv := by
      rw [Fu.map_comp]
      have u2 : pl Fu adjL (𝟙_ D) ≫ Fu.map (ρ_ (L.obj (𝟙_ C))).hom = η Fu ≫ un Fu adjL := by
        unfold pl
        rw [Functor.Monoidal.map_rightUnitor]
        simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
        rw [← whisker_exchange_assoc, rightUnitor_naturality, ← unitors_equal]
        rw [← leftUnitor_inv_naturality_assoc]
        simp [unitors_equal]
        try rw [← unitors_equal, Iso.inv_hom_id_assoc]
      rw [reassoc_of% u2]
    exact lhs.trans rhs.symm
  have T2 : c ▷ R.obj (𝟙_ C) ≫ (α_ _ _ _).hom ≫ R.obj (𝟙_ C) ◁ e = (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← cancel_mono (projR Fu adjR (𝟙_ D))]
    apply (adjR.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm, pr_eq]
    have lhs : Fu.map (c ▷ R.obj (𝟙_ C) ≫ (α_ _ _ _).hom ≫ R.obj (𝟙_ C) ◁ e) ≫ pr Fu adjR (𝟙_ D) =
        Fu.map (λ_ (R.obj (𝟙_ C))).hom ≫ co Fu adjR ≫ ε Fu := by
      rw [Fu.map_comp, Fu.map_comp, Category.assoc, Category.assoc, pr_nat, reassoc_of% (pr_tensor Fu adjR (L.obj (𝟙_ C)) (R.obj (𝟙_ C))),
        ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, C1]
      have u3 : un Fu adjL ▷ Fu.obj (R.obj (𝟙_ C)) ≫ μ Fu _ _ = (λ_ _).hom ≫ pl Fu adjL (R.obj (𝟙_ C)) := by
        simp [pl]
      rw [comp_whiskerRight, Category.assoc, reassoc_of% u3, E1, Functor.Monoidal.map_leftUnitor]
      simp only [Category.assoc]
    have rhs : Fu.map ((λ_ (R.obj (𝟙_ C))).hom ≫ (ρ_ _).inv) ≫ pr Fu adjR (𝟙_ D) =
        Fu.map (λ_ (R.obj (𝟙_ C))).hom ≫ co Fu adjR ≫ ε Fu := by
      rw [Fu.map_comp, Category.assoc]
      congr 1
      unfold pr
      rw [Functor.Monoidal.map_rightUnitor_inv]
      simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality, unitors_equal, ← rightUnitor_inv_naturality_assoc]
      simp [← unitors_equal]
      try rw [unitors_equal, Iso.inv_hom_id_assoc]
    exact lhs.trans rhs.symm
  exact ⟨{ coevaluation' := c, evaluation' := e, coevaluation_evaluation' := T1, evaluation_coevaluation' := T2 }, he⟩

end OMA_H_S

open CategoryTheory MonoidalCategory OMA.S_mo_273241 in
theorem OMA.solution : type_of% @OMA.S_mo_273241.main := by
  intro D C _ _ _ _ Fu _ L R adjL adjR hL hR
  have P := OMA_H_S.pairing Fu adjL adjR hL hR
  refine ⟨P, ?_⟩
  intro Sh adjS w w' _ _ _ hSh
  obtain ⟨i⟩ := hSh
  obtain ⟨E, _⟩ := P
  have adj := (tensorRightAdjunction w w').comp (adjS.ofNatIsoRight i)
  let j : (Fu ⋙ tensorRight w) ⋙ tensorRight w' ≅ Fu :=
    NatIso.ofComponents (fun Z =>
      α_ (Fu.obj Z) w w' ≪≫
      whiskerLeftIso (Fu.obj Z) (asIso (η_ w w')).symm ≪≫
      rightUnitor (Fu.obj Z)) (by
        intro X Y f
        change (Fu.map f ▷ w) ▷ w' ≫ (α_ (Fu.obj Y) w w').hom ≫ Fu.obj Y ◁ inv (η_ w w') ≫ (ρ_ (Fu.obj Y)).hom =
          ((α_ (Fu.obj X) w w').hom ≫ Fu.obj X ◁ inv (η_ w w') ≫ (ρ_ (Fu.obj X)).hom) ≫ Fu.map f
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
        simp only [Category.assoc])
  have k := adjL.leftAdjointUniq (adj.ofNatIsoRight j)
  have x : R.obj (tensorUnit C) ≅ L.obj w' :=
    (k.app w' ≪≫ R.mapIso (asIso (ε_ w w'))).symm
  refine ⟨⟨k⟩, ⟨x⟩, ⟨exactPairingCongrLeft x.symm⟩, ?_⟩
  intro S hS B
  obtain ⟨s⟩ := hS
  have := hL S
  have := hR B
  exact ⟨(asIso (projR Fu adjR B)).symm ≪≫
    whiskerRightIso
      (x ≪≫ L.mapIso s ≪≫ asIso (projL Fu adjL S)) B⟩
