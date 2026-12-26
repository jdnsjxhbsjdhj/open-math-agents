import OMAStatements.S_mo_500472
import Mathlib

-- Credit: @bigdegenenergy
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_500472
open scoped TensorProduct

namespace OMA.R_mo_500472_R1

-- Finite polynomial systems whose defining ideal remains prime over an algebraic closure.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F →
    IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (n m : ℕ) (r : Fin m → MvPolynomial (Fin n) F),
      (Ideal.span (Set.range (fun i ↦
        (r i).map (algebraMap F (AlgebraicClosure F))))).IsPrime →
      ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (ZMod p)) M)
        (_ : Algebra F M) (_ : IsScalarTower (RatFunc (ZMod p)) F M),
        FiniteDimensional (RatFunc (ZMod p)) M ∧
        IsGalois (RatFunc (ZMod p)) M ∧
        Group.IsSolvable (M ≃ₐ[RatFunc (ZMod p)] M) ∧
        ∃ x : Fin n → M, ∀ i, MvPolynomial.aeval x (r i) = 0

-- An integral base change has a nonempty affine chart from the original scheme.
def H2 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of K)),
    LocallyOfFiniteType f →
    IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K E)))) →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (j : Spec (.of A) ⟶ X),
      Spec.map (CommRingCat.ofHom (algebraMap K A)) = j ≫ f ∧
      Algebra.FiniteType K A ∧ IsDomain (A ⊗[K] E)

section

private theorem solvableSup {K L : Type} [Field K] [Field L] [Algebra K L]
    (F G : IntermediateField K L) [IsGalois K F] [IsGalois K G]
    [Group.IsSolvable (F ≃ₐ[K] F)] [Group.IsSolvable (G ≃ₐ[K] G)] :
    Group.IsSolvable ((F ⊔ G : IntermediateField K L) ≃ₐ[K] (F ⊔ G : IntermediateField K L)) := by
  let M := F ⊔ G
  let F' := IntermediateField.restrict (le_sup_left : F ≤ M)
  let G' := IntermediateField.restrict (le_sup_right : G ≤ M)
  let eF : F ≃ₐ[K] F' := IntermediateField.restrictAlgEquiv le_sup_left
  let eG : G ≃ₐ[K] G' := IntermediateField.restrictAlgEquiv le_sup_right
  have : Normal K F' := Normal.of_algEquiv eF
  have : Normal K G' := Normal.of_algEquiv eG
  have : Group.IsSolvable (F' ≃ₐ[K] F') :=
    Group.isSolvable_of_isSolvable_injective
      (f := eF.autCongr.symm.toMonoidHom) eF.autCongr.symm.injective
  have : Group.IsSolvable (G' ≃ₐ[K] G') :=
    Group.isSolvable_of_isSolvable_injective
      (f := eG.autCongr.symm.toMonoidHom) eG.autCongr.symm.injective
  let restrictPair : (M ≃ₐ[K] M) →* (F' ≃ₐ[K] F') × (G' ≃ₐ[K] G') :=
    (AlgEquiv.restrictNormalHom F').prod (AlgEquiv.restrictNormalHom G')
  have hSup : F' ⊔ G' = ⊤ := by
    apply IntermediateField.lift_injective M
    rw [IntermediateField.lift_sup, IntermediateField.lift_top]
    simp [F', G', M]
  apply Group.isSolvable_of_isSolvable_injective (f := restrictPair)
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  rw [← Subgroup.mem_bot, ← IntermediateField.fixingSubgroup_top, ← hSup,
    IntermediateField.fixingSubgroup_sup]
  constructor
  · rw [← IntermediateField.restrictNormalHom_ker]
    change AlgEquiv.restrictNormalHom F' σ = 1
    exact congrArg Prod.fst hσ
  · rw [← IntermediateField.restrictNormalHom_ker]
    change AlgEquiv.restrictNormalHom G' σ = 1
    exact congrArg Prod.snd hσ

private theorem finiteCoefficients {K L : Type} [Field K] [Field L] [Algebra K L]
    (h : IsSolvableClosure K L) (s : Finset L) :
    ∃ F : IntermediateField K L, (↑s : Set L) ⊆ F ∧ FiniteDimensional K F ∧
      IsGalois K F ∧ Group.IsSolvable (F ≃ₐ[K] F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let F : IntermediateField K L := ⊥
    have hG : Group.IsSolvable (F ≃ₐ[K] F) :=
      Group.isSolvable_of_isSolvable_injective
        (f := (IntermediateField.botEquiv K L).autCongr.toMonoidHom)
        (IntermediateField.botEquiv K L).autCongr.injective
    exact ⟨F, by simp, inferInstance, inferInstance, hG⟩
  | @insert a s _ ih =>
    obtain ⟨F, hF, hFinF, hGalF, hSolF⟩ := ih
    obtain ⟨G, ha, hFinG, hGalG, hSolG⟩ := h.2.2.1 a
    refine ⟨F ⊔ G, ?_, inferInstance, inferInstance, solvableSup F G⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (le_sup_right : G ≤ F ⊔ G) ha
    · exact (le_sup_left : F ≤ F ⊔ G) (hF hx)

private theorem affinePoint (h : H1) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [Algebra (RatFunc (ZMod p)) L]
    (hSolv : IsSolvableClosure (RatFunc (ZMod p)) L)
    (A : Type) [CommRing A] [Algebra L A] (hFinite : Algebra.FiniteType L A)
    (hDomain : IsDomain (A ⊗[L] AlgebraicClosure L)) : Nonempty (A →ₐ[L] L) := by
  classical
  have : Algebra.FinitePresentation L A :=
    Algebra.FinitePresentation.of_finiteType.mp hFinite
  obtain ⟨n, m, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin L A
  let coeffs : Finset L := Finset.univ.biUnion fun i : Fin m ↦ (P.relation i).coeffs
  obtain ⟨F, hCoeffs, hF, hGal, hSol⟩ := finiteCoefficients hSolv coeffs
  have hLift (i : Fin m) : ∃ q : MvPolynomial (Fin n) F,
      q.map (algebraMap F L) = P.relation i := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    have ha' : a ∈ coeffs := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
    exact ⟨⟨a, hCoeffs ha'⟩, rfl⟩
  choose r hr using hLift
  let E := AlgebraicClosure L
  have : IsDomain (E ⊗[L] A) :=
    (Algebra.TensorProduct.comm L E A).toMulEquiv.isDomain _
  let Q := P.baseChange E
  have hPrime : Q.ker.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      (Q.quotientEquiv.toMulEquiv.isDomain _)
  have hRel (i : Fin m) : (r i).map (algebraMap F E) = Q.relation i := by
    change _ = (P.relation i).map (algebraMap L E)
    rw [← hr i, MvPolynomial.map_map, IsScalarTower.algebraMap_eq F L E]
  have hRelations : (fun i ↦ (r i).map (algebraMap F E)) = Q.relation :=
    funext hRel
  have hIdeal : (Ideal.span (Set.range (fun i ↦
      (r i).map (algebraMap F (AlgebraicClosure L))))).IsPrime := by
    change (Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F E)))).IsPrime
    rwa [hRelations, Q.span_range_relation_eq_ker]
  have := hSolv.1
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) F
  have : Module.IsTorsionFree F E := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosure F E :=
    ⟨AlgebraicClosure.isAlgClosed L, Algebra.IsAlgebraic.trans F L E⟩
  let e : E ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equiv F E (AlgebraicClosure F)
  let ePoly := MvPolynomial.mapEquiv (Fin n) e.toRingEquiv
  have hPrimeMap : (Ideal.map ePoly (Ideal.span (Set.range (fun i ↦
      (r i).map (algebraMap F E))))).IsPrime := inferInstance
  rw [Ideal.map_span, ← Set.range_comp] at hPrimeMap
  have hPoly : ePoly ∘ (fun i ↦ (r i).map (algebraMap F E)) =
      (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))) := by
    funext i
    change ((r i).map (algebraMap F E)).map e.toRingHom = _
    have hComm : e.toRingHom.comp (algebraMap F E) =
        algebraMap F (AlgebraicClosure F) := RingHom.ext fun a ↦ e.commutes a
    rw [MvPolynomial.map_map, hComm]
  rw [hPoly] at hPrimeMap
  obtain ⟨M, hM, hKM, hFM, hTower, hFinM, hGalM, hSolM, y, hy⟩ :=
    h p F hF hGal hSol n m r hPrimeMap
  have : Algebra.IsAlgebraic (RatFunc (ZMod p)) M := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨ι⟩ := hSolv.2.2.2 M
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective M (ι.restrictNormal' F).symm
  let liftPoint : M →ₐ[F] L :=
    { toRingHom := (ι.comp τ.toAlgHom).toRingHom
      commutes' := fun a ↦ by
        change ι (τ (algebraMap F M a)) = algebraMap F L a
        rw [← AlgEquiv.restrictNormal_commutes τ F, ← AlgHom.restrictNormal_commutes ι F]
        change algebraMap F L ((ι.restrictNormal' F) ((AlgEquiv.restrictNormalHom F τ) a)) = _
        rw [hτ, AlgEquiv.apply_symm_apply] }
  let x := liftPoint ∘ y
  have hx (i : Fin m) : MvPolynomial.aeval x (r i) = 0 := by
    change MvPolynomial.aeval (fun j ↦ liftPoint (y j)) (r i) = 0
    rw [← MvPolynomial.comp_aeval_apply y liftPoint, hy i, map_zero]
  refine ⟨AlgHom.liftOfSurjective (MvPolynomial.aeval P.val)
    P.aeval_val_surjective (MvPolynomial.aeval x) ?_⟩
  change RingHom.ker (MvPolynomial.aeval P.val) ≤ RingHom.ker (MvPolynomial.aeval x)
  rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change MvPolynomial.aeval (R := L) x (P.relation i) = 0
  rw [← hr i]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
  exact hx i

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_500472.main := by
  intro h1 h2 p hp L hL hAlg hSolv X f hFT hGeom
  have hBase : IsIntegral (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))) :=
    hGeom.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)
  obtain ⟨A, hRing, hAlgA, j, hj, hFinite, hDomain⟩ :=
    h2 L (AlgebraicClosure L) X f hFT hBase
  obtain ⟨point⟩ := affinePoint h1 p L hSolv A hFinite hDomain
  refine ⟨Spec.map (CommRingCat.ofHom point.toRingHom) ≫ j, ?_⟩
  rw [Category.assoc, ← hj, ← Spec.map_comp]
  have hComp : CommRingCat.ofHom (algebraMap L A) ≫
      CommRingCat.ofHom point.toRingHom = 𝟙 (CommRingCat.of L) := by
    ext x
    exact point.commutes x
  rw [hComp, Spec.map_id]

end OMA.R_mo_500472_R1
