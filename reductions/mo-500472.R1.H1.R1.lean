import OMAReductions.R_mo_500472_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial
open scoped TensorProduct

namespace OMA.R_mo_500472_R1_H1_R1

-- A geometrically integral scheme of dimension zero is a rational point.
private theorem pointOfGeometricMaximal (F : Type) [Field F] (n m : ℕ)
    (r : Fin m → MvPolynomial (Fin n) F)
    (h : (Ideal.span (Set.range (fun i ↦
      (r i).map (algebraMap F (AlgebraicClosure F))))).IsMaximal) :
    ∃ x : Fin n → F, ∀ i, MvPolynomial.aeval x (r i) = 0 := by
  let E := AlgebraicClosure F
  let P := MvPolynomial (Fin n) F
  let I : Ideal P := Ideal.span (Set.range r)
  let A := P ⧸ I
  let J : Ideal (MvPolynomial (Fin n) E) := I.map (MvPolynomial.map (algebraMap F E))
  have hJ : J.IsMaximal := by
    simpa only [J, I, Ideal.map_span, ← Set.range_comp, Function.comp_def] using h
  obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal E hJ
  let ev := MvPolynomial.aeval (R := E) y
  have hKer : J = RingHom.ker ev := by
    rw [hy]
    ext a
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  have hSurj : Function.Surjective ev := fun a ↦ ⟨MvPolynomial.C a, by simp [ev]⟩
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) F E
  let iR : P →+* E ⊗[F] P := Algebra.TensorProduct.includeRight.toRingHom
  have he : e.toRingHom.comp iR = MvPolynomial.map (algebraMap F E) := by
    apply RingHom.ext
    intro a
    change e (1 ⊗ₜ[F] a) = a.map (algebraMap F E)
    simp [e, MvPolynomial.algebraTensorAlgEquiv_tmul]
  let eA : E ⊗[F] A ≃ₐ[E] (MvPolynomial (Fin n) E ⧸ J) :=
    (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E P E I).trans
      (Ideal.quotientEquivAlg _ _ e (show J = (I.map iR).map e.toRingHom by
        rw [Ideal.map_map, he]))
  let eJ : (MvPolynomial (Fin n) E ⧸ J) ≃ₐ[E] E :=
    (Ideal.quotientEquivAlgOfEq E hKer).trans (Ideal.quotientKerAlgEquivOfSurjective hSurj)
  have hrank : Module.finrank F A = 1 := by
    rw [← Module.finrank_baseChange (R := E), (eA.trans eJ).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  let eF : F ≃ₐ[F] A := AlgEquiv.ofBijective (Algebra.ofId F A)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hrank)
  let f : P →ₐ[F] F := eF.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I)
  let x : Fin n → F := fun i ↦ f (MvPolynomial.X i)
  have hEval : MvPolynomial.aeval x = f := by
    ext i
    simp [x]
  refine ⟨x, fun i ↦ ?_⟩
  rw [hEval]
  change eF.symm (Ideal.Quotient.mk I (r i)) = 0
  have hr : r i ∈ I := Ideal.subset_span (show r i ∈ Set.range r from ⟨i, rfl⟩)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

private theorem permFourSolvable : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  let A := alternatingGroup (Fin 4)
  let N := alternatingGroup.kleinFour (Fin 4)
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have : N.Normal := alternatingGroup.normal_kleinFour h4
  have hKlein : IsKleinFour N := alternatingGroup.kleinFour_isKleinFour h4
  have : IsMulCommutative N := hKlein.isMulCommutative
  have hIndex := N.index_mul_card
  rw [N.index_eq_card, alternatingGroup.kleinFour_card_of_card_eq_four h4,
    alternatingGroup.card_of_card_eq_four h4] at hIndex
  change Nat.card (A ⧸ N) * 4 = 12 at hIndex
  have hCard : Nat.card (A ⧸ N) = 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (A ⧸ N) := isCyclic_of_prime_card hCard
  have : Group.IsSolvable A := (Group.isSolvable_iff_subgroup_quotient N).mpr
    ⟨Group.isSolvable_of_comm mul_comm', Group.isSolvable_of_comm mul_comm'⟩
  apply Group.isSolvable_of_ker_le_range A.subtype Equiv.Perm.sign
  rw [A.range_subtype]
  exact le_rfl

private theorem solvableRoot (K : Type) [Field K] (f : K[X]) (hSep : f.Separable)
    (hPos : 0 < f.natDegree) (hDeg : f.natDegree ≤ 4) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ IsGalois K L ∧ Group.IsSolvable (L ≃ₐ[K] L) ∧
      ∃ z : L, aeval z f = 0 := by
  classical
  let L := f.SplittingField
  have hSplit : Splits (f.map (algebraMap K L)) := SplittingField.splits f
  have : Fact (Splits (f.map (algebraMap K L))) := ⟨hSplit⟩
  have hCard : Fintype.card (f.rootSet L) ≤ 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (f.ncard_rootSet_le L).trans hDeg
  let e : f.rootSet L ↪ Fin 4 :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hCard)
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := permFourSolvable
  have : Group.IsSolvable (Equiv.Perm (f.rootSet L)) :=
    Group.isSolvable_of_isSolvable_injective (Equiv.Perm.extendDomainHom_injective (Equiv.ofInjective e e.injective))
  have hSol : Group.IsSolvable f.Gal :=
    Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective f L)
  have hGal : IsGalois K L := IsGalois.of_separable_splitting_field hSep
  have hDegree : (f.map (algebraMap K L)).degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
    exact Nat.ne_of_gt hPos
  obtain ⟨z, hz⟩ := hSplit.exists_eval_eq_zero hDegree
  exact ⟨L, inferInstance, inferInstance, inferInstance, hGal, hSol, z,
    by simpa [eval_map, aeval_def] using hz⟩


-- Solvable points on geometrically integral affine curves.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F →
    IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (n m : ℕ) (r : Fin m → MvPolynomial (Fin n) F),
      let I := Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
      I.IsPrime → ¬ I.IsMaximal →
      ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I) ≤ 1 →
      ¬ (∃ f : F[X], f.Separable ∧ 0 < f.natDegree ∧ f.natDegree ≤ 4 ∧
        ∀ (E : Type) [Field E] [Algebra F E] (z : E), Polynomial.aeval z f = 0 →
          ∃ x : Fin n → E, ∀ i, MvPolynomial.aeval x (r i) = 0) →
      ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
        FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
        ∃ x : Fin n → E, ∀ i, MvPolynomial.aeval x (r i) = 0

-- A tower of finite solvable Galois extensions embeds in one over the bottom field.
def H2 : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E],
    FiniteDimensional K F → IsGalois K F → Group.IsSolvable (F ≃ₐ[K] F) →
    FiniteDimensional F E → IsGalois F E → Group.IsSolvable (E ≃ₐ[F] E) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M)
      (_ : Algebra F M) (_ : IsScalarTower K F M),
      FiniteDimensional K M ∧ IsGalois K M ∧
      Group.IsSolvable (M ≃ₐ[K] M) ∧ Nonempty (E →ₐ[F] M)

-- A Bertini section lowers the dimension over an infinite field.
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n m : ℕ)
    (r : Fin m → MvPolynomial (Fin n) F),
    let I := Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
    let dim := ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I)
    I.IsPrime → 1 < dim →
    ∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin n) F),
      let J := Ideal.span (Set.range (fun i ↦ (s i).map (algebraMap F (AlgebraicClosure F))))
      Ideal.span (Set.range r) ≤ Ideal.span (Set.range s) ∧
      J.IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ J) < dim

theorem sliceToCurve (hs : H3) (F : Type) [Field F] [Infinite F] (n : ℕ) :
    let I := fun {m : ℕ} (r : Fin m → MvPolynomial (Fin n) F) ↦
      Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
    let dim := fun {m : ℕ} (r : Fin m → MvPolynomial (Fin n) F) ↦
      ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I r)
    ∀ (d : WithBot ℕ∞) (m : ℕ) (r : Fin m → MvPolynomial (Fin n) F),
      dim r = d → (I r).IsPrime →
      ∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin n) F),
        Ideal.span (Set.range r) ≤ Ideal.span (Set.range s) ∧
        (I s).IsPrime ∧ dim s ≤ 1 := by
  intro I dim d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro m r hd hPrime
    by_cases hSmall : dim r ≤ 1
    · exact ⟨m, r, le_rfl, hPrime, hSmall⟩
    · obtain ⟨k, s, hSpan, hPrimeS, hDrop⟩ := hs F n m r hPrime (lt_of_not_ge hSmall)
      obtain ⟨l, u, hSpanU, hPrimeU, hDimU⟩ :=
        ih (dim s) (hDrop.trans_eq hd) k s rfl hPrimeS
      exact ⟨l, u, hSpan.trans hSpanU, hPrimeU, hDimU⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_500472_R1.H1 := by
  intro hp ht hs p _ F _ _ hFin hGal hSol n m r hPrime
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  obtain ⟨k, s, hSpan, hPrimeS, hDim⟩ := sliceToCurve hs F n _ m r rfl hPrime
  have hPoint :
      ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
        FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
        ∃ x : Fin n → E, ∀ i, MvPolynomial.aeval x (s i) = 0 := by
    by_cases hMax : (Ideal.span (Set.range (fun i ↦
      (s i).map (algebraMap F (AlgebraicClosure F))))).IsMaximal
    · obtain ⟨x, hx⟩ := pointOfGeometricMaximal F n k s hMax
      exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, x, hx⟩
    · by_cases hLow : ∃ f : F[X], f.Separable ∧ 0 < f.natDegree ∧ f.natDegree ≤ 4 ∧
        ∀ (E : Type) [Field E] [Algebra F E] (z : E), Polynomial.aeval z f = 0 →
          ∃ x : Fin n → E, ∀ i, MvPolynomial.aeval x (s i) = 0
      · obtain ⟨f, hSep, hPos, hDeg, hf⟩ := hLow
        obtain ⟨E, _, _, hFinE, hGalE, hSolE, z, hz⟩ := solvableRoot F f hSep hPos hDeg
        exact ⟨E, inferInstance, inferInstance, hFinE, hGalE, hSolE, hf E z hz⟩
      · exact hp p F hFin hGal hSol n k s hPrimeS hMax hDim hLow
  obtain ⟨E, _, _, hFinE, hGalE, hSolE, x, hx⟩ := hPoint
  have hx' (i : Fin m) : MvPolynomial.aeval x (r i) = 0 := by
    have hKer : Ideal.span (Set.range s) ≤ RingHom.ker (MvPolynomial.aeval x) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hx j
    exact hKer (hSpan (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨M, _, _, _, _, hFinM, hGalM, hSolM, ⟨f⟩⟩ :=
    ht (RatFunc (ZMod p)) F E hFin hGal hSol hFinE hGalE hSolE
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    hFinM, hGalM, hSolM, f ∘ x, fun i ↦ ?_⟩
  change MvPolynomial.aeval (fun j ↦ f (x j)) (r i) = 0
  rw [← MvPolynomial.comp_aeval_apply x f, hx' i, map_zero]

end OMA.R_mo_500472_R1_H1_R1
