import OMAStatements.S_mo_440568
import Mathlib

open MvPolynomial OMA.S_mo_440568

section
variable {S : Type} [CommRing S] {r : ℕ}


lemma rees_monomial (d : Fin r ⊕ Fin r →₀ ℕ) (s : S) :
    rees S r (monomial d s) =
      AddMonoidAlgebra.single (fun i => (d (Sum.inl i) : ℤ) - d (Sum.inr i))
        (monomial (Finsupp.equivFunOnFinite.symm fun i => d (Sum.inr i)) s) := by
  rw [rees, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rw [AddMonoidAlgebra.single_mul_single, one_mul, IsScalarTower.algebraMap_apply S (MvPolynomial (Fin r) S),
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add]
  congr 1
  · funext j
    simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg]
  · rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [algebraMap_eq]

lemma rees_coeff (p : (MvPolynomial (Fin r ⊕ Fin r) S)) (a b : Fin r →₀ ℕ) :
    coeff b ((rees S r p).coeff fun i => (a i : ℤ) - b i) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d s =>
    rw [rees_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
    have hiff : ((fun i => (d (Sum.inl i) : ℤ) - d (Sum.inr i)) = (fun i => (a i : ℤ) - b i) ∧
        (Finsupp.equivFunOnFinite.symm fun i => d (Sum.inr i)) = b) ↔
        d = Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) := by
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : ∀ i, d (Sum.inr i) = b i := fun i => by
          have := DFunLike.congr_fun h2 i
          simpa using this
        ext (i | i)
        · have := congrFun h1 i
          simp only [h3] at this
          simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl]
          omega
        · simpa using h3 i
      · rintro rfl
        refine ⟨by funext i; simp, ?_⟩
        ext i
        simp
    by_cases h : d = Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)
    · obtain ⟨h1, h2⟩ := hiff.mpr h
      rw [if_pos h1, coeff_monomial, if_pos h2, if_pos h]
    · rw [if_neg h]
      split
      · next h1 =>
        rw [coeff_monomial, if_neg]
        exact fun h2 => h (hiff.mp ⟨h1, h2⟩)
      · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_add, coeff_add, hp, hq]

lemma rees_injective : Function.Injective (rees S r) := by
  intro p q h
  ext d
  have key : d = Finsupp.sumFinsuppEquivProdFinsupp.symm
      (Finsupp.sumFinsuppEquivProdFinsupp d) := (Equiv.symm_apply_apply _ _).symm
  rw [key, ← rees_coeff, ← rees_coeff, h]

lemma prod_X_eq_monomial (n : Fin r → ℕ) :
    (∏ i, (X i : (MvPolynomial (Fin r) S)) ^ n i) = monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

lemma mem_cond (y : (MvPolynomial (Fin r) S)) (n : Fin r → ℕ) :
    y ∈ Ideal.span {∏ i, (X i : (MvPolynomial (Fin r) S)) ^ n i} ↔ ∀ c ∈ y.support, ∀ i, n i ≤ c i := by
  rw [prod_X_eq_monomial]
  have := mem_ideal_span_monomial_image (x := y)
    (s := {Finsupp.equivFunOnFinite.symm n})
  rw [Set.image_singleton] at this
  rw [this]
  refine forall₂_congr fun c _ => ?_
  simp [Finsupp.le_def]

lemma rees_range (x : Laurent S r) : x ∈ (rees S r).range ↔
    ∀ m : Fin r → ℤ, x.coeff m ∈ Ideal.span {∏ i, (X i : (MvPolynomial (Fin r) S)) ^ (-(m i)).toNat} := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ m
    show (rees S r p).coeff m ∈ _
    induction p using MvPolynomial.induction_on' with
    | monomial d s =>
      rw [rees_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split
      · next h =>
        rw [mem_cond]
        intro c hc i
        have h1 := support_monomial_subset hc
        rw [Finset.mem_singleton] at h1
        subst h1
        have := congrFun h i
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        omega
      · exact zero_mem _
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem hp hq
  · intro h
    have hterm : ∀ m, AddMonoidAlgebra.single m (x.coeff m) ∈ (rees S r).range := by
      intro m
      have hm := (mem_cond _ _).mp (h m)
      rw [(x.coeff m).as_sum]
      have : AddMonoidAlgebra.single m (∑ c ∈ (x.coeff m).support, monomial c (coeff c (x.coeff m)))
          = ∑ c ∈ (x.coeff m).support,
            AddMonoidAlgebra.single m (monomial c (coeff c (x.coeff m))) :=
        map_sum (AddMonoidAlgebra.singleAddHom m) _ _
      rw [this]
      refine sum_mem fun c hc => ?_
      refine ⟨monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm
        (Finsupp.equivFunOnFinite.symm fun i => (m i + c i).toNat, c)) (coeff c (x.coeff m)), ?_⟩
      show rees S r _ = _
      rw [rees_monomial]
      congr 1
      · funext i
        have := hm c hc i
        simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
          Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.coe_equivFunOnFinite_symm]
        omega
      · congr 2
        ext i
        simp
    have hx : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) :=
      (AddMonoidAlgebra.sum_coeff_single x).symm
    rw [hx]
    exact sum_mem fun m _ => hterm m

lemma rees_uv (i : Fin r) : rees S r (X (Sum.inl i) * X (Sum.inr i)) =
    algebraMap (MvPolynomial (Fin r) S) (Laurent S r) (X i) := by
  rw [rees, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr,
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, ← Pi.single_add, add_neg_cancel, Pi.single_zero]
  rfl

lemma special_surj : Function.Surjective (special S r) := by
  intro y
  refine ⟨rename Sum.inr y, ?_⟩
  have : (special S r).comp (rename Sum.inr) = AlgHom.id S (MvPolynomial (Fin r) S) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [special]
  exact DFunLike.congr_fun this y

lemma special_ker : RingHom.ker (special S r) =
    Ideal.span (Set.range fun i => (X (Sum.inl i) : (MvPolynomial (Fin r ⊕ Fin r) S))) := by
  apply le_antisymm
  · intro p hp
    set I := Ideal.span (Set.range fun i => (X (Sum.inl i) : (MvPolynomial (Fin r ⊕ Fin r) S))) with hI
    have : (Ideal.Quotient.mkₐ S I).comp ((rename Sum.inr).comp (special S r)) =
        Ideal.Quotient.mkₐ S I := by
      apply MvPolynomial.algHom_ext
      rintro (i | i)
      · have : Ideal.Quotient.mk I (X (Sum.inl i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        simp [special, this]
      · simp [special]
    have h1 := DFunLike.congr_fun this p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [special]

end

theorem OMA.solution : type_of% @OMA.S_mo_440568.main := by
  intro S _ r
  refine ⟨rees_injective, rees_range, rees_uv, special_surj, special_ker, fun g N => ?_⟩
  set uv : MvPolynomial (Fin r) S →ₐ[S] MvPolynomial (Fin r ⊕ Fin r) S :=
    aeval fun i => X (Sum.inl i) * X (Sum.inr i) with huv
  have hcomp : (rees S r).comp uv =
      IsScalarTower.toAlgHom S (MvPolynomial (Fin r) S) (Laurent S r) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, huv, aeval_X]
    exact rees_uv i
  have hsp : (special S r).comp uv = (Algebra.ofId S _).comp (aeval fun _ => (0 : S)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [huv, special]
  set q := uv g * ∏ i, X (Sum.inr i) ^ N i with hq
  have h1 : rees S r ((∏ i, X (Sum.inl i) ^ N i) * q) =
      algebraMap (MvPolynomial (Fin r) S) (Laurent S r) (g * ∏ i, X i ^ N i) := by
    have : (∏ i, X (Sum.inl i) ^ N i) * q =
        uv (g * ∏ i, X i ^ N i) := by
      rw [hq, map_mul, map_prod]
      simp only [map_pow, huv, aeval_X, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [this]
    exact DFunLike.congr_fun hcomp _
  have h2 : special S r q = C (constantCoeff g) * ∏ i, X i ^ N i := by
    have h3 : special S r (uv g) = C (constantCoeff g) := by
      have := DFunLike.congr_fun hsp g
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at this
      rw [this]
      show C (aeval (fun _ => (0 : S)) g) = _
      rw [aeval_zero']
      rfl
    rw [hq, map_mul, map_prod, h3]
    simp [special]
  refine ⟨q, ⟨h1, h2⟩, fun q' hq' => ?_⟩
  have hunit : IsUnit (rees S r (∏ i, X (Sum.inl i) ^ N i)) := by
    rw [map_prod, IsUnit.prod_iff]
    intro i _
    rw [map_pow]
    refine IsUnit.pow _ (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (Pi.single i (-1)) 1) ?_)
    rw [rees, aeval_X, Sum.elim_inl, AddMonoidAlgebra.single_mul_single, one_mul,
      ← Pi.single_add, add_neg_cancel, Pi.single_zero]
    rfl
  apply rees_injective
  apply hunit.mul_left_cancel
  rw [← map_mul, ← map_mul, hq'.1, h1]
