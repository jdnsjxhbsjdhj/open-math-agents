import OMAStatements.S_mo_167385
import Mathlib

-- Credit: @evstki
/-!
# Cohen–Macaulayness of monoid algebras

https://mathoverflow.net/questions/167385
-/

namespace Mo167385

open OMA.S_mo_167385 IsLocalRing RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem cm_dim_one [IsNoetherianRing R] [IsDomain R] [Ring.KrullDimLE 1 R] :
    IsCohenMacaulay R := by
  refine ⟨inferInstance, ?_⟩
  intro p hp
  let A := Localization.AtPrime p
  have hd := IsLocalization.AtPrime.ringKrullDim_eq_height p A
  by_cases h : p = ⊥
  · refine ⟨[], by simp, IsRegular.nil _ _, ?_⟩
    rw [hd, Ideal.height_eq_zero_iff_eq_bot.mpr h]
    simp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let y := algebraMap R A x
  have hy : y ∈ maximalIdeal A := (IsLocalization.AtPrime.to_map_mem_maximal_iff A p x).2 hx
  have hy0 : y ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors)).2 hx0
  have hm : ∀ z ∈ [y], z ∈ maximalIdeal A := by simpa using hy
  refine ⟨[y], hm, IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A hm
    ((isWeaklyRegular_singleton_iff A y).2 (.of_ne_zero hy0)), ?_⟩
  have hu := (Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top).trans
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R))
  have hl := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr h)
  rw [hd]
  apply le_antisymm
  · simpa using hu
  · simpa [Ideal.height_eq_zero_iff_eq_bot.mpr (rfl : (⊥ : Ideal R) = ⊥)] using hl

private def Witness (A : Type*) [CommRing A] : Prop :=
  ∃ rs : List A, (∀ x ∈ rs, ¬IsUnit x) ∧ RingTheory.Sequence.IsRegular A rs ∧
    ringKrullDim A = (rs.length : WithBot ℕ∞)

private theorem flat_witness [Algebra R S] [Module.Flat R S] [IsNoetherianRing S]
    (h : IsCohenMacaulay R)
    (Q : Ideal S) [Q.IsPrime] (he : Q.height = (Q.under R).height) :
    Witness (Localization.AtPrime Q) := by
  let p := Q.under R
  let A := Localization.AtPrime p
  let B := Localization.AtPrime Q
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsLocalHom (algebraMap A B) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom p Q (algebraMap R S) Ideal.LiesOver.over
  obtain ⟨rs, hm, hr, hd⟩ := h.2 p
  have hm' : ∀ y ∈ rs.map (algebraMap A B), y ∈ maximalIdeal B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [← Ideal.mem_comap, maximalIdeal_comap]
    exact hm x hx
  refine ⟨_, hm', IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal B hm' ?_, ?_⟩
  · apply (isWeaklyRegular_map_algebraMap_iff B B rs).2
    exact ((TensorProduct.rid A B).isWeaklyRegular_congr rs).mp
      hr.toIsWeaklyRegular.isWeaklyRegular_lTensor
  rw [List.length_map, ← hd, IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    IsLocalization.AtPrime.ringKrullDim_eq_height p]
  apply congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
  exact he

private theorem cm_flat [Algebra R S] [Module.Flat R S] [IsNoetherianRing S]
    (h : IsCohenMacaulay R)
    (he : ∀ Q : Ideal S, Q.IsPrime → Q.height = (Q.under R).height) :
    IsCohenMacaulay S := by
  refine ⟨inferInstance, ?_⟩
  intro Q hQ
  exact flat_witness h Q (he Q hQ)

private theorem cm_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (h : IsCohenMacaulay R) : IsCohenMacaulay S := by
  have := IsLocalization.isNoetherianRing M S h.1
  have := IsLocalization.flat S M
  exact cm_flat h fun Q _ => (IsLocalization.height_under M Q).symm

private theorem cm_finite_flat [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (h : IsCohenMacaulay R) : IsCohenMacaulay S := by
  have := h.1
  have := Algebra.FiniteType.isNoetherianRing R S
  apply cm_flat h
  intro Q hQ
  let p := Q.under R
  apply le_antisymm
  · let f := PrimeSpectrum.comap (algebraMap R S)
    have hf : StrictMono f := by
      intro a b hab
      exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) hab
    let q : PrimeSpectrum S := ⟨Q, hQ⟩
    exact (PrimeSpectrum.height_eq_orderHeight q).le.trans
      ((Order.height_le_height_apply_of_strictMono f hf q).trans
        (PrimeSpectrum.height_eq_orderHeight (f q)).ge)
  · rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q]
    exact le_self_add

private theorem cm_finite_monoid (k M : Type*) [CommRing k] [IsDedekindDomain k]
    [CommMonoid M] [Finite M] : IsCohenMacaulay (MonoidAlgebra k M) :=
  cm_finite_flat (R := k) cm_dim_one

private theorem noetherian (k : Type*) [CommRing k] [IsNoetherianRing k]
    {G : Type*} [CommGroup G] (M : Submonoid G)
    (h : ∃ s : Finset G, Submonoid.closure (s : Set G) = M) :
    IsNoetherianRing (MonoidAlgebra k M) := by
  have := (Monoid.fg_iff_submonoid_fg M).2 h
  exact Algebra.FiniteType.isNoetherianRing k _

private theorem cm_equiv (e : R ≃+* S) (h : IsCohenMacaulay R) : IsCohenMacaulay S := by
  let := e.toRingHom.toAlgebra
  let f := (AlgEquiv.ofBijective (Algebra.ofId R S) e.bijective).toLinearEquiv
  have := Module.Free.of_equiv f
  have := Module.Finite.equiv f
  exact cm_finite_flat h

variable {G L T : Type*} [CommGroup G] [CommGroup L] [CommGroup T]

private def Saturated (M : Submonoid G) : Prop :=
  ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ M → x ∈ M

private theorem cm_split (k : Type*) [CommRing k] [Finite T]
    (e : G ≃* L × T) (M : Submonoid G) (hf : M.FG) (hg : Subgroup.closure (M : Set G) = ⊤)
    (hs : Saturated M)
    (h : ∀ N : Submonoid L, N.FG → Subgroup.closure (N : Set L) = ⊤ → Saturated N →
      IsCohenMacaulay (MonoidAlgebra k N)) :
    IsCohenMacaulay (MonoidAlgebra k M) := by
  let f := (MonoidHom.fst L T).comp e.toMonoidHom
  let N := M.map f
  have surj : Function.Surjective f := fun x => ⟨e.symm (x, 1), by simp [f]⟩
  have ker : ∀ x, f x = 1 → x ∈ M := by
    intro x hx
    apply hs x (orderOf (e x).2) (orderOf_pos _)
    suffices x ^ orderOf (e x).2 = 1 by rw [this]; exact M.one_mem
    apply e.injective
    rw [map_pow, map_one]
    change (e x).1 = 1 at hx
    exact Prod.ext (by simp [hx]) (pow_orderOf_eq_one _)
  have mem : ∀ x, f x ∈ N ↔ x ∈ M := by
    intro x
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, he⟩
    simpa using M.mul_mem (ker (x / y) (by simp [he])) hy
  have sat : Saturated N := by
    intro x n hn hx
    obtain ⟨y, rfl⟩ := surj x
    rw [← map_pow, mem] at hx
    exact (mem y).2 (hs y n hn hx)
  have gen : Subgroup.closure (N : Set L) = ⊤ := by
    change Subgroup.closure (f '' (M : Set G)) = ⊤
    rw [← MonoidHom.map_closure, hg]
    exact Subgroup.map_top_of_surjective f surj
  have hn := h N (hf.map f) gen sat
  let g : M →* T × N :=
    { toFun := fun x => ((e x).2, ⟨f x, (mem x).2 x.property⟩)
      map_one' := Prod.ext (by simp) (Subtype.ext (map_one f))
      map_mul' := fun x y => Prod.ext (by simp) (Subtype.ext (map_mul f x.val y.val)) }
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (e.injective (Prod.ext (congrArg (fun z : T × N => z.2.val) he)
        (congrArg Prod.fst he)))
    · rintro ⟨t, x⟩
      let y := e.symm (x.val, t)
      have hy : e y = (x.val, t) := e.apply_symm_apply _
      have fy : f y = x.val := congrArg Prod.fst hy
      exact ⟨⟨y, (mem y).1 (fy.symm ▸ x.property)⟩,
        Prod.ext (congrArg Prod.snd hy) (Subtype.ext fy)⟩
  let a := (MonoidAlgebra.mapDomainRingEquiv k (MulEquiv.ofBijective g bij)).trans
    MonoidAlgebra.curryRingEquiv
  exact cm_equiv a.symm (cm_finite_flat hn)

private theorem reduce_to_lattice (k : Type*) [CommRing k]
    (h : ∀ (ι : Type) [Fintype ι] (N : Submonoid (ι → Multiplicative ℤ)), N.FG →
      Subgroup.closure (N : Set (ι → Multiplicative ℤ)) = ⊤ → Saturated N → IsCohenMacaulay (MonoidAlgebra k N))
    (M : Submonoid G) (hf : M.FG) (hg : Subgroup.closure (M : Set G) = ⊤)
    (hs : Saturated M) : IsCohenMacaulay (MonoidAlgebra k M) := by
  have : Group.FG G := by
    obtain ⟨s, he⟩ := hf
    refine Group.fg_iff.mpr ⟨s, top_unique ?_, s.finite_toSet⟩
    rw [← hg, Subgroup.closure_le]
    change M ≤ (Subgroup.closure (s : Set G)).toSubmonoid
    rw [← he, Submonoid.closure_le]
    exact Subgroup.subset_closure
  obtain ⟨ι, j, _, _, p, hp, n, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact cm_split k e M hf hg hs (h j)

private theorem transport (e : R ≃+* S) (h : Witness R) : Witness S := by
  obtain ⟨rs, hm, hr, hd⟩ := h
  refine ⟨rs.map e, ?_, ?_, by rw [← ringKrullDim_eq_of_ringEquiv e, hd, List.length_map]⟩
  · intro y hy hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hm x hx (by simpa using hu.map e.symm)
  · apply (AddEquiv.isRegular_congr (e := e.toAddEquiv) (as := rs) ?_).mp hr
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x _ y => map_mul e x y)

open scoped Pointwise
private theorem lift_regular [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular R x)
    (h : Witness (R ⧸ Ideal.span {x})) : Witness R := by
  let I := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  obtain ⟨rs, hm, hr, hd⟩ := h
  obtain ⟨l, rfl⟩ := (List.map_surjective_iff.mpr (show Function.Surjective f from
    Ideal.Quotient.mk_surjective)) rs
  refine ⟨x :: l, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact fun hu => hm _ (List.mem_map_of_mem hy) (hu.map f)
  · have eq : x • (⊤ : Ideal R) = I := by simp [I, ← Submodule.ideal_span_singleton_smul]
    refine (isRegular_cons_iff R x l).2 ⟨reg, ?_⟩
    let e := Submodule.quotEquivOfEq _ _ eq
    apply (e.isRegular_congr l).mpr
    apply (AddEquiv.isRegular_congr (e := AddEquiv.refl (R ⧸ I)) (bs := l.map f) ?_).mpr hr
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun a _ b =>
      (algebraMap_smul (R ⧸ I) a b).symm)
  · rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim reg hx, hd]
    simp

private theorem local_witness [IsLocalRing R] (h : IsCohenMacaulay R) : Witness R := by
  let m := maximalIdeal R
  have hu : m.primeCompl ≤ IsUnit.submonoid R := fun _ hx =>
    Classical.byContradiction fun hn => hx hn
  exact transport (IsLocalization.atUnits R m.primeCompl
    (S := Localization.AtPrime m) hu).symm.toRingEquiv (h.2 m)

open Polynomial Ideal in
private theorem polynomial_witness [IsLocalRing R] (h : IsCohenMacaulay R)
    (p : Ideal R[X]) [p.IsPrime] (max : p.comap C = maximalIdeal R) :
    Witness (Localization.AtPrime p) := by
  have := h.1
  by_cases eq : p = (maximalIdeal R).map C
  · apply flat_witness h
    change p.height = (p.comap C).height
    rw [max, eq, height_map_C]
  have hm : (p.comap C).IsMaximal := max.symm ▸ maximalIdeal.isMaximal R
  obtain ⟨f, hf, he⟩ := Polynomial.exists_monic_span_sup_map_eq R p hm (by simpa [max])
  have hp : f ∈ p := by
    rw [he]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  let B := Localization.AtPrime p
  have := hf.free_quotient
  have := hf.finite_quotient
  have hc : IsCohenMacaulay (R[X] ⧸ Ideal.span {f}) := cm_finite_flat h
  apply lift_regular ((IsLocalization.AtPrime.to_map_mem_maximal_iff B p f).2 hp)
    (IsSMulRegular.of_flat (S := B) hf.isRegular.left)
  have hw := cm_localization (S := B ⧸ (Ideal.span {f}).map (algebraMap R[X] B))
    (Algebra.algebraMapSubmonoid (R[X] ⧸ Ideal.span {f}) p.primeCompl) hc
  rw [Ideal.map_span, Set.image_singleton] at hw
  have hn : Ideal.span {algebraMap R[X] B f} ≠ ⊤ := by
    apply Ideal.span_singleton_eq_top.not.mpr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B p f).2 hp
  have := Ideal.Quotient.nontrivial_iff.mpr hn
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {algebraMap R[X] B f}))
    Ideal.Quotient.mk_surjective
  exact local_witness hw

open Polynomial Ideal in
private theorem cm_polynomial (h : IsCohenMacaulay R) : IsCohenMacaulay R[X] := by
  have := h.1
  refine ⟨inferInstance, ?_⟩
  intro p hp
  change Witness (Localization.AtPrime p)
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra R[X] S := algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have eq : comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  exact transport (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv
    (polynomial_witness (cm_localization q.primeCompl h) pS eq)

private theorem cm_mvPolynomial (h : IsCohenMacaulay R) (ι : Type*) [Finite ι] :
    IsCohenMacaulay (MvPolynomial ι R) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e H => exact cm_equiv (MvPolynomial.renameEquiv R e).toRingEquiv H
  | h_empty => exact cm_equiv (MvPolynomial.isEmptyRingEquiv R _).symm h
  | h_option IH =>
    exact cm_equiv (MvPolynomial.optionEquivLeft _ _).toRingEquiv.symm (cm_polynomial IH)

private theorem fiber_witness [Algebra R S] (p : Ideal R) [p.IsPrime]
    (h : IsCohenMacaulay (p.Fiber S)) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] :
    Witness (Localization.AtPrime Q ⧸
      (p.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime Q))) := by
  obtain ⟨q, hq⟩ := (PrimeSpectrum.primesOverOrderIsoFiber R S p).symm.surjective
    ⟨Q, inferInstance, inferInstance⟩
  have eq := congrArg Subtype.val hq
  change _ = Q at eq
  subst Q
  exact transport (Ideal.Fiber.algEquivAux₂ p q.asIdeal).toRingEquiv (h.2 q.asIdeal)

private theorem cm_dedekind_flat [IsDedekindDomain R] [Algebra R S]
    [IsNoetherianRing S] [Module.Flat R S]
    (h : ∀ p : Ideal R, [p.IsPrime] → IsCohenMacaulay (p.Fiber S)) :
    IsCohenMacaulay S := by
  refine ⟨inferInstance, ?_⟩
  intro Q hQ
  let p := Q.under R
  let A := Localization.AtPrime p
  let B := Localization.AtPrime Q
  change Witness B
  have hw := fiber_witness p (h p) Q
  by_cases hp : p = ⊥
  · have eq : (p.map (algebraMap R S)).map (algebraMap S B) = ⊥ := by simp [hp]
    exact transport ((Ideal.quotEquivOfEq eq).trans (RingEquiv.quotientBot B)) hw
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp A
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsLocalHom (algebraMap A B) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom p Q (algebraMap R S) Ideal.LiesOver.over
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
  rw [Ideal.submodule_span_eq] at hx
  have hx0 : x ≠ 0 := by
    intro he
    apply IsDiscreteValuationRing.not_isField A
    rw [isField_iff_maximalIdeal_eq, hx, he, Ideal.span_singleton_eq_bot]
  have hm : algebraMap A B x ∈ maximalIdeal B := by
    rw [← Ideal.mem_comap, maximalIdeal_comap, hx]
    exact Ideal.subset_span (Set.mem_singleton x)
  have eq : (p.map (algebraMap R S)).map (algebraMap S B) =
      Ideal.span {algebraMap A B x} := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R A B,
      ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal p A, hx, Ideal.map_span,
      Set.image_singleton]
  exact lift_regular hm (IsSMulRegular.of_flat (S := B) (IsSMulRegular.of_ne_zero hx0))
    (transport (Ideal.quotEquivOfEq eq) hw)

universe u

private theorem cm_dedekind_monoid (k : Type u) [CommRing k] [IsDedekindDomain k]
    (M : Type*) [CommMonoid M] [Monoid.FG M]
    (h : ∀ K : Type u, [Field K] → IsCohenMacaulay (MonoidAlgebra K M)) :
    IsCohenMacaulay (MonoidAlgebra k M) := by
  have := Algebra.FiniteType.isNoetherianRing k (MonoidAlgebra k M)
  apply cm_dedekind_flat (R := k)
  intro p hp
  exact cm_equiv (MonoidAlgebra.scalarTensorEquiv k (M := M) p.ResidueField).symm.toRingEquiv
    (h p.ResidueField)

universe v

private theorem reduce_to_field_lattice
    (h : ∀ (K : Type u) [Field K] (ι : Type) [Fintype ι]
      (N : Submonoid (ι → Multiplicative ℤ)), N.FG →
      Subgroup.closure (N : Set (ι → Multiplicative ℤ)) = ⊤ → Saturated N →
      IsCohenMacaulay (MonoidAlgebra K N)) :
    type_of% @OMA.S_mo_167385.main.{u, v} := by
  intro k _ _ G _ M hf hg hs
  apply reduce_to_lattice k _ M hf hg hs
  intro ι _ N hN hgen hsat
  have := (Monoid.fg_iff_submonoid_fg N).2 hN
  exact cm_dedekind_monoid k N fun K _ => h K ι N hN hgen hsat

private theorem cm_laurent {R : Type*} [CommRing R] (h : IsCohenMacaulay R)
    (ι : Type) [Finite ι] : IsCohenMacaulay (MonoidAlgebra R (ι → Multiplicative ℤ)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    exact cm_equiv (MonoidAlgebra.mapDomainRingEquiv R
      ((MulEquiv.refl (Multiplicative ℤ)).arrowCongr e)) H
  | h_empty => exact cm_equiv (MonoidAlgebra.uniqueRingEquiv _).symm h
  | @h_option ι _ IH =>
    let e : (Option ι → Multiplicative ℤ) ≃* Multiplicative ℤ × (ι → Multiplicative ℤ) :=
      { Equiv.piOptionEquivProd (β := fun _ => Multiplicative ℤ) with map_mul' := fun _ _ => rfl }
    let A := MonoidAlgebra R (ι → Multiplicative ℤ)
    have hc : IsCohenMacaulay (LaurentPolynomial A) :=
      cm_localization (Submonoid.powers (Polynomial.X : Polynomial A)) (cm_polynomial IH)
    exact cm_equiv ((MonoidAlgebra.mapDomainRingEquiv R e).trans
      MonoidAlgebra.curryRingEquiv).symm (cm_equiv (AddMonoidAlgebra.toMultiplicative A ℤ) hc)

private theorem cm_group {R : Type*} [CommRing R] (h : IsCohenMacaulay R)
    (G : Type*) [CommGroup G] [Group.FG G] : IsCohenMacaulay (MonoidAlgebra R G) := by
  obtain ⟨ι, j, _, _, p, hp, n, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact cm_equiv ((MonoidAlgebra.mapDomainRingEquiv R e).trans
    MonoidAlgebra.curryRingEquiv).symm (cm_laurent (cm_finite_flat h) j)

variable {ι : Type} [Fintype ι]

private theorem section_exists (f : G →* (ι → Multiplicative ℤ)) (hf : Function.Surjective f) :
    ∃ s : (ι → Multiplicative ℤ) →* G, ∀ x, f (s x) = x := by
  classical
  choose g hg using fun i : ι => hf (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)))
  let s : (ι → Multiplicative ℤ) →* G :=
    { toFun := fun x => ∏ i, g i ^ (x i).toAdd
      map_one' := by simp
      map_mul' := by intros; simp [zpow_add, Finset.prod_mul_distrib] }
  refine ⟨s, fun x => ?_⟩
  change f (∏ i, g i ^ (x i).toAdd) = x
  rw [map_prod]
  ext i
  simp only [Finset.prod_apply, map_zpow, hg, Pi.pow_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji.symm]
  · simp

private theorem split_kernel (f : G →* (ι → Multiplicative ℤ)) (hf : Function.Surjective f) :
    ∃ e : G ≃* (ι → Multiplicative ℤ) × f.ker, ∀ x, (e x).1 = f x := by
  obtain ⟨s, hs⟩ := section_exists f hf
  let e : G ≃* (ι → Multiplicative ℤ) × f.ker :=
    { toFun := fun x => (f x, ⟨x / s (f x), by simp [MonoidHom.mem_ker, hs]⟩)
      invFun := fun x => x.2.val * s x.1
      left_inv := fun x => div_mul_cancel _ _
      right_inv := by
        rintro ⟨x, y⟩
        have hy : f y = 1 := y.property
        exact Prod.ext (by simp [hy, hs]) (Subtype.ext (by simp [hy, hs]))
      map_mul' := fun x y => Prod.ext (map_mul f x y)
        (Subtype.ext (by simp [map_mul, div_mul_div_comm])) }
  exact ⟨e, fun _ => rfl⟩

private def Sharp (M : Submonoid G) : Prop :=
  ∀ x ∈ M, x⁻¹ ∈ M → x = 1

private theorem reduce_sharp (k : Type*) [CommRing k] [Group.FG G]
    (M : Submonoid G) (hf : M.FG) (hg : Subgroup.closure (M : Set G) = ⊤)
    (hs : Saturated M)
    (h : ∀ (j : Type) [Fintype j] (N : Submonoid (j → Multiplicative ℤ)), N.FG →
      Subgroup.closure (N : Set (j → Multiplicative ℤ)) = ⊤ → Saturated N → Sharp N →
      IsCohenMacaulay (MonoidAlgebra k N)) :
    IsCohenMacaulay (MonoidAlgebra k M) := by
  let U : Subgroup G :=
    { carrier := {x | x ∈ M ∧ x⁻¹ ∈ M}
      one_mem' := ⟨M.one_mem, by simp⟩
      mul_mem' := fun hx hy => ⟨M.mul_mem hx.1 hy.1, by
        rw [mul_inv_rev]; exact M.mul_mem hy.2 hx.2⟩
      inv_mem' := fun hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
  let q := QuotientGroup.mk' U
  obtain ⟨a, j, _, _, p, hp, n, ⟨b⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (G ⧸ U)
  have : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let L := j → Multiplicative ℤ
  let T := (i : a) → Multiplicative (ZMod (p i ^ n i))
  let f := (MonoidHom.fst L T).comp (b.toMonoidHom.comp q)
  let N := M.map f
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective U (b.symm (x, 1))
    exact ⟨y, congrArg Prod.fst ((congrArg b hy).trans (b.apply_symm_apply _))⟩
  have ker : ∀ x, f x = 1 → x ∈ M := by
    intro x hx
    apply hs x (orderOf (b (q x)).2) (orderOf_pos _)
    have hu : q (x ^ orderOf (b (q x)).2) = 1 := by
      apply b.injective
      rw [map_pow, map_pow, map_one]
      change (b (q x)).1 = 1 at hx
      exact Prod.ext (by simp [hx]) (pow_orderOf_eq_one _)
    exact (show x ^ orderOf (b (q x)).2 ∈ U from (QuotientGroup.eq_one_iff _).mp hu).1
  have mem : ∀ x, f x ∈ N ↔ x ∈ M := by
    intro x
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, he⟩
    simpa using M.mul_mem (ker (x / y) (by simp [he])) hy
  have sat : Saturated N := by
    intro x n hn hx
    obtain ⟨y, rfl⟩ := surj x
    rw [← map_pow, mem] at hx
    exact (mem y).2 (hs y n hn hx)
  have gen : Subgroup.closure (N : Set L) = ⊤ := by
    change Subgroup.closure (f '' (M : Set G)) = ⊤
    rw [← MonoidHom.map_closure, hg]
    exact Subgroup.map_top_of_surjective f surj
  have sharp : Sharp N := by
    intro x hx hi
    obtain ⟨y, rfl⟩ := surj x
    rw [← map_inv, mem] at hi
    have hu : y ∈ U := ⟨(mem y).1 hx, hi⟩
    have he : q y = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    simp [f, he]
  have hn := h j N (hf.map f) gen sat sharp
  obtain ⟨e, hfst⟩ := split_kernel f surj
  have : Group.FG f.ker := Group.fg_of_surjective
    (f := (MonoidHom.snd L f.ker).comp e.toMonoidHom)
    (fun x => ⟨e.symm (1, x), by simp⟩)
  let g : M →* f.ker × N :=
    { toFun := fun x => ((e x).2, ⟨f x, (mem x).2 x.property⟩)
      map_one' := Prod.ext (by simp) (Subtype.ext (map_one f))
      map_mul' := fun x y => Prod.ext (by simp) (Subtype.ext (map_mul f x.val y.val)) }
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply e.injective
      refine Prod.ext ?_ (congrArg Prod.fst he)
      rw [hfst, hfst]
      exact congrArg (fun z : f.ker × N => z.2.val) he
    · rintro ⟨t, x⟩
      let y := e.symm (x.val, t)
      have hy : e y = (x.val, t) := e.apply_symm_apply _
      have fy : f y = x.val := (hfst y).symm.trans (congrArg Prod.fst hy)
      exact ⟨⟨y, (mem y).1 (fy.symm ▸ x.property)⟩,
        Prod.ext (congrArg Prod.snd hy) (Subtype.ext fy)⟩
  let a := (MonoidAlgebra.mapDomainRingEquiv k (MulEquiv.ofBijective g bij)).trans
    MonoidAlgebra.curryRingEquiv
  exact cm_equiv a.symm (cm_group hn _)

private theorem cm_ray (K : Type*) [Field K] (M : Submonoid G)
    (hs : Saturated M) (hu : Sharp M) (e : G ≃* Multiplicative ℤ)
    (hpos : ∃ x ∈ M, 0 < (e x).toAdd) : IsCohenMacaulay (MonoidAlgebra K M) := by
  let t := e.symm (Multiplicative.ofAdd 1)
  have ht (n : ℕ) : (e (t ^ n)).toAdd = n := by simp [t]
  have hinj : Function.Injective (fun y => (e y).toAdd) :=
    Multiplicative.toAdd.injective.comp e.injective
  obtain ⟨x, hx, hp⟩ := hpos
  have htM : t ∈ M := by
    apply hs t (e x).toAdd.toNat (by omega)
    have he : t ^ (e x).toAdd.toNat = x :=
      hinj ((ht _).trans (Int.toNat_of_nonneg hp.le))
    rwa [he]
  let f : Multiplicative ℕ →* M :=
    { toFun := fun n => ⟨t ^ n.toAdd, M.pow_mem htM _⟩
      map_one' := Subtype.ext (pow_zero t)
      map_mul' := fun a b => Subtype.ext (pow_add t a.toAdd b.toAdd) }
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg (fun y : M => (e y.val).toAdd) hab
      change (e (t ^ a.toAdd)).toAdd = (e (t ^ b.toAdd)).toAdd at h
      rw [ht, ht] at h
      exact Multiplicative.toAdd.injective (Int.ofNat_inj.mp h)
    · intro y
      have hy : 0 ≤ (e y.val).toAdd := by
        by_contra! h
        have he : t ^ (-(e y.val).toAdd).toNat = y.val⁻¹ := by
          apply hinj
          simp only [ht, map_inv, toAdd_inv]
          omega
        have hi : y.val⁻¹ ∈ M := he ▸ M.pow_mem htM _
        simp [hu _ y.property hi] at h
      exact ⟨Multiplicative.ofAdd (e y.val).toAdd.toNat,
        Subtype.ext (hinj ((ht _).trans (Int.toNat_of_nonneg hy)))⟩
  exact cm_equiv (((Polynomial.toFinsuppIso K).trans
    (AddMonoidAlgebra.toMultiplicative K ℕ)).trans
    (MonoidAlgebra.mapDomainRingEquiv K (MulEquiv.ofBijective f bij)))
    (cm_polynomial cm_dim_one)

private theorem cm_rank_one (K : Type*) [Field K] (M : Submonoid G)
    (hs : Saturated M) (hu : Sharp M) (e : G ≃* Multiplicative ℤ) :
    IsCohenMacaulay (MonoidAlgebra K M) := by
  by_cases h : ∀ x ∈ M, x = 1
  · have : Subsingleton M := ⟨fun x y => Subtype.ext
      ((h _ x.property).trans (h _ y.property).symm)⟩
    exact cm_equiv (MonoidAlgebra.uniqueRingEquiv M).symm cm_dim_one
  push Not at h
  obtain ⟨x, hx, hn⟩ := h
  have hne : (e x).toAdd ≠ 0 := fun he => hn (e.injective
    (by rw [map_one]; exact Multiplicative.toAdd.injective he))
  rcases lt_or_gt_of_ne hne with hl | hl
  · apply cm_ray K M hs hu (e.trans (MulEquiv.inv _))
    exact ⟨x, hx, by simpa using hl⟩
  · exact cm_ray K M hs hu e ⟨x, hx, hl⟩

private theorem reduce_to_sharp_field
    (h : ∀ (K : Type u) [Field K] (ι : Type) [Fintype ι] [Nontrivial ι]
      (N : Submonoid (ι → Multiplicative ℤ)), N.FG →
      Subgroup.closure (N : Set (ι → Multiplicative ℤ)) = ⊤ → Saturated N → Sharp N →
      IsCohenMacaulay (MonoidAlgebra K N)) :
    type_of% @OMA.S_mo_167385.main.{u, v} := by
  apply reduce_to_field_lattice
  intro K _ ι _ M hf hg hs
  have : Group.FG (ι → Multiplicative ℤ) := by
    obtain ⟨s, he⟩ := hf
    refine Group.fg_iff.mpr ⟨s, top_unique ?_, s.finite_toSet⟩
    rw [← hg, Subgroup.closure_le]
    change M ≤ (Subgroup.closure (s : Set (ι → Multiplicative ℤ))).toSubmonoid
    rw [← he, Submonoid.closure_le]
    exact Subgroup.subset_closure
  apply reduce_sharp K M hf hg hs
  intro j _ N hN hgen hsat hsharp
  cases isEmpty_or_nonempty j with
  | inl he => exact cm_equiv (MonoidAlgebra.uniqueRingEquiv N).symm cm_dim_one
  | inr hn =>
    cases subsingleton_or_nontrivial j with
    | inl he =>
      let : Unique j := uniqueOfSubsingleton (Classical.choice hn)
      exact cm_rank_one K N hsat hsharp (MulEquiv.piUnique _)
    | inr ht => exact h K j N hN hgen hsat hsharp

end Mo167385

/-! Rational polyhedral cones, lattice points and line shellings. -/

namespace ConeFarkas

open Finset
variable {d : ℕ}

abbrev V (d : ℕ) := Fin d → ℚ
abbrev Dual (E : Type) [AddCommGroup E] [Module ℚ E] := E →ₗ[ℚ] ℚ

section
variable {E : Type} [AddCommGroup E] [Module ℚ E]

def cone (G : Finset E) : Set E :=
  {x | ∃ c : G → ℚ, (∀ g, 0 ≤ c g) ∧ x = ∑ g, c g • g.val}

private lemma coeff (G : Finset E) (x : E) :
    x ∈ cone G ↔ ∃ c : E → ℚ, (∀ g ∈ G, 0 ≤ c g) ∧ x = ∑ g ∈ G, c g • g := by
  classical
  constructor
  · rintro ⟨c,h,rfl⟩
    let f := fun g => if hg : g ∈ G then c ⟨g,hg⟩ else 0
    refine ⟨f, fun g hg => by simpa [f,hg] using h ⟨g,hg⟩, ?_⟩
    rw [← sum_finset_coe (fun g => f g • g)]
    simp [f]
  · rintro ⟨c,h,rfl⟩
    exact ⟨fun g => c g, fun g => h g g.property,
      (sum_finset_coe (fun g => c g • g) G).symm⟩

private lemma eliminate (F : Finset (Dual E)) (v : E) :
    ∃ H : Finset (Dual E), ∀ x : E,
      (∃ t : ℚ, 0 ≤ t ∧ ∀ f ∈ F, 0 ≤ f (x - t • v)) ↔ ∀ f ∈ H, 0 ≤ f x := by
  classical
  let P := F.filter fun f => 0 < f v
  let N := F.filter fun f => f v < 0
  let A := F.filter fun f => 0 ≤ f v
  let b := fun f : Dual E => (f v)⁻¹ • f
  refine ⟨A ∪ (P ×ˢ N).image (fun z => b z.1 - b z.2), fun x => ?_⟩
  have B (f : Dual E) : b f x = f x / f v := by simp [b,div_eq_inv_mul]
  simp only [map_sub,map_smul,smul_eq_mul,mem_union,or_imp,forall_and,
    forall_mem_image, Prod.forall,mem_product,and_imp,LinearMap.sub_apply,B]
  constructor
  · rintro ⟨t,ht,h⟩
    constructor
    · intro f hf
      obtain ⟨hf,hv⟩ := mem_filter.mp hf
      exact (sub_nonneg.mp (h f hf)).trans' (mul_nonneg ht hv)
    · intro f g hf hg
      obtain ⟨hf,hv⟩ := mem_filter.mp hf
      obtain ⟨hg,hw⟩ := mem_filter.mp hg
      exact sub_nonneg.mpr (((div_le_iff_of_neg hw).mpr (sub_nonneg.mp (h g hg))).trans
        ((le_div_iff₀ hv).mpr (sub_nonneg.mp (h f hf))))
  · rintro ⟨h,l⟩
    obtain ⟨t,ht,hm⟩ := exists_max_image (insert 0 (N.image fun g => g x / g v)) id
      (insert_nonempty _ _)
    have ht0 : 0 ≤ t := hm 0 (mem_insert_self ..)
    refine ⟨t,ht0,fun f hf => sub_nonneg.mpr ?_⟩
    rcases lt_trichotomy (f v) 0 with hn|hz|hp
    · exact (div_le_iff_of_neg hn).mp (hm _ (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨hf,hn⟩))))
    · rw [hz,mul_zero]
      exact h f (mem_filter.mpr ⟨hf,hz.ge⟩)
    · apply (le_div_iff₀ hp).mp
      rcases mem_insert.mp ht with rfl|ht
      · exact div_nonneg (h f (mem_filter.mpr ⟨hf,hp.le⟩)) hp.le
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact sub_nonneg.mp (l f g (mem_filter.mpr ⟨hf,hp⟩) hg)

theorem cone_eq_halfspaces [FiniteDimensional ℚ E] (G : Finset E) :
    ∃ F : Finset (Dual E), cone G = {x | ∀ f ∈ F, 0 ≤ f x} := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    let e := Module.finBasis ℚ E
    let f := fun i => e.coord i
    refine ⟨univ.image f ∪ univ.image (fun i => -f i), ?_⟩
    ext x
    simp only [coeff, notMem_empty, false_implies, implies_true, true_and, sum_empty, exists_const, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      simp
    · intro h
      apply e.repr.injective
      ext i
      exact le_antisymm (by simpa [f] using h (-f i) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))) (by simpa [f] using h (f i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  | @insert v G hv ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨H,hH⟩ := eliminate F v
    refine ⟨H,Set.ext fun x => ?_⟩
    have mem (y : E) : (∀ f ∈ F, 0 ≤ f y) ↔ y ∈ cone G := by rw [hF]; rfl
    simp only [Set.mem_ofPred_eq,← hH,mem,coeff,sum_insert hv]
    constructor
    · rintro ⟨c,h,rfl⟩
      exact ⟨c v,h _ (mem_insert_self ..),c,fun a ha => h a (mem_insert_of_mem ha),
        add_sub_cancel_left ..⟩
    · rintro ⟨t,ht,c,h,hx⟩
      refine ⟨Function.update c v t,?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · simpa using ht
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hv)]
        exact h a ha
      rw [Function.update_self,← sub_eq_iff_eq_add',hx]
      exact sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hv)]

theorem farkas_iff [FiniteDimensional ℚ E] (G : Finset E) (x : E) :
    x ∉ cone G ↔ ∃ f : Dual E, (∀ g ∈ G, 0 ≤ f g) ∧ f x < 0 := by
  classical
  constructor
  · obtain ⟨F,h⟩ := cone_eq_halfspaces G
    rw [h,Set.mem_ofPred_eq]
    push Not
    rintro ⟨f,hf,hn⟩
    refine ⟨f,fun g hg => ?_,hn⟩
    have hg' : g ∈ cone G := by
      rw [coeff]
      exact ⟨fun a => if a = g then 1 else 0, fun a _ => by dsimp only; split <;> norm_num,
        by simp [ite_smul,hg]⟩
    rw [h] at hg'
    exact hg' f hf
  · rintro ⟨f,h,hn⟩ ⟨c,hc,rfl⟩
    rw [map_sum] at hn
    exact hn.not_ge (sum_nonneg fun a _ => by
      rw [map_smul,smul_eq_mul]; exact mul_nonneg (hc a) (h a a.property))

theorem halfspaces_eq_cone [FiniteDimensional ℚ E] (F : Finset (Dual E)) :
    ∃ G : Finset E, {x | ∀ f ∈ F, 0 ≤ f x} = cone G := by
  classical
  let e := Module.evalEquiv ℚ E
  obtain ⟨H,hH⟩ := cone_eq_halfspaces F
  refine ⟨H.image e.symm,Set.ext fun x => ?_⟩
  have he (f : Dual E) (l : Dual (Dual E)) : f (e.symm l) = l f :=
    DFunLike.congr_fun (e.apply_symm_apply l) f
  have hh (f : Dual E) : (∀ g ∈ H.image e.symm, 0 ≤ f g) ↔ f ∈ cone F := by
    simp [hH,he]
  rw [← not_iff_not,farkas_iff]
  simp only [hh,Set.mem_ofPred_eq]
  push Not
  constructor
  · rintro ⟨f,hf,hn⟩
    refine ⟨f,?_,hn⟩
    rw [coeff]
    exact ⟨fun g => if g = f then 1 else 0, fun g _ => by dsimp only; split <;> norm_num,
      by simp [ite_smul,hf]⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hn⟩
    by_contra! h
    rw [LinearMap.sum_apply] at hn
    exact hn.not_ge (sum_nonneg fun a _ => mul_nonneg (hc a) (h a a.property))
end

structure PointedCone (d : ℕ) where
  s : ℕ
  t : ℕ
  σ : Fin s → Dual (V d)
  r : Fin t → V d
  r_mem : ∀ a j, 0 ≤ σ j (r a)
  r_ne_zero : ∀ a, r a ≠ 0
  cone_eq : ∀ x, (∀ j, 0 ≤ σ j x) ↔
    ∃ c : Fin t → ℚ, (∀ a, 0 ≤ c a) ∧ x = ∑ a, c a • r a
  pointed : ∀ x, (∀ j, σ j x = 0) → x = 0
  has_interior : ∃ x, ∀ j, 0 < σ j x
  irredundant : ∀ j, ∃ x, σ j x = 0 ∧ ∀ i, i ≠ j → 0 < σ i x

private lemma prune (S : Finset (Dual (V d))) (y : V d) (hy : ∀ f ∈ S, 0 < f y) :
    ∃ T : Finset (Dual (V d)), T ⊆ S ∧
      (∀ x, (∀ f ∈ T, 0 ≤ f x) ↔ ∀ f ∈ S, 0 ≤ f x) ∧
      ∀ f ∈ T, ∃ x, f x = 0 ∧ ∀ g ∈ T, g ≠ f → 0 < g x := by
  classical
  let P := fun T : Finset (Dual (V d)) => ∀ x, (∀ f ∈ T, 0 ≤ f x) → ∀ f ∈ S, 0 ≤ f x
  have hn : (S.powerset.filter P).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ h => h⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image _ card hn
  obtain ⟨hs,hp⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  refine ⟨T,sub,fun x => ⟨hp x,fun h f hf => h f (sub hf)⟩,fun f hf => ?_⟩
  have hn' : ¬ P (T.erase f) := fun h =>
    (card_erase_lt_of_mem hf).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),h⟩))
  unfold P at hn'
  push Not at hn'
  obtain ⟨x,hx,g,hg,hneg⟩ := hn'
  have hfx : f x < 0 := by
    by_contra! h
    apply hneg.not_ge
    apply hp x _ g hg
    intro i hi
    by_cases e : i = f
    · exact e.symm ▸ h
    exact hx i (mem_erase.mpr ⟨e,hi⟩)
  refine ⟨f y • x + (-f x) • y,by simp [mul_comm],fun i hi e => ?_⟩
  simp only [map_add,map_smul,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (hy f (sub hf)).le (hx i (mem_erase.mpr ⟨e,hi⟩)))
    (mul_pos (neg_pos.mpr hfx) (hy i (sub hi)))

def negFacets (C : PointedCone d) (u : V d) := univ.filter fun j => C.σ j u < 0
def facetRays (C : PointedCone d) (j : Fin C.s) := univ.filter fun a => C.σ j (C.r a) = 0
def negComplex (C : PointedCone d) (u : V d) (I : Finset (Fin C.t)) : Prop :=
  I = ∅ ∨ ∃ j ∈ negFacets C u, I ⊆ facetRays C j


private lemma assemble {t : ℕ} (r : Fin t → V d) (hr : ∀ a, r a ≠ 0)
    (S : Finset (Dual (V d))) (y : V d) (hy : ∀ f ∈ S, 0 < f y)
    (hp : ∀ x, (∀ f ∈ S, f x = 0) → x = 0)
    (he : ∀ x, (∀ f ∈ S, 0 ≤ f x) ↔
      ∃ c : Fin t → ℚ, (∀ a, 0 ≤ c a) ∧ x = ∑ a, c a • r a) :
    ∃ C : PointedCone d, ∃ e : Fin C.t ≃ Fin t, (∀ a, C.r a = r (e a)) ∧
      (∀ j, C.σ j ∈ S) ∧ ∀ x, (∀ j, 0 ≤ C.σ j x) ↔ ∀ f ∈ S, 0 ≤ f x := by
  classical
  obtain ⟨T,sub,eq,hi⟩ := prune S y hy
  let e := T.equivFin.symm
  let σ := fun j => (e j).val
  have H (x) : (∀ j, 0 ≤ σ j x) ↔ ∀ f ∈ S, 0 ≤ f x := by
    rw [← eq]
    exact ⟨fun h f hf => by simpa [σ] using h (e.symm ⟨f,hf⟩),
      fun h j => h _ (e j).property⟩
  have mem (j) : σ j ∈ S := sub (e j).property
  refine ⟨⟨T.card,t,σ,r,?_,hr,fun x => (H x).trans (he x),?_,
    ⟨y,fun j => hy _ (mem j)⟩,?_⟩,Equiv.refl _,fun _ => rfl,mem,H⟩
  · intro a
    apply (H _).mpr
    apply (he _).mpr
    exact ⟨fun i => if i = a then 1 else 0, fun i => by dsimp only; split <;> norm_num,
      by simp [ite_smul]⟩
  · intro x hx
    apply hp
    intro f hf
    have h := (H (-x)).mp (fun j => by simp [hx]) f hf
    exact le_antisymm (by simpa using h) ((H x).mp (fun j => (hx j).ge) f hf)
  · intro j
    obtain ⟨x,hx,h⟩ := hi _ (e j).property
    exact ⟨x,hx,fun i hn => h _ (e i).property fun heq => hn (e.injective (Subtype.ext heq))⟩

private lemma rankKer (C : PointedCone d) (j : Fin C.s) :
    Module.finrank ℚ (LinearMap.ker (C.σ j)) + 1 = d := by
  obtain ⟨x,h⟩ := C.has_interior
  have hn : C.σ j ≠ 0 := fun e => (h j).ne' (by rw [e]; rfl)
  simpa [V] using Module.Dual.finrank_ker_add_one_of_ne_zero hn

theorem d_eq_one_facets (C : PointedCone 1) :
    C.s = 1 ∧ ∀ j, facetRays C j = ∅ := by
  have zero (j) (x) (hx : C.σ j x = 0) : x = 0 := by
    have h := rankKer C j
    have : Subsingleton (LinearMap.ker (C.σ j)) :=
      Module.finrank_zero_iff.mp (by omega : Module.finrank ℚ (LinearMap.ker (C.σ j)) = 0)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : LinearMap.ker (C.σ j)) 0)
  constructor
  · have : Nonempty (Fin C.s) := by
      by_contra! h
      exact one_ne_zero (C.pointed 1 fun j => isEmptyElim j)
    have : Subsingleton (Fin C.s) := by
      constructor
      intro i j
      obtain ⟨x,hx,h⟩ := C.irredundant j
      by_contra hn
      exact (h i hn).ne' (by rw [zero j x hx,map_zero])
    let u : Unique (Fin C.s) := ⟨⟨Classical.arbitrary _⟩,fun _ => Subsingleton.elim ..⟩
    simpa only [Fintype.card_fin] using Fintype.card_unique (α := Fin C.s)
  · intro j
    exact eq_empty_iff_forall_notMem.mpr fun a ha =>
      C.r_ne_zero a (zero j _ (mem_filter.mp ha).2)


private lemma facet (C : PointedCone d) (j : Fin C.s) :
    ∃ (F : PointedCone (d-1)) (φ : Fin F.t ↪ Fin C.t) (L : V (d-1) →ₗ[ℚ] V d),
      univ.map φ = facetRays C j ∧ (∀ a, L (F.r a) = C.r (φ a)) ∧
      (∀ x, C.σ j x = 0 → ∃ p, L p = x) ∧
      (∀ x, (∀ l, 0 ≤ F.σ l x) ↔ ∀ i, 0 ≤ C.σ i (L x)) ∧
      ∀ l, ∃ i, i ≠ j ∧ F.σ l = (C.σ i).comp L := by
  classical
  let K := LinearMap.ker (C.σ j)
  let e : V (d-1) ≃ₗ[ℚ] K := LinearEquiv.ofFinrankEq _ _ (by
    simp only [V,Module.finrank_pi,Fintype.card_fin]
    have h : Module.finrank ℚ K + 1 = d := rankKer C j
    exact (congrArg (fun n => n - 1) h).symm.trans (Nat.add_sub_cancel _ _))
  let L := K.subtype.comp e.toLinearMap
  have inj : Function.Injective L := K.subtype_injective.comp e.injective
  have sur (x) (hx : C.σ j x = 0) : ∃ p, L p = x :=
    ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let A := facetRays C j
  let b := A.equivFin.symm
  let φ := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have ma : univ.map φ = A := by
    ext a
    simp only [mem_map,mem_univ,true_and]
    exact ⟨by rintro ⟨i,rfl⟩; exact (b i).property,
      fun h => ⟨b.symm ⟨a,h⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩⟩
  choose r hr using fun i => sur (C.r (φ i)) (mem_filter.mp (b i).property).2
  let S := (univ.erase j).image fun i => (C.σ i).comp L
  have H (x) : (∀ f ∈ S, 0 ≤ f x) ↔ ∀ i, 0 ≤ C.σ i (L x) := by
    constructor
    · intro h i
      by_cases hi : i = j
      · subst i; exact le_of_eq (Eq.symm (show C.σ j (L x) = 0 from (e x).property))
      exact h _ (mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩))
    · intro h f hf
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      exact h i
  obtain ⟨y,hj,hy⟩ := C.irredundant j
  obtain ⟨z,hz⟩ := sur y hj
  have pos : ∀ f ∈ S, 0 < f z := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    rw [LinearMap.comp_apply,hz]
    exact hy i (mem_erase.mp hi).1
  have pt (x) (hx : ∀ f ∈ S, f x = 0) : x = 0 := by
    apply inj
    rw [map_zero]
    apply C.pointed
    intro i
    by_cases hi : i = j
    · subst i; exact (e x).property
    exact hx _ (mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩))
  have gen (x) : (∀ f ∈ S, 0 ≤ f x) ↔
      ∃ c : Fin A.card → ℚ, (∀ a, 0 ≤ c a) ∧ x = ∑ a, c a • r a := by
    rw [H]
    constructor
    · intro h
      obtain ⟨c,hc,he⟩ := (C.cone_eq _).mp h
      have h0 : C.σ j (L x) = 0 := (e x).property
      rw [he,map_sum] at h0
      have van := (sum_eq_zero_iff_of_nonneg (fun a _ => show
          0 ≤ C.σ j (c a • C.r a) by
            rw [map_smul,smul_eq_mul]; exact mul_nonneg (hc a) (C.r_mem a j))).mp h0
      refine ⟨fun i => c (φ i),fun i => hc _,inj ?_⟩
      simp only [he,map_sum,map_smul,hr]
      rw [← sum_map (f := fun a => c a • C.r a) univ φ,ma]
      symm
      apply sum_subset (subset_univ _)
      intro a ha hn
      have hv := van a ha
      rw [map_smul,smul_eq_mul] at hv
      rw [ (mul_eq_zero.mp hv).resolve_right (fun h => hn (mem_filter.mpr ⟨ha,h⟩)),zero_smul]
    · rintro ⟨c,hc,rfl⟩ i
      simp only [map_sum,map_smul,hr,smul_eq_mul]
      exact sum_nonneg fun a _ => mul_nonneg (hc a) (C.r_mem _ _)
  obtain ⟨F,q,hq,hs,hh⟩ := assemble r (fun a h => C.r_ne_zero (φ a)
    (by rw [← hr,h,map_zero])) S z pos pt gen
  refine ⟨F,q.toEmbedding.trans φ,L,?_,fun a => by rw [hq,hr]; rfl,sur,
    fun x => (hh x).trans (H x),fun l => ?_⟩
  · have hu : univ.map q.toEmbedding = univ := by
      ext i
      simp
    rw [← map_map,hu,ma]
  obtain ⟨i,hi,he⟩ := mem_image.mp (hs l)
  exact ⟨i,(mem_erase.mp hi).1,he.symm⟩


theorem facetRays_nonempty (C : PointedCone d) (hd : 2 ≤ d) (j : Fin C.s) :
    (facetRays C j).Nonempty := by
  obtain ⟨F,φ,_,he,_⟩ := facet C j
  rw [← he]
  have : Nonempty (Fin (d-1)) := ⟨⟨0,by omega⟩⟩
  have hn : Nonempty (Fin F.s) := by
    by_contra! h
    exact one_ne_zero (F.pointed 1 fun i => isEmptyElim i)
  obtain ⟨i⟩ := hn
  obtain ⟨x,hx⟩ := F.has_interior
  obtain ⟨c,_,he'⟩ := (F.cone_eq x).mp fun l => (hx l).le
  by_contra h
  have hz : (univ : Finset (Fin F.t)) = ∅ :=
    not_nonempty_iff_eq_empty.mp fun ha => h ha.map
  rw [hz,sum_empty] at he'
  exact (hx i).ne' (by rw [he',map_zero])

private lemma shift {ι : Type} [Fintype ι] (a b : ι → ℚ) (hb : ∀ i, 0 ≤ b i) :
    ∃ n : ℕ, ∀ i, 0 < b i → 0 < a i + n * b i := by
  choose m hm using fun i => exists_nat_gt (-a i / b i)
  refine ⟨univ.sup m,fun i hi => ?_⟩
  have h : (m i : ℚ) ≤ ↑(univ.sup m) := by exact_mod_cast le_sup (mem_univ i)
  have := (div_lt_iff₀ hi).mp (hm i)
  linarith [mul_le_mul_of_nonneg_right h (hb i)]

private lemma avoid (S : Finset (Dual (V d))) (hn : ∀ f ∈ S, f ≠ 0)
    (C : PointedCone d) : ∃ x, (∀ j, 0 < C.σ j x) ∧ ∀ f ∈ S, f x ≠ 0 := by
  classical
  have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
    (univ : Finset S) (fun f => LinearMap.ker f.val)
    (fun f => fun e => hn _ f.property (LinearMap.ker_eq_top.mp e)) (by simp)
  obtain ⟨z,_,hz⟩ := Set.exists_of_ssubset h
  have hz' (f : S) : f.val z ≠ 0 := fun e => hz
    (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨mem_univ _,e⟩⟩)
  obtain ⟨y,hy⟩ := C.has_interior
  obtain ⟨n,h1⟩ := shift (fun i => C.σ i z) (fun i => C.σ i y) (fun i => (hy i).le)
  obtain ⟨m,h2⟩ := shift (fun f : S => -|f.val z|) (fun f => |f.val y|)
    (fun _ => abs_nonneg _)
  refine ⟨z + ((n : ℚ) + m) • y,fun i => ?_,fun f hf he => ?_⟩
  · rw [map_add,map_smul,smul_eq_mul,add_mul]
    linarith [h1 i (hy i),mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (hy i).le]
  rw [map_add,map_smul,smul_eq_mul] at he
  by_cases e : f y = 0
  · exact hz' ⟨f,hf⟩ (by simpa [e] using he)
  have h3 : 0 < -|f z| + m * |f y| := h2 ⟨f,hf⟩ (abs_pos.mpr e)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,abs_mul,abs_of_nonneg (by positivity :
    (0 : ℚ) ≤ n + (m : ℚ)),add_mul] at h3
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (abs_nonneg (f y))]


private lemma ordered {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    (t : ι → ℚ) (ht : Function.Injective t) :
    ∃ e : Fin n ≃ ι, ∀ i j, t (e i) < t (e j) ↔ i.val < j.val := by
  let _ := LinearOrder.lift' t ht
  let e := Fintype.orderIsoFinOfCardEq ι hn
  exact ⟨e.toEquiv,fun i j => e.lt_iff_lt⟩

private lemma crossings (C : PointedCone d) (u : V d) :
    ∃ ord : Fin (negFacets C u).card ≃ negFacets C u,
      ∀ k, ∃ x, C.σ (ord k).val x = 0 ∧ ∀ i, C.σ i x < 0 ↔
        ∃ m : Fin (negFacets C u).card, m.val < k.val ∧ (ord m).val = i := by
  classical
  let A := negFacets C u
  have neg (i : A) : C.σ i.val u < 0 := (mem_filter.mp i.property).2
  let D := fun z : A × A =>
    C.σ z.1.val u • C.σ z.2.val - C.σ z.2.val u • C.σ z.1.val
  let S := (univ.filter fun z : A × A => z.1 ≠ z.2).image D
  have hn : ∀ f ∈ S, f ≠ 0 := by
    intro f hf
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hf
    obtain ⟨y,hy,hp⟩ := C.irredundant i.val
    have hj := hp j.val (fun he => (mem_filter.mp h).2 (Subtype.ext he.symm))
    intro he
    have h0 := DFunLike.congr_fun he y
    simp [D,hy,(neg i).ne,hj.ne'] at h0
  obtain ⟨y,hy,h⟩ := avoid S hn C
  let t := fun i : A => C.σ i.val u / C.σ i.val y
  have ht : Function.Injective t := by
    intro i j he
    by_contra hij
    apply h _ (mem_image_of_mem D (mem_filter.mpr ⟨mem_univ (i,j),hij⟩))
    exact sub_eq_zero.mpr ((div_eq_div_iff (hy _).ne' (hy _).ne').mp he)
  obtain ⟨o,ho⟩ := ordered (Fintype.card_coe A) t ht
  refine ⟨o,fun k => ⟨u - t (o k) • y,?_,fun i => ?_⟩⟩
  · rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ (hy _).ne').symm
  rw [map_sub,map_smul,smul_eq_mul,sub_neg]
  constructor
  · intro hi
    have hneg := hi.trans (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg (o k))
      (hy _)) (hy i))
    obtain ⟨m,hm⟩ := o.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,hneg⟩⟩
    refine ⟨m,(ho m k).mp ?_,congrArg Subtype.val hm⟩
    rw [hm]
    exact (div_lt_iff₀ (hy i)).mpr hi
  · rintro ⟨m,hm,rfl⟩
    exact (div_lt_iff₀ (hy _)).mp ((ho m k).mpr hm)


private lemma transfer (F : PointedCone d) (p : V d) (τ : Dual (V d))
    (ht : ∀ x, (∀ l, 0 ≤ F.σ l x) → 0 ≤ τ x) (hn : τ p < 0)
    (J : Finset (Fin F.t)) (hj : ∀ a ∈ J, τ (F.r a) = 0) :
    ∃ l ∈ negFacets F p, J ⊆ facetRays F l := by
  let y := ∑ a ∈ J, F.r a
  have hy (l) : 0 ≤ F.σ l y := by
    unfold y
    rw [map_sum]
    exact sum_nonneg fun a _ => F.r_mem _ _
  obtain ⟨n,h⟩ := shift (fun l => F.σ l p) (fun l => F.σ l y) hy
  by_contra! bad
  have ht' := ht (p + (n : ℚ) • y) (by
    intro l
    rw [map_add,map_smul,smul_eq_mul]
    rcases (hy l).eq_or_lt with he|hp
    · rw [← he,mul_zero,add_zero]
      by_contra! hl
      apply bad l (mem_filter.mpr ⟨mem_univ _,hl⟩)
      have hz := he.symm
      unfold y at hz
      rw [map_sum] at hz
      exact fun a ha => mem_filter.mpr ⟨mem_univ _,
        (sum_eq_zero_iff_of_nonneg (fun b _ => F.r_mem b l)).mp hz a ha⟩
    exact (h l hp).le)
  unfold y at ht'
  rw [map_add,map_smul,map_sum,sum_eq_zero hj,smul_zero,add_zero] at ht'
  exact hn.not_ge ht'

private lemma allNeg (C : PointedCone d) (j : Fin C.s) (F : PointedCone (d-1))
    (L : V (d-1) →ₗ[ℚ] V d) (p : V (d-1))
    (sur : ∀ x, C.σ j x = 0 → ∃ q, L q = x)
    (H : ∀ x, (∀ l, 0 ≤ F.σ l x) ↔ ∀ i, 0 ≤ C.σ i (L x))
    (sub : ∀ l, ∃ i, i ≠ j ∧ F.σ l = (C.σ i).comp L) :
    negFacets F p = univ ↔ ∀ i, i ≠ j → C.σ i (L p) < 0 := by
  constructor
  · intro h i hi
    obtain ⟨y,hj,hy⟩ := C.irredundant j
    obtain ⟨q,hq⟩ := sur y hj
    have hn (l) : 0 < F.σ l (-p) := by
      rw [map_neg,neg_pos]
      exact (mem_filter.mp (show l ∈ negFacets F p by rw [h]; simp)).2
    obtain ⟨n,hm⟩ := shift (fun l => F.σ l (-q)) (fun l => F.σ l (-p))
      (fun l => (hn l).le)
    have h0 := (H (-q + (n : ℚ) • (-p))).mp (fun l => by
      rw [map_add,map_smul,smul_eq_mul]; exact (hm l (hn l)).le) i
    simp only [map_add,map_neg,map_smul,hq,smul_eq_mul] at h0
    by_contra! hle
    linarith [hy i hi,mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hle]
  · intro h
    apply eq_univ_of_forall
    intro l
    obtain ⟨i,hi,he⟩ := sub l
    exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact h i hi⟩


theorem line_shelling_step (C : PointedCone d) (_hd : 2 ≤ d) (u : V d)
    (_hn : (negFacets C u).Nonempty) :
    ∃ ord : Fin (negFacets C u).card ≃ negFacets C u,
      ∀ k : Fin (negFacets C u).card, 0 < k.val →
      ∃ (F : PointedCone (d-1)) (p : V (d-1)) (φ : Fin F.t ↪ Fin C.t),
        univ.map φ = facetRays C (ord k).val ∧
        (negFacets F p).Nonempty ∧
        (negFacets F p = univ ↔ negFacets C u = univ ∧ k.val + 1 = (negFacets C u).card) ∧
        ∀ I : Finset (Fin C.t), I.Nonempty →
          ((I ⊆ facetRays C (ord k).val ∧
            ∃ m : Fin (negFacets C u).card, m.val < k.val ∧ I ⊆ facetRays C (ord m).val) ↔
          ∃ J : Finset (Fin F.t), J.Nonempty ∧ J.map φ = I ∧ negComplex F p J) := by
  obtain ⟨o,ho⟩ := crossings C u
  refine ⟨o,fun k hk => ?_⟩
  obtain ⟨x,hx,h⟩ := ho k
  obtain ⟨F,φ,L,he,hr,sur,H,sub⟩ := facet C (o k).val
  obtain ⟨p,rfl⟩ := sur x hx
  have tr (i) (hi : C.σ i (L p) < 0) := transfer F p ((C.σ i).comp L)
    (fun z hz => (H z).mp hz i) hi
  refine ⟨F,p,φ,he,?_,?_,?_⟩
  · let m : Fin (negFacets C u).card := ⟨0,hk.trans k.isLt⟩
    obtain ⟨l,hl,_⟩ := tr _ ((h _).mpr ⟨m,hk,rfl⟩) ∅ (by simp)
    exact ⟨l,hl⟩
  · rw [allNeg C _ F L p sur H sub]
    simp only [h]
    constructor
    · intro hall
      constructor
      · apply eq_univ_of_forall
        intro i
        by_cases e : i = (o k).val
        · exact e.symm ▸ (o k).property
        obtain ⟨m,_,rfl⟩ := hall i e
        exact (o m).property
      · by_contra hn
        let a : Fin (negFacets C u).card := ⟨k.val+1,by omega⟩
        obtain ⟨m,hm,eq⟩ := hall (o a).val (fun e => by
          have := congrArg Fin.val (o.injective (Subtype.ext e))
          simp [a] at this)
        have := congrArg Fin.val (o.injective (Subtype.ext eq))
        simp only [a] at this
        omega
    · rintro ⟨ha,hk'⟩ i hi
      obtain ⟨m,hm⟩ := o.surjective ⟨i,by rw [ha]; simp⟩
      have eq : (o m).val = i := congrArg Subtype.val hm
      have : m ≠ k := fun e => hi (by rw [← e,eq])
      exact ⟨m,by omega,eq⟩
  intro I hI
  constructor
  · rintro ⟨hs,m,hm,hs'⟩
    rw [← he] at hs
    let J := univ.filter fun a => φ a ∈ I
    have eq : J.map φ = I := by
      ext a
      constructor
      · intro ha
        obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hb).2
      · intro ha
        obtain ⟨b,hb,rfl⟩ := mem_map.mp (hs ha)
        exact mem_map.mpr ⟨b,mem_filter.mpr ⟨hb,ha⟩,rfl⟩
    refine ⟨J,by by_contra! h0; simp [h0] at eq; exact hI.ne_empty eq.symm,eq,Or.inr ?_⟩
    apply tr _ ((h _).mpr ⟨m,hm,rfl⟩)
    intro a ha
    rw [LinearMap.comp_apply,hr]
    exact (mem_filter.mp (hs' (mem_filter.mp ha).2)).2
  · rintro ⟨J,hJ,rfl,hc⟩
    obtain ⟨l,hl,hs⟩ := hc.resolve_left hJ.ne_empty
    obtain ⟨i,_,hi⟩ := sub l
    have hn := (mem_filter.mp hl).2
    rw [hi,LinearMap.comp_apply] at hn
    obtain ⟨m,hm,rfl⟩ := (h i).mp hn
    refine ⟨by rw [← he]; exact map_subset_map.mpr (subset_univ _),m,hm,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    have hz := (mem_filter.mp (hs hb)).2
    rw [hi,LinearMap.comp_apply,hr] at hz
    exact mem_filter.mpr ⟨mem_univ _,hz⟩


abbrev Z (d : ℕ) := Fin d → ℤ

def cast : Z d →+ V d where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def Saturated (M : AddSubmonoid (Z d)) : Prop :=
  ∀ x : Z d, ∀ n : ℕ, 0 < n → n • x ∈ M → x ∈ M

def Sharp (M : AddSubmonoid (Z d)) : Prop :=
  ∀ x ∈ M, -x ∈ M → x = 0

private lemma cast_inj : Function.Injective (cast (d := d)) := by
  intro x y h
  ext i
  exact_mod_cast (show (x i : ℚ) = y i from congrFun h i)

private lemma clearDen {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ (n : ℕ) (g : ι → ℤ), 0 < n ∧ ∀ i, (g i : ℚ) = n * f i := by
  let n := ∏ i, (f i).den
  have hn : 0 < n := prod_pos fun i _ => Rat.den_pos _
  have div (i) : (f i).den ∣ n := dvd_prod_of_mem _ (mem_univ i)
  choose m hm using div
  refine ⟨n,fun i => (m i : ℤ) * (f i).num,hn,fun i => ?_⟩
  rw [hm i]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

private lemma lattice (M : AddSubmonoid (Z d)) (hs : Saturated M)
    (G : Finset (V d)) (hg : ∀ g ∈ G, ∃ z ∈ M, cast z = g)
    (u : Z d) (hu : cast u ∈ cone G) : u ∈ M := by
  obtain ⟨c,hc,he⟩ := hu
  choose z hz he' using fun g : G => hg _ g.property
  obtain ⟨n,m,hn,hm⟩ := clearDen c
  have pos (i) : 0 ≤ m i := by
    have h : (0 : ℚ) ≤ m i := (hm i).symm ▸ mul_nonneg (Nat.cast_nonneg n) (hc i)
    exact_mod_cast h
  have h : n • u = ∑ i, (m i).toNat • z i := by
    apply cast_inj
    rw [map_nsmul,he,← Nat.cast_smul_eq_nsmul ℚ,smul_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_nsmul,he',← Nat.cast_smul_eq_nsmul ℚ,smul_smul,← hm,
      ← Int.cast_natCast,Int.toNat_of_nonneg (pos i)]
  apply hs u n hn
  rw [h]
  exact M.sum_mem fun i _ => M.nsmul_mem (hz i) _

private lemma generators (M : AddSubmonoid (Z d)) (fg : M.FG) (hs : Saturated M) :
    ∃ G : Finset (V d), (∀ g ∈ G, (∃ z ∈ M, cast z = g) ∧ g ≠ 0) ∧
      ∀ u, u ∈ M ↔ cast u ∈ cone G := by
  classical
  obtain ⟨A,hA⟩ := fg
  let G := (A.image cast).erase 0
  have hg (g) (h : g ∈ G) : (∃ z ∈ M, cast z = g) ∧ g ≠ 0 := by
    obtain ⟨hn,ha⟩ := mem_erase.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact ⟨⟨z,hA ▸ AddSubmonoid.subset_closure hz,rfl⟩,hn⟩
  refine ⟨G,hg,fun u => ⟨?_,lattice M hs G (fun g h => (hg g h).1) u⟩⟩
  intro hu
  by_contra hn
  obtain ⟨f,hf,hneg⟩ := (farkas_iff G _).mp hn
  apply hneg.not_ge
  clear hn hneg
  rw [← hA] at hu
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_cases h : cast x = 0
    · simp [h]
    exact hf _ (mem_erase.mpr ⟨h,mem_image_of_mem _ hx⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add]; exact add_nonneg hx hy


structure Presentation (M : AddSubmonoid (Z d)) where
  C : PointedCone d
  rInt : Fin C.t → Z d
  rInt_mem : ∀ a, rInt a ∈ M
  rInt_ne_zero : ∀ a, rInt a ≠ 0
  rInt_cast : ∀ a k, (rInt a k : ℚ) = C.r a k
  mem : ∀ u, u ∈ M ↔ ∀ j, 0 ≤ C.σ j (cast u)

theorem mem_iff_cone {M : AddSubmonoid (Z d)} (P : Presentation M) (u : Z d) :
    u ∈ M ↔ ∀ j, 0 ≤ P.C.σ j (fun k => (u k : ℚ)) := P.mem u

private lemma basisSum (x : V d) :
    ∑ i, x i • (Pi.single i (1 : ℚ) : V d) = x := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

private lemma full (M : AddSubmonoid (Z d)) (h : AddSubgroup.closure (M : Set (Z d)) = ⊤)
    (f : Dual (V d)) (hf : ∀ u ∈ M, f (cast u) = 0) : f = 0 := by
  have H (u : Z d) : f (cast u) = 0 := by
    have hu : u ∈ AddSubgroup.closure (M : Set (Z d)) := by rw [h]; trivial
    induction hu using AddSubgroup.closure_induction with
    | mem x hx => exact hf x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | neg x _ hx => simp [hx]
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← basisSum x,map_sum]
  apply sum_eq_zero
  intro i _
  have he : (Pi.single i (1 : ℚ) : V d) = cast (Pi.single i (1 : ℤ)) := by
    ext j
    simp [cast,Pi.single_apply,apply_ite]
  rw [map_smul,he,H,smul_zero]


theorem pointedCone_of_monoid (_hd : 1 ≤ d) (M : AddSubmonoid (Z d)) (fg : M.FG)
    (hfull : AddSubgroup.closure (M : Set (Z d)) = ⊤)
    (hs : Saturated M) (sharp : Sharp M) : Nonempty (Presentation M) := by
  classical
  obtain ⟨G,hg,hm⟩ := generators M fg hs
  obtain ⟨T,ht⟩ := cone_eq_halfspaces G
  let S := T.erase 0
  have H (x) : (∀ f ∈ S, 0 ≤ f x) ↔ x ∈ cone G := by
    rw [ht]
    constructor
    · intro h f hf
      by_cases e : f = 0
      · simp [e]
      exact h f (mem_erase.mpr ⟨e,hf⟩)
    exact fun h f hf => h f (mem_erase.mp hf).2
  have mem (g : G) : g.val ∈ cone G := by
    obtain ⟨z,hz,he⟩ := (hg _ g.property).1
    rw [← he]
    exact (hm z).mp hz
  have nonneg (g : G) (f) (hf : f ∈ S) := (H g.val).mpr (mem g) f hf
  have pos (f) (hf : f ∈ S) : 0 < f (∑ g : G, g.val) := by
    rw [map_sum]
    apply sum_pos' (fun g _ => nonneg g f hf)
    by_contra! h
    apply (mem_erase.mp hf).1
    apply full M hfull
    intro u hu
    obtain ⟨c,_,he⟩ := (hm u).mp hu
    rw [he,map_sum]
    exact sum_eq_zero fun g ha => by
      rw [map_smul,le_antisymm (h g ha) (nonneg g f hf),smul_zero]
  have sep (g : G) : ∃ f ∈ S, 0 < f g.val := by
    by_contra! h
    obtain ⟨z,hz,he⟩ := (hg _ g.property).1
    have hn : -z ∈ M := by
      rw [hm,map_neg,he,← H]
      exact fun f hf => by rw [map_neg]; exact neg_nonneg.mpr (h f hf)
    exact (hg _ g.property).2 (by rw [← he,sharp z hz hn,map_zero])
  have pt (x) (hx : ∀ f ∈ S, f x = 0) : x = 0 := by
    obtain ⟨c,hc,he⟩ := (H x).mp fun f hf => (hx f hf).ge
    rw [he]
    apply sum_eq_zero
    intro g ha
    obtain ⟨f,hf,hp⟩ := sep g
    have hz := hx f hf
    rw [he,map_sum] at hz
    have h0 := (sum_eq_zero_iff_of_nonneg (fun a _ => show 0 ≤ f (c a • a.val) by
      rw [map_smul,smul_eq_mul]; exact mul_nonneg (hc a) (nonneg a f hf))).mp hz g ha
    rw [map_smul,smul_eq_mul] at h0
    rw [(mul_eq_zero.mp h0).resolve_right hp.ne',zero_smul]
  let e := G.equivFin.symm
  let r := fun i => (e i).val
  have gen (x) : (∀ f ∈ S, 0 ≤ f x) ↔
      ∃ c : Fin G.card → ℚ, (∀ a, 0 ≤ c a) ∧ x = ∑ a, c a • r a := by
    rw [H]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨fun i => c (e i),fun _ => hc _,(e.sum_comp (fun g => c g • g.val)).symm⟩
    · rintro ⟨c,hc,rfl⟩
      refine ⟨fun g => c (e.symm g),fun _ => hc _,?_⟩
      simpa [r] using (e.symm.sum_comp (fun i => c i • r i)).symm
  obtain ⟨C,b,hb,_,hc⟩ := assemble r (fun i => (hg _ (e i).property).2) S _ pos pt gen
  choose z hz he using fun a => (hg _ (e (b a)).property).1
  have eq (a) : cast (z a) = C.r a := (he a).trans (hb a).symm
  exact ⟨⟨C,z,hz,fun a h => C.r_ne_zero a (by rw [← eq,h,map_zero]),
    fun a => congrFun (eq a),fun u => (hm u).trans ((hc _).trans (H _)).symm⟩⟩


theorem mem_loc_iff {M : AddSubmonoid (Z d)} (P : Presentation M)
    (I : Finset (Fin P.C.t)) (u : Z d) :
    (∃ n : ℕ, u + n • (∑ a ∈ I, P.rInt a) ∈ M) ↔
      ∀ j, (∀ a ∈ I, P.C.σ j (P.C.r a) = 0) →
        0 ≤ P.C.σ j (fun k => (u k : ℚ)) := by
  let b := fun j => ∑ a ∈ I, P.C.σ j (P.C.r a)
  have hb (j) : 0 ≤ b j := sum_nonneg fun a _ => P.C.r_mem _ _
  have hz (j) : b j = 0 ↔ ∀ a ∈ I, P.C.σ j (P.C.r a) = 0 :=
    sum_eq_zero_iff_of_nonneg fun a _ => P.C.r_mem _ _
  have he (a) : cast (P.rInt a) = P.C.r a := funext (P.rInt_cast a)
  simp only [P.mem,map_add,map_nsmul,map_sum,he,← hz]
  simp only [nsmul_eq_mul]
  constructor
  · rintro ⟨n,h⟩ j hj
    have H : 0 ≤ P.C.σ j (cast u) + n * b j := h j
    rw [hj,mul_zero,add_zero] at H
    exact H
  · intro h
    obtain ⟨n,hn⟩ := shift (fun j => P.C.σ j (cast u)) b hb
    refine ⟨n,fun j => ?_⟩
    change 0 ≤ P.C.σ j (cast u) + n * b j
    rcases (hb j).eq_or_lt with e|hp
    · rw [← e,mul_zero,add_zero]
      exact h j e.symm
    exact (hn j hp).le

theorem exists_pos_grading {M : AddSubmonoid (Z d)} (P : Presentation M) :
    ∃ deg : Z d →+ ℤ, ∀ m ∈ M, m ≠ 0 → 0 < deg m := by
  let f := ∑ j, P.C.σ j
  obtain ⟨n,g,hn,hg⟩ := clearDen (fun i : Fin d => f (Pi.single i 1))
  let deg : Z d →+ ℤ := {
    toFun := fun m => ∑ i, m i * g i
    map_zero' := by simp
    map_add' := by intros; simp [add_mul,sum_add_distrib] }
  refine ⟨deg,fun m hm hne => ?_⟩
  have pos : 0 < f (cast m) := by
    unfold f
    rw [LinearMap.sum_apply]
    apply sum_pos' (fun j _ => (P.mem m).mp hm j)
    by_contra! h
    apply hne
    apply cast_inj
    rw [map_zero]
    exact P.C.pointed _ fun j => le_antisymm (h j (mem_univ _)) ((P.mem m).mp hm j)
  have he : (deg m : ℚ) = n * f (cast m) := by
    change ((∑ i, m i * g i : ℤ) : ℚ) = _
    conv_rhs => rw [← basisSum (cast m),map_sum,mul_sum]
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,hg,map_smul,smul_eq_mul]
    change (m i : ℚ) * _ = _ * ((m i : ℚ) * _)
    ring
  have h : (0 : ℚ) < deg m := he.symm ▸ mul_pos (by exact_mod_cast hn) pos
  exact_mod_cast h

end ConeFarkas

/-! Augmented cochains, line shelling and the graded Čech complex of a saturated monoid. -/

namespace CechShelling
noncomputable section
open Finset ConeFarkas
universe u
variable (K : Type u) [Field K] {t : ℕ}

abbrev Faces (t : ℕ) := Finset (Fin t)
abbrev Simplex (Δ : Faces t → Prop) (n : ℕ) := {I : Faces t // I.card = n ∧ Δ I}
abbrev Cochain (Δ : Faces t → Prop) (n : ℕ) := Simplex Δ n → K
def fullSimplex (S : Faces t) (I : Faces t) := I ⊆ S
def Closed (Δ : Faces t → Prop) := ∀ ⦃I J⦄, J ⊆ I → Δ I → Δ J

private def sign (I : Faces t) (a : Fin t) : K := (-1 : K) ^ (I.filter (· < a)).card

variable {K} {A B : Faces t → Prop} {n : ℕ}
private def δ (f : Faces t → K) (I : Faces t) := ∑ a ∈ I, sign K I a * f (I.erase a)

private lemma swap_lt (I : Faces t) {a b : Fin t} (ha : a ∈ I) (h : a < b) :
    sign K I a * sign K (I.erase a) b = -(sign K I b * sign K (I.erase b) a) := by
  have e : (I.erase b).filter (· < a) = I.filter (· < a) := by
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun z => ⟨z.1.2,z.2⟩,fun z => ⟨⟨(z.2.trans h).ne,z.1⟩,z.2⟩⟩
  have l := card_erase_add_one (mem_filter.mpr ⟨ha,h⟩ : a ∈ I.filter (· < b))
  unfold sign
  rw [e, filter_erase, ← l, pow_succ]
  ring

private lemma swap (I : Faces t) {a b : Fin t} (ha : a ∈ I) (hb : b ∈ I) (h : a ≠ b) :
    sign K I a * sign K (I.erase a) b = -(sign K I b * sign K (I.erase b) a) := by
  rcases h.lt_or_gt with l|l
  · exact swap_lt I ha l
  rw [swap_lt I hb l, neg_neg]

private lemma square (f : Faces t → K) (I : Faces t) : δ (δ f) I = 0 := by
  let T := fun a b => if b = a then 0 else
    sign K I a * sign K (I.erase a) b * f ((I.erase a).erase b)
  have e : δ (δ f) I = ∑ a ∈ I, ∑ b ∈ I, T a b := by
    apply sum_congr rfl
    intro a ha
    unfold δ
    rw [mul_sum, ← add_sum_erase I (T a) ha, show T a a = 0 by simp [T], zero_add]
    exact sum_congr rfl fun b hb => by simp [T,(mem_erase.mp hb).1,mul_assoc]
  -- Pair terms by the smaller vertex, also in characteristic two.
  rw [e]
  have splitT (a b) : T a b = (if a < b then T a b else 0) +
      (if b < a then T a b else 0) := by
    rcases lt_trichotomy a b with l|l|l
    · simp [l,l.not_gt]
    · simp [T,l]
    · simp [l,l.not_gt]
  conv_lhs => enter [2,a,2,b]; rw [splitT]
  simp only [sum_add_distrib]
  apply eq_neg_iff_add_eq_zero.mp
  conv_rhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  split
  next h => simp only [T, if_neg h.ne, if_neg h.ne', swap I ha hb h.ne, neg_mul,
    erase_right_comm]
  simp

private lemma sign_map {s : ℕ} (ψ : Fin t ↪o Fin s) (I : Faces t) (a : Fin t) :
    sign K (I.map ψ.toEmbedding) (ψ a) = sign K I a := by
  simp [sign,filter_map]

private lemma sorted (f : Faces t → K) (I : Faces t) (h : I.card = n) :
    δ f I = ∑ p : Fin n, (-1 : K)^p.val * f (I.erase (I.orderEmbOfFin h p)) := by
  let ψ := I.orderEmbOfFin h
  have e : univ.map ψ.toEmbedding = I := map_orderEmbOfFin_univ I h
  unfold δ
  conv_lhs => arg 1; rw [← e]
  rw [sum_map]
  refine sum_congr rfl fun p _ => ?_
  have s := sign_map (K := K) ψ univ p
  rw [e] at s
  change sign K I (ψ p) * _ = _
  rw [s]
  simp [ψ,sign,show univ.filter (· < p) = Iio p by ext; simp]

private def liftC (f : Cochain K A n) (I : Faces t) : K := by
  classical
  exact if h : I.card = n ∧ A I then f ⟨I,h⟩ else 0

def dCoboundary : Cochain K A n →ₗ[K] Cochain K A (n+1) where
  toFun f I := ∑ p : Fin (n+1), (-1 : K)^p.val *
    liftC f (I.val.erase (I.val.orderEmbOfFin I.property.1 p))
  map_add' f g := by
    classical
    funext I
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold liftC
    split <;> simp only [Pi.add_apply,mul_add,mul_zero,add_zero]
  map_smul' c f := by
    classical
    funext I
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    unfold liftC
    split <;> simp [mul_left_comm]

private lemma calcD (f : Cochain K A n) (I : Simplex A (n+1)) :
    dCoboundary f I = δ (liftC f) I.val := by
  exact (sorted _ _ I.property.1).symm

theorem dCoboundary_sorted (hA : Closed A) (f : Cochain K A n) (I : Simplex A (n+1)) :
    dCoboundary f I = ∑ p : Fin (n+1), (-1 : K)^p.val *
      f ⟨I.val.erase (I.val.orderEmbOfFin I.property.1 p), by
        rw [card_erase_of_mem (orderEmbOfFin_mem ..),I.property.1,Nat.add_sub_cancel],
        hA (erase_subset ..) I.property.2⟩ := by
  rw [calcD, sorted _ _ I.property.1]
  refine sum_congr rfl fun p _ => ?_
  have h : (I.val.erase (I.val.orderEmbOfFin I.property.1 p)).card = n := by
    rw [card_erase_of_mem (orderEmbOfFin_mem ..),I.property.1,Nat.add_sub_cancel]
  rw [liftC,dif_pos ⟨h,hA (erase_subset ..) I.property.2⟩]

private lemma congrD (hA : Closed A) {f g : Faces t → K}
    (h : ∀ I, I.card = n → A I → f I = g I)
    (I : Faces t) (hi : I.card = n+1) (ha : A I) : δ f I = δ g I := by
  refine sum_congr rfl fun a hmem => congrArg (_ * ·) (h _ ?_ (hA (erase_subset ..) ha))
  rw [card_erase_of_mem hmem, hi, Nat.add_sub_cancel]

theorem dCoboundary_comp (hA : Closed A) (f : Cochain K A n) :
    dCoboundary (dCoboundary f) = 0 := by
  funext I
  rw [calcD]
  refine (congrD hA (g := δ (liftC f)) ?_ _ I.property.1 I.property.2).trans (square ..)
  intro J hj ha
  simpa [liftC,hj,ha] using calcD f ⟨J,hj,ha⟩

variable (K)
def AcyclicAt (Δ : Faces t → Prop) : ℕ → Prop
  | 0 => ∀ f : Cochain K Δ 0, dCoboundary f = 0 → f = 0
  | n+1 => ∀ f : Cochain K Δ (n+1), dCoboundary f = 0 →
      ∃ g : Cochain K Δ n, dCoboundary g = f
variable {K}


private def ExactOn (K : Type u) [Field K] (A : Faces t → Prop) (n : ℕ) :=
  ∀ f : Faces t → K, (∀ I, I.card = n+1 → A I → δ f I = 0) →
    ∃ g : Faces t → K, ∀ I, I.card = n → A I → δ g I = f I

private lemma restrictD (hA : Closed A) (f : Faces t → K) (I : Simplex A (n+1)) :
    dCoboundary (fun J : Simplex A n => f J.val) I = δ f I.val := by
  rw [calcD]
  exact congrD hA (fun J hj ha => by simp [liftC,hj,ha]) _ I.property.1 I.property.2

private lemma exact_iff (hA : Closed A) : AcyclicAt K A n ↔ ExactOn K A n := by
  constructor
  · intro h f hf
    have z : dCoboundary (fun J : Simplex A n => f J.val) = 0 := by
      funext I
      exact (restrictD hA f I).trans (hf _ I.property.1 I.property.2)
    cases n with
    | zero =>
      refine ⟨0,fun I hi ha => ?_⟩
      have e := congrFun (h _ z) ⟨I,hi,ha⟩
      simpa [δ] using e.symm
    | succ n =>
      obtain ⟨g,hg⟩ := h _ z
      exact ⟨liftC g,fun I hi ha => (calcD g ⟨I,hi,ha⟩).symm.trans (congrFun hg _)⟩
  intro h
  have aux (f : Cochain K A n) (hf : dCoboundary f = 0) :
      ∃ g : Faces t → K, ∀ I : Simplex A n, δ g I.val = f I := by
    obtain ⟨g,hg⟩ := h (liftC f) fun I hi ha =>
      (calcD f ⟨I,hi,ha⟩).symm.trans (congrFun hf _)
    exact ⟨g,fun I => by simpa [liftC,I.property] using hg _ I.property.1 I.property.2⟩
  cases n with
  | zero =>
    intro f hf
    obtain ⟨g,hg⟩ := aux f hf
    funext I
    rw [← hg,card_eq_zero.mp I.property.1]
    simp [δ]
  | succ n =>
    intro f hf
    obtain ⟨g,hg⟩ := aux f hf
    exact ⟨fun I => g I.val, funext fun I => (restrictD hA g I).trans (hg I)⟩

private lemma fullClosed (S : Faces t) : Closed (fullSimplex S) :=
  fun _ _ h e => h.trans e

variable (K)
theorem simplex_acyclic {S : Faces t} (hs : S.Nonempty) (n : ℕ) :
    AcyclicAt K (fullSimplex S) n := by
  obtain ⟨v,hv⟩ := hs
  rw [exact_iff (fullClosed S)]
  intro f hf
  let g := fun J : Faces t => if v ∈ J then 0 else sign K (insert v J) v * f (insert v J)
  have sq (I : Faces t) : sign K I v * sign K I v = 1 := by
    simp [sign,← mul_pow]
  refine ⟨g,fun I hi ha => ?_⟩
  by_cases h : v ∈ I
  · unfold δ
    rw [sum_eq_single_of_mem v h]
    · simp [g,insert_erase h,← mul_assoc,sq]
    intro a _ ne
    simp [g,ne.symm,h]
  let J := insert v I
  have jv : v ∈ J := mem_insert_self ..
  have je : J.erase v = I := erase_insert h
  have z := hf J (by simp [J,h,hi]) (insert_subset hv ha)
  unfold δ at z
  rw [← add_sum_erase J _ jv,je] at z
  have e : δ g I = -(sign K J v * ∑ a ∈ I, sign K J a * f (J.erase a)) := by
    rw [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun a ham => ?_
    have ne : v ≠ a := by rintro rfl; contradiction
    have s := swap (K := K) J jv (mem_insert_of_mem ham) ne
    have ea : J.erase a = insert v (I.erase a) := erase_insert_of_ne ne
    rw [je,ea] at s
    simp only [g,if_neg (show v ∉ I.erase a from fun l => h (mem_of_mem_erase l)),
      ← mul_assoc,ea]
    have w := congrArg (fun x => sign K J v * x * sign K (insert v (I.erase a)) v) s
    change sign K J v * _ * _ = sign K J v * _ * _ at w
    rw [← mul_assoc,sq,one_mul,mul_neg,neg_mul,mul_assoc (sign K J v) _ (sign K _ v),mul_assoc (sign K J a),sq,mul_one] at w
    rw [w,neg_mul]
  rw [e,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans z),mul_neg,neg_neg,← mul_assoc,sq,one_mul]


private lemma pull {s : ℕ} (ψ : Fin t ↪o Fin s) (f : Faces s → K) (I : Faces t) :
    δ (f ∘ Finset.map ψ.toEmbedding) I = δ f (I.map ψ.toEmbedding) := by
  simp [δ,sum_map,map_erase,sign_map]

theorem acyclic_of_orderEmb {s : ℕ} {D : Faces s → Prop}
    (hA : Closed A) (hD : Closed D) (ψ : Fin t ↪o Fin s)
    (e : ∀ I, D I ↔ ∃ J, A J ∧ J.map ψ.toEmbedding = I) (n : ℕ) :
    AcyclicAt K A n ↔ AcyclicAt K D n := by
  classical
  rw [exact_iff hA,exact_iff hD]
  let m := Finset.map ψ.toEmbedding
  let r := Function.invFun m
  have inv : Function.LeftInverse r m := Function.leftInverse_invFun (map_injective _)
  have pd (f : Faces t → K) (I) : δ (f ∘ r) (m I) = δ f I := by
    rw [← show δ ((f ∘ r) ∘ m) I = δ (f ∘ r) (m I) from pull K ψ _ _]
    simp [Function.comp_def,inv _]
  constructor
  · intro h f hf
    obtain ⟨g,hg⟩ := h (f ∘ m) fun J hj ha =>
      (pull K ψ f J).trans (hf _ (by simpa) ((e _).mpr ⟨J,ha,rfl⟩))
    refine ⟨g ∘ r,fun I hi hd => ?_⟩
    obtain ⟨J,ha,rfl⟩ := (e I).mp hd
    exact (pd g J).trans (hg J (by simpa using hi) ha)
  intro h f hf
  obtain ⟨g,hg⟩ := h (f ∘ r) (by
    intro I hi hd
    obtain ⟨J,ha,rfl⟩ := (e I).mp hd
    exact (pd f J).trans (hf J (by simpa using hi) ha))
  refine ⟨g ∘ m,fun I hi ha => (pull K ψ g I).trans ?_⟩
  exact (hg _ (by simpa) ((e _).mpr ⟨I,ha,rfl⟩)).trans (congrArg f (inv I))

private lemma subD (f g : Faces t → K) (I) : δ (f - g) I = δ f I - δ g I := by
  simp [δ,mul_sub,sum_sub_distrib]

theorem mayer_vietoris_zero (hA : Closed A) (hB : Closed B) (ha : A ∅)
    (h : AcyclicAt K A 0) : AcyclicAt K (fun I => A I ∨ B I) 0 := by
  rw [exact_iff (show Closed (fun I => A I ∨ B I) from
    fun _ _ s => Or.imp (hA s) (hB s))]
  intro f hf
  obtain ⟨g,hg⟩ := (exact_iff hA).mp h f fun I hi a => hf I hi (.inl a)
  exact ⟨g,fun I hi _ => hg I hi (by rwa [card_eq_zero.mp hi])⟩

theorem mayer_vietoris (hA : Closed A) (hB : Closed B)
    (a : AcyclicAt K A (n+1)) (b : AcyclicAt K B (n+1))
    (c : AcyclicAt K (fun I => A I ∧ B I) n) :
    AcyclicAt K (fun I => A I ∨ B I) (n+1) := by
  classical
  rw [exact_iff (show Closed (fun I => A I ∨ B I) from
    fun _ _ s => Or.imp (hA s) (hB s))]
  intro f hf
  obtain ⟨g,hg⟩ := (exact_iff hA).mp a f fun I hi l => hf I hi (.inl l)
  obtain ⟨k,hk⟩ := (exact_iff hB).mp b f fun I hi l => hf I hi (.inr l)
  have hc : Closed (fun I => A I ∧ B I) := fun _ _ s h => ⟨hA s h.1,hB s h.2⟩
  obtain ⟨z,hz⟩ := (exact_iff hc).mp c (g-k) fun I hi l => by
    rw [subD,hg I hi l.1,hk I hi l.2,sub_self]
  refine ⟨fun I => if A I then (g - δ z) I else k I,fun I hi l => ?_⟩
  rcases l with l|l
  · rw [congrD hA (g := g - δ z) (fun J _ hj => if_pos hj) I hi l,subD,square,sub_zero,hg I hi l]
  refine (congrD hB (g := k) ?_ I hi l).trans (hk I hi l)
  intro J hj hb
  split
  next ha => simp [hz J hj ⟨ha,hb⟩]
  rfl


variable {d : ℕ}

private lemma negClosed (C : ConeFarkas.PointedCone d) (x : V d) :
    Closed (negComplex C x) := by
  rintro I J h (rfl|⟨j,hj,s⟩)
  · exact .inl (subset_empty.mp h)
  exact .inr ⟨j,hj,h.trans s⟩

private def reorder (C : ConeFarkas.PointedCone d) (e : Equiv.Perm (Fin C.t)) :
    ConeFarkas.PointedCone d where
  s := C.s
  t := C.t
  σ := C.σ
  r := C.r ∘ e
  r_mem a := C.r_mem (e a)
  r_ne_zero a := C.r_ne_zero (e a)
  pointed := C.pointed
  has_interior := C.has_interior
  irredundant := C.irredundant
  cone_eq x := by
    rw [C.cone_eq]
    constructor
    · rintro ⟨c,h,rfl⟩
      exact ⟨c ∘ e,fun a => h _, (Equiv.sum_comp e (fun a => c a • C.r a)).symm⟩
    rintro ⟨c,h,rfl⟩
    refine ⟨c ∘ e.symm,fun a => h _,?_⟩
    simpa using Equiv.sum_comp e (fun a => c (e.symm a) • C.r a)

private lemma ordered {s : ℕ} (φ : Fin t ↪ Fin s) :
    ∃ (e : Equiv.Perm (Fin t)) (ψ : Fin t ↪o Fin s), ∀ i, ψ i = φ (e i) := by
  let S := univ.map φ
  have h : S.card = t := by simp [S]
  let f : Fin t → S := fun i => ⟨φ i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have b : Function.Bijective f := by
    refine ⟨fun i j he => φ.injective (congrArg Subtype.val he),fun i => ?_⟩
    obtain ⟨j,_,hj⟩ := mem_map.mp i.property
    exact ⟨j,Subtype.ext hj⟩
  let l := Equiv.ofBijective f b
  refine ⟨(S.orderIsoOfFin h).toEquiv.trans l.symm,S.orderEmbOfFin h,fun i => ?_⟩
  exact congrArg Subtype.val (l.apply_symm_apply (S.orderIsoOfFin h i)).symm

private lemma reorder_image (F : ConeFarkas.PointedCone d) (p : V d)
    {s : ℕ} (φ : Fin F.t ↪ Fin s) (e : Equiv.Perm (Fin F.t)) (ψ : Fin F.t ↪o Fin s)
    (he : ∀ i, ψ i = φ (e i)) (I : Faces s) :
    (∃ J, negComplex F p J ∧ J.map φ = I) ↔
    ∃ J, negComplex (reorder F e) p J ∧ J.map ψ.toEmbedding = I := by
  have eq (J : Faces F.t) : negComplex F p (J.map e.toEmbedding) ↔
      negComplex (reorder F e) p J := by
    unfold negComplex
    rw [map_eq_empty]
    refine or_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl ?_)
    constructor
    · intro h a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (mem_map.mpr ⟨a,ha,rfl⟩))).2⟩
    intro h a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h hb)).2⟩
  have m (J : Faces F.t) : (J.map e.toEmbedding).map φ = J.map ψ.toEmbedding := by
    rw [map_map]
    exact congrArg (fun l => J.map l) (Function.Embedding.ext fun i => (he i).symm)
  constructor
  · rintro ⟨J,h,rfl⟩
    let L := J.map e.symm.toEmbedding
    have hl : L.map e.toEmbedding = J := by ext; simp [L]
    exact ⟨L,(eq L).mp (hl.symm ▸ h : negComplex F p (L.map e.toEmbedding)),
      (m L).symm.trans (by rw [hl])⟩
  rintro ⟨J,h,rfl⟩
  exact ⟨_,(eq J).mpr h,m J⟩


private lemma shell (d : ℕ) (hd : 1 ≤ d) (C : ConeFarkas.PointedCone d) (u : V d)
    (hn : (negFacets C u).Nonempty) (n : ℕ)
    (bound : negFacets C u = univ → n+1 < d) :
    AcyclicAt K (negComplex C u) n := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
  have hd2 : 2 ≤ d := by
    by_contra! h
    obtain rfl : d = 1 := by omega
    have eq : negFacets C u = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]
      exact (d_eq_one_facets C).1.le.trans (card_pos.mpr hn))
    specialize bound eq
    omega
  obtain ⟨ord,step⟩ := line_shelling_step C hd2 u hn
  let N := (negFacets C u).card
  have pos : 0 < N := card_pos.mpr hn
  let S := fun k : Fin N => facetRays C (ord k).val
  let D := fun k : ℕ => fun I : Faces C.t => ∃ m : Fin N, m.val ≤ k ∧ I ⊆ S m
  have cl (k) : Closed (D k) := by
    rintro I J h ⟨m,hm,s⟩
    exact ⟨m,hm,h.trans s⟩
  have aux (k : ℕ) (hk : k < N) : AcyclicAt K (D k) n := by
    induction k with
    | zero =>
      have e : D 0 = fullSimplex (S ⟨0,pos⟩) := by
        funext I
        apply propext
        constructor
        · rintro ⟨m,hm,s⟩
          obtain rfl : m = ⟨0,pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hm)
          exact s
        exact fun h => ⟨_,le_rfl,h⟩
      rw [e]
      exact simplex_acyclic K (facetRays_nonempty C hd2 _) _
    | succ k prev =>
      let i : Fin N := ⟨k+1,hk⟩
      let B := fullSimplex (S i)
      have e : D (k+1) = fun I => D k I ∨ B I := by
        funext I
        apply propext
        constructor
        · rintro ⟨m,hm,s⟩
          rcases hm.eq_or_lt with l|l
          · rw [show m = i from Fin.ext l] at s
            exact .inr s
          exact .inl ⟨m,Nat.le_of_lt_succ l,s⟩
        rintro (⟨m,l,s⟩|s)
        · exact ⟨m,l.trans (Nat.le_succ _),s⟩
        exact ⟨i,le_rfl,s⟩
      rw [e]
      have a := prev (by omega)
      have b : Closed B := fullClosed _
      cases n with
      | zero => exact mayer_vietoris_zero K (cl k) b ⟨⟨0,pos⟩,Nat.zero_le _,empty_subset _⟩ a
      | succ q =>
        refine mayer_vietoris K (cl k) b a (simplex_acyclic K (facetRays_nonempty C hd2 _) _) ?_
        obtain ⟨F,p,φ,_,nf,fe,meet⟩ := step i (Nat.succ_pos _)
        obtain ⟨r,ψ,hr⟩ := ordered φ
        have hc : Closed (fun I => D k I ∧ B I) :=
          fun _ _ s l => ⟨cl k s l.1,b s l.2⟩
        refine (acyclic_of_orderEmb K (negClosed (reorder F r) p) hc ψ ?_ q).mp
          (ih (d-1) (by omega) (by omega) (reorder F r) p nf q ?_)
        · intro I
          refine Iff.trans ?_ (reorder_image F p φ r ψ hr I)
          rcases eq_empty_or_nonempty I with rfl|hi
          · exact iff_of_true ⟨⟨⟨0,pos⟩,Nat.zero_le _,empty_subset _⟩,empty_subset _⟩
              ⟨∅,.inl rfl,by simp⟩
          rw [and_comm]
          change (I ⊆ S i ∧ ∃ m : Fin N, m.val ≤ k ∧ I ⊆ S m) ↔ _
          have mt := meet I hi
          simp only [i,Nat.lt_succ_iff] at mt
          refine Iff.trans mt ?_
          constructor
          · rintro ⟨J,_,l,h⟩
            exact ⟨J,h,l⟩
          rintro ⟨J,h,rfl⟩
          exact ⟨J,by simpa using hi,rfl,h⟩
        intro h
        have l := bound (fe.mp h).1
        omega
  have eq : negComplex C u = D (N-1) := by
    funext I
    apply propext
    constructor
    · rintro (rfl|⟨j,hj,s⟩)
      · exact ⟨⟨0,pos⟩,Nat.zero_le _,empty_subset _⟩
      refine ⟨ord.symm ⟨j,hj⟩,Nat.le_sub_one_of_lt (Fin.isLt _),?_⟩
      simpa [S] using s
    rintro ⟨m,_,s⟩
    exact .inr ⟨_,(ord m).property,s⟩
  rw [eq]
  exact aux _ (by omega)

theorem negComplex_acyclic_proper (d : ℕ) (hd : 1 ≤ d) (C : ConeFarkas.PointedCone d)
    (u : V d) (hn : (negFacets C u).Nonempty) (hp : negFacets C u ≠ univ) (n : ℕ) :
    AcyclicAt K (negComplex C u) n :=
  shell K d hd C u hn n (fun h => (hp h).elim)

private lemma facetsExist (C : ConeFarkas.PointedCone d) (hd : 1 ≤ d) : Nonempty (Fin C.s) := by
  by_contra h
  have e := C.pointed 1 (fun j => (h ⟨j⟩).elim)
  exact one_ne_zero (congrFun e ⟨0,hd⟩ : (1 : ℚ) = 0)

theorem negComplex_acyclic_full (d : ℕ) (hd : 1 ≤ d) (C : ConeFarkas.PointedCone d)
    (u : V d) (h : negFacets C u = univ) (n : ℕ) (hn : n+1 < d) :
    AcyclicAt K (negComplex C u) n :=
  shell K d hd C u (by rw [h]; have := facetsExist C hd; exact univ_nonempty) n (fun _ => hn)


variable {M : AddSubmonoid (Z d)} (P : Presentation M)

def locSubmonoid (I : Faces P.C.t) : AddSubmonoid (Z d) where
  carrier := {u | ∃ n : ℕ, u + n • (∑ a ∈ I, P.rInt a) ∈ M}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,l⟩
    exact ⟨n+m,by rw [add_smul,add_add_add_comm]; exact M.add_mem h l⟩

theorem le_locSubmonoid (I : Faces P.C.t) : M ≤ locSubmonoid P I :=
  fun _ h => ⟨0,by simpa⟩

theorem locSubmonoid_mono {I J : Faces P.C.t} (s : I ⊆ J) :
    locSubmonoid P I ≤ locSubmonoid P J :=
  fun x h => (mem_loc_iff P J x).mpr fun j l =>
    (mem_loc_iff P I x).mp h j fun a ha => l a (s ha)

theorem locSubmonoid_empty : locSubmonoid P ∅ = M := by
  ext x
  simp [locSubmonoid]

open AddMonoidAlgebra

instance locAlgebra (I : Faces P.C.t) :
    Algebra (AddMonoidAlgebra K M) (AddMonoidAlgebra K (locSubmonoid P I)) :=
  (mapDomainRingHom K (AddSubmonoid.inclusion (le_locSubmonoid P I))).toAlgebra

abbrev Index (t p : ℕ) := {I : Faces t // I.card = p}
abbrev CechMod (p : ℕ) := ∀ I : Index P.C.t p, AddMonoidAlgebra K (locSubmonoid P I.val)


private def inc {L N : AddSubmonoid (Z d)} (h : L ≤ N) :
    AddMonoidAlgebra K L →+* AddMonoidAlgebra K N :=
  mapDomainRingHom K (AddSubmonoid.inclusion h)

private lemma tower {L N T : AddSubmonoid (Z d)} (h : L ≤ N) (g : N ≤ T)
    (x : AddMonoidAlgebra K L) : inc K g (inc K h x) = inc K (h.trans g) x := by
  exact DFunLike.congr_fun (mapDomainRingHom_comp (R := K)
    (AddSubmonoid.inclusion g) (AddSubmonoid.inclusion h)).symm x

private lemma scalar (I : Faces P.C.t) (a : AddMonoidAlgebra K M)
    (x : AddMonoidAlgebra K (locSubmonoid P I)) :
    a • x = inc K (le_locSubmonoid P I) a * x := rfl

private def face {p : ℕ} (I : Index t (p+1)) (i : Fin (p+1)) : Index t p :=
  ⟨I.val.erase (I.val.orderEmbOfFin I.property i),by
    rw [card_erase_of_mem (orderEmbOfFin_mem ..),I.property,Nat.add_sub_cancel]⟩

private def term {p : ℕ} (I : Index P.C.t (p+1)) (i : Fin (p+1)) :
    CechMod K P p →ₗ[AddMonoidAlgebra K M] AddMonoidAlgebra K (locSubmonoid P I.val) where
  toFun x := inc K (locSubmonoid_mono P (I := (face I i).val) (erase_subset ..)) (x (face I i))
  map_add' x y := map_add _ _ _
  map_smul' a x := by
    change inc K _ (a • x (face I i)) = a • _
    rw [scalar,scalar,map_mul,tower]

def cechDiff (p : ℕ) : CechMod K P p →ₗ[AddMonoidAlgebra K M] CechMod K P (p+1) :=
  LinearMap.pi fun I => ∑ i : Fin (p+1), ((-1 : ℤ)^i.val) • term K P I i

def cechModZeroEquiv : CechMod K P 0 ≃ₗ[AddMonoidAlgebra K M] AddMonoidAlgebra K M := by
  let f : AddMonoidAlgebra K M →ₗ[AddMonoidAlgebra K M] CechMod K P 0 :=
    { toFun := fun x I => inc K (le_locSubmonoid P I.val) x
      map_add' := fun x y => funext fun _ => map_add _ _ _
      map_smul' := fun a x => funext fun I => (map_mul _ a x).trans (scalar K P I.val a _).symm }
  have bij (I : Index P.C.t 0) : Function.Bijective (inc K (le_locSubmonoid P I.val)) := by
    have e : M = locSubmonoid P I.val := by rw [card_eq_zero.mp I.property,locSubmonoid_empty]
    suffices ∀ (N : AddSubmonoid (Z d)) (h : M ≤ N), M = N → Function.Bijective (inc K h) from
      this _ _ e
    rintro _ h rfl
    have id : ⇑(inc K h) = _root_.id := by
      funext x
      change mapDomain _root_.id x = x
      apply coeff_injective
      ext a
      exact Finsupp.mapDomain_apply Function.injective_id x.coeff a
    rw [id]
    exact Function.bijective_id
  let O : Index P.C.t 0 := ⟨∅,rfl⟩
  refine (LinearEquiv.ofBijective f ⟨fun _ _ h => (bij O).1 (congrFun h O),fun y => ?_⟩).symm
  obtain ⟨x,hx⟩ := (bij O).2 (y O)
  refine ⟨x,funext fun I => ?_⟩
  obtain rfl : I = O := Subtype.ext (card_eq_zero.mp I.property)
  exact hx

private def ambient (L : AddSubmonoid (Z d)) :
    AddMonoidAlgebra K L →+* AddMonoidAlgebra K (Z d) :=
  mapDomainRingHom K L.subtype

private lemma ambient_inc {L N : AddSubmonoid (Z d)} (h : L ≤ N) (x : AddMonoidAlgebra K L) :
    ambient K N (inc K h x) = ambient K L x :=
  DFunLike.congr_fun (mapDomainRingHom_comp (R := K) N.subtype (AddSubmonoid.inclusion h)).symm x

variable {K P} {p : ℕ}
private def grade (x : CechMod K P p) (u : Z d) (I : Faces P.C.t) : K :=
  if h : I.card = p then (ambient K _ (x ⟨I,h⟩)).coeff u else 0

private lemma grade_at (x : CechMod K P p) (u : Z d) (I : Index P.C.t p) :
    grade x u I.val = (ambient K _ (x I)).coeff u := by simp [grade,I.property]

private lemma grade_ext {x y : CechMod K P p}
    (h : ∀ u I, I.card = p → grade x u I = grade y u I) : x = y := by
  funext I
  apply mapDomain_injective (f := (locSubmonoid P I.val).subtype) Subtype.val_injective
  apply coeff_injective
  ext u
  exact (grade_at x u I).symm.trans ((h u _ I.property).trans (grade_at y u I))

private lemma grade_zero (u : Z d) (I : Faces P.C.t) :
    grade (0 : CechMod K P p) u I = 0 := by
  simp [grade]


private lemma grade_diff (x : CechMod K P p) (u : Z d) (I : Faces P.C.t)
    (hi : I.card = p+1) : grade (cechDiff K P p x) u I = δ (grade x u) I := by
  let J : Index P.C.t (p+1) := ⟨I,hi⟩
  rw [sorted _ _ hi,show grade (cechDiff K P p x) u I = _ from grade_at _ u J]
  change (ambient K _ ((∑ i : Fin (p+1), ((-1 : ℤ)^i.val) • term K P J i) x)).coeff u = _
  rw [LinearMap.sum_apply,map_sum,coeff_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,map_zsmul]
  change (((-1 : ℤ)^i.val) • ambient K _ (inc K _ (x (face J i)))).coeff u =
    _ * grade x u (face J i).val
  rw [ambient_inc,grade_at]
  rw [coeff_smul_apply,zsmul_eq_mul]
  simp

private lemma grade_out (x : CechMod K P p) (u : Z d) (I : Faces P.C.t)
    (h : u ∉ locSubmonoid P I) : grade x u I = 0 := by
  unfold grade
  split
  next hi =>
    exact Finsupp.mapDomain_of_notMem_range (f := (locSubmonoid P I).subtype)
      (x ⟨I,hi⟩).coeff u (by rintro ⟨a,rfl⟩; exact h a.property)
  rfl

variable (K P)
theorem cechDiff_comp (p : ℕ) (x : CechMod K P p) :
    cechDiff K P (p+1) (cechDiff K P p x) = 0 := by
  apply grade_ext
  intro u I hi
  rw [grade_zero,grade_diff _ _ _ hi]
  exact (congrD (fullClosed univ) (fun J hj _ => grade_diff x u J hj)
    I hi (subset_univ _)).trans (square ..)

private lemma rays (C : ConeFarkas.PointedCone d) (hd : 1 ≤ d) :
    (univ : Faces C.t).Nonempty := by
  obtain ⟨j⟩ := facetsExist C hd
  obtain ⟨x,hx⟩ := C.has_interior
  obtain ⟨c,_,e⟩ := (C.cone_eq x).mp fun i => (hx i).le
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at e
  simpa [e] using hx j

theorem cech_exact_zero (hd : 1 ≤ d) : Function.Injective (cechDiff K P 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply grade_ext
  intro u I hi
  obtain ⟨g,hg⟩ := (exact_iff (fullClosed _)).mp (simplex_acyclic K (rays P.C hd) 0)
    (grade x u) fun J hj _ => by rw [← grade_diff x u J hj,hx,grade_zero]
  rw [grade_zero,← hg I hi (subset_univ _),card_eq_zero.mp hi]
  simp [δ]


private lemma allowed (u : Z d) (I : Faces P.C.t) :
    u ∉ locSubmonoid P I ↔ ∃ j ∈ negFacets P.C (fun k => (u k : ℚ)), I ⊆ facetRays P.C j := by
  change ¬ (∃ n : ℕ, u + n • (∑ a ∈ I, P.rInt a) ∈ M) ↔ _
  rw [mem_loc_iff]
  push Not
  simp [negFacets,facetRays,subset_iff,and_comm]

variable {K P}
private lemma primitive (hp : p+1 < d) (x : CechMod K P (p+1))
    (hx : cechDiff K P (p+1) x = 0) (u : Z d) :
    ∃ g : Faces P.C.t → K, (∀ I, I.card = p+1 → δ g I = grade x u I) ∧
      ∀ I, I.card = p → u ∉ locSubmonoid P I → g I = 0 := by
  have hd : 1 ≤ d := by omega
  obtain ⟨g,hg⟩ := (exact_iff (fullClosed _)).mp (simplex_acyclic K (rays P.C hd) (p+1))
    (grade x u) fun J hj _ => by rw [← grade_diff x u J hj,hx,grade_zero]
  let v : V d := fun k => (u k : ℚ)
  by_cases hn : (negFacets P.C v).Nonempty
  · have ac : AcyclicAt K (negComplex P.C v) p := by
      by_cases h : negFacets P.C v = univ
      · exact negComplex_acyclic_full K d hd P.C v h p hp
      exact negComplex_acyclic_proper K d hd P.C v hn h p
    obtain ⟨z,hz⟩ := (exact_iff (negClosed ..)).mp ac g (by
      intro I hi l
      rw [hg I hi (subset_univ _)]
      apply grade_out
      apply (allowed P u I).mpr
      exact l.resolve_left (by rintro rfl; simp at hi))
    refine ⟨g - δ z,fun I hi => ?_,fun I hi h => ?_⟩
    · rw [subD,square,sub_zero,hg I hi (subset_univ _)]
    rw [Pi.sub_apply,hz I hi (.inr ((allowed P u I).mp h)),sub_self]
  refine ⟨g,fun I hi => hg I hi (subset_univ _),fun I _ h => ?_⟩
  obtain ⟨j,hj,_⟩ := (allowed P u I).mp h
  exact (hn ⟨j,hj⟩).elim

private lemma realize (u : Z d) (g : Faces P.C.t → K)
    (h : ∀ I, I.card = p → u ∉ locSubmonoid P I → g I = 0) :
    ∃ y : CechMod K P p, ∀ I : Index P.C.t p,
      ambient K _ (y I) = single u (g I.val) := by
  classical
  refine ⟨fun I => if l : u ∈ locSubmonoid P I.val then single ⟨u,l⟩ (g I.val) else 0,?_⟩
  intro I
  dsimp only
  split
  next l => exact mapDomain_single
  next l => simp [h _ I.property l]

variable (K P)
theorem cech_exact_pos (p : ℕ) (hp : p+1 < d) (x : CechMod K P (p+1))
    (hx : cechDiff K P (p+1) x = 0) :
    ∃ y : CechMod K P p, cechDiff K P p y = x := by
  classical
  choose g hg hs using primitive hp x hx
  choose y hy using fun u => realize (P := P) u (g u) (hs u)
  let S := univ.biUnion fun I : Index P.C.t (p+1) => (ambient K _ (x I)).coeff.support
  let z := ∑ u ∈ S, y u
  have gz (u : Z d) (J : Faces P.C.t) (hj : J.card = p) :
      grade z u J = if u ∈ S then g u J else 0 := by
    let L : Index P.C.t p := ⟨J,hj⟩
    rw [show grade z u J = _ from grade_at z u L]
    simp only [z,Finset.sum_apply,map_sum,hy,coeff_sum,Finsupp.finsetSum_apply,coeff_single]
    simp [Finsupp.single_apply,L]
  refine ⟨z,grade_ext fun u I hi => ?_⟩
  rw [grade_diff _ _ _ hi]
  by_cases hu : u ∈ S
  · exact (congrD (fullClosed univ) (g := g u)
      (fun J hj _ => (gz u J hj).trans (if_pos hu)) I hi (subset_univ _)).trans (hg u I hi)
  have he : grade x u I = 0 := by
    rw [show grade x u I = _ from grade_at x u ⟨I,hi⟩]
    by_contra h
    exact hu (mem_biUnion.mpr ⟨⟨I,hi⟩,mem_univ _,Finsupp.mem_support_iff.mpr h⟩)
  rw [he]
  refine (congrD (fullClosed univ) (g := 0)
    (fun J hj _ => (gz u J hj).trans (if_neg hu)) I hi (subset_univ _)).trans ?_
  simp [δ]


private lemma local_unit (I : Faces P.C.t) (hi : I.Nonempty)
    (θ : Fin d → AddMonoidAlgebra K M)
    (h : ∀ a : Fin P.C.t, ∃ N : ℕ, 0 < N ∧
      (single (⟨P.rInt a,P.rInt_mem a⟩ : M) (1 : K)) ^ N ∈ Ideal.span (Set.range θ)) :
    ∃ b : Fin d → AddMonoidAlgebra K (locSubmonoid P I), ∑ i, θ i • b i = 1 := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨N,_,hN⟩ := h a
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hN
  have neg : -P.rInt a ∈ locSubmonoid P I := by
    refine ⟨1,?_⟩
    rw [one_smul,← add_sum_erase I P.rInt ha,neg_add_cancel_left]
    exact M.sum_mem fun b _ => P.rInt_mem b
  let v : M := ⟨P.rInt a,P.rInt_mem a⟩
  let w : locSubmonoid P I := ⟨-P.rInt a,neg⟩
  let f := inc K (le_locSubmonoid P I)
  let W := single w (1 : K)
  have inv : f (single v 1) * W = 1 := by
    have e : f (single v 1) = single (AddSubmonoid.inclusion (le_locSubmonoid P I) v) 1 :=
      mapDomain_single
    have l : AddSubmonoid.inclusion (le_locSubmonoid P I) v + w = 0 :=
      Subtype.ext (add_neg_cancel _)
    rw [e,show W = single w (1 : K) from rfl,single_mul_single,l,one_mul]
    rfl
  refine ⟨fun i => f (c i) * W^N,?_⟩
  calc
    _ = f (∑ i, c i * θ i) * W^N := by
      rw [map_sum,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [scalar,map_mul]
      change f (θ i) * (f (c i) * W^N) = _
      rw [← mul_assoc,mul_comm (f (θ i))]
    _ = 1 := by
      rw [hc,map_pow,← mul_pow,inv,one_pow]

theorem cech_unit_span (p : ℕ) (hp : 1 ≤ p) (θ : Fin d → AddMonoidAlgebra K M)
    (h : ∀ a : Fin P.C.t, ∃ N : ℕ, 0 < N ∧
      (single (⟨P.rInt a,P.rInt_mem a⟩ : M) (1 : K)) ^ N ∈ Ideal.span (Set.range θ)) :
    ∃ c : Fin d → (CechMod K P p →ₗ[AddMonoidAlgebra K M] CechMod K P p),
      ∀ x : CechMod K P p, ∑ i, θ i • c i x = x := by
  choose b hb using fun I : Index P.C.t p => local_unit K P I.val
    (card_pos.mp (by rw [I.property]; exact hp)) θ h
  let c : Fin d → (CechMod K P p →ₗ[AddMonoidAlgebra K M] CechMod K P p) := fun i =>
    { toFun := fun x I => b I i * x I
      map_add' := fun x y => funext fun _ => mul_add _ _ _
      map_smul' := by
        intro a x
        funext I
        change b I i * (a • x I) = a • (b I i * x I)
        rw [scalar,scalar,mul_left_comm] }
  refine ⟨c,fun x => funext fun I => ?_⟩
  rw [Finset.sum_apply]
  change ∑ i, θ i • (b I i * x I) = x I
  simp_rw [← smul_mul_assoc]
  rw [← sum_mul,hb,one_mul]

end
end CechShelling

/-! A homogeneous polynomial subring over which the sharp monoid algebra is finite free. -/
namespace FieldCase
noncomputable section
open Finset CechShelling ConeFarkas
universe u
variable {d : ℕ} {R : Type*} [CommRing R] {N L : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

private def sg (R : Type*) [CommRing R] (I : Faces d) (a : Fin d) : R :=
  (-1 : R) ^ (I.filter (· < a)).card

private lemma ins (I : Faces d) {a b : Fin d} (ha : a ∉ I) :
    sg R (insert a I) b = if a < b then -sg R I b else sg R I b := by
  unfold sg
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1), pow_succ, mul_neg_one]
  rfl

-- Only the values on sets of the prescribed cardinality enter each boundary.
private def bd (t : Fin d → R) (f : Faces d → N) (I : Faces d) : N :=
  ∑ a, if a ∈ I then 0 else (sg R I a * t a) • f (insert a I)

private lemma natural (t : Fin d → R) (g : N →ₗ[R] L) (f : Faces d → N) (I : Faces d) :
    g (bd t f I) = bd t (g ∘ f) I := by simp [bd,apply_ite g]

private lemma square (t : Fin d → R) (f : Faces d → N) (I : Faces d) :
    bd t (bd t f) I = 0 := by
  let T := fun a b => if a ∈ I then (0 : N) else if b ∈ insert a I then 0 else
    (sg R I a * t a * (sg R (insert a I) b * t b)) • f (insert b (insert a I))
  have e : bd t (bd t f) I = ∑ a, ∑ b, T a b := by
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ I <;> simp [h,T,bd,smul_sum,smul_ite,mul_smul]
  have flip (a b) (h : a < b) : T a b = -T b a := by
    by_cases ha : a ∈ I
    · simp [T,ha]
    by_cases hb : b ∈ I
    · simp [T,hb]
    simp only [T,ha,hb,mem_insert,h.ne,h.ne',or_self,if_false,ins _ ha,ins _ hb,
      if_pos h,if_neg h.not_gt,← neg_smul]
    rw [insert_comm]
    congr 1
    ring
  have splitT (a b) : T a b = (if a < b then T a b else 0) +
      (if b < a then T a b else 0) := by
    rcases lt_trichotomy a b with l|l|l
    · simp [l,l.not_gt]
    · simp [T,l]
    · simp [l,l.not_gt]
  rw [e]
  conv_lhs => enter [2,a,2,b]; rw [splitT]
  simp only [sum_add_distrib]
  apply eq_neg_iff_add_eq_zero.mp
  conv_rhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  split
  next h => exact flip a b h
  simp

private def up (R : Type*) [CommRing R] [Module R N] (b : Fin d) (f : Faces d → N)
    (I : Faces d) : N := if b ∈ I then sg R (I.erase b) b • f (I.erase b) else 0

private lemma contract (t : Fin d → R) (b : Fin d) (f : Faces d → N) (I : Faces d) :
    bd t (up R b f) I + up R b (bd t f) I = t b • f I := by
  have sq (J : Faces d) : sg R J b * sg R J b = 1 := by
    unfold sg
    rw [← mul_pow, neg_one_mul,neg_neg,one_pow]
  by_cases hb : b ∈ I
  · obtain ⟨J,hJ,rfl⟩ : ∃ J : Faces d, b ∉ J ∧ I = insert b J :=
      ⟨I.erase b,notMem_erase _ _,(insert_erase hb).symm⟩
    simp only [up,mem_insert_self,if_true,erase_insert hJ,bd,smul_sum,← sum_add_distrib]
    rw [sum_eq_single b]
    · simp [hJ,← mul_smul,← mul_assoc,sq]
    · intro a _ hab
      by_cases ha : a ∈ J
      · simp [ha]
      simp only [mem_insert,hab,ha,or_self,if_false,true_or,or_true,if_true,
        erase_insert_of_ne hab,erase_insert hJ,← mul_smul,ins _ ha,ins _ hJ]
      rcases hab.lt_or_gt with h|h <;> simp only [if_pos h,if_neg h.not_gt] <;>
        rw [← add_smul] <;> ring_nf <;> simp
    · simp
  simp only [up,hb,if_false,add_zero,bd]
  rw [sum_eq_single b]
  · simp [hb,← mul_smul,mul_right_comm (sg R I b) (t b),sq]
  · intro a _ h
    simp [hb,Ne.symm h]
  simp

private lemma bd_eq (t : Fin d → R) {p : ℕ} {f g : Faces d → N}
    (h : ∀ I, I.card = p + 1 → f I = g I) (I : Faces d) (hi : I.card = p) :
    bd t f I = bd t g I := by
  refine sum_congr rfl fun a _ => ?_
  split
  · rfl
  next ha => rw [h _ ((card_insert_of_notMem ha).trans (congrArg Nat.succ hi))]

private lemma solve (t : Fin d → R) (c : Fin d → (N →ₗ[R] N))
    (hc : ∀ x, ∑ i, t i • c i x = x) (p : ℕ) (f : Faces d → N)
    (hf : ∀ I : Faces d, I.card + 1 = p → bd t f I = 0) :
    ∃ g : Faces d → N, ∀ I : Faces d, I.card = p → bd t g I = f I := by
  refine ⟨fun I => ∑ i, up R i (c i ∘ f) I,fun I hi => ?_⟩
  have E : bd t (fun J => ∑ i, up R i (c i ∘ f) J) I =
      ∑ i, bd t (up R i (c i ∘ f)) I := by
    unfold bd
    rw [sum_comm (f := fun i a => if a ∈ I then (0 : N) else
      (sg R I a * t a) • up R i (c i ∘ f) (insert a I))]
    exact sum_congr rfl fun a _ => by split <;> simp [*,smul_sum]
  rw [E,← hc (f I)]
  refine sum_congr rfl fun i _ => ?_
  have h := contract t i (c i ∘ f) I
  have z : up R i (bd t (c i ∘ f)) I = 0 := by
    unfold up
    split
    next H => rw [← natural,hf _ ((card_erase_add_one H).trans hi),map_zero,smul_zero]
    rfl
  rwa [z,add_zero] at h

variable (K : Type u) [Field K] {M : AddSubmonoid (Z d)} (P : Presentation M)
open AddMonoidAlgebra

-- Increase both degrees together. At the last step there are no larger Koszul faces.
private lemma chase (t : Fin d → AddMonoidAlgebra K M)
    (h : ∀ a : Fin P.C.t, ∃ n : ℕ, 0 < n ∧
      (single (⟨P.rInt a,P.rInt_mem a⟩ : M) (1 : K)) ^ n ∈ Ideal.span (Set.range t))
    (p : ℕ) (hp : 1 ≤ p) (f : Faces d → CechMod K P p)
    (hf : ∀ I : Faces d, I.card + 1 = p → bd t f I = 0)
    (hz : ∀ I, cechDiff K P p (f I) = 0) :
    ∃ g : Faces d → CechMod K P p, (∀ I : Faces d, I.card = p → bd t g I = f I) ∧
      ∀ I, cechDiff K P p (g I) = 0 := by
  by_cases hd : d < p
  · refine ⟨0,fun I hi => ?_,fun I => map_zero _⟩
    have := card_le_univ I
    simp at this
    omega
  obtain ⟨c,hc⟩ := cech_unit_span K P p hp t h
  obtain ⟨g,hg⟩ := solve t c hc p f hf
  by_cases he : d = p
  · refine ⟨0,fun I hi => ?_,fun I => map_zero _⟩
    rw [← hg I hi]
    apply bd_eq t _ I hi
    intro J hj
    have := card_le_univ J
    simp at this
    omega
  obtain ⟨k,hk,hz'⟩ := chase t h (p+1) (by omega) (cechDiff K P p ∘ g)
    (fun I hi => by rw [← natural,hg I (Nat.succ.inj hi),hz])
    (fun I => cechDiff_comp K P p _)
  have lift (I : Faces d) : ∃ x, cechDiff K P p x = if I.card = p+2 then k I else 0 := by
    split
    next hi =>
      have := card_le_univ I
      simp at this
      exact cech_exact_pos K P p (by omega) _ (hz' I)
    exact ⟨0,map_zero _⟩
  choose l hl using lift
  let w := fun I : Faces d => if I.card = p+1 then g I - bd t l I else 0
  refine ⟨w,fun I hi => ?_,fun I => ?_⟩
  · have ew : bd t w I = bd t (fun J => g J - bd t l J) I :=
      bd_eq t (fun J hj => if_pos hj) I hi
    rw [ew,← hg I hi]
    conv_rhs => rw [← sub_zero (bd t g I),← square t l I]
    unfold bd
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by split <;> simp [*,smul_sub]
  · unfold w
    split
    next hi =>
      rw [map_sub,natural,bd_eq t (f := cechDiff K P p ∘ l) (g := k) (fun J hj => (hl J).trans (if_pos hj)) I hi,
        hk I hi,Function.comp_apply,sub_self]
    exact map_zero _
termination_by d + 1 - p

-- Every relation on the parameters is a Koszul boundary.
private theorem syzygy (hd : 2 ≤ d) (t : Fin d → AddMonoidAlgebra K M)
    (h : ∀ a : Fin P.C.t, ∃ n : ℕ, 0 < n ∧
      (single (⟨P.rInt a,P.rInt_mem a⟩ : M) (1 : K)) ^ n ∈ Ideal.span (Set.range t))
    (v : Fin d → AddMonoidAlgebra K M) (hv : ∑ i, t i * v i = 0) :
    ∃ g : Faces d → AddMonoidAlgebra K M, ∀ i, bd t g {i} = v i := by
  let e := (cechModZeroEquiv K P).symm
  let a := (cechDiff K P 0).comp e.toLinearMap
  have inj := (cech_exact_zero K P (by omega)).comp e.injective
  let f : Faces d → AddMonoidAlgebra K M := fun I => ∑ i ∈ I, v i
  have z : bd t f ∅ = 0 := by simpa [bd,f,sg] using hv
  obtain ⟨g,hg,hz⟩ := chase K P t h 1 le_rfl (a ∘ f)
    (by
      intro I hi
      have he : I = ∅ := card_eq_zero.mp (by omega)
      rw [he,← natural,z,map_zero])
    (fun I => cechDiff_comp K P 0 _)
  choose l hl using fun I => cech_exact_pos K P 0 hd (g I) (hz I)
  let w := e.symm ∘ l
  have ew : a ∘ w = g := funext fun I => by
    change cechDiff K P 0 (e (e.symm (l I))) = _
    rw [LinearEquiv.apply_symm_apply,hl]
  refine ⟨w,fun i => ?_⟩
  apply (show Function.Injective a from inj)
  rw [natural,ew,hg _ (card_singleton _)]
  simp [f]

section
open MvPolynomial
variable {B : Type u} [CommRing B] [Algebra K B] {ι : Type} [Fintype ι]

private lemma splitPoly (p : MvPolynomial (Fin d) K) :
    p - C (constantCoeff p) ∈ Ideal.span (Set.range X : Set (MvPolynomial (Fin d) K)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    rw [map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

omit [Algebra K B] [Fintype ι] in
-- Repeated divisibility by the variable ideal forces each coefficient to vanish.
private lemma separated (E : (ι → MvPolynomial (Fin d) K) → B)
    (div : ∀ f, E f = 0 → ∃ g : Fin d → ι → MvPolynomial (Fin d) K,
      (∀ i, E (g i) = 0) ∧ ∀ j, f j = ∑ i, X i * g i j) :
    ∀ f, E f = 0 → ∀ j, f j = 0 := by
  suffices ∀ m : Fin d →₀ ℕ, ∀ f, E f = 0 → ∀ j, coeff m (f j) = 0 by
    intro f hf j
    ext m
    rw [this m f hf,MvPolynomial.coeff_zero]
  intro m
  induction m using WellFounded.induction (measure (fun a : Fin d →₀ ℕ => a.degree)).wf with
  | h m ih =>
    intro f hf j
    obtain ⟨g,hg,e⟩ := div f hf
    rw [e,MvPolynomial.coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_X_mul']
    split
    next hi =>
      apply ih _ _ _ (hg i)
      change (m - Finsupp.single i 1).degree < m.degree
      have l : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      have z := congrArg Finsupp.degree (tsub_add_cancel_of_le l)
      rw [map_add,Finsupp.degree_single] at z
      omega
    rfl

-- Lift a Koszul boundary to the polynomial module to divide a relation by the variables.
private theorem independence (t : Fin d → B)
    (sy : ∀ v : Fin d → B, ∑ i, t i * v i = 0 →
      ∃ g : Faces d → B, ∀ i, bd t g {i} = v i)
    (e : ι → B) (li : LinearIndependent K (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t)) ∘ e))
    (sp : ∀ y : B, ∃ f : ι → MvPolynomial (Fin d) K, ∑ j, aeval t (f j) * e j = y) :
    ∀ f : ι → MvPolynomial (Fin d) K, ∑ j, aeval t (f j) * e j = 0 → ∀ j, f j = 0 := by
  classical
  let A := MvPolynomial (Fin d) K
  let E := fun f : ι → A => ∑ j, aeval t (f j) * e j
  let I := Ideal.span (Set.range t)
  let q := Ideal.Quotient.mkₐ K I
  have qt (i) : q (t i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self _))
  have qc (p : MvPolynomial (Fin d) K) : q (aeval t p) = algebraMap K _ (constantCoeff p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [q]
    | add p r hp hr => rw [map_add,map_add,hp,hr,map_add,map_add]
    | mul_X p i _ => simp [qt]
  apply separated K E
  intro f hf
  have z : ∀ j, constantCoeff (f j) = 0 := by
    apply (Fintype.linearIndependent_iff.mp li)
    have h := congrArg q hf
    unfold E at h
    simpa only [map_sum,map_mul,qc,map_zero,Function.comp_apply,Algebra.smul_def] using h
  choose a ha using fun j => Ideal.mem_span_range_iff_exists_fun.mp (splitPoly K (f j))
  have fa (j) : f j = ∑ i, X i * a j i := by
    simpa only [z,map_zero,sub_zero,mul_comm] using (ha j).symm
  let b := fun i j => a j i
  have hE (l : Fin d → ι → A) : E (fun j => ∑ i, X i * l i j) =
      ∑ i, t i * E (l i) := by
    unfold E
    simp only [map_sum,map_mul,aeval_X,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have hb : ∑ i, t i * E (b i) = 0 := by
    rw [← hE,← show f = fun j => ∑ i, X i * b i j from funext fa,hf]
  obtain ⟨g,hg⟩ := sy _ hb
  choose w hw using fun J => sp (g J)
  let x : Fin d → A := X
  have eval (J : Faces d) : E (bd x w J) = bd t g J := by
    unfold E bd
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
      map_sum,apply_ite (aeval t),map_zero,map_mul,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J
    · simp [hi]
    simp only [hi,if_false,← hw (insert i J),mul_sum,x,aeval_X,sg,map_pow,map_neg,map_one,
      mul_assoc]
  refine ⟨fun i => b i - bd x w {i},fun i => ?_,fun j => ?_⟩
  · change E (b i - bd x w {i}) = 0
    have sub (a c : ι → A) : E (a-c) = E a - E c := by
      simp only [E,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
    rw [sub,eval,hg,sub_self]
  · have hh := congrFun (square x w ∅) j
    change (∑ i, if i ∈ (∅ : Faces d) then 0 else
      (sg A ∅ i * x i) • bd x w (insert i ∅)) j = _ at hh
    simp only [Finset.sum_apply,notMem_empty,if_false,sg,filter_empty,card_empty,pow_zero,one_mul,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply,x] at hh
    change ∑ i, X i * bd x w {i} j = 0 at hh
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,hh,sub_zero]
    exact fa j

end


private def space (s : Set (Fin P.C.s)) : Submodule ℚ (V d) :=
  ⨅ j ∈ s, LinearMap.ker (P.C.σ j)

-- The linear span of the smallest face containing the lattice point.
private def face (x : M) := space P {j | P.C.σ j (ConeFarkas.cast x.val) = 0}

private lemma face_mem (x : M) (y : V d) :
    y ∈ face P x ↔ ∀ j, P.C.σ j (ConeFarkas.cast x.val) = 0 → P.C.σ j y = 0 := by
  simp [face,space,Submodule.mem_iInf]

private lemma face_add (x y : M) : face P x ≤ face P (x+y) := by
  intro z hz
  rw [face_mem] at hz ⊢
  intro j hj
  change P.C.σ j (ConeFarkas.cast (x.val + y.val)) = 0 at hj
  rw [map_add,map_add] at hj
  exact hz j (by linarith [(P.mem _).mp x.property j,(P.mem _).mp y.property j])

private lemma divides (x y : M) (h : face P x ≤ face P y) :
    ∃ n : ℕ, single x (1 : K) ∣ single y (1 : K) ^ n := by
  let a := fun j => P.C.σ j (ConeFarkas.cast x.val)
  let b := fun j => P.C.σ j (ConeFarkas.cast y.val)
  choose m hm using fun j => exists_nat_gt (a j / b j)
  let n := univ.sup m
  have hn : n • y.val - x.val ∈ M := by
    rw [P.mem]
    intro j
    rw [map_sub,map_nsmul,map_sub,map_nsmul,nsmul_eq_mul,sub_nonneg]
    change a j ≤ (n : ℚ) * b j
    rcases ((P.mem _).mp y.property j).eq_or_lt with e|e
    · have z : a j = 0 := (face_mem P y _).mp
        (h ((face_mem P x _).mpr fun _ H => H)) j e.symm
      rw [z,show b j = 0 from e.symm,mul_zero]
    have l : (m j : ℚ) ≤ n := by exact_mod_cast (le_sup (f := m) (mem_univ j))
    exact ((div_lt_iff₀ e).mp (hm j)).le.trans (mul_le_mul_of_nonneg_right l e.le)
  refine ⟨n,single (⟨_,hn⟩ : M) 1,?_⟩
  rw [single_pow,one_pow,single_mul_single,one_mul]
  congr 1
  exact Subtype.ext (by change n • y.val = x.val + (n • y.val - x.val); abel)

private def wt (w : M →+ ℕ) : AddMonoidAlgebra K M →ₐ[K] Polynomial (AddMonoidAlgebra K M) :=
  lift K _ M {
    toFun := fun x => Polynomial.C (single x.toAdd 1) * Polynomial.X ^ w x.toAdd
    map_one' := by simp [show single (0 : M) (1 : K) = 1 from rfl]
    map_mul' := by
      intro x y
      simp only [toAdd_mul,map_add,pow_add]
      rw [mul_mul_mul_comm (Polynomial.C _) (Polynomial.X ^ _) (Polynomial.C _),
        ← map_mul,single_mul_single,one_mul] }

private lemma wt_single (w : M →+ ℕ) (x : M) :
    wt K w (single x 1) = Polynomial.C (single x 1) * Polynomial.X ^ w x := by
  rw [wt,lift_single,one_smul]
  rfl

-- Pick one monomial per nonzero face, equalize their weights, and sum by dimension.
-- Outside a prime, a face of maximal dimension is unique since faces grow under addition.
private theorem parameters (P : Presentation M) :
    ∃ (w : M →+ ℕ) (D : ℕ) (t : Fin d → AddMonoidAlgebra K M), 0 < D ∧
      (∀ i, wt K w (t i) = Polynomial.C (t i) * Polynomial.X ^ D) ∧
      ∀ x : M, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ single x (1 : K) ^ n ∈ Ideal.span (Set.range t) := by
  classical
  obtain ⟨deg,hdeg⟩ := exists_pos_grading P
  have nn (x : M) : 0 ≤ deg x.val := by
    by_cases h : x.val = 0
    · simp [h]
    exact (hdeg _ x.property h).le
  let w : M →+ ℕ := {
    toFun := fun x => (deg x.val).toNat
    map_zero' := by simp
    map_add' := by
      intro x y
      change (deg (x.val+y.val)).toNat = _
      rw [map_add,Int.toNat_add (nn x) (nn y)] }
  let S := Set.range (fun x : {x : M // x ≠ 0} => face P x.val)
  have fs : S.Finite := (Set.finite_range (space P)).subset (by
    rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  let := fs.fintype
  choose r hr using fun s : S => s.property
  have er (s : S) : face P (r s).val = s.val := hr s
  have pos (s : S) : 0 < w (r s).val :=
    by change 0 < (deg (r s).val.val).toNat; have := hdeg _ (r s).val.property (fun e => (r s).property (Subtype.ext e)); omega
  let D := ∏ s : S, w (r s).val
  have dp : 0 < D := prod_pos fun s _ => pos s
  choose n hn using fun s : S => dvd_prod_of_mem (fun j => w (r j).val) (mem_univ s)
  have np (s : S) : 0 < n s := Nat.pos_of_ne_zero fun e => by
    have := hn s
    rw [e,mul_zero] at this
    exact dp.ne' this
  let X := fun s : S => single (r s).val (1 : K) ^ n s
  let rk := fun s : S => Module.finrank ℚ s.val
  let T := fun i : Fin d => univ.filter fun s => rk s = i.val + 1
  let t := fun i => ∑ s ∈ T i, X s
  refine ⟨w,D,t,dp,fun i => ?_,fun x hx => ?_⟩
  · unfold t
    rw [map_sum,map_sum,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    unfold X
    rw [map_pow,wt_single,mul_pow,← pow_mul,map_pow,show D = _ from hn s]
  suffices single x (1 : K) ∈ (Ideal.span (Set.range t)).radical by
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp this
    exact ⟨m+1,Nat.succ_pos _,by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hm⟩
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro Q ⟨hle,hQ⟩
  by_contra h
  have outside (a b : M) (hab : face P a ≤ face P b) (hb : single b (1 : K) ∉ Q) :
      single a (1 : K) ∉ Q := by
    obtain ⟨m,c,hc⟩ := divides K P a b hab
    intro ha
    exact hb (hQ.mem_of_pow_mem m (by rw [hc]; exact Ideal.mul_mem_right _ _ ha))
  let U := univ.filter fun s : S => single (r s).val (1 : K) ∉ Q
  have u : U.Nonempty := by
    let s : S := ⟨face P x,⟨⟨x,hx⟩,rfl⟩⟩
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,outside _ x (er s).le h⟩⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image U rk u
  have rp : 0 < rk s := by
    have nz : ConeFarkas.cast (r s).val.val ≠ 0 := by
      intro e
      apply (r s).property
      ext i
      exact Int.cast_injective (α := ℚ) (by change _ = ((0 : ℤ) : ℚ); rw [Int.cast_zero]; exact congrFun e i)
    rw [show rk s = Module.finrank ℚ (face P (r s).val) by rw [er]]
    exact Module.finrank_pos_iff.mpr ⟨⟨_,(face_mem P _ _).mpr fun _ H => H⟩,0,
      fun e => nz (congrArg Subtype.val e)⟩
  have ru : rk s ≤ d := by simpa [V,rk] using s.val.finrank_le
  let i : Fin d := ⟨rk s - 1,by omega⟩
  have hi : rk s = i.val + 1 := by simp [i,Nat.sub_add_cancel rp]
  have hs' := (mem_filter.mp hs).2
  apply hs'
  apply hQ.mem_of_pow_mem (n s)
  change X s ∈ Q
  have ht := hle (Ideal.subset_span (Set.mem_range_self i))
  rw [show t i = _ from (add_sum_erase (T i) X (mem_filter.mpr ⟨mem_univ _,hi⟩)).symm] at ht
  refine (Q.add_mem_iff_left ?_).mp ht
  apply Q.sum_mem
  intro b hb
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  by_contra hnot
  have out : single (r b).val (1 : K) ∉ Q := fun e => hnot (Q.pow_mem_of_mem e (n b) (np b))
  let y := (r s).val + (r b).val
  have yo : single y (1 : K) ∉ Q := by
    rw [show single y (1 : K) = single (r s).val 1 * single (r b).val 1 by
      rw [single_mul_single,one_mul]]
    exact hQ.mul_notMem hs' out
  have yn : y ≠ 0 := fun e => by
    have z := congrArg w e
    unfold y at z
    rw [map_add,map_zero] at z
    have := pos s
    omega
  let a : S := ⟨face P y,⟨⟨y,yn⟩,rfl⟩⟩
  have le := hm a (mem_filter.mpr ⟨mem_univ _,outside _ y (er a).le yo⟩)
  have sa : s.val ≤ a.val := (er s).ge.trans (face_add P _ _)
  have ba : b.val ≤ a.val := (er b).ge.trans (by
    change _ ≤ face P ((r s).val + (r b).val)
    rw [add_comm]; exact face_add P _ _)
  exact hne (Subtype.ext ((Submodule.eq_of_le_of_finrank_le ba
    (le.trans (hi.trans (mem_filter.mp hb).2.symm).le)).trans
      (Submodule.eq_of_le_of_finrank_le sa le).symm))

private lemma finiteQuot (fg : M.FG) (I : Ideal (AddMonoidAlgebra K M))
    (h : ∀ x : M, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ single x (1 : K) ^ n ∈ I) :
    Module.Finite K (AddMonoidAlgebra K M ⧸ I) := by
  have := (AddMonoid.fg_iff_addSubmonoid_fg M).mpr fg
  have : Algebra.IsIntegral K (AddMonoidAlgebra K M ⧸ I) := by
    constructor
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsIntegral K (Ideal.Quotient.mkₐ K I f)
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      change IsIntegral K (Ideal.Quotient.mk I (single m 1))
      by_cases hm : m = 0
      · rw [hm,show single (0 : M) (1 : K) = 1 from rfl,map_one]
        exact isIntegral_one
      obtain ⟨n,hn,he⟩ := h m hm
      apply IsIntegral.of_pow hn
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr he]
      exact isIntegral_zero
    | add x y hx hy => rw [map_add]; exact hx.add hy
    | smul r x hx => rw [map_smul]; exact hx.smul r
  exact Algebra.IsIntegral.finite

-- Extract coefficients of the weight polynomial to reduce the degree by D.
private lemma spanning (w : M →+ ℕ) (D : ℕ) (dp : 0 < D)
    (t : Fin d → AddMonoidAlgebra K M)
    (ht : ∀ i, wt K w (t i) = Polynomial.C (t i) * Polynomial.X ^ D)
    {ι : Type} [Fintype ι] (a : ι → M)
    (hs : ∀ x : M, ∃ c : ι → K, single x (1 : K) - ∑ j, c j • single (a j) 1 ∈
      Ideal.span (Set.range t))
    (U : Submodule K (AddMonoidAlgebra K M)) (hu : ∀ j, single (a j) 1 ∈ U)
    (hm : ∀ i y, y ∈ U → y * t i ∈ U) : ∀ y, y ∈ U := by
  have all (n : ℕ) (y : AddMonoidAlgebra K M) : (wt K w y).coeff n ∈ U := by
    induction n using Nat.strong_induction_on generalizing y with
    | h n ih =>
      induction y using AddMonoidAlgebra.induction_on with
      | add x y hx hy => rw [map_add,Polynomial.coeff_add]; exact U.add_mem hx hy
      | smul r x hx => rw [map_smul,Polynomial.coeff_smul]; exact U.smul_mem r hx
      | of m =>
        change (wt K w (single m 1)).coeff n ∈ U
        obtain ⟨c,hc⟩ := hs m
        obtain ⟨f,hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
        rw [← sub_add_cancel (single m (1 : K)) (∑ j, c j • single (a j) 1),← hf,
          map_add,Polynomial.coeff_add,map_sum,map_sum,Polynomial.finsetSum_coeff,
          Polynomial.finsetSum_coeff]
        apply U.add_mem
        · apply U.sum_mem
          intro i _
          rw [map_mul,ht,← mul_assoc,Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_C]
          split
          next l => exact hm i _ (ih _ (by omega) _)
          exact U.zero_mem
        apply U.sum_mem
        intro j _
        rw [map_smul,Polynomial.coeff_smul,wt_single,Polynomial.coeff_C_mul_X_pow]
        apply U.smul_mem
        split
        · exact hu j
        exact U.zero_mem
  intro y
  induction y using AddMonoidAlgebra.induction_on with
  | of m => simpa [wt_single,Polynomial.coeff_C_mul_X_pow] using all (w m) (single m 1)
  | add x y hx hy => exact U.add_mem hx hy
  | smul r x hx => exact U.smul_mem r hx

theorem lattice {ι : Type} [Fintype ι] [Nontrivial ι]
    (N : Submonoid (ι → Multiplicative ℤ)) (fg : N.FG)
    (gen : Subgroup.closure (N : Set (ι → Multiplicative ℤ)) = ⊤)
    (sat : ∀ x n, 0 < n → x ^ (n : ℕ) ∈ N → x ∈ N)
    (sharp : ∀ x ∈ N, x⁻¹ ∈ N → x = 1) :
    ∃ (d : ℕ) (M : AddSubmonoid (Z d)), 2 ≤ d ∧ M.FG ∧ Nonempty (Presentation M) ∧
      Nonempty (Multiplicative M ≃* N) := by
  let d := Fintype.card ι
  have hd : 2 ≤ d := Fintype.one_lt_card
  let b := Fintype.equivFin ι
  let e : Additive (ι → Multiplicative ℤ) ≃+ Z d := {
    toFun := fun x j => (x.toMul (b.symm j)).toAdd
    invFun := fun y => Additive.ofMul fun i => Multiplicative.ofAdd (y (b i))
    left_inv := by
      intro x
      apply Additive.toMul.injective
      funext i
      simp
    right_inv := by intro x; funext j; simp
    map_add' := by intros; rfl }
  let T := N.toAddSubmonoid
  let M := T.map e.toAddMonoidHom
  have mf : M.FG := (N.fg_iff_add_fg.mp fg).map _
  have mg : AddSubgroup.closure (M : Set (Z d)) = ⊤ := by
    have g : AddSubgroup.closure (T : Set (Additive (ι → Multiplicative ℤ))) = ⊤ := by
      change AddSubgroup.closure (Additive.toMul ⁻¹' (N : Set (ι → Multiplicative ℤ))) = _
      rw [← Subgroup.toAddSubgroup_closure,gen,map_top]
    unfold M
    rw [AddSubmonoid.coe_map,← AddMonoidHom.map_closure,g,
      AddSubgroup.map_top_of_surjective _ e.surjective]
  have mem (x) : e x ∈ M ↔ x.toMul ∈ N := by
    change e x ∈ T.map e.toAddMonoidHom ↔ x ∈ T
    exact ⟨fun ⟨y,hy,h⟩ => e.injective h ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  have ms : Saturated M := by
    intro x n hn
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← map_nsmul,mem,mem,toMul_nsmul]
    exact sat _ _ hn
  have mu : Sharp M := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← map_neg,mem,mem]
    intro h k
    have hy : y = 0 := Additive.toMul.injective (sharp _ h k)
    rw [hy,map_zero]
  let a : Multiplicative T ≃* N := {
    toFun := fun x => ⟨x.toAdd.val.toMul,x.toAdd.property⟩
    invFun := fun x => Multiplicative.ofAdd ⟨Additive.ofMul x.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  exact ⟨d,M,hd,mf,pointedCone_of_monoid (by omega) M mf mg ms mu,
    ⟨(AddEquiv.toMultiplicative (e.addSubmonoidMap T).symm).trans a⟩⟩

/-- Lift a monomial basis modulo the parameters to a free polynomial basis. -/
theorem normalization (P : Presentation M) (fg : M.FG) (hd : 2 ≤ d) :
    ∃ _ : Algebra (MvPolynomial (Fin d) K) (AddMonoidAlgebra K M),
      Module.Finite (MvPolynomial (Fin d) K) (AddMonoidAlgebra K M) ∧
      Module.Free (MvPolynomial (Fin d) K) (AddMonoidAlgebra K M) := by
  classical
  obtain ⟨w,D,t,dp,ht,h⟩ := parameters K P
  let I := Ideal.span (Set.range t)
  let q := Ideal.Quotient.mkₐ K I
  have := finiteQuot K fg I h
  let v : M → AddMonoidAlgebra K M ⧸ I := fun m => q (single m 1)
  obtain ⟨ι,a,_,hs,li⟩ := exists_linearIndependent' K v
  have := li.finite
  let := Fintype.ofFinite ι
  let e := fun j => single (a j) (1 : K)
  have gen (x : M) : ∃ c : ι → K, single x (1 : K) - ∑ j, c j • e j ∈ I := by
    have mem : v x ∈ Submodule.span K (Set.range (v ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
    refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change q _ = 0
    rw [map_sub,map_sum,sub_eq_zero]
    simp_rw [map_smul]
    exact hc.symm
  let A := MvPolynomial (Fin d) K
  let B := AddMonoidAlgebra K M
  let F : A →ₐ[K] B := MvPolynomial.aeval t
  let : Algebra A B := F.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r => (F.commutes r).symm
  let U := Submodule.span A (Set.range e)
  have span : ∀ y, y ∈ U := by
    apply spanning K w D dp t ht a gen (U.restrictScalars K)
    · exact fun j => Submodule.subset_span (Set.mem_range_self j)
    intro i y hy
    rw [mul_comm]
    have eq : t i = algebraMap A B (MvPolynomial.X i) := (MvPolynomial.aeval_X t i).symm
    rw [eq,← Algebra.smul_def]
    exact U.smul_mem _ hy
  have sp (y : B) : ∃ f : ι → A, ∑ j, F (f j) * e j = y := by
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (span y)
    simp_rw [Algebra.smul_def] at hf
    exact ⟨f,hf⟩
  have sy := syzygy K P hd t (fun i => h _ (fun he => P.rInt_ne_zero i
    (congrArg Subtype.val he)))
  have ind : LinearIndependent A e := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    simp_rw [Algebra.smul_def] at hf
    exact independence K t sy e li sp f hf
  let b := Module.Basis.mk ind (fun y _ => span y)
  exact ⟨inferInstance,Module.Finite.of_basis b,Module.Free.of_basis b⟩

end
end FieldCase

theorem OMA.solution : type_of% @OMA.S_mo_167385.main := by
  apply Mo167385.reduce_to_sharp_field
  intro K _ ι _ _ N fg gen sat sharp
  obtain ⟨d,M,hd,mf,⟨P⟩,⟨e⟩⟩ := FieldCase.lattice N fg gen sat sharp
  obtain ⟨alg,fin,free⟩ := FieldCase.normalization K P mf hd
  apply Mo167385.cm_equiv ((AddMonoidAlgebra.toMultiplicative K M).trans
    (MonoidAlgebra.mapDomainRingEquiv K e))
  exact Mo167385.cm_finite_flat (Mo167385.cm_mvPolynomial
    (Mo167385.cm_dim_one (R := K)) (Fin d))
