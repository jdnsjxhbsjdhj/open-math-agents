import OMAStatements.S_mo_97704

namespace OMA.S_mo_97704

open Polynomial

lemma ext_hom {B A Ω : Type} [CommRing B] [CommRing A] [Algebra B A] [Algebra.IsIntegral B A]
    (hinj : Function.Injective (algebraMap B A)) [Field Ω] [IsAlgClosed Ω] (β : B →+* Ω) :
    ∃ y : A →+* Ω, y.comp (algebraMap B A) = β := by
  have hP : (RingHom.ker β).IsPrime := RingHom.ker_isPrime β
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker β)
    (⊥ : Ideal A) (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le)
  let j : B ⧸ RingHom.ker β →+* A ⧸ Q := Ideal.quotientMap Q (algebraMap B A) hQP.ge
  let i : B ⧸ RingHom.ker β →+* Ω := Ideal.Quotient.lift (RingHom.ker β) β (fun a h => h)
  letI : Algebra (B ⧸ RingHom.ker β) (A ⧸ Q) := j.toAlgebra
  letI : Algebra (B ⧸ RingHom.ker β) Ω := i.toAlgebra
  have hj : Function.Injective (algebraMap (B ⧸ RingHom.ker β) (A ⧸ Q)) :=
    Ideal.quotientMap_injective' hQP.le
  have hi : Function.Injective (algebraMap (B ⧸ RingHom.ker β) Ω) :=
    RingHom.kerLift_injective β
  haveI : IsDomain (B ⧸ RingHom.ker β) := Ideal.Quotient.isDomain _
  haveI : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree (B ⧸ RingHom.ker β) (A ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  haveI : Module.IsTorsionFree (B ⧸ RingHom.ker β) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  haveI : Algebra.IsIntegral (B ⧸ RingHom.ker β) (A ⧸ Q) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨p, hp, h0⟩ := Algebra.IsIntegral.isIntegral (R := B) a
    refine ⟨p.map (Ideal.Quotient.mk _), hp.map _, ?_⟩
    rw [eval₂_map]
    have h := hom_eval₂ p (algebraMap B A) (Ideal.Quotient.mk Q) a
    rw [h0, map_zero] at h
    exact h.symm
  let l : (A ⧸ Q) →ₐ[B ⧸ RingHom.ker β] Ω := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun b => ?_⟩
  exact l.commutes (Ideal.Quotient.mk _ b)

theorem partOne (R A : Type) [CommRing R] [IsReduced R] [CommRing A] [Algebra R A] :
    (Function.Injective (algebraMap R A) ∧ Module.Finite R A) ↔
      (Algebra.FiniteType R A ∧
        Function.Surjective (PrimeSpectrum.comap (algebraMap R A)) ∧
        IsClosedMap (PrimeSpectrum.comap (mapRingHom (algebraMap R A)))) := by
  constructor
  · rintro ⟨hinj, hfin⟩
    have hint : (algebraMap R A).IsIntegral := fun a => Algebra.IsIntegral.isIntegral a
    refine ⟨inferInstance, hint.comap_surjective hinj, ?_⟩
    apply PrimeSpectrum.isClosedMap_comap_of_isIntegral
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      refine RingHom.IsIntegralElem.mul _ ?_ ?_
      · obtain ⟨p, hp, h0⟩ := hint a
        refine ⟨p.map C, hp.map _, ?_⟩
        rw [eval₂_map]
        have h := hom_eval₂ p (algebraMap R A) (C : A →+* A[X]) a
        rw [h0, map_zero] at h
        rw [h]
        congr 1
        exact RingHom.ext fun r => by simp
      · have h := RingHom.isIntegralElem_map (mapRingHom (algebraMap R A)) (x := (X ^ n : R[X]))
        simpa using h
  · rintro ⟨hft, hsurj, hcl⟩
    have hint := PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom _ hcl
    haveI : Algebra.IsIntegral R A := ⟨hint⟩
    refine ⟨?_, Algebra.IsIntegral.finite⟩
    have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R A)).mp
      hsurj.denseRange
    rw [nilradical_eq_zero] at h
    exact (RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp h)

lemma clear {R : Type} [CommRing R] [IsDomain R] (p : (FractionRing R)[X]) :
    ∃ b : R, b ≠ 0 ∧ ∃ P : R[X], P.map (algebraMap R (FractionRing R)) =
      C (algebraMap R (FractionRing R) b) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨b, nonZeroDivisors.ne_zero hb, _, h.trans ?_⟩
  rw [← algebraMap_smul (FractionRing R) b p, smul_eq_C_mul]

lemma fibre_eval {R A Ω : Type} [CommRing R] [CommRing A] [Algebra R A] [Field Ω]
    {x : R →+* Ω} (y : Fibre A x) (a : A) (P : R[X]) :
    y.1 (aeval a P) = eval₂ x (y.1 a) P := by
  rw [aeval_def, hom_eval₂, y.2]

lemma fibre_finite {R A Ω : Type} [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Field Ω] (x : R →+* Ω) : Finite (Fibre A x) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := A)
  have hint : ∀ a : A, IsIntegral R a := fun a => Algebra.IsIntegral.isIntegral a
  have hroot : ∀ (y : Fibre A x) (a : A), y.1 a ∈ ((minpoly R a).map x).roots.toFinset := by
    intro y a
    rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic (hint a)).map x).ne_zero, IsRoot.def,
      eval_map, ← fibre_eval, minpoly.aeval, map_zero]
  let e : Fibre A x → ((a : S) → {β // β ∈ ((minpoly R (a : A)).map x).roots.toFinset}) :=
    fun y a => ⟨y.1 a, hroot y a⟩
  refine Finite.of_injective e fun y z h => Subtype.ext (RingHom.ext fun a => ?_)
  have ha : a ∈ Submodule.span R (S : Set A) := by rw [hS]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact congrArg Subtype.val (congrFun h ⟨a, ha⟩)
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha =>
    rw [Algebra.smul_def, map_mul, map_mul, ha]
    congr 1
    exact (RingHom.congr_fun y.2 r).trans (RingHom.congr_fun z.2 r).symm

theorem sheets (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A]
    [Algebra R A] (hinj : Function.Injective (algebraMap R A)) [Module.Finite R A] :
    ∃ g : R, g ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : R →+* Ω),
      x g ≠ 0 → Nat.card (Fibre A x) = Module.finrank R A := by
  classical
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  haveI : Algebra.IsIntegral R A := inferInstance
  letI : Algebra (FractionRing R) (FractionRing A) := FractionRing.liftAlgebra R (FractionRing A)
  haveI : IsScalarTower R (FractionRing R) (FractionRing A) :=
    FractionRing.isScalarTower_liftAlgebra R (FractionRing A)
  haveI : Module.Finite (FractionRing R) (FractionRing A) :=
    Module.Finite.of_isLocalizedModule (nonZeroDivisors R) (Rₚ := FractionRing R)
      (IsScalarTower.toAlgHom R A (FractionRing A)).toLinearMap
  have hiK : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hiL : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective _ _
  haveI : CharZero (FractionRing R) := charZero_of_injective_algebraMap hiK
  -- a primitive element in A
  obtain ⟨y, htop⟩ : ∃ y : A, IntermediateField.adjoin (FractionRing R)
      {algebraMap A (FractionRing A) y} = ⊤ := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing R) (FractionRing A)
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) α
    obtain ⟨r, hr, c, hc⟩ :=
      (Algebra.IsAlgebraic.isAlgebraic (R := R) b).exists_nonzero_dvd hb
    refine ⟨a * c, ?_⟩
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hb0 : algebraMap A (FractionRing A) b ≠ 0 :=
      (map_ne_zero_iff _ hiL).mpr (nonZeroDivisors.ne_zero hb)
    have hr0 : algebraMap (FractionRing R) (FractionRing A) (algebraMap R (FractionRing R) r)
        = algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) c := by
      rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing A),
        IsScalarTower.algebraMap_apply R A (FractionRing A), hc, map_mul]
    have hr1 : algebraMap (FractionRing R) (FractionRing A) (algebraMap R (FractionRing R) r)
        ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap (FractionRing R) (FractionRing A)).injective,
        map_ne_zero_iff _ hiK]
      exact hr
    have e : α = algebraMap A (FractionRing A) (a * c) /
        algebraMap (FractionRing R) (FractionRing A) (algebraMap R (FractionRing R) r) := by
      rw [eq_div_iff hr1, hr0, ← hab, map_mul]
      field_simp
    rw [e]
    exact div_mem (IntermediateField.mem_adjoin_simple_self _ _)
      (IntermediateField.algebraMap_mem _ _)
  set Y := algebraMap A (FractionRing A) y with hY
  have hYint : IsIntegral (FractionRing R) Y := Algebra.IsIntegral.isIntegral Y
  set f := minpoly (FractionRing R) Y with hf
  have hfn : f.natDegree = Module.finrank R A := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq (FractionRing R) Y).mp htop]
    exact IsFractionRing.finrank_eq R (FractionRing R) A (FractionRing A)
  have key : ∀ (P : R[X]) (p : (FractionRing R)[X]) (c : R),
      P.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) c) * p →
      algebraMap A (FractionRing A) (aeval y P) =
        algebraMap A (FractionRing A) (algebraMap R A c) * aeval Y p := by
    intro P p c h
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap (FractionRing R), h, map_mul, aeval_C,
      ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing A),
      ← IsScalarTower.algebraMap_apply R A (FractionRing A)]
  obtain ⟨b, hb, F, hF⟩ := clear f
  have hbK : algebraMap R (FractionRing R) b ≠ 0 := (map_ne_zero_iff _ hiK).mpr hb
  have hFy : aeval y F = 0 := by
    apply hiL
    rw [key F f b hF, minpoly.aeval, mul_zero, map_zero]
  have hFn : F.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective hiK F, hF, natDegree_C_mul hbK]
  have hFl : F.leadingCoeff = b := by
    apply hiK
    rw [← leadingCoeff_map_of_injective hiK, hF, leadingCoeff_mul, leadingCoeff_C,
      (minpoly.monic hYint).leadingCoeff, mul_one]
  have hsep : f.Separable := Algebra.IsSeparable.isSeparable (FractionRing R) Y
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨bu, hbu, U, hU⟩ := clear u
  obtain ⟨bv, hbv, V, hV⟩ := clear v
  have hid : C bv * U * F + C bu * V * derivative F = C (bu * bv * b) := by
    apply Polynomial.map_injective _ hiK
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hU, hV, ← derivative_map, hF,
      derivative_C_mul, map_mul]
    linear_combination (C (algebraMap R (FractionRing R) bu) *
      C (algebraMap R (FractionRing R) bv) * C (algebraMap R (FractionRing R) b)) * huv
  have hgen : ∀ a : A, ∃ c : R, c ≠ 0 ∧ ∃ P : R[X], aeval y P = algebraMap R A c * a := by
    intro a
    have h1 := (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (hYint.isAlgebraic)).mp htop
    have h2 : algebraMap A (FractionRing A) a ∈ Algebra.adjoin (FractionRing R) {Y} := by
      rw [h1]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨p, hp⟩ := h2
    obtain ⟨c, hc, P, hP⟩ := clear p
    refine ⟨c, hc, P, hiL ?_⟩
    rw [key P p c hP, map_mul]
    congr 1
  choose c hc P hP using hgen
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := A)
  refine ⟨(bu * bv * b) * ∏ a ∈ S, c a,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hbu hbv) hb)
      (Finset.prod_ne_zero_iff.mpr fun a _ => hc a), ?_⟩
  intro Ω _ _ x hx
  rw [map_mul, map_prod] at hx
  have hx1 : x (bu * bv * b) ≠ 0 := left_ne_zero_of_mul hx
  have hx2 : ∀ a ∈ S, x (c a) ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  have hxb : x b ≠ 0 := by
    rw [map_mul] at hx1; exact right_ne_zero_of_mul hx1
  have hFxn : (F.map x).natDegree = f.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero x (by rw [hFl]; exact hxb), hFn]
  have hfpos : 0 < f.natDegree := minpoly.natDegree_pos hYint
  have hFx0 : F.map x ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hFxn; omega
  have hFxs : (F.map x).Separable := by
    have h := congrArg (Polynomial.map x) hid
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h
    refine ⟨C (x (bu * bv * b))⁻¹ * (C (x bv) * U.map x),
      C (x (bu * bv * b))⁻¹ * (C (x bu) * V.map x), ?_⟩
    have h1 : C (x (bu * bv * b))⁻¹ * C (x (bu * bv * b)) = (1 : Polynomial Ω) := by
      rw [← C_mul, inv_mul_cancel₀ hx1, C_1]
    rw [derivative_map]
    linear_combination C (x (bu * bv * b))⁻¹ * h + h1
  have hroot : ∀ z : Fibre A x, z.1 y ∈ (F.map x).roots.toFinset := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hFx0, IsRoot.def, eval_map, ← fibre_eval, hFy, map_zero]
  let e : Fibre A x → {β // β ∈ (F.map x).roots.toFinset} := fun z => ⟨z.1 y, hroot z⟩
  have he : Function.Bijective e := by
    constructor
    · intro z w h
      have hzw : z.1 y = w.1 y := congrArg Subtype.val h
      refine Subtype.ext (RingHom.ext fun a => ?_)
      have hr : ∀ r, z.1 (algebraMap R A r) = x r ∧ w.1 (algebraMap R A r) = x r := fun r =>
        ⟨RingHom.congr_fun z.2 r, RingHom.congr_fun w.2 r⟩
      have ha : a ∈ Submodule.span R (S : Set A) := by rw [hS]; trivial
      induction ha using Submodule.span_induction with
      | mem a ha =>
        have h1 := fibre_eval z y (P a)
        have h2 := fibre_eval w y (P a)
        rw [hzw, ← h2, hP, map_mul, map_mul, (hr _).1, (hr _).2] at h1
        exact mul_left_cancel₀ (hx2 a ha) h1
      | zero => rw [map_zero, map_zero]
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | smul r a _ ha => rw [Algebra.smul_def, map_mul, map_mul, ha, (hr r).1, (hr r).2]
    · rintro ⟨β, hβ⟩
      rw [Multiset.mem_toFinset, mem_roots hFx0, IsRoot.def, eval_map] at hβ
      have hker : ∀ (N : ℕ) (G : R[X]), G.natDegree = N → aeval y G = 0 → eval₂ x β G = 0 := by
        intro N
        induction N using Nat.strong_induction_on with
        | _ N ih =>
          intro G hGN hG
          rcases Nat.lt_or_ge G.natDegree F.natDegree with hlt | hge
          · have hG0 : G = 0 := by
              by_contra hne
              have h1 : aeval Y (G.map (algebraMap R (FractionRing R))) = 0 := by
                rw [aeval_map_algebraMap, hY, aeval_algebraMap_apply, hG, map_zero]
              have h2 : f.natDegree ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ h1)
                ((Polynomial.map_ne_zero_iff hiK).mpr hne)
              rw [natDegree_map_eq_of_injective hiK] at h2
              omega
            rw [hG0, eval₂_zero]
          · have h1 := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hge (by omega)
            have h2 : aeval y (F.cancelLeads G) = 0 := by
              simp [cancelLeads, hG, hFy]
            have h3 := ih _ (hGN ▸ h1) _ rfl h2
            rw [cancelLeads, Nat.sub_eq_zero_of_le hge, pow_zero, mul_one, eval₂_sub, eval₂_mul,
              eval₂_mul, hβ, mul_zero, sub_zero, eval₂_C, hFl] at h3
            exact (mul_eq_zero.mp h3).resolve_left hxb
      let q : R[X] →ₐ[R] A := aeval y
      have hqs : Function.Surjective q.rangeRestrict := q.rangeRestrict_surjective
      have hk : RingHom.ker q.rangeRestrict.toRingHom ≤ RingHom.ker (eval₂RingHom x β) := by
        intro G hG
        have h1 : q.rangeRestrict G = 0 := hG
        have h2 : aeval y G = 0 := congrArg Subtype.val h1
        exact hker _ G rfl h2
      let γ : q.range →+* Ω :=
        RingHom.liftOfSurjective q.rangeRestrict.toRingHom hqs ⟨eval₂RingHom x β, hk⟩
      have hγ : ∀ G, γ (q.rangeRestrict G) = eval₂ x β G := fun G =>
        RingHom.liftOfSurjective_comp_apply q.rangeRestrict.toRingHom hqs
          ⟨eval₂RingHom x β, hk⟩ G
      haveI : Algebra.IsIntegral q.range A := Algebra.IsIntegral.tower_top (R := R)
      obtain ⟨z, hz⟩ := ext_hom (B := q.range) (A := A) Subtype.val_injective γ
      have hz' : ∀ G, z (aeval y G) = eval₂ x β G := fun G => by
        rw [← hγ, ← hz]; rfl
      refine ⟨⟨z, RingHom.ext fun r => ?_⟩, Subtype.ext ?_⟩
      · have := hz' (C r)
        rwa [aeval_C, eval₂_C] at this
      · have := hz' X
        rwa [aeval_X, eval₂_X] at this
  rw [Nat.card_eq_of_bijective e he, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots hFxs),
    ← (IsAlgClosed.splits (F.map x)).natDegree_eq_card_roots, hFxn, hfn]

end OMA.S_mo_97704

open OMA.S_mo_97704 in
theorem OMA.solution : type_of% @OMA.S_mo_97704.main := by
  refine ⟨fun R A _ _ _ _ => partOne R A, fun R A _ _ _ _ _ _ hinj hfin => ?_⟩
  obtain ⟨g, hg, h⟩ := sheets R A hinj
  refine ⟨g, hg, fun Ω _ _ x => ⟨fibre_finite x, ?_, h Ω x⟩⟩
  haveI : Algebra.IsIntegral R A := inferInstance
  obtain ⟨y, hy⟩ := ext_hom hinj x
  exact ⟨⟨y, hy⟩⟩
