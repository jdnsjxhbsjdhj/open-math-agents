import OMAStatements.S_mo_90011
import Mathlib
universe u
open AlgebraicGeometry CategoryTheory OMA.S_mo_90011
namespace OMA_Helpers

lemma loc_away (S : Type u) [CommRing S] [IsDomain S] (f : S) (h0 : f ≠ 0) (hu : ¬ IsUnit f) :
    ¬ Module.Finite S (Localization.Away f) := by
  intro h
  have : FaithfulSMul S (Localization.Away f) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have h2 : IsUnit (algebraMap S (Localization.Away f) f) := IsLocalization.Away.algebraMap_isUnit f
  exact hu (isUnit_of_map_unit _ _ h2)

lemma part3 (S : Type u) [CommRing S] [IsDomain S] (f : S) (h0 : f ≠ 0) (hu : ¬ IsUnit f) :
    ¬ Module.Finite S (Localization.Away f) ∧
    ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))) := by
  refine ⟨loc_away S f h0 hu, fun h => loc_away S f h0 hu ?_⟩
  have h1 := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨h, inferInstance⟩
  have h2 := (IsFinite.SpecMap_iff _).mp h1
  exact RingHom.finite_algebraMap.mp h2

lemma not_proper_ι (k : Type u) [Field k] : ¬ IsProper (punctA2 k).ι := by
  intro h
  have h1 : IsClosed (Set.range (punctA2 k).ι) := (punctA2 k).ι.isClosedMap.isClosed_range
  rw [Scheme.Opens.range_ι] at h1
  let m : Ideal (poly2 k) := RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := k))
  have hm : m.IsPrime := RingHom.ker_isPrime _
  let o : PrimeSpectrum (poly2 k) := ⟨m, hm⟩
  let g : PrimeSpectrum (poly2 k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hg : (show A2 k from g) ∈ punctA2 k := by
    left
    change ¬ (MvPolynomial.X 0 : poly2 k) ∈ (⊥ : Ideal (poly2 k))
    simp
  have ho : (show A2 k from o) ∈ punctA2 k := by
    have hs : g ⤳ o := (PrimeSpectrum.le_iff_specializes _ _).mp (bot_le (a := m))
    exact hs.mem_closed h1 hg
  rcases ho with h | h
  · exact h (by change MvPolynomial.constantCoeff _ = 0; simp)
  · exact h (by change MvPolynomial.constantCoeff _ = 0; simp)

lemma key (k : Type u) [Field k] (a b : poly2 k) (n m : ℕ)
    (h : a * MvPolynomial.X 1 ^ m = b * MvPolynomial.X 0 ^ n) :
    ∃ r, a = r * MvPolynomial.X 0 ^ n ∧ b = r * MvPolynomial.X 1 ^ m := by
  have hp : Prime (MvPolynomial.X 0 : poly2 k) := MvPolynomial.X_prime
  have hd : ¬ (MvPolynomial.X 0 : poly2 k) ∣ MvPolynomial.X 1 ^ m := by
    intro h
    have := hp.dvd_of_dvd_pow h
    rw [MvPolynomial.X_dvd_X] at this
    simp at this
  have h1 : (MvPolynomial.X 0 : poly2 k) ^ n ∣ a :=
    hp.pow_dvd_of_dvd_mul_right n hd (Dvd.intro_left b h.symm)
  obtain ⟨r, rfl⟩ := h1
  refine ⟨r, mul_comm _ _, ?_⟩
  have h0 : (MvPolynomial.X 0 : poly2 k) ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  apply mul_right_cancel₀ h0
  rw [← h]; ring

lemma key2 (k : Type u) [Field k] (a b : poly2 k) (n m : ℕ)
    (h : (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ m : poly2 k) =
      a * MvPolynomial.X 1 ^ (m+1) + b * MvPolynomial.X 0 ^ (n+1)) : False := by
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 m)) h
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    MvPolynomial.coeff_add, MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial',
    MvPolynomial.coeff_monomial, if_pos rfl, if_neg, if_neg] at h2
  · simp at h2
  · intro h; have := h 0; simp at this
  · intro h; have := h 1; simp at this

lemma X_ne (k : Type u) [Field k] (i : Fin 2) : (MvPolynomial.X i : poly2 k) ≠ 0 :=
  MvPolynomial.X_ne_zero i

lemma inj (R : Type u) [CommRing R] [IsDomain R] (f : R) (hf : f ≠ 0) (A : Type u) [CommRing A]
    [Algebra R A] [IsLocalization.Away f A] : Function.Injective (algebraMap R A) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

lemma isLoc (R : CommRingCat.{u}) (x : R) (D : (Spec R).Opens)
    (hD : D = PrimeSpectrum.basicOpen x) : IsLocalization.Away x Γ(Spec R, D) := by
  subst hD
  exact StructureSheaf.IsLocalization.to_basicOpen R x

lemma glue (R : CommRingCat.{u}) [IsDomain R] (x y : R) (hx : x ≠ 0) (hy : y ≠ 0)
    (key : ∀ (a b : R) (n m : ℕ), a * y ^ m = b * x ^ n → ∃ r, a = r * x ^ n ∧ b = r * y ^ m)
    (U : (Spec R).Opens) (hU : ∀ p : PrimeSpectrum R, (show Spec R from p) ∈ U ↔
      p ∈ PrimeSpectrum.basicOpen x ∨ p ∈ PrimeSpectrum.basicOpen y) :
    Function.Bijective
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom := by
  change Function.Bijective (algebraMap R Γ(Spec R, U))
  let D0 : (Spec R).Opens := PrimeSpectrum.basicOpen x
  let D1 : (Spec R).Opens := PrimeSpectrum.basicOpen y
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen (x * y)
  let i0 : D0 ⟶ U := homOfLE (fun p hp => (hU p).mpr (Or.inl hp))
  let i1 : D1 ⟶ U := homOfLE (fun p hp => (hU p).mpr (Or.inr hp))
  let j0 : D ⟶ D0 := homOfLE (PrimeSpectrum.basicOpen_mul_le_left x y)
  let j1 : D ⟶ D1 := homOfLE (PrimeSpectrum.basicOpen_mul_le_right x y)
  have : IsLocalization.Away x Γ(Spec R, D0) := isLoc R x D0 rfl
  have : IsLocalization.Away y Γ(Spec R, D1) := isLoc R y D1 rfl
  have : IsLocalization.Away (x * y) Γ(Spec R, D) := isLoc R (x * y) D rfl
  have hc : ∀ {V W : (Spec R).Opens} (i : V ⟶ W) (r : R),
      ((Spec R).presheaf.map i.op).hom (algebraMap R Γ(Spec R, W) r) =
        algebraMap R Γ(Spec R, V) r := by
    intro V W i r
    rfl
  have inj0 : Function.Injective (algebraMap R Γ(Spec R, D0)) := inj R x hx _
  have injD : Function.Injective (algebraMap R Γ(Spec R, D)) := inj R (x * y) (mul_ne_zero hx hy) _
  constructor
  · intro a b h
    apply inj0
    rw [← hc i0, ← hc i0, h]
  · intro s
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x (((Spec R).presheaf.map i0.op).hom s)
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj y (((Spec R).presheaf.map i1.op).hom s)
    have hs : ((Spec R).presheaf.map j0.op).hom (((Spec R).presheaf.map i0.op).hom s) =
        ((Spec R).presheaf.map j1.op).hom (((Spec R).presheaf.map i1.op).hom s) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
    have ha' := congrArg ((Spec R).presheaf.map j0.op).hom ha
    have hb' := congrArg ((Spec R).presheaf.map j1.op).hom hb
    rw [map_mul, map_pow, hc, hc] at ha' hb'
    have hk : a * y ^ m = b * x ^ n := by
      apply injD
      rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← hb', hs]
      ring
    obtain ⟨r, h1, h2⟩ := key a b n m hk
    refine ⟨r, ?_⟩
    apply (Spec R).sheaf.eq_of_locally_eq₂ i0 i1 (fun p hp => (hU p).mp hp)
    · change ((Spec R).presheaf.map i0.op).hom _ = ((Spec R).presheaf.map i0.op).hom _
      rw [hc]
      apply ((IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, D0)) x).pow n).mul_right_cancel
      rw [ha, ← map_pow, ← map_mul]
      exact congrArg _ h1.symm
    · change ((Spec R).presheaf.map i1.op).hom _ = ((Spec R).presheaf.map i1.op).hom _
      rw [hc]
      apply ((IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, D1)) y).pow m).mul_right_cancel
      rw [hb, ← map_pow, ← map_mul]
      exact congrArg _ h2.symm

lemma hartogs (k : Type u) [Field k] : Function.Bijective (resToPunctA2 k).hom := by
  have : IsDomain (CommRingCat.of (poly2 k)) := inferInstanceAs (IsDomain (poly2 k))
  have h := glue (CommRingCat.of (poly2 k)) (MvPolynomial.X 0 : poly2 k)
    (MvPolynomial.X 1 : poly2 k) (X_ne k 0) (X_ne k 1) (key k)
  exact h (punctA2 k) (fun p => Iff.rfl)

lemma fac (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE le_top : U ⟶ ⊤).op) = U.ι := by
  have h := Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top U
  rw [Spec.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ Spec.map (Scheme.ΓSpecIso R).inv) h).trans ?_
  simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

lemma not_proper_toSpec (k : Type u) [Field k] : ¬ IsProper (punctA2 k).toSpecΓ := by
  intro h
  have : IsIso (resToPunctA2 k) := (ConcreteCategory.isIso_iff_bijective _).mpr (hartogs k)
  have e : (punctA2 k).toSpecΓ ≫ Spec.map (resToPunctA2 k) = (punctA2 k).ι := fac _ _
  apply not_proper_ι k
  rw [← e]
  infer_instance

lemma h0 (k : Type u) [Field k] : Module.Finite (poly2 k) (cechH0 k) := by
  have hx := X_ne k 0
  have hy := X_ne k 1
  let f : poly2 k →ₗ[poly2 k] cechH0 k := LinearMap.toSpanSingleton _ _
    ⟨(1, 1), by simp [cechH0]⟩
  apply Module.Finite.of_surjective f
  rintro ⟨⟨u, v⟩, h⟩
  have h' : mapXtoXY k u = mapYtoXY k v := by
    simpa [cechH0, sub_eq_zero] using h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 : poly2 k) u
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (MvPolynomial.X 1 : poly2 k) v
  have ha' := congrArg (mapXtoXY k) ha
  have hb' := congrArg (mapYtoXY k) hb
  rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes] at ha' hb'
  have hk : a * MvPolynomial.X 1 ^ m = b * MvPolynomial.X 0 ^ n := by
    apply inj _ _ (mul_ne_zero hx hy) (locXY k)
    rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← hb', h']
    ring
  obtain ⟨r, h1, h2⟩ := key k a b n m hk
  refine ⟨r, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change r • (1 : locX k) = u
    rw [Algebra.smul_def, mul_one]
    apply ((IsLocalization.Away.algebraMap_isUnit (S := locX k)
      (MvPolynomial.X 0 : poly2 k)).pow n).mul_right_cancel
    rw [ha, ← map_pow, ← map_mul, ← h1]
  · change r • (1 : locY k) = v
    rw [Algebra.smul_def, mul_one]
    apply ((IsLocalization.Away.algebraMap_isUnit (S := locY k)
      (MvPolynomial.X 1 : poly2 k)).pow m).mul_right_cancel
    rw [hb, ← map_pow, ← map_mul, ← h2]

lemma unif {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R)
    (h : ∀ q : M, ∃ n : ℕ, x ^ n • q = 0) : ∃ N : ℕ, ∀ q : M, x ^ N • q = 0 := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose N hN using h
  refine ⟨S.sum N, fun q => ?_⟩
  have hq : q ∈ Submodule.span R (S : Set M) := hS ▸ Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz : N z ≤ S.sum N)
    rw [hc, add_comm, pow_add, mul_smul, hN, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_comm, ha, smul_zero]

lemma h1 (k : Type u) [Field k] : ¬ Module.Finite (poly2 k)
    (locXY k ⧸ ((mapXtoXY k).toLinearMap.range ⊔ (mapYtoXY k).toLinearMap.range)) := by
  intro hfin
  have hx := X_ne k 0
  have hy := X_ne k 1
  obtain ⟨N, hN⟩ := unif (MvPolynomial.X 0 : poly2 k) (M := locXY k ⧸
    ((mapXtoXY k).toLinearMap.range ⊔ (mapYtoXY k).toLinearMap.range)) (by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k) z
    refine ⟨n, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    apply Submodule.mem_sup_right
    obtain ⟨t, ht⟩ := (IsLocalization.Away.algebraMap_isUnit (S := locY k)
      (MvPolynomial.X 1 : poly2 k)).exists_right_inv
    refine ⟨algebraMap _ _ a * t ^ n, ?_⟩
    change mapYtoXY k _ = _
    have ht' := congrArg (mapYtoXY k) ht
    rw [map_mul, AlgHom.commutes, map_one] at ht'
    rw [map_mul, AlgHom.commutes, map_pow, ← ha, Algebra.smul_def, map_mul, map_pow, mul_pow]
    calc _ = algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0) ^ n * z *
          (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1) * mapYtoXY k t) ^ n := by ring
      _ = _ := by rw [ht', one_pow, mul_one])
  obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := locXY k)
    (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)).exists_right_inv
  have h := hN (Submodule.Quotient.mk (w ^ (N + 1)))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, h⟩ := h
  change mapXtoXY k u + mapYtoXY k v = _ at h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 : poly2 k) u
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (MvPolynomial.X 1 : poly2 k) v
  have ha' := congrArg (mapXtoXY k) ha
  have hb' := congrArg (mapYtoXY k) hb
  rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes] at ha' hb'
  rw [Algebra.smul_def, map_pow] at h
  apply key2 k (a * MvPolynomial.X 0 * MvPolynomial.X 1 ^ N) (b * MvPolynomial.X 1 ^ (N + 1)) n m
  apply mul_left_cancel₀ (pow_ne_zero N hx)
  apply inj _ _ (mul_ne_zero hx hy) (locXY k)
  simp only [map_mul, map_add, map_pow] at hw ⊢
  rw [← ha', ← hb']
  generalize algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0) = x at *
  generalize algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1) = y at *
  calc _ = x ^ N * w ^ (N+1) * (x ^ n * y ^ m * (x * y) ^ (N+1)) := by
        rw [show x ^ N * w ^ (N+1) * (x ^ n * y ^ m * (x * y) ^ (N+1)) =
          x ^ N * (x ^ n * y ^ m) * (x * y * w) ^ (N+1) by ring, hw]
        ring
    _ = _ := by rw [← h]; ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_90011.main := by
  refine ⟨fun k _ => ⟨OMA_Helpers.not_proper_ι k, OMA_Helpers.hartogs k,
    OMA_Helpers.not_proper_toSpec k, OMA_Helpers.h0 k, OMA_Helpers.h1 k⟩,
    fun k _ => Polynomial.not_finite, fun S _ _ f h0 hu => OMA_Helpers.part3 S f h0 hu⟩
