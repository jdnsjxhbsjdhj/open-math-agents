import OMAStatements.S_mse_2302051

open OMA.S_mse_2302051

private lemma factors_of_local {R : Type} [CommRing R] [IsLocalRing R]
    {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A)
    (hf : IsZariskiCover f) (φ : A →+* R) : FactorsThroughCover f φ := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range f) := by
    rw [hf]
    trivial
  have h1R : (1 : R) ∈ Ideal.span (Set.range (fun i => φ (f i))) := by
    have hm := Ideal.mem_map_of_mem φ h1
    rw [map_one, Ideal.map_span] at hm
    convert hm using 2
    ext x
    simp
  have hex : ∃ i : Fin n, IsUnit (φ (f i)) := by
    by_contra h
    push Not at h
    have hsub : Ideal.span (Set.range (fun i => φ (f i))) ≤ IsLocalRing.maximalIdeal R := by
      refine Ideal.span_le.mpr ?_
      rintro x ⟨i, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr (h i)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hsub h1R) isUnit_one)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, IsLocalization.Away.lift (f i) hi, ?_⟩
  ext x
  exact IsLocalization.Away.lift_eq (f i) hi x

private lemma prime_eq_comap {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R]
    (φ : A →+* R) (p : PrimeSpectrum A)
    (ψ : Localization.AtPrime p.asIdeal →+* R)
    (hloc : IsLocalHom ψ)
    (hcomp : ψ.comp (algebraMap A (Localization.AtPrime p.asIdeal)) = φ) :
    p.asIdeal = (IsLocalRing.maximalIdeal R).comap φ := by
  ext a
  have ha : φ a = ψ (algebraMap A (Localization.AtPrime p.asIdeal) a) := by
    rw [← hcomp]
    rfl
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, ha]
  constructor
  · intro hp hu
    have huA : IsUnit (algebraMap A (Localization.AtPrime p.asIdeal) a) :=
      isUnit_of_map_unit ψ _ hu
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal a] at huA
    exact huA hp
  · intro hnu
    by_contra hp
    have huA : IsUnit (algebraMap A (Localization.AtPrime p.asIdeal) a) :=
      IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨a, hp⟩ : p.asIdeal.primeCompl)
    exact hnu (huA.map ψ)

theorem OMA.solution : type_of% @OMA.S_mse_2302051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    constructor
    · intro hR m k g n f hf φ
      exact @factors_of_local R _ hR _ _ n f hf φ
    · intro h
      have hnt : Nontrivial R := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        let g : Fin 1 → MvPolynomial (Fin 0) ℤ := fun _ => 1
        have htop : Ideal.span (Set.range g) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
        have hcov : IsZariskiCover (Fin.elim0 : Fin 0 → FpRing 0 1 g) := by
          change Ideal.span (Set.range (Fin.elim0 : Fin 0 → FpRing 0 1 g)) = ⊤
          ext x
          have : Subsingleton (FpRing 0 1 g) := Ideal.Quotient.subsingleton_iff.mpr htop
          rw [Subsingleton.elim x 0]
          simp
        let φ : FpRing 0 1 g →+* R :=
          { toFun := fun _ => 0
            map_one' := Subsingleton.elim _ _
            map_mul' := fun _ _ => Subsingleton.elim _ _
            map_zero' := rfl
            map_add' := fun _ _ => Subsingleton.elim _ _ }
        rcases h 0 1 g 0 Fin.elim0 hcov φ with ⟨i, _⟩
        exact i.elim0
      refine @IsLocalRing.of_isUnit_or_isUnit_one_sub_self R _ hnt ?_
      intro r
      let g : Fin 0 → MvPolynomial (Fin 1) ℤ := Fin.elim0
      let q : MvPolynomial (Fin 1) ℤ →+* FpRing 1 0 g := Ideal.Quotient.mk _
      let f : Fin 2 → FpRing 1 0 g :=
        fun i => if i = 0 then q (MvPolynomial.X 0) else 1 - q (MvPolynomial.X 0)
      have hcov : IsZariskiCover f := by
        change Ideal.span (Set.range f) = ⊤
        have h0 : f 0 ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨0, rfl⟩
        have h1 : f 1 ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨1, rfl⟩
        have hsum : f 0 + f 1 = 1 := by simp [f]
        have hm : (1 : FpRing 1 0 g) ∈ Ideal.span (Set.range f) := by
          rw [← hsum]
          exact Ideal.add_mem _ h0 h1
        exact Ideal.eq_top_of_isUnit_mem _ hm isUnit_one
      let ev : MvPolynomial (Fin 1) ℤ →+* R :=
        MvPolynomial.eval₂Hom (Int.castRingHom R) (fun _ => r)
      have hker : ∀ x ∈ Ideal.span (Set.range g), ev x = 0 := by
        have hbot : Ideal.span (Set.range g) = ⊥ := by
          rw [Set.range_eq_empty g, Ideal.span_empty]
        intro x hx
        rw [hbot] at hx
        simp only [Ideal.mem_bot] at hx
        rw [hx, map_zero]
      let φ : FpRing 1 0 g →+* R := Ideal.Quotient.lift (Ideal.span (Set.range g)) ev hker
      rcases h 1 0 g 2 f hcov φ with ⟨i, ψ, hcomp⟩
      have hu : IsUnit (φ (f i)) := by
        have h1 : IsUnit (algebraMap (FpRing 1 0 g) (Localization.Away (f i)) (f i)) :=
          IsLocalization.Away.algebraMap_isUnit (f i)
        have h2 := h1.map ψ
        rwa [show ψ (algebraMap (FpRing 1 0 g) (Localization.Away (f i)) (f i)) = φ (f i) by
          rw [← hcomp]; rfl] at h2
      fin_cases i
      · left
        convert hu using 1
        simp [f, q, φ, ev]
      · right
        convert hu using 1
        simp [f, q, φ, ev]
  · intro R _ hR A _ n f hf φ
    exact @factors_of_local R _ hR A _ n f hf φ
  · intro A R _ _ _ φ
    let p0 : PrimeSpectrum A := ⟨(IsLocalRing.maximalIdeal R).comap φ, inferInstance⟩
    have hunit : ∀ s : p0.asIdeal.primeCompl, IsUnit (φ s) := by
      intro s
      have hs : (s : A) ∉ (IsLocalRing.maximalIdeal R).comap φ := s.property
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hs
      exact not_not.mp hs
    let ψ0 : Localization.AtPrime p0.asIdeal →+* R := IsLocalization.lift hunit
    have hcomp0 : ψ0.comp (algebraMap A (Localization.AtPrime p0.asIdeal)) = φ := by
      ext a
      exact IsLocalization.lift_eq hunit a
    have hloc0 : IsLocalHom ψ0 := by
      refine ⟨fun x hx => ?_⟩
      rcases IsLocalization.surj p0.asIdeal.primeCompl x with ⟨⟨a, s⟩, hxs⟩
      have hmul : ψ0 x * φ s = φ a := by
        have h1 := congr_arg ψ0 hxs
        rw [map_mul] at h1
        have ha : ψ0 (algebraMap A (Localization.AtPrime p0.asIdeal) a) = φ a :=
          IsLocalization.lift_eq hunit a
        have hs : ψ0 (algebraMap A (Localization.AtPrime p0.asIdeal) s) = φ s :=
          IsLocalization.lift_eq hunit s
        rwa [ha, hs] at h1
      have hua : IsUnit (φ a) := by
        rw [← hmul]
        exact hx.mul (hunit s)
      have ha_mem : a ∈ p0.asIdeal.primeCompl := by
        change a ∉ (IsLocalRing.maximalIdeal R).comap φ
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
        exact not_not.mpr hua
      have hu_mul : IsUnit (x * algebraMap A (Localization.AtPrime p0.asIdeal) s) := by
        rw [hxs]
        exact IsLocalization.map_units (Localization.AtPrime p0.asIdeal) (⟨a, ha_mem⟩ : p0.asIdeal.primeCompl)
      exact isUnit_of_mul_isUnit_left hu_mul
    refine ⟨p0, ⟨ψ0, ⟨hloc0, hcomp0⟩, ?_⟩, ?_⟩
    · rintro ψ ⟨_, hcomp⟩
      refine IsLocalization.ringHom_ext p0.asIdeal.primeCompl ?_
      rw [hcomp, hcomp0]
    · rintro p ⟨ψ, ⟨hloc, hcomp⟩, _⟩
      exact PrimeSpectrum.ext (prime_eq_comap φ p ψ hloc hcomp)
  · intro A R _ _ _ φ p ψ hloc hcomp
    exact prime_eq_comap φ p ψ hloc hcomp
