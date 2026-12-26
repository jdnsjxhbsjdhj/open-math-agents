import OMAStatements.S_mo_108722

open OMA.S_mo_108722 Polynomial KaehlerDifferential

private theorem constant {B : Type} [CommRing B] {f g : B[X]}
    (h : Compatible f g) : f = C (f.coeff 0) := by
  have c (n : ℕ) : f.toLaurent.coeff n = f.coeff n := by
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n
  unfold Compatible at h
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [← c,h,LaurentPolynomial.invert_apply,LaurentPolynomial.coeff_toLaurent,
    coeff_C,if_neg hn]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k,hk⟩
  change (k : ℤ) = -(n : ℤ) at hk
  omega

private theorem both (B : Type) [CommRing B] (f g : B[X]) :
    Compatible f g ↔ ∃! b : B, f = C b ∧ g = C b := by
  constructor
  · intro h
    have r := constant h
    have q : g = C (f.coeff 0) := by
      apply Polynomial.toLaurent_injective
      apply LaurentPolynomial.invert.injective
      rw [← show f.toLaurent = _ from h]
      conv_lhs => rw [r]
      simp
    refine ⟨_,⟨r,q⟩,fun b hb => ?_⟩
    exact C_injective (hb.1.symm.trans r)
  · rintro ⟨b,⟨rfl,rfl⟩,_⟩
    simp [Compatible]

theorem OMA.solution : type_of% @OMA.S_mo_108722.main := by
  refine ⟨both,?_⟩
  intro K _
  constructor
  · intro f g
    constructor
    · rintro ⟨h,hf,_⟩
      obtain ⟨b,⟨rfl,rfl⟩,_⟩ := (both _ _ _).mp h
      have fst : TrivSqZeroExt.fst b = 0 := by
        rw [map_C,← C_0] at hf
        exact C_injective hf
      have e : b = TrivSqZeroExt.inr (TrivSqZeroExt.snd b) := TrivSqZeroExt.ext fst rfl
      refine ⟨_,⟨congrArg C e,congrArg C e⟩,fun v hv => ?_⟩
      exact congrArg TrivSqZeroExt.snd (C_injective hv.1.symm)
    · rintro ⟨v,⟨rfl,rfl⟩,_⟩
      simp [Compatible]
  let p := RingHom.ker (evalRingHom (0 : K))
  have inst : p.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime p
  let e := polynomialEquiv K
  have de : e (D K K[X] X) = 1 := by simp [e]
  refine ⟨⟨e,de⟩,?_⟩
  intro F lin inj
  let d : Ω[K[X]⁄K] →ₗ[K[X]] R := (Algebra.linearMap K[X] R).comp e.toLinearMap
  have dx : d (D K K[X] X) = 1 := by
    change algebraMap K[X] R (e _) = 1
    rw [de,map_one]
  have dn : d ≠ 0 := by
    intro h
    rw [h,LinearMap.zero_apply] at dx
    exact zero_ne_one dx
  have ne : F d ≠ 0 := by
    intro h
    apply dn
    apply inj
    simpa only [C_0,zero_smul,zero_mul,h] using (lin 0 d).symm
  let a := F ((X : K[X]) • d) / F d
  have eq : (X : K[X]) • d = C a • d := by
    apply inj
    rw [lin]
    exact (div_mul_cancel₀ _ ne).symm
  have atX := congrArg (fun l : Ω[K[X]⁄K] →ₗ[K[X]] R => l (D K K[X] X)) eq
  simp only [LinearMap.smul_apply,dx,Algebra.smul_def,mul_one] at atX
  have contra := FaithfulSMul.algebraMap_injective K[X] R atX
  have endeq := congrArg (fun z : K[X] => z.coeff 1) contra
  simp at endeq
