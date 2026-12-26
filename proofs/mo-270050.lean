import OMAStatements.S_mo_270050

open OMA.S_mo_270050

universe u v

private theorem lift_surjective {R : Type u} [CommRing R] (I : Ideal R)
    {E : Type v} [AddCommGroup E] [Module R E] (φ : E →ₗ[R] I)
    (hφ : Function.Surjective φ) : Function.Surjective (reesLift φ) := by
  let f := (reesAlg I).val.comp (reesLift φ)
  let A := f.range
  have hmono : ∀ n (r : R), r ∈ I ^ n → Polynomial.monomial n r ∈ A := by
    intro n
    induction n with
    | zero =>
      intro r hr
      rw [Polynomial.monomial_zero_left]
      exact A.algebraMap_mem r
    | succ n ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro a ha b hb
        have ha' := ih a ha
        obtain ⟨e, he⟩ := hφ ⟨b, hb⟩
        have hb' : Polynomial.monomial 1 b ∈ A := by
          refine ⟨SymmetricAlgebra.ι R E e, ?_⟩
          change ((reesLift φ (SymmetricAlgebra.ι R E e) : reesAlg I) :
            Polynomial R) = _
          rw [reesLift, SymmetricAlgebra.lift_ι_apply]
          change Polynomial.C (φ e).val * Polynomial.X = _
          rw [he, Polynomial.C_mul_X_eq_monomial]
        rw [← Polynomial.monomial_mul_monomial n 1 a b]
        exact A.mul_mem ha' hb'
      · intro a b ha hb
        rw [map_add]
        exact A.add_mem ha hb
  intro p
  have hp : (p : Polynomial R) ∈ A := by
    rw [← Polynomial.sum_monomial_eq (p : Polynomial R)]
    exact A.sum_mem fun n _ => hmono n ((p : Polynomial R).coeff n) (p.property n)
  obtain ⟨q, hq⟩ := hp
  exact ⟨q, Subtype.ext hq⟩

theorem OMA.solution : type_of% @OMA.S_mo_270050.main := by
  constructor
  · intro R _ I E _ _ φ hφ
    have h := lift_surjective I φ hφ
    exact ⟨h, ⟨Ideal.quotientKerAlgEquivOfSurjective h⟩⟩
  · have hs : Function.Surjective surjXY := by
      intro r
      have hr := r.property
      change (r : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span
        {MvPolynomial.X 0, MvPolynomial.X 1} at hr
      rw [Ideal.mem_span_pair] at hr
      obtain ⟨a, b, hab⟩ := hr
      exact ⟨(a, b), Subtype.ext hab⟩
    refine ⟨hs, lift_surjective idealXY surjXY hs, ?_⟩
    rw [RingHom.mem_ker]
    apply Subtype.ext
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul,
      reesLift, SymmetricAlgebra.lift_ι_apply]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_zero, Subalgebra.coe_smul,
      Algebra.smul_def, Polynomial.algebraMap_eq]
    change Polynomial.C (MvPolynomial.X 1) *
      (Polynomial.C (1 * MvPolynomial.X 0 + 0 * MvPolynomial.X 1) * Polynomial.X) -
      Polynomial.C (MvPolynomial.X 0) *
      (Polynomial.C (0 * MvPolynomial.X 0 + 1 * MvPolynomial.X 1) * Polynomial.X) = 0
    simp only [one_mul, zero_mul, zero_add, add_zero]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (MvPolynomial.X 1), sub_self]
