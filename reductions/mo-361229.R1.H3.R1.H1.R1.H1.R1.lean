import OMAReductions.R_mo_361229_R1_H3_R1_H1_R1

namespace OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A common arithmetic chart with an absolutely irreducible generic plane section. -/
def H1 : Prop :=
  let commonChart (X Y : Type) [CommRing X] [CommRing Y] : Prop :=
    ∃ (x : X) (y : Y), x ≠ 0 ∧ y ≠ 0 ∧ Nonempty (Localization.Away x ≃+* Localization.Away y)
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] (d : ℕ)
    (hd : ringKrullDim A = ((d+1)+1 : ℕ))
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((d+1)+1 : ℕ)),
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (d+1)) (Localization.Away (s : NumberField.RingOfIntegers k))),
      let L := Localization.Away (s : NumberField.RingOfIntegers k)
      let B := AdjoinRoot Q
      Q.Monic ∧ IsDomain B ∧ @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) ∧
      ringKrullDim B = ((d+1)+1 : ℕ) ∧
      commonChart A B ∧
      ∃ (_ : Algebra L k), IsScalarTower (NumberField.RingOfIntegers k) L k ∧ IsFractionRing L k ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin d → Fin 3 → E),
        AlgebraicIndependent k (fun q : Fin d × Fin 3 => p q.1 q.2) ∧
        IntermediateField.adjoin k (Set.range fun q : Fin d × Fin 3 => p q.1 q.2) = ⊤ ∧
        Irreducible ((Polynomial.Bivariate.equivMvPolynomial E
          ((Q.map (MvPolynomial.map (algebraMap L k))).map
            (MvPolynomial.aeval (Fin.cons (Polynomial.X : Polynomial E) fun i =>
              Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A generic plane section over the field of fractions yields a uniform square-root
point estimate on the reductions of the integral model. -/
def H2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (s : ℤ), s ≠ 0 →
    let L := Localization.Away (s : NumberField.RingOfIntegers k)
    ∀ (d : ℕ) (Q : Polynomial (MvPolynomial (Fin (d+1)) L)), Q.Monic →
    ∀ [Algebra L k] [IsFractionRing L k] (E : Type) [Field E] [Algebra k E]
      (p : Fin d → Fin 3 → E),
    AlgebraicIndependent k (fun q : Fin d × Fin 3 => p q.1 q.2) →
    IntermediateField.adjoin k (Set.range fun q : Fin d × Fin 3 => p q.1 q.2) = ⊤ →
        Irreducible ((Polynomial.Bivariate.equivMvPolynomial E
          ((Q.map (MvPolynomial.map (algebraMap L k))).map
            (MvPolynomial.aeval (Fin.cons (Polynomial.X : Polynomial E) fun i =>
              Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) →
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F : Type) [Field F] [Fintype F] [Algebra L F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap L F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (d+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(d+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))

theorem main : H1 → H2 → OMA.R_mo_361229_R1_H3_R1_H1_R1.H1 := by
  intro geometry estimate A _ _ _ _ d hd hu
  obtain ⟨k, _, _, s, hs, Q, hQ, hB, ft, dim, chart, α, tower, frac, E, _, _, p, hi, hg, ha⟩ :=
    geometry A d hd hu
  letI := α
  letI := frac
  exact ⟨k, inferInstance, inferInstance, s, hs, Q, hQ, hB, ft, dim, chart,
    estimate k s hs d Q hQ E p hi hg ha⟩

end OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1
