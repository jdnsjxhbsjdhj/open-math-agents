import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1
-- Credit: @drdedge

/-!
# Split the identity-component reduction by reduction type

Good reduction needs no component group, so every inertia-fixed point lies in
the identity component. Multiplicative and additive reduction keep the
annihilator of the component group.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Good reduction: the whole inertia-fixed group reduces onto the smooth fiber. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R →
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let X := (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := E.toAffine) τ.toAlgHom P = P
    ∃ (U : AddSubgroup X) (red : U →+ Y), Function.Surjective red ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)) ∧
      (∀ P : X, P ∈ U ↔ fixed P) ∧
      (∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P))

/-- Bad reduction: the reduction exists on a finite-index subgroup of the
inertia-fixed points, whose exponent is bounded by the component group. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R →
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let X := (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := E.toAffine) τ.toAlgHom P = P
    ∃ (m : ℕ) (U : AddSubgroup X) (red : U →+ Y),
      0 < m ∧ Function.Surjective red ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)) ∧
      (∀ P : U, fixed P.val) ∧ (∀ P : X, fixed P → m • P ∈ U) ∧
      (∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P))

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro good bad v inst Q σ hQ hO hσ E hE
  by_cases hg : ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)
  · obtain ⟨U, red, onto, div, mem, act⟩ := good v Q σ hQ hO hσ E hE hg
    exact ⟨1, U, red, one_pos, onto, div, fun P => (mem P.val).mp P.property,
      fun P h => by rw [one_smul]; exact (mem P).mpr h, act⟩
  · exact bad v Q σ hQ hO hσ E hE hg

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1
