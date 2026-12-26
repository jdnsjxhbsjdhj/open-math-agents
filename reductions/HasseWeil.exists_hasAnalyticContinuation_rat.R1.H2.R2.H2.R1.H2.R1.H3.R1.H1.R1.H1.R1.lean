import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @drdedge

/-!
# Good reduction through a residue map

Fix a residue map of the integral closure into the algebraic closure of the residue field with kernel Q.
The Frobenius lift then acts on residues as the p-th power. The local statement may use this map to
define the reduction of points.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- A prime of the integral closure over p is the kernel of a map into the
algebraic closure of the residue field. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    ∃ ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)), RingHom.ker ψ = Q

/-- Good reduction given a residue map compatible with the Frobenius lift. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
    RingHom.ker ψ = Q → (∀ x y, σ x.val = y.val → ψ y = ψ x ^ (primesEquiv v).val) →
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

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro res good v inst Q σ hQ hO hσ
  obtain ⟨ψ, hψ⟩ := res v Q hQ hO
  refine good v Q σ hQ hO hσ ψ hψ (fun x y h => ?_)
  have hm : y - x ^ (primesEquiv v).val ∈ RingHom.ker ψ := hψ ▸ hσ x y h
  rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at hm
  exact hm

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1