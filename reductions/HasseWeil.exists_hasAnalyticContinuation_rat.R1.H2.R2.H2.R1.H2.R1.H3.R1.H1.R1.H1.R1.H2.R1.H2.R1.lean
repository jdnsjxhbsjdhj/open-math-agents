import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# The shared filtration, split into its parts

The identity component is the set of inertia-fixed points that do not reduce to a
singular point. The reduction map on it is given by reducing coordinates, and
non-integral points go to zero. Any such map is onto by Hensel's lemma. Its kernel
consists of formal-group points and is uniquely divisible away from p. It commutes
with Frobenius.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- The identity component is a subgroup carrying the coordinate reduction map. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    ∃ (U : AddSubgroup X) (red : U →+ Y),
      ((∀ P : X, P ∈ U ↔ (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w) ∧
      ∀ (P : U) x y h, P.val = Affine.Point.some x y h →
        (∀ u w, res x u → res y w → ∃ hn, red P = Affine.Point.some u w hn) ∧
        ((∀ u w, ¬ (res x u ∧ res y w)) → red P = 0))

/-- Hensel lifting: the coordinate reduction map is onto the smooth locus. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    ∀ (U : AddSubgroup X) (red : U →+ Y),
      ((∀ P : X, P ∈ U ↔ (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w) ∧
      ∀ (P : U) x y h, P.val = Affine.Point.some x y h →
        (∀ u w, res x u → res y w → ∃ hn, red P = Affine.Point.some u w hn) ∧
        ((∀ u w, ¬ (res x u ∧ res y w)) → red P = 0)) →
      Function.Surjective red

/-- The kernel consists of formal-group points and is uniquely divisible away from p. -/
def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    ∀ (U : AddSubgroup X) (red : U →+ Y),
      ((∀ P : X, P ∈ U ↔ (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w) ∧
      ∀ (P : U) x y h, P.val = Affine.Point.some x y h →
        (∀ u w, res x u → res y w → ∃ hn, red P = Affine.Point.some u w hn) ∧
        ((∀ u w, ¬ (res x u ∧ res y w)) → red P = 0)) →
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)

/-- The coordinate reduction map intertwines the Frobenius lift with Frobenius. -/
def H4 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q → (∀ x y, σ x.val = y.val → ψ y = ψ x ^ (primesEquiv v).val) →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    ∀ (U : AddSubgroup X) (red : U →+ Y),
      ((∀ P : X, P ∈ U ↔ (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w) ∧
      ∀ (P : U) x y h, P.val = Affine.Point.some x y h →
        (∀ u w, res x u → res y w → ∃ hn, red P = Affine.Point.some u w hn) ∧
        ((∀ u w, ¬ (res x u ∧ res y w)) → red P = 0)) →
      ∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P)

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro sub hensel formal frob v inst Q σ hQ hO ψ hψ hfrob W D hW k cres c1 c2 c3 c4 c6 res X Y
  obtain ⟨U, red, hch⟩ := sub v Q ψ hψ W D hW c1 c2 c3 c4 c6
  exact ⟨U, red, hensel v Q ψ hψ W D hW c1 c2 c3 c4 c6 U red hch,
    formal v Q ψ hψ W D hW c1 c2 c3 c4 c6 U red hch, hch.1,
    frob v Q σ ψ hψ hfrob W D hW c1 c2 c3 c4 c6 U red hch⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
