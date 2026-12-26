import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @drdedge

/-!
# Coordinate reduction on the identity component, split in two

First, reducing coordinates gives a well-defined map sending the origin to the origin.
Second, the inertia-fixed points with smooth reduction are closed under the group law,
and the map is additive on them. Together these give the subgroup and its homomorphism.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Coordinate reduction is a well-defined map, sending the origin to the origin. -/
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
    ∃ r : X → Y, r 0 = 0 ∧ ∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w →
        ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0)

/-- The inertia-fixed points with smooth reduction are closed under the group law,
and coordinate reduction is additive on them. -/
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
    let S := fun P : X => (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ r : X → Y, r 0 = 0 → (∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w →
        ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0)) →
    (∀ P P', S P → S P' → S (P + P') ∧ r (P + P') = r P + r P') ∧ ∀ P, S P → S (-P)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 v Q ψ hQ W D hW k cres c1 c2 c3 c4 c6 res X Y
  obtain ⟨r, r0, hr⟩ := h1 v Q ψ hQ W D hW c1 c2 c3 c4 c6
  obtain ⟨hadd, hneg⟩ := h2 v Q ψ hQ W D hW c1 c2 c3 c4 c6 r r0 hr
  have s0 : (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom (0 : X) = 0) ∧
        ∀ x y h u w, (0 : X) = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w :=
    ⟨fun τ _ => map_zero _, fun x y h u w e => by cases e⟩
  refine ⟨{
      carrier := Set.ofPred fun P => ((∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w)
      zero_mem' := s0
      add_mem' := fun ha hb => (hadd _ _ ha hb).1
      neg_mem' := fun ha => hneg _ ha },
    {
      toFun := fun P => r P.1
      map_zero' := r0
      map_add' := fun P P' => (hadd _ _ P.2 P'.2).2 }, fun P => Iff.rfl, ?_⟩
  intro P x y h hP
  refine ⟨fun u w hu hw => (hr P.1 x y h hP).1 u w hu hw (P.2.2 x y h u w hP hu hw),
    (hr P.1 x y h hP).2⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
