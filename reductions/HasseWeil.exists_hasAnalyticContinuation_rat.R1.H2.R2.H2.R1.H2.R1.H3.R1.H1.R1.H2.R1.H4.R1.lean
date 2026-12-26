import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.
-- Credit: @drdedge

/-!
# Component bound, split by reduction type

For a minimal model with bad reduction, the reduction is multiplicative when the
reduced curve has nonzero `c₄` (a node) and additive when `c₄` vanishes (a cusp).
In the multiplicative case the component group over the residue closure is cyclic
of order the discriminant valuation; in the additive case it has order at most 4,
so the multiple 12 always works.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Multiplicative reduction: some fixed multiple of every inertia-fixed point does
not reduce to the node. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q → ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R →
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    D.c₄ ≠ 0 →
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (W.baseChange (v.adicCompletion ℚ)).IsMinimal R →
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∃ m : ℕ, 0 < m ∧ ∀ P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) →
      ∀ x y h u w, m • P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w

/-- Additive reduction: 12 times every inertia-fixed point does not reduce to the
cusp. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q → ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R →
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    D.c₄ = 0 →
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (W.baseChange (v.adicCompletion ℚ)).IsMinimal R →
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∀ P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) →
      ∀ x y h u w, (12 : ℕ) • P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro mult add v Q ψ hψ E hE R k hg D cres W hW hWm c1 c2 c3 c4 c6 res
  by_cases hc : D.c₄ = 0
  · exact ⟨12, by norm_num, add v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6⟩
  · exact mult v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
