import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.
-- Credit: @drdedge

/-!
# Additive reduction: identity component and a component bound

Call a point of `W` over the algebraic closure *good* when every residue of its
coordinates is a nonsingular point of the reduced curve; the origin and points
with non-integral coordinates are good. The good points are closed under
addition (the identity component is a subgroup). For additive reduction the
component group has order at most 4, so some `n` with `1 ≤ n ≤ 4` sends each
inertia-fixed point into the good points. Since each such `n` divides 12, the
multiple 12 does too.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- The good points (nonsingular reduction) are closed under addition. -/
def H1 : Prop :=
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
    let good := fun T : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, T = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ P P' : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, good P → good P' → good (P + P')

/-- Component bound: some `n ≤ 4` sends each inertia-fixed point into the good points. -/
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
      ∃ n : ℕ, 0 < n ∧ n ≤ 4 ∧ ∀ x y h u w, n • P = Affine.Point.some x y h → res x u →
        res y w → (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro hadd hbd v Q ψ hψ E hE R k hg D hc cres W hW hWm c1 c2 c3 c4 c6 res P hP
  have cl := hadd v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
  obtain ⟨n, hn0, hn4, hn⟩ := hbd v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6 P hP
  have hmul : ∀ j : ℕ, ∀ x y h u w, (j • (n • P)) = Affine.Point.some x y h → res x u →
      res y w → (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := by
    intro j
    induction j with
    | zero => intro x y h u w e; simp at e
    | succ j ih =>
      rw [succ_nsmul]
      exact cl _ _ ih hn
  have h12 : 12 = (12 / n) * n := by interval_cases n <;> rfl
  intro x y h u w e
  rw [h12, mul_nsmul'] at e
  exact hmul _ x y h u w e

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
