import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.
-- Credit: @drdedge

/-!
# Multiplicative component bound from closure and finite index

Call an inertia-fixed point *good* when every residue of it is a nonsingular point of
the reduced curve. If good fixed points are closed under addition (`H1`) and some
positive multiple `k ≤ N` of every fixed point is good (`H2`, finiteness of the
component group), then `N!` times every fixed point is good.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Good inertia-fixed points are closed under addition. -/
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
    let fix := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P
    let good := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ P P', fix P → fix P' → good P → good P' → good (P + P')

/-- Finite component group: a bounded positive multiple of each fixed point is good. -/
def H2 : Prop :=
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
    ∃ N : ℕ, 0 < N ∧ ∀ P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) →
      ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∀ x y h u w, n • P = Affine.Point.some x y h → res x u →
        res y w → (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro hadd hfin v Q ψ hψ E hE R k hg D hc cres W hW hWm c1 c2 c3 c4 c6 res
  obtain ⟨N, hN, hP⟩ := hfin v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
  have add := hadd v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
  refine ⟨N.factorial, N.factorial_pos, fun P hPf => ?_⟩
  obtain ⟨n, hn0, hnN, hgood⟩ := hP P hPf
  have fixS : ∀ j : ℕ, ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := W.toAffine) τ.toAlgHom (j • P) = j • P := by
    intro j τ hτ
    rw [map_nsmul, hPf τ hτ]
  have key : ∀ j : ℕ, ∀ x y h u w, (j * n) • P = Affine.Point.some x y h → res x u →
      res y w → (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := by
    intro j
    induction j with
    | zero => intro x y h u w e; simp at e
    | succ j ih =>
      have e : ((j + 1) * n) • P = (j * n) • P + n • P := by rw [add_mul, one_mul, add_nsmul]
      rw [e]
      exact add _ _ (fixS _) (fixS _) ih hgood
  obtain ⟨j, hj⟩ := Nat.dvd_factorial hn0 hnN
  rw [hj, mul_comm]
  exact key j

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
