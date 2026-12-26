import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
-- Credit: @drdedge

/-!
# Additive component bound from at most four components

If good points are closed under addition (`H1`) and negation (`H2`), and at
most four points represent every inertia-fixed point modulo good points
(`H3`), then by pigeonhole on `0•P, …, 4•P` some `n•P` with `0 < n ≤ 4` is good.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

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
    let good := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ P P' : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, good P → good P' → good (P + P')

/-- Negation preserves good points: the residue of `-y - a₁x - a₃` is `-w - a₁u - a₃`,
and the reduced curve is nonsingular at `(u, w)` iff it is at `(u, -w - a₁u - a₃)`. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q → ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    ∀ W : WeierstrassCurve ℚ, cres W.a₁ D.a₁ → cres W.a₃ D.a₃ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let good := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ P, good P → good (-P)

/-- Component bound: at most four inertia-fixed points represent every
inertia-fixed point modulo the good points. -/
def H3 : Prop :=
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
    let fix := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P
    let good := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∃ L : List (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, L.length ≤ 4 ∧
      ∀ P, fix P → ∃ T ∈ L, good (P - T)

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro hadd hneg hfin v Q ψ hψ E hE R k hg D hc cres W hW hWm c1 c2 c3 c4 c6 res P hP
  have add := hadd v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
  have neg := hneg v Q ψ hψ E hE W c1 c3
  obtain ⟨L, hL4, hL⟩ := hfin v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
  have hmul : ∀ i : ℕ, ∃ idx : Fin L.length, ∀ x y h u w,
      i • P - L.get idx = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := by
    intro i
    obtain ⟨T, hT, hg⟩ := hL (i • P) (fun τ hτ => by rw [map_nsmul, hP τ hτ])
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hT
    exact ⟨idx, hg⟩
  choose g hgd using hmul
  have key : ∀ a b : ℕ, a < b → b ≤ L.length → g a = g b → ∃ n : ℕ, 0 < n ∧ n ≤ 4 ∧
      ∀ x y h u w, n • P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := by
    intro a b hab hb hgab
    refine ⟨b - a, Nat.sub_pos_of_lt hab, le_trans (le_trans (Nat.sub_le _ _) hb) hL4, ?_⟩
    have e : (b - a) • P = (b • P - L.get (g b)) + -(a • P - L.get (g b)) := by
      have : b • P = (b - a) • P + a • P := by rw [← add_nsmul, Nat.sub_add_cancel hab.le]
      rw [this]; abel
    have ga := hgd a
    rw [hgab] at ga
    have gb := hgd b
    rw [e]
    exact add _ _ gb (neg _ ga)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (L.length + 1) => g t) (by simp)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (Nat.lt_succ_iff.1 j.2) he
  · exact key j i h (Nat.lt_succ_iff.1 i.2) he.symm

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
