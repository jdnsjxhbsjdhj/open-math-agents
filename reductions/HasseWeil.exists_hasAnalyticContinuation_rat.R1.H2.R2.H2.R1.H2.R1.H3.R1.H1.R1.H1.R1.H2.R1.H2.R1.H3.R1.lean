import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @drdedge

/-!
# The formal kernel is uniquely divisible away from p

A point of the reduction kernel is zero or has coordinates that are not integral at Q.
On that set, multiplication by a prime ℓ ≠ p is injective, and every point has an
ℓ-th part there. Inertia preserves the set, so by uniqueness that ℓ-th part is fixed
by inertia and lies in the kernel.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Multiplication by ℓ ≠ p is injective on the points with non-integral coordinates. -/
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
    let E1 := fun P : X => P = 0 ∨
      ∃ x y h, P = Affine.Point.some x y h ∧ ∀ u w, ¬ (res x u ∧ res y w)
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
      ∀ P R : X, E1 P → E1 R → ℓ • P = ℓ • R → P = R

/-- Every point with non-integral coordinates is ℓ times such a point, for ℓ ≠ p. -/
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
    let E1 := fun P : X => P = 0 ∨
      ∃ x y h, P = Affine.Point.some x y h ∧ ∀ u w, ¬ (res x u ∧ res y w)
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
      ∀ P : X, E1 P → ∃ R : X, E1 R ∧ ℓ • R = P

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro inj div v Q ψ hψ W D hW k cres c1 c2 c3 c4 c6 res X Y U red hch ℓ hℓ hℓp
  have hinj := inj v Q ψ hψ W D hW c1 c2 c3 c4 c6 ℓ hℓ hℓp
  have hdiv := div v Q ψ hψ W D hW c1 c2 c3 c4 c6 ℓ hℓ hℓp
  have hker : ∀ P : U, red P = 0 → (P.val = 0 ∨
      ∃ x y h, P.val = Affine.Point.some x y h ∧ ∀ u w, ¬ (res x u ∧ res y w)) := by
    intro P hP
    rcases hPv : P.val with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨x, y, h, rfl, fun u w huw => ?_⟩
      obtain ⟨hn, he⟩ := (hch.2 P x y h hPv).1 u w huw.1 huw.2
      exact Affine.Point.some_ne_zero hn (he ▸ hP)
  have hτres : ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      ∀ z u, res (τ z) u → res z u := by
    rintro τ hτ z u ⟨a, b, hb, hab, hψab⟩
    have ha' : IsIntegral ℤ (τ.symm a.val) := a.prop.map (τ.symm.toAlgHom.restrictScalars ℤ)
    have hb' : IsIntegral ℤ (τ.symm b.val) := b.prop.map (τ.symm.toAlgHom.restrictScalars ℤ)
    have hqa : a - ⟨_, ha'⟩ ∈ Q := hτ ⟨_, ha'⟩ a (by simp)
    have hqb : b - ⟨_, hb'⟩ ∈ Q := hτ ⟨_, hb'⟩ b (by simp)
    rw [← hψ, RingHom.mem_ker, map_sub, sub_eq_zero] at hqa hqb
    refine ⟨⟨_, ha'⟩, ⟨_, hb'⟩, fun hQ => hb ?_, ?_, ?_⟩
    · rw [← hψ, RingHom.mem_ker] at hQ ⊢
      rw [hqb, hQ]
    · show τ.symm b.val * z = τ.symm a.val
      rw [← hab, map_mul, AlgEquiv.symm_apply_apply]
    · rw [← hqa, ← hqb]
      exact hψab
  have hmap : ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      ∀ R : X, (R = 0 ∨ ∃ x y h, R = Affine.Point.some x y h ∧ ∀ u w, ¬ (res x u ∧ res y w)) →
      (Affine.Point.map (W' := W.toAffine) τ.toAlgHom R = 0 ∨ ∃ x y h,
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom R = Affine.Point.some x y h ∧
          ∀ u w, ¬ (res x u ∧ res y w)) := by
    rintro τ hτ R (hR | ⟨x, y, h, rfl, hbad⟩)
    · exact Or.inl (by rw [hR]; exact map_zero _)
    · exact Or.inr ⟨_, _, _, Affine.Point.map_some _ h, fun u w huw =>
        hbad u w ⟨hτres τ hτ x u huw.1, hτres τ hτ y w huw.2⟩⟩
  refine ⟨fun P P' hPP => ?_, fun P => ?_⟩
  · have h := hinj P.val.val P'.val.val (hker _ (AddMonoidHom.mem_ker.mp P.prop))
      (hker _ (AddMonoidHom.mem_ker.mp P'.prop))
      (by simpa using congrArg (fun T : red.ker => T.val.val) hPP)
    exact Subtype.ext (Subtype.ext h)
  · obtain ⟨R, hR, hRP⟩ := hdiv P.val.val (hker _ (AddMonoidHom.mem_ker.mp P.prop))
    have hRU : R ∈ U := by
      refine (hch.1 R).mpr ⟨fun τ hτ => ?_, fun x y h u w hR' hu hw => ?_⟩
      · have hPU := ((hch.1 P.val.val).mp P.val.prop).1 τ hτ
        refine hinj _ _ (hmap τ hτ R hR) hR ?_
        rw [← map_nsmul, hRP]
        exact hPU
      · exfalso
        rcases hR with h0 | ⟨x', y', h', hR'', hbad⟩
        · rw [h0] at hR'
          exact Affine.Point.some_ne_zero h hR'.symm
        · rw [hR''] at hR'
          cases hR'
          exact hbad u w ⟨hu, hw⟩
    refine ⟨⟨⟨R, hRU⟩, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      rcases hR with h0 | ⟨x, y, h, hR', hbad⟩
      · have h1 : (⟨R, hRU⟩ : U) = 0 := Subtype.ext h0
        rw [h1, map_zero]
      · exact (hch.2 ⟨R, hRU⟩ x y h hR').2 hbad
    · exact Subtype.ext (Subtype.ext (by simpa using hRP))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
