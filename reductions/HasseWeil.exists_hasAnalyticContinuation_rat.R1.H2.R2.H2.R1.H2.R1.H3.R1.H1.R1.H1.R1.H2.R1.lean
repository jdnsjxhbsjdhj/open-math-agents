import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @drdedge

/-!
# Good reduction from a rational integral model

Pass to a rational model whose coefficients reduce to the minimal model's
reduction. On that model the identity component consists of the points that do
not reduce to a singular point. The shared filtration statement gives its
reduction map. For good reduction every integral point reduces to a nonsingular
point, so the identity component is all of the inertia-fixed points.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- A rational model with p-integral coefficients reducing to D, with a
Galois-equivariant isomorphism of point groups. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (E : WeierstrassCurve ℚ), E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧ cres W.a₁ D.a₁ ∧ cres W.a₂ D.a₂ ∧
      cres W.a₃ D.a₃ ∧ cres W.a₄ D.a₄ ∧ cres W.a₆ D.a₆ ∧
      ∃ φ : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point ≃+
          (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
        ∀ (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
          φ (Affine.Point.map (W' := E.toAffine) τ.toAlgHom P) =
            Affine.Point.map (W' := W.toAffine) τ.toAlgHom (φ P)

/-- Shared filtration statement: on a p-integral model reducing to D, the points
that do not reduce to a singular point surject onto the smooth locus over
the residue closure, with a kernel that is uniquely divisible away from p. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    ∀ ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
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
    ∃ (U : AddSubgroup X) (red : U →+ Y), Function.Surjective red ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)) ∧
      (∀ P : X, P ∈ U ↔ (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P) ∧
        ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w) ∧
      (∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P))

/-- With smooth reduction every integral point reduces to a nonsingular point. -/
def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    D.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∀ x y, (W.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y → ∀ u w, res x u → res y w →
      (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro model filt smooth v inst Q σ hQ hO hσ ψ hψ hfrob E hE R k hg D X Y fixed
  obtain ⟨W, hW, c1, c2, c3, c4, c6, φ, hφ⟩ := model v E hE
  have hD : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  obtain ⟨U, red, onto, div, mem, act⟩ :=
    filt v Q σ hQ hO ψ hψ hfrob W D hW c1 c2 c3 c4 c6
  let U' : AddSubgroup X := U.comap φ.toAddMonoidHom
  let f : U' →+ U := (φ.toAddMonoidHom.comp U'.subtype).codRestrict U (fun P => P.property)
  have hf (P : U') : (f P).val = φ P.val := rfl
  let back (P : U) : U' := ⟨φ.symm P.val, by
    change φ (φ.symm P.val) ∈ U
    rw [φ.apply_symm_apply]; exact P.property⟩
  have fb (P : U) : f (back P) = P := Subtype.ext (φ.apply_symm_apply P.val)
  have finj : Function.Injective f := fun a b h =>
    Subtype.ext (φ.injective (congrArg Subtype.val h))
  refine ⟨U', red.comp f, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨u, hu⟩ := onto y
    exact ⟨back u, by rw [AddMonoidHom.comp_apply, fb, hu]⟩
  · intro ℓ hl hn
    obtain ⟨dinj, dsurj⟩ := div ℓ hl hn
    have toK (a : (red.comp f).ker) : f a.val ∈ red.ker := a.property
    constructor
    · intro a b hab
      have h1 : (ℓ • (⟨f a.val, toK a⟩ : red.ker)) = ℓ • ⟨f b.val, toK b⟩ := by
        apply Subtype.ext
        change ℓ • f a.val = ℓ • f b.val
        rw [← map_nsmul, ← map_nsmul]
        exact congrArg (fun z : (red.comp f).ker => f z.val) hab
      have h2 := congrArg Subtype.val (dinj h1)
      exact Subtype.ext (finj h2)
    · intro c
      obtain ⟨d, hd⟩ := dsurj ⟨f c.val, toK c⟩
      have hk : back d.val ∈ (red.comp f).ker := by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, fb]
        exact d.property
      refine ⟨⟨back d.val, hk⟩, Subtype.ext (finj ?_)⟩
      change f (ℓ • back d.val) = f c.val
      rw [map_nsmul, fb]
      exact congrArg Subtype.val hd
  · intro P
    change φ P ∈ U ↔ fixed P
    rw [mem]
    have eqv : (∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        Affine.Point.map (W' := W.toAffine) τ.toAlgHom (φ P) = φ P) ↔ fixed P := by
      refine forall_congr' fun τ => forall_congr' fun _ => ?_
      rw [← hφ]
      exact φ.injective.eq_iff
    rw [← eqv]
    refine ⟨fun h => h.1, fun h => ⟨h, fun x y hn u w _ hu hw =>
      smooth v Q ψ hψ W D hD c1 c2 c3 c4 c6 x y hn u w hu hw⟩⟩
  · intro P
    obtain ⟨P', h1, h2⟩ := act (f P)
    refine ⟨back P', ?_, ?_⟩
    · change φ.symm P'.val = _
      rw [h1, hf, ← hφ, φ.symm_apply_apply]
    · rw [AddMonoidHom.comp_apply, fb, h2]
      rfl

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
