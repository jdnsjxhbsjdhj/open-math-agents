import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/e6524b3a8a7b65f04e19523f27eac589a5af4b4d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H3.lean

-- Change of variables adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Descending an inertia-fixed torsion point

The two coordinates of a fixed affine point descend separately. The
inclusion of the fixed field induces an injective additive map, so its
inverse on its image descends the point without changing its order.
We transport it along the given field embedding and change of variables.
-/

namespace PointDescend

open WeierstrassCurve

section Transport

variable {K : Type} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

private def ptX (x : K) : K := (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private def ptY (x y : K) : K := (↑C.u⁻¹ : K) ^ 3 * (y - C.s * x + (C.s * C.r - C.t))

private lemma ptX_injective : Function.Injective (ptX C) := by
  intro x y he
  unfold ptX at he
  have h := mul_left_cancel₀ (pow_ne_zero 2 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma ptY_injective (x : K) : Function.Injective (ptY C x) := by
  intro y z he
  unfold ptY at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma negY_pt (x y : K) :
    (C • W).toAffine.negY (ptX C x) (ptY C x y) = ptY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma addX_pt (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (ptX C x₁) (ptX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, ptX, variableChange_a₁, variableChange_a₂]
  ring

private lemma addY_pt (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, ptX, ptY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃]
  ring

private lemma evalEval_polynomial_pt (x y : K) :
    (C • W).toAffine.polynomial.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  ring

private lemma evalEval_polynomialX_pt (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private lemma evalEval_polynomialY_pt (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma equation_pt_iff (x y : K) :
    (C • W).toAffine.Equation (ptX C x) (ptY C x y) ↔ W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_pt,
    (C.u⁻¹.isUnit.pow 6).mul_right_eq_zero]

private lemma nonsingular_pt_iff (x y : K) :
    (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_pt_iff, evalEval_polynomialX_pt,
    evalEval_polynomialY_pt]
  simp only [ne_eq, (C.u⁻¹.isUnit.pow 4).mul_right_eq_zero, (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ => ?_
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
  · simp only [hY, mul_zero, add_zero, not_true_eq_false, or_false]
  · simp only [hY, not_false_eq_true, or_true]

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (ptY C x₂ y₂) =
      ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hu' : (↑C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : ptY C x₁ y₁ ≠ (C • W).toAffine.negY (ptX C x₁) (ptY C x₁ y₁) := by
      rw [negY_pt]
      exact fun h => hy (ptY_injective C x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      evalEval_polynomialX_pt, evalEval_polynomialY_pt]
    field_simp <;> ring
  · have hx' : ptX C x₁ ≠ ptX C x₂ := fun h => hx (ptX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by
      simp only [ptX]
      ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]
      ring
    rw [hden, hnum]
    field_simp <;> ring

private noncomputable def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private noncomputable def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := pointFun C W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (negY_pt C W x₁ y₂).symm).symm
      · have hxy' : ¬(ptX C x₁ = ptX C x₂ ∧ ptY C x₁ y₁ =
            (C • W).toAffine.negY (ptX C x₂) (ptY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := ptX_injective C hx
          rw [negY_pt] at hy
          exact hxy ⟨rfl, ptY_injective C x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt C W h₁.1 h₂.1 hxy, addX_pt, addY_pt]
        exact ⟨rfl, rfl⟩

private lemma pointMap_injective : Function.Injective (pointMap C W) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x, y, h⟩) he
  · rfl
  · exact (Affine.Point.some_ne_zero ((nonsingular_pt_iff C W x y).mpr h) he).elim

end Transport

private lemma fixed_preimage (E : WeierstrassCurve ℚ) {L : Type}
    [Field L] [CharZero L] [DecidableEq L] (H : Subgroup (L ≃ₐ[ℚ] L))
    (P : (E.baseChange L).toAffine.Point)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) :
    P ∈ (Affine.Point.map (W' := E.toAffine) (IntermediateField.fixedField H).val.toRingHom.toRatAlgHom).range := by
  rcases P with (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · have hxy (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ H) : σ x = x ∧ σ y = y := by
      have he := hf σ hσ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at he
      exact he
    let D := IntermediateField.fixedField H
    let a : D := ⟨x, (IntermediateField.mem_fixedField_iff H x).mpr fun σ hs => (hxy σ hs).1⟩
    let b : D := ⟨y, (IntermediateField.mem_fixedField_iff H y).mpr fun σ hs => (hxy σ hs).2⟩
    have hd : (E.baseChange D).toAffine.Nonsingular a b :=
      (E.toAffine.baseChange_nonsingular D.val.toRingHom.toRatAlgHom.injective a b).mp h
    exact ⟨.some a b hd, rfl⟩

theorem descend (E : WeierstrassCurve ℚ) (L : Type) [Field L] [CharZero L] [DecidableEq L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) (l : ℕ)
    (P : (E.baseChange L).toAffine.Point) (hp : P ≠ 0) (hl : l • P = 0)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P)
    (F K : Type) [Field F] [Algebra ℚ F] [Field K] [CharZero K] [DecidableEq K]
    (ι : F →+* K) (j : IntermediateField.fixedField H →+* K) (C : VariableChange F) :
    ∃ T : ((C • E.baseChange F).map ι).toAffine.Point, T ≠ 0 ∧ l • T = 0 := by
  let D := IntermediateField.fixedField H
  let u := Affine.Point.map (W' := E.toAffine) D.val.toRingHom.toRatAlgHom
  have hu : Function.Injective u := Affine.Point.map_injective (W' := E.toAffine) D.val.toRingHom.toRatAlgHom
  obtain ⟨R,hR⟩ := fixed_preimage E H P hf
  change u R = P at hR
  have hr : R ≠ 0 := by
    intro eq
    rw [eq,map_zero] at hR
    exact hp hR.symm
  have hr' : l • R = 0 := hu (by rw [map_nsmul,hR,hl,map_zero])
  let f := Affine.Point.map (W' := E.toAffine) j.toRatAlgHom
  have hfi : Function.Injective f :=
    Affine.Point.map_injective (W' := E.toAffine) j.toRatAlgHom
  have hb : (E.baseChange F).map ι = E.baseChange K := by
    rw [baseChange, baseChange, map_map]
    exact congrArg E.map (Subsingleton.elim _ _)
  rw [← WeierstrassCurve.map_variableChange, hb]
  let g := pointMap (C.map ι) (E.baseChange K)
  have hg := pointMap_injective (C.map ι) (E.baseChange K)
  refine ⟨g (f R),?_,?_⟩
  · intro h
    have h0 : g (f R) = g (f 0) := by rw [map_zero, map_zero,h]
    exact hr (hfi (hg h0))
  · rw [← map_nsmul, ← map_nsmul, hr',map_zero,map_zero]

end PointDescend

namespace InertiaIndex

open NumberField IsDedekindDomain

private lemma inertia_card (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (G : Type) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Nat.card (Q.inertia G) = Q.ramificationIdx (𝓞 K) := by
  haveI : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  haveI : Finite ((𝓞 K) ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := G) v.asIdeal Q).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G)

/-- The contraction of the chosen prime to its inertia field is unramified. -/
theorem index_one_below (v : HeightOneSpectrum (𝓞 ℚ)) (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    let D := IntermediateField.fixedField (Q.inertia (L ≃ₐ[ℚ] L))
    ∃ w : HeightOneSpectrum (𝓞 D), Q.LiesOver w.asIdeal ∧
      w.asIdeal.LiesOver v.asIdeal ∧ w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  intro D
  let H := Q.inertia (L ≃ₐ[ℚ] L)
  haveI : IsGaloisGroup H D L := IsGaloisGroup.subgroup (L ≃ₐ[ℚ] L) ℚ L H
  let q := Q.under (𝓞 D)
  haveI hQ : Q.LiesOver q := ⟨rfl⟩
  haveI hq : q.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot Q q v.asIdeal
  let w : HeightOneSpectrum (𝓞 D) :=
    ⟨q, Ideal.isPrime_of_liesOver Q q, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩
  refine ⟨w, hQ, hq, ?_⟩
  haveI : Q.LiesOver w.asIdeal := hQ
  have he : Q.ramificationIdx (𝓞 D) = Q.ramificationIdx (𝓞 ℚ) := by
    calc
      _ = Nat.card (Q.inertia H) := (inertia_card D L H w Q).symm
      _ = Nat.card H := Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (show H ≤ H from le_rfl)).toEquiv
      _ = _ := inertia_card ℚ L (L ≃ₐ[ℚ] L) v Q
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 ℚ) q Q
  rw [he, right_eq_mul₀ (Q.ramificationIdx_pos (𝓞 ℚ)).ne'] at ht
  exact ht

theorem index_one (v : HeightOneSpectrum (𝓞 ℚ)) (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    let D := IntermediateField.fixedField (Q.inertia (L ≃ₐ[ℚ] L))
    ∃ w : HeightOneSpectrum (𝓞 D), w.asIdeal.LiesOver v.asIdeal ∧
      w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  obtain ⟨w, _, hw⟩ := index_one_below v L Q
  exact ⟨w, hw⟩

end InertiaIndex

namespace FixedPlane

open IsDedekindDomain IsDiscreteValuationRing NumberField
open scoped Classical WithZero
open UniformSpace

open WithZeroTopology in
private lemma embed (v : HeightOneSpectrum (𝓞 ℚ)) (D : Type) [Field D] [NumberField D]
    (w : HeightOneSpectrum (𝓞 D)) [w.asIdeal.LiesOver v.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    ∃ ι : v.adicCompletion ℚ →+* (w.valuation D).Completion,
      ∀ z, Valued.v (ι z) = Valued.v z := by
  let X := WithVal (v.valuation ℚ)
  let Y := WithVal (w.valuation D)
  let f := algebraMap X Y
  have hf : UniformContinuous f := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (L := D) (K := ℚ) v w
  let g := Completion.mapRingHom f hf.continuous
  refine ⟨g.comp (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom, ?_⟩
  suffices hall : ∀ z : Completion X, Valued.v (g z) = Valued.v z from fun z => hall _
  have hx : Function.Surjective (Valued.v : Completion X → ℤᵐ⁰) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (v.valuation_surjective ℚ)
  have hy : Function.Surjective (Valued.v : Completion Y → ℤᵐ⁰) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (w.valuation_surjective D)
  intro z
  refine Completion.induction_on z ?_ ?_
  · exact isClosed_eq ((Valued.continuous_valuation_of_surjective hy).comp
      (show Continuous g from Completion.continuous_map))
      (Valued.continuous_valuation_of_surjective hx)
  · intro x
    rw [show g x = (f x : Completion Y) from Completion.mapRingHom_coe hf.continuous x,
      Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
    have h := HeightOneSpectrum.valuation_liesOver D v w (WithVal.equiv _ x)
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, he, pow_one] at h
    exact h.symm

end FixedPlane

namespace FiniteCompletion

open IsDedekindDomain NumberField Filter
open scoped WithZero Topology

section Continuity

variable {F K : Type} [Field F] [Field K] [Valued F ℤᵐ⁰] [Valued K ℤᵐ⁰]

open MonoidWithZeroHom.ValueGroup₀ in
private lemma continuous_of_preserves (hf : Function.Surjective (Valued.v : F → ℤᵐ⁰))
    (ι : F →+* K) (hi : ∀ z, Valued.v (ι z) = Valued.v z) : Continuous ι := by
  refine continuous_of_tendsto_nhds_zero ι ?_
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨z, hz⟩ := hf (embedding γ.val)
  have hz0 : Valued.v.restrict z ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, hz]
    exact embedding_unit_ne_zero γ
  rw [Filter.mem_map]
  refine Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ hz0, ?_⟩
  intro x hx
  change ι x ∈ s
  apply hγ
  change Valued.v.restrict (ι x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hi, ← hz]
  exact Valued.v.restrict_lt_iff.mp hx

private lemma lt_one_of_continuous (σ : K →+* K) (hc : Continuous σ)
    {x : K} (hx : Valued.v x < 1) : Valued.v (σ x) < 1 := by
  have ht := (hc.tendsto' 0 0 (map_zero σ)).comp (Valued.tendsto_zero_pow_of_v_lt_one hx)
  have hmem : ∀ᶠ y : K in 𝓝 0, Valued.v y < 1 := by
    refine Valued.mem_nhds_zero.mpr ⟨1, ?_⟩
    intro y hy
    exact Valued.v.restrict_lt_one_iff.mp hy
  obtain ⟨n, hn⟩ := (ht.eventually hmem).exists
  change Valued.v (σ (x ^ n)) < 1 at hn
  rw [map_pow, map_pow] at hn
  exact lt_of_not_ge fun h => hn.not_ge (one_le_pow₀ h)

-- The topology detects strict inequalities against 1. Each value already occurs in F,
-- so the resulting equivalence of valuations is equality.
private lemma aut_preserves [Algebra F K] (hf : Function.Surjective (Valued.v : F → ℤᵐ⁰))
    (hi : ∀ z : F, Valued.v (algebraMap F K z) = Valued.v z)
    (σ : K ≃ₐ[F] K) (hc : Continuous σ) (hc' : Continuous σ.symm) (x : K) :
    Valued.v (σ x) = Valued.v x := by
  let u : Valuation K ℤᵐ⁰ := Valued.v
  have he : u.IsEquiv (u.comap σ.toRingEquiv.toRingHom) := by
    rw [Valuation.isEquiv_iff_val_lt_one]
    intro y
    change Valued.v y < 1 ↔ Valued.v (σ y) < 1
    refine ⟨lt_one_of_continuous σ.toRingEquiv.toRingHom hc, ?_⟩
    intro hy
    have h : Valued.v (σ.symm (σ y)) < 1 :=
      lt_one_of_continuous σ.symm.toRingEquiv.toRingHom hc' hy
    rwa [σ.symm_apply_apply] at h
  obtain ⟨t, ht⟩ := hf (Valued.v x)
  have h : Valued.v (algebraMap F K t) = Valued.v x := (hi t).trans ht
  have hx := he.eq_iff.mp h.symm
  change Valued.v (σ x) = Valued.v (σ (algebraMap F K t)) at hx
  rwa [σ.commutes, h] at hx

end Continuity

open scoped Valued in
theorem build (v : HeightOneSpectrum (𝓞 ℚ)) (D : Type) [Field D] [NumberField D]
    (w : HeightOneSpectrum (𝓞 D)) [w.asIdeal.LiesOver v.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    ∃ A : Algebra (v.adicCompletion ℚ) (w.adicCompletion D),
      letI := A
      (∀ x : v.adicCompletion ℚ,
        Valued.v (algebraMap (v.adicCompletion ℚ) (w.adicCompletion D) x) = Valued.v x) ∧
      FiniteDimensional (v.adicCompletion ℚ) (w.adicCompletion D) ∧
      ∀ σ : w.adicCompletion D ≃ₐ[v.adicCompletion ℚ] w.adicCompletion D,
        ∀ x, Valued.v (σ x) = Valued.v x := by
  obtain ⟨f, hf⟩ := FixedPlane.embed v D w he
  let F := v.adicCompletion ℚ
  let K := w.adicCompletion D
  let ι : F →+* K := (HeightOneSpectrum.adicCompletion.equiv D w).symm.toRingHom.comp f
  letI A : Algebra F K := ι.toAlgebra
  have hi (x : F) : Valued.v (algebraMap F K x) = Valued.v x := hf x
  haveI : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : ContinuousSMul F K := continuousSMul_of_algebraMap F K
    (continuous_of_preserves (v.valuedAdicCompletion_surjective ℚ) (algebraMap F K) hi)
  haveI : FiniteDimensional F K := inferInstance
  refine ⟨A, hi, inferInstance, ?_⟩
  intro σ x
  exact aut_preserves (v.valuedAdicCompletion_surjective ℚ) hi σ
    σ.toLinearMap.continuous_of_finiteDimensional
    σ.symm.toLinearMap.continuous_of_finiteDimensional x

end FiniteCompletion

open NumberField IsDedekindDomain WeierstrassCurve
open scoped Classical WithZero

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro E v l L _ _ _ _ Q _ _ P hp ht hf F R M hl
  let H := Q.inertia (L ≃ₐ[ℚ] L)
  let D := IntermediateField.fixedField H
  obtain ⟨w, hw, he⟩ := InertiaIndex.index_one v L Q
  obtain ⟨A,hb,hfd,ha⟩ := FiniteCompletion.build v D w he
  let K := w.adicCompletion D
  let S := w.adicCompletionIntegers D
  let ι := algebraMap F K
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap D K).injective
  letI : DecidableEq K := Classical.decEq K
  refine ⟨D,inferInstance,inferInstance,w,A,hfd,hb,ha,?_,?_⟩
  · have hu : IsUnit (l : R) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
      exact hl
    have hu' : Valued.v (l : F) = 1 := by
      simpa using (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu)
    have hv : Valued.v (l : K) = 1 := by rw [← map_natCast ι, show Valued.v (ι (l : F)) =
        Valued.v (l : F) from hb _,hu']
    have hs : IsUnit (l : S) :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr (by simpa using hv)
    simpa using (hs.map (IsLocalRing.residue S)).ne_zero
  · exact PointDescend.descend E L H l P hp ht hf F K ι (algebraMap D K)
      ((E.baseChange F).exists_isMinimal R).choose
