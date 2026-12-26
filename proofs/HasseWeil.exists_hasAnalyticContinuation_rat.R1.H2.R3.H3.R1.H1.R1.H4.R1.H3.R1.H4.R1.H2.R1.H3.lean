import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/af658bc47f21c0f2f713a92847a9f3bccf35f0c9/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/e6524b3a8a7b65f04e19523f27eac589a5af4b4d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/6e4518cb921b0c4cdef1d97e7f9c66ca1f1d3318/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/23823dd411f02df519f4264c9035d5069683ada7/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a9507475e20f1826c85bc4b96b424154c6ae142d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97

open IsDiscreteValuationRing
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Change of variables adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Descending a fixed torsion plane

The two coordinates of a fixed affine point descend separately. The
inclusion of the fixed field induces an injective additive map, so its
inverse on its image descends the entire plane at once. We then transport
the plane along the given field embedding and change of variables.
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

/-- Transport the fixed plane to a changed model over any common extension. -/
theorem descend (E : WeierstrassCurve ℚ) (L : Type) [Field L] [CharZero L] [DecidableEq L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) (l : ℕ)
    (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point)
    (ht : Function.Injective T)
    (hf : ∀ σ ∈ H, ∀ i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) = T i)
    (F K : Type) [Field F] [Algebra ℚ F] [Field K] [CharZero K] [DecidableEq K]
    (ι : F →+* K) (j : IntermediateField.fixedField H →+* K) (C : VariableChange F) :
    ∃ S : (Fin 2 → ZMod l) →+ ((C • E.baseChange F).map ι).toAffine.Point,
      Function.Injective S := by
  let D := IntermediateField.fixedField H
  let u := Affine.Point.map (W' := E.toAffine) D.val.toRingHom.toRatAlgHom
  have hu : Function.Injective u := Affine.Point.map_injective (W' := E.toAffine) D.val.toRingHom.toRatAlgHom
  let e := (AddMonoidHom.ofInjective hu).symm
  have hr (i) : T i ∈ u.range := fixed_preimage E H (T i) fun σ hs => hf σ hs i
  let U := T.codRestrict u.range hr
  have hU : Function.Injective U := fun _ _ h => ht (Subtype.ext_iff.mp h)
  let f := Affine.Point.map (W' := E.toAffine) j.toRatAlgHom
  have hfi : Function.Injective f :=
    Affine.Point.map_injective (W' := E.toAffine) j.toRatAlgHom
  have hb : (E.baseChange F).map ι = E.baseChange K := by
    rw [baseChange, baseChange, map_map]
    exact congrArg E.map (Subsingleton.elim _ _)
  rw [← WeierstrassCurve.map_variableChange, hb]
  let g := pointMap (C.map ι) (E.baseChange K)
  exact ⟨g.comp (f.comp (e.toAddMonoidHom.comp U)),
    (pointMap_injective (C.map ι) (E.baseChange K)).comp (hfi.comp (e.injective.comp hU))⟩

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

private lemma least (a : ℤᵐ⁰) (ha : 1 < a) : WithZero.exp (1 : ℤ) ≤ a := by
  have hz := (zero_lt_one.trans ha).ne'
  have h : 0 < WithZero.log a :=
    (WithZero.lt_log_iff_exp_lt hz).mpr (by simpa using ha)
  exact (WithZero.le_log_iff_exp_le hz).mp (by omega)

/-- Equivalent surjective valuations into the discrete value group agree. -/
private lemma normalized {F : Type} [Field F] {u v : Valuation F ℤᵐ⁰}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (h : u.IsEquiv v) (z : F) : u z = v z := by
  obtain ⟨x, hx⟩ := hu (WithZero.exp 1)
  obtain ⟨y, hy⟩ := hv (WithZero.exp 1)
  have hp : (1 : ℤᵐ⁰) < WithZero.exp 1 := by
    simpa using (WithZero.exp_lt_exp.mpr (show (0 : ℤ) < 1 by decide))
  have he : v x = WithZero.exp 1 := by
    refine le_antisymm ?_ (least _ (h.one_lt_iff_one_lt.mp (hx.symm ▸ hp)))
    rw [← hy, ← h.le_iff_le, hx]
    exact least _ (h.one_lt_iff_one_lt.mpr (hy.symm ▸ hp))
  by_cases h0 : u z = 0
  · exact h0.trans (h.eq_zero.mp h0).symm
  let n := WithZero.log (u z)
  have pow : WithZero.exp (1 : ℤ) ^ n = u z := by
    rw [← WithZero.exp_zsmul, smul_eq_mul, mul_one]
    exact WithZero.exp_log h0
  have hzx : u z = u (x ^ n) := by rw [map_zpow₀, hx, pow]
  rw [h.eq_iff.mp hzx, map_zpow₀, he, pow]

private lemma dvr (v : HeightOneSpectrum (𝓞 ℚ)) (z : v.adicCompletion ℚ) :
    Valued.v z = (maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ) z := by
  let R := v.adicCompletionIntegers ℚ
  let F := v.adicCompletion ℚ
  refine normalized (v.valuedAdicCompletion_surjective ℚ)
    ((maximalIdeal R).valuation_surjective F) ?_ z
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  constructor
  · intro h
    exact (maximalIdeal R).valuation_le_one (⟨x,h⟩ : R)
  · intro h
    obtain ⟨r, rfl⟩ := exists_lift_of_le_one h
    exact r.2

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

private lemma unit_at (v : HeightOneSpectrum (𝓞 ℚ)) (l : ℕ) [Fact l.Prime]
    (hp : 0 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hl : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) < l) :
    Valued.v (l : v.adicCompletion ℚ) = 1 := by
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  haveI : Finite k := (Nat.card_pos_iff.mp hp).2
  letI : Fintype k := Fintype.ofFinite k
  have hu : IsUnit (l : k) := by
    rw [isUnit_iff_not_dvd_char, prime_dvd_char_iff_dvd_card, ← Nat.card_eq_fintype_card]
    exact Nat.not_dvd_of_pos_of_lt hp hl
  have hu' : IsUnit (l : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact hu.ne_zero
  have hz : Valued.v ((l : R) : v.adicCompletion ℚ) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu'
  simpa using hz

end FixedPlane

open NumberField IsDedekindDomain WeierstrassCurve
open scoped Classical WithZero

set_option maxHeartbeats 1400000 in
private theorem plane_descent :
  ∀ (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] (l : ℕ) [Fact l.Prime],
    let F := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange F).minimal R
    0 < Nat.card (IsLocalRing.ResidueField R) → Nat.card (IsLocalRing.ResidueField R) < l →
    ∀ T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point, Function.Injective T →
    (∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), ∀ i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) = T i) →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : DecidableEq K)
      (w : Valuation K ℤᵐ⁰) (ι : F →+* K)
      (U : (Fin 2 → ZMod l) →+ (M.map ι).toAffine.Point),
      w (l : K) = 1 ∧ (∀ z, w (ι z) = (maximalIdeal R).valuation F z) ∧ Function.Injective U := by
  intro E v L _ _ _ _ Q _ _ l _ F R M hp hl T ht hf
  let H := Q.inertia (L ≃ₐ[ℚ] L)
  let D := IntermediateField.fixedField H
  obtain ⟨w, hw, he⟩ := InertiaIndex.index_one v L Q
  obtain ⟨ι, hι⟩ := FixedPlane.embed v D w he
  let K := (w.valuation D).Completion
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap D K).injective
  letI : DecidableEq K := Classical.decEq K
  let j := algebraMap D K
  obtain ⟨U, hu⟩ := PointDescend.descend E L H l T ht hf F K ι j
    ((E.baseChange F).exists_isMinimal R).choose
  refine ⟨K, inferInstance, inferInstance, inferInstance, Valued.v, ι, U, ?_,
    fun z => (hι z).trans (FixedPlane.dvr v z), hu⟩
  rw [← map_natCast ι, hι]
  exact FixedPlane.unit_at v l hp hl

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

open WeierstrassCurve
open scoped WithZero

namespace NodeScale

section
variable {K : Type} [Field K]

private def model (E : WeierstrassCurve K) (a : K) : WeierstrassCurve K :=
  ⟨a * E.a₁, a ^ 2 * E.a₂, a ^ 3 * E.a₃, a ^ 4 * E.a₄, a ^ 6 * E.a₆⟩

private lemma on_model {E : WeierstrassCurve K} {a x y : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0)
    (h : E.toAffine.Nonsingular x y) :
    (model E a).toAffine.Nonsingular (a ^ 2 * x) (a ^ 3 * y) := by
  have hc : model E a = (⟨(Units.mk0 a ha)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp [model, variableChange_def]
  have hd' : (model E a).Δ ≠ 0 := by
    rw [hc, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  have he := (Affine.equation_iff x y).mp h.1
  simp only [Affine.equation_iff, model, toAffine]
  linear_combination a ^ 6 * he

private lemma neg_y (E : WeierstrassCurve K) (a x y : K) :
    (model E a).toAffine.negY (a ^ 2 * x) (a ^ 3 * y) = a ^ 3 * E.toAffine.negY x y := by
  simp only [Affine.negY, model, toAffine]
  ring

private lemma ratio {u : K} (hu : u ≠ 0) (a x y : K) :
    u * (a * x) / (u * y) = a * (x / y) := by
  rw [mul_div_mul_left _ _ hu, mul_div_assoc]

variable [DecidableEq K]

private lemma slope (E : WeierstrassCurve K) {a : K} (ha : a ≠ 0) (x z y w : K) :
    (model E a).toAffine.slope (a ^ 2 * x) (a ^ 2 * z) (a ^ 3 * y) (a ^ 3 * w) =
      a * E.toAffine.slope x z y w := by
  simp only [Affine.slope, neg_y, mul_right_inj' (pow_ne_zero 2 ha),
    mul_right_inj' (pow_ne_zero 3 ha)]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_sub, ← ratio (pow_ne_zero 3 ha) a]
    congr 1
    simp only [model, toAffine]
    ring
  · rw [← mul_sub, ← mul_sub, ← ratio (pow_ne_zero 2 ha) a]
    congr 1
    ring

private def liftPoint {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point → (model E a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (on_model hd ha h)

private noncomputable def liftHom {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point →+ (model E a).toAffine.Point where
  toFun := liftPoint hd ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x = z ∧ y = E.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [liftPoint, Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq (congrArg (a ^ 2 * ·) hxy.1)
          (by rw [neg_y, hxy.2])).symm
      · have hxy' : ¬(a ^ 2 * x = a ^ 2 * z ∧ a ^ 3 * y =
            (model E a).toAffine.negY (a ^ 2 * z) (a ^ 3 * w)) := by
          simpa only [neg_y, mul_right_inj' (pow_ne_zero 2 ha),
            mul_right_inj' (pow_ne_zero 3 ha)] using hxy
        rw [Affine.Point.add_some hxy]
        simp only [liftPoint]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope E ha]
        simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, model, toAffine]
        constructor <;> ring

private lemma injective {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    Function.Injective (liftHom hd ha) := by
  change Function.Injective (liftPoint hd ha)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩) he
  · rfl
  · cases he
  · cases he
  · simpa only [liftPoint, Affine.Point.some.injEq, mul_right_inj' (pow_ne_zero 2 ha),
      mul_right_inj' (pow_ne_zero 3 ha)] using he
end

section
variable {K : Type} [Field K]

-- Outside the integral chart the leading monomials must have equal value.
private lemma bounds (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨ (1 < v x ∧ v x < v y ∧ v y ^ 2 = v x ^ 3) := by
  have h₁ : v (E.a₁ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₂ : v (E.a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [v.map_mul, v.map_pow]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₄ : v (E.a₄ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₆ : v E.a₆ ≤ 1 := hl _ (by simp)
  let m := E.a₁ * x + E.a₃
  let r := E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  have he : y ^ 2 + m * y = x ^ 3 + r := by
    unfold m r
    rw [add_mul, ← add_assoc, ← add_assoc (x ^ 3), ← add_assoc (x ^ 3)]
    exact (Affine.equation_iff x y).mp h.1
  have hm : v m ≤ max (v x) 1 :=
    v.map_add_le (h₁.trans (le_max_left _ _)) ((hl E.a₃ (by simp)).trans (le_max_right _ _))
  have hbig (hy : max (v x) 1 < v y) : v (x ^ 3 + r) = v y ^ 2 := by
    have ht : v (m * y) < v (y ^ 2) := by
      rw [v.map_mul, v.map_pow, pow_two]
      exact mul_lt_mul_of_pos_right (hm.trans_lt hy) (lt_of_le_of_lt zero_le hy)
    rw [← he, v.map_add_eq_of_lt_left ht, v.map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · left
    refine ⟨hx, le_of_not_gt fun hy => ?_⟩
    have hr : v (x ^ 3 + r) ≤ 1 := by
      refine v.map_add_le ?_ (v.map_add_le
        (v.map_add_le (h₂.trans (pow_le_one₀ zero_le hx)) (h₄.trans hx)) h₆)
      rw [v.map_pow]
      exact pow_le_one₀ zero_le hx
    rw [hbig (by rwa [max_eq_right hx])] at hr
    exact (one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge hr
  · have h2 : v x < v x ^ 2 := lt_self_pow₀ hx (by decide)
    have h3 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
    have hr : v (x ^ 3 + r) = v x ^ 3 := by
      have ht : v r < v (x ^ 3) := by
        rw [v.map_pow]
        exact v.map_add_lt (v.map_add_lt (h₂.trans_lt h3) (h₄.trans_lt (h2.trans h3)))
          (h₆.trans_lt (hx.trans (h2.trans h3)))
      rw [v.map_add_eq_of_lt_left ht, v.map_pow]
    rw [max_eq_left hx.le] at hm hbig
    have hy : v x < v y := by
      by_contra! hy
      have hw : v (y ^ 2 + m * y) ≤ v x ^ 2 := by
        apply v.map_add_le
        · rw [v.map_pow]
          exact pow_le_pow_left₀ zero_le hy _
        · rw [v.map_mul, pow_two]
          exact mul_le_mul hm hy zero_le zero_le
      rw [he, hr] at hw
      exact h3.not_ge hw
    exact .inr ⟨hx, hy, (hbig hy).symm.trans hr⟩

private def size (v : Valuation K ℤᵐ⁰) {E : Affine K} : E.Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => v x

private lemma small (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {a : K} (ha : v a < 1) :
    ∀ t ∈ ({(model E a).a₁, (model E a).a₂, (model E a).a₃,
             (model E a).a₄, (model E a).a₆} : Set K), v t < 1 := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp only [model, v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hl _ (by simp))
  all_goals
    simp only [model, v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le ha (by decide))
      (hl _ (by simp))
end

theorem scale (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (l : ℕ) [Fact l.Prime]
    (T : (Fin 2 → ZMod l) →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ¬ ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) :
    ∃ (D : WeierstrassCurve K) (U : (Fin 2 → ZMod l) →+ D.toAffine.Point),
      Function.Injective U ∧
      (∀ x ∈ ({D.a₁, D.a₂, D.a₃, D.a₄, D.a₆} : Set K), v x < 1) ∧
      (∀ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h ∧ v x = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => size v (T j)) Finset.univ_nonempty
  have hmax : 1 < size v (T i) := by
    by_contra! hle
    apply hb
    intro j x y h he
    have hx := (hi j (Finset.mem_univ j)).trans hle
    rw [he] at hx
    exact (bounds v E hl h).resolve_right fun hh => hh.1.not_ge hx
  cases he : T i with
  | zero =>
    rw [he] at hmax
    exact False.elim (hmax.not_ge zero_le_one)
  | some x y h =>
    rw [he] at hmax
    change 1 < v x at hmax
    obtain ⟨_, hxy, hy⟩ := (bounds v E hl h).resolve_left fun hh => hmax.not_ge hh.1
    have hx0 := zero_lt_one.trans hmax
    have hy0 := hx0.trans hxy
    let a := x / y
    have ha : a ≠ 0 := div_ne_zero (v.ne_zero_iff.mp hx0.ne') (v.ne_zero_iff.mp hy0.ne')
    have hva : v a < 1 := by
      rw [show a = x / y from rfl, v.map_div]
      exact (div_lt_one₀ hy0).mpr hxy
    have hu : v a ^ 2 * v x = 1 := by
      rw [show a = x / y from rfl, v.map_div, div_pow, hy, div_mul_eq_mul_div₀, ← pow_succ]
      exact div_self_eq_one₀.mpr (pow_ne_zero 3 hx0.ne')
    have hs := small v E hl hva
    refine ⟨model E a, (liftHom hd ha).comp T, (injective hd ha).comp ht, hs, ?_, ?_⟩
    · intro j z w g hj
      apply (bounds v (model E a) (fun t ht' => (hs t ht').le) g).resolve_right
      intro hz
      apply hz.1.not_ge
      change liftPoint hd ha (T j) = .some z w g at hj
      have hj' := hi j (Finset.mem_univ j)
      rw [he] at hj'
      cases hp : T j with
      | zero =>
        rw [hp] at hj
        cases hj
      | some r s f =>
        rw [hp] at hj hj'
        simp only [liftPoint, Affine.Point.some.injEq] at hj
        rw [← hj.1, v.map_mul, v.map_pow]
        exact (mul_le_mul_of_nonneg_left hj' zero_le).trans hu.le
    · refine ⟨i, a ^ 2 * x, a ^ 3 * y, on_model hd ha h, ?_, ?_⟩
      · change liftPoint hd ha (T i) = _
        simp only [he, liftPoint]
      · rw [v.map_mul, v.map_pow, hu]

end NodeScale

namespace NodeDepth

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K]

private def vert (E : WeierstrassCurve K) (x y : K) : K :=
  2 * y + E.a₁ * x + E.a₃

private def horiz (E : WeierstrassCurve K) (x y : K) : K :=
  3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y

private structure Near (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K) (x y : K) : Prop where
  eqn : E.toAffine.Equation x y
  ix : v x ≤ 1
  iy : v y ≤ 1
  cy : v (vert E x y) < 1
  bx : v (horiz E x y) < 1

variable {v : Valuation K ℤᵐ⁰} {E : WeierstrassCurve K} {x y z w : K}

private lemma small_mul {a b : K} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [v.map_mul]
  exact mul_lt_of_le_one_of_lt ha hb

-- The partial derivatives at two points control the cube of their difference in x.
private lemma close_x (P : Near v E x y) (Q : Near v E z w) : v (x - z) < 1 := by
  have he : (x - z) ^ 3 = (x - z) * (horiz E x y + horiz E z w) -
      (y - w) * (vert E x y + vert E z w) := by
    have hp := (Affine.equation_iff' ..).mp P.eqn
    have hq := (Affine.equation_iff' ..).mp Q.eqn
    unfold horiz vert
    linear_combination 2 * hp - 2 * hq
  have h : v ((x - z) ^ 3) < 1 := by
    rw [he]
    exact v.map_sub_lt (small_mul (v.map_sub_le P.ix Q.ix) (v.map_add_lt P.bx Q.bx))
      (small_mul (v.map_sub_le P.iy Q.iy) (v.map_add_lt P.cy Q.cy))
  rw [v.map_pow] at h
  exact lt_of_not_ge fun hge => h.not_ge (one_le_pow₀ hge)

private lemma node (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) :
    ¬ v (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) < 1 := by
  intro hb
  have he : E.c₄ = (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) ^ 2 -
      24 * (2 * horiz E x y + E.a₁ * vert E x y) := by
    simp only [c₄, b₂, b₄, horiz, vert]
    ring
  have h : v E.c₄ < 1 := by
    rw [he]
    apply v.map_sub_lt
    · rw [v.map_pow]
      exact pow_lt_one₀ zero_le hb (by decide : (2 : ℕ) ≠ 0)
    · have h24 : v (24 : K) ≤ 1 := ofNat_mem v.integer 24
      have h2 : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
      exact small_mul h24 (v.map_add_lt (small_mul h2 P.bx) (small_mul ha P.cy))
  exact h.ne hu

-- Translating the chosen point to the origin makes the last coefficient zero.
private lemma translated (P : Near v E x y) :
    E.Δ = (⟨E.a₁, E.a₂ + 3 * x, vert E x y, horiz E x y, 0⟩ : WeierstrassCurve K).Δ := by
  let C : VariableChange K := ⟨1, x, 0, y⟩
  have hc : C • E = ⟨E.a₁, E.a₂ + 3 * x, vert E x y, horiz E x y, 0⟩ := by
    have h := (Affine.equation_iff' ..).mp P.eqn
    ext <;> simp only [C, variableChange_def, inv_one, one_pow, Units.val_one, vert, horiz]
    all_goals first | ring1 | linear_combination -h
  rw [← hc, variableChange_Δ]
  simp [C]

private def rest (a b c m : K) : K :=
  -(a ^ 2 + 4 * b) ^ 2 * (b - a * m - m ^ 2) - 8 * c * (2 * m + a) ^ 3 -
    27 * c ^ 2 + 9 * (a ^ 2 + 4 * b) * (2 * m + a) * c

private lemma delta_factor (a b c m : K) :
    (⟨a, b, c, m * c, 0⟩ : WeierstrassCurve K).Δ = c ^ 2 * rest a b c m := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, rest]
  ring

private lemma rest_bound {a b c m : K} (ha : a ∈ v.integer) (hb : b ∈ v.integer)
    (hc : c ∈ v.integer) (hm : m ∈ v.integer) : v (rest a b c m) ≤ 1 := by
  let O := v.integer
  have hd : a ^ 2 + 4 * b ∈ O := add_mem (O.pow_mem ha 2) (mul_mem (ofNat_mem O 4) hb)
  have ht : 2 * m + a ∈ O := add_mem (mul_mem (ofNat_mem O 2) hm) ha
  have hf : b - a * m - m ^ 2 ∈ O := sub_mem (sub_mem hb (mul_mem ha hm)) (O.pow_mem hm 2)
  change rest a b c m ∈ O
  unfold rest
  exact add_mem
    (sub_mem
      (sub_mem (mul_mem (neg_mem (O.pow_mem hd 2)) hf)
        (mul_mem (mul_mem (ofNat_mem O 8) hc) (O.pow_mem ht 3)))
      (mul_mem (ofNat_mem O 27) (O.pow_mem hc 2)))
    (mul_mem (mul_mem (mul_mem (ofNat_mem O 9) hd) ht) hc)

variable [DecidableEq K]

private lemma lower (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hb : v E.a₂ ≤ 1)
    (hy : y ≠ E.toAffine.negY x y)
    (h2 : v (E.toAffine.addX x x (E.toAffine.slope x x y y)) ≤ 1) :
    v E.Δ ≤ v (vert E x y) := by
  let m := E.toAffine.slope x x y y
  have hm : v m ≤ 1 := by
    by_contra! h
    have hlt : v E.a₁ * v m < v m ^ 2 :=
      mul_lt_of_le_one_of_lt ha (lt_self_pow₀ h (by decide : 1 < (2 : ℕ)))
    have hsum : v (E.toAffine.addX x x m + x + x + E.a₂) ≤ 1 :=
      v.map_add_le (v.map_add_le (v.map_add_le h2 P.ix) P.ix) hb
    have he : m ^ 2 = E.toAffine.addX x x m + x + x + E.a₂ - E.a₁ * m := by
      unfold Affine.addX
      ring
    have hbad : v (m ^ 2) < v m ^ 2 := by
      rw [he]
      apply v.map_sub_lt (hsum.trans_lt (one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0)))
      rwa [v.map_mul]
    rw [v.map_pow] at hbad
    exact lt_irrefl _ hbad
  have hB : horiz E x y = m * vert E x y := by
    have hc : vert E x y = y - E.toAffine.negY x y := by
      unfold vert Affine.negY
      ring
    unfold m horiz
    rw [hc, Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have hA : E.a₂ + 3 * x ∈ v.integer :=
    add_mem (show E.a₂ ∈ v.integer from hb)
      (mul_mem (ofNat_mem v.integer 3) (show x ∈ v.integer from P.ix))
  have hr := rest_bound (v := v) (a := E.a₁) (c := vert E x y) (m := m) ha hA P.cy.le hm
  rw [translated P, hB, delta_factor, v.map_mul, v.map_pow, pow_two]
  exact (mul_le_of_le_one_right zero_le hr).trans (mul_le_of_le_one_right zero_le P.cy.le)

-- For an ordinary node the two secants through P and ±Q cannot have both
-- the sum of their slopes plus a₁ and the difference of their slopes small.
private lemma separate (P : Near v E x y) (Q : Near v E z w)
    (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) (hx : x ≠ z)
    (hp : v (E.toAffine.addX x z (E.toAffine.slope x z y w) - x) < 1)
    (hq : v (E.toAffine.addX x z (E.toAffine.slope x z y (E.toAffine.negY z w)) - x) < 1) :
    v (vert E x y) ≠ v (vert E z w) := by
  intro heq
  let m := E.toAffine.slope x z y w
  let n := E.toAffine.slope x z y (E.toAffine.negY z w)
  have hm : m * (x - z) = y - w := by
    unfold m
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have hn : n * (x - z) = y - E.toAffine.negY z w := by
    unfold n
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  simp only [Affine.negY] at hn
  have hc : (x - z) * (m + n + E.a₁) = vert E x y := by
    unfold vert
    linear_combination hm + hn
  have hd : (x - z) * (n - m) = vert E z w := by
    unfold vert
    linear_combination hn - hm
  have hv : v (m + n + E.a₁) = v (n - m) := by
    apply mul_left_cancel₀ (v.ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    rw [← v.map_mul, ← v.map_mul, hc, hd, heq]
  have hprod : (n - m) * (m + n + E.a₁) =
      (E.toAffine.addX x z n - x) - (E.toAffine.addX x z m - x) := by
    unfold Affine.addX
    ring
  have hlt : v ((n - m) * (m + n + E.a₁)) < 1 := by
    rw [hprod]
    exact v.map_sub_lt hq hp
  rw [v.map_mul, hv] at hlt
  have hdiff : v (n - m) < 1 :=
    lt_of_not_ge fun hge => hlt.not_ge (one_le_mul_of_one_le_of_one_le hge hge)
  have htan : v (2 * m + E.a₁) < 1 := by
    rw [show 2 * m + E.a₁ = (m + n + E.a₁) - (n - m) by ring]
    exact v.map_sub_lt (hv.trans_lt hdiff) hdiff
  apply node P ha hu
  have hb : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x) =
      (2 * m + E.a₁) ^ 2 - 4 * ((E.toAffine.addX x z m - x) + (z - x)) := by
    unfold Affine.addX
    ring
  rw [hb]
  apply v.map_sub_lt
  · rw [v.map_pow]
    exact pow_lt_one₀ zero_le htan (by decide : (2 : ℕ) ≠ 0)
  · have h4 : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
    exact small_mul h4 (v.map_add_lt hp (close_x Q P))

private lemma near_sum {l : ℕ} (T : ZMod l →+ E.toAffine.Point)
    (hall : ∀ i x y (h : E.toAffine.Nonsingular x y),
      T i = Affine.Point.some x y h → Near v E x y)
    {i j : ZMod l} {p : E.toAffine.Nonsingular x y} {q : E.toAffine.Nonsingular z w}
    (hp : T i = Affine.Point.some x y p) (hq : T j = Affine.Point.some z w q)
    (hne : ¬ (x = z ∧ y = E.toAffine.negY z w)) :
    Near v E (E.toAffine.addX x z (E.toAffine.slope x z y w))
      (E.toAffine.addY x z y (E.toAffine.slope x z y w)) := by
  apply hall (i + j) _ _ (Affine.nonsingular_add p q hne)
  rw [map_add, hp, hq, Affine.Point.add_some hne]

end

private lemma count_depths {N : ℕ} {d : ℤᵐ⁰} (hd : d ≠ 0) (hm : d < 1)
    (f : Fin N → ℤᵐ⁰) (hlo : ∀ i, d ≤ f i) (hhi : ∀ i, f i < 1)
    (hinj : Function.Injective f) : N ≤ (WithZero.log d).natAbs + 1 := by
  have hn (i : Fin N) : f i ≠ 0 := ((zero_lt_iff.mpr hd).trans_le (hlo i)).ne'
  have hd' : WithZero.log d ≤ 0 := by
    simpa only [WithZero.log_one] using (WithZero.log_le_log hd one_ne_zero).mpr hm.le
  have hi (i : Fin N) : WithZero.log (f i) ≤ 0 := by
    simpa only [WithZero.log_one] using (WithZero.log_le_log (hn i) one_ne_zero).mpr (hhi i).le
  have hsize (i : Fin N) : (WithZero.log (f i)).natAbs ≤ (WithZero.log d).natAbs := by
    have h := (WithZero.log_le_log hd (hn i)).mpr (hlo i)
    have a := Int.ofNat_natAbs_of_nonpos hd'
    have b := Int.ofNat_natAbs_of_nonpos (hi i)
    omega
  let code (i : Fin N) : Fin ((WithZero.log d).natAbs + 1) :=
    ⟨(WithZero.log (f i)).natAbs, Nat.lt_succ_of_le (hsize i)⟩
  have hc : Function.Injective code := by
    intro i j h
    have he : WithZero.log (f i) = WithZero.log (f j) :=
      (Int.natAbs_inj_of_nonpos_of_nonpos (hi i) (hi j)).mp (congrArg Fin.val h)
    apply hinj
    exact (WithZero.exp_log (hn i)).symm.trans ((congrArg WithZero.exp he).trans
      (WithZero.exp_log (hn j)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code hc

/-- Bound a cyclic subgroup whose nonzero points all specialise to the node. -/
theorem depth (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (hm : v E.Δ < 1) (hu : v E.c₄ = 1)
    (l : ℕ) [Fact l.Prime] (h5 : 5 ≤ l)
    (T : ZMod l →+ E.toAffine.Point) (ht : Function.Injective T)
    (hs : ∀ i : ZMod l, i ≠ 0 → ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 ∧ v (2 * y + E.a₁ * x + E.a₃) < 1 ∧
        v (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) < 1) :
    l ≤ 2 * (WithZero.log (v E.Δ)).natAbs + 3 := by
  have ha := hl E.a₁ (by simp)
  have hb := hl E.a₂ (by simp)
  have hall (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y)
      (he : T i = Affine.Point.some x y h) : Near v E x y := by
    have hi : i ≠ 0 := by
      intro h0
      rw [h0, map_zero] at he
      exact Affine.Point.some_ne_zero h he.symm
    obtain ⟨hx, hy, hc, hb'⟩ := hs i hi x y h he
    exact ⟨h.1, hx, hy, hc, hb'⟩
  -- The first half of the nonzero residues contains no opposite pair.
  let N := (l - 1) / 2
  let z (i : Fin N) : ZMod l := ((i.val + 1 : ℕ) : ZMod l)
  have vz (i : Fin N) : (z i).val = i.val + 1 := by
    have hi := i.isLt
    unfold N at hi
    exact ZMod.val_natCast_of_lt (by omega)
  have inz : Function.Injective z := by
    intro i j he
    have h : (z i).val = (z j).val := congrArg ZMod.val he
    rw [vz, vz] at h
    exact Fin.ext (Nat.succ.inj h)
  have nsum (i j : Fin N) : z i + z j ≠ 0 := by
    have hi := i.isLt
    have hj := j.isLt
    unfold N at hi hj
    have hlt : i.val + 1 + (j.val + 1) < l := by omega
    intro he
    unfold z at he
    rw [← Nat.cast_add] at he
    have h := (ZMod.val_natCast_of_lt hlt).symm.trans
      ((congrArg (fun a : ZMod l => a.val) he).trans ZMod.val_zero)
    omega
  have points (i : Fin N) : ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      T (z i) = Affine.Point.some x y h := by
    cases he : T (z i) with
    | zero =>
      have h0 : z i = 0 := ht (he.trans (map_zero T).symm)
      exact (nsum i i (by rw [h0, add_zero])).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  choose x y h e using points
  have p (i : Fin N) := hall _ _ _ (h i) (e i)
  let f (i : Fin N) := v (vert E (x i) (y i))
  have hlo (i : Fin N) : v E.Δ ≤ f i := by
    have hy : y i ≠ E.toAffine.negY (x i) (y i) := by
      intro hy
      apply nsum i i
      apply ht
      rw [map_add, e i, Affine.Point.add_self_of_Y_eq hy, map_zero]
    have q := near_sum T hall (e i) (e i) (fun H => hy H.2)
    exact lower (p i) ha hb hy q.ix
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hx : x i ≠ x j := by
      intro he
      rcases (Affine.Point.X_eq_iff (h₁ := h i) (h₂ := h j)).mp he with hp | hn
      · apply hne
        apply inz
        exact ht ((e i).trans (hp.trans (e j).symm))
      · apply nsum i j
        apply ht
        rw [map_add, e i, e j, hn, neg_add_cancel, map_zero]
    have hn : E.toAffine.Nonsingular (x j) (E.toAffine.negY (x j) (y j)) :=
      (Affine.nonsingular_neg ..).mpr (h j)
    have en : T (-(z j)) = Affine.Point.some _ _ hn := by
      rw [map_neg, e j, Affine.Point.neg_some]
    have plus := near_sum T hall (e i) (e j) (fun H => hx H.1)
    have minus := near_sum T hall (e i) en (fun H => hx H.1)
    exact separate (p i) (p j) ha hu hx (close_x plus (p i)) (close_x minus (p i)) hij
  have hn := count_depths (v.ne_zero_iff.mpr hd) hm f hlo (fun i => (p i).cy) hinj
  unfold N at hn
  obtain ⟨k, hk⟩ := (Fact.out : l.Prime).odd_of_ne_two (by omega)
  omega

end NodeDepth

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_Affine_Point_finite_and_ncard_torsion_le_of_isNode.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_torsion_not_inZeroComponentAt_of_ne_residueChar.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.
-- Uses explicit singular coordinates, a common product formula for the
-- two tangent lines and Mathlib's base change on affine points.

namespace NodeCard

open WeierstrassCurve

section
variable {K : Type} [Field K]

private lemma singular_coordinates (W : WeierstrassCurve K) (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y : K,
      y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ∧
      W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    have ha : W.a₁ ≠ 0 := by
      intro h
      apply hu
      rw [c₄_of_char_two, h]
      norm_num
    let x := W.a₃ / W.a₁
    let y := (x ^ 2 + W.a₄) / W.a₁
    have hx : W.a₁ * x = W.a₃ := by unfold x; field_simp
    have hy : W.a₁ * y = x ^ 2 + W.a₄ := by unfold y; field_simp
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [Δ_of_char_two, b₈_of_char_two, ← hx] at hd
      rw [← hx]
      apply mul_left_cancel₀ (pow_ne_zero 6 ha)
      rw [mul_zero]
      linear_combination -hd + W.a₁ ^ 4 * (W.a₁ * y + x ^ 2 + W.a₄) * hy +
        W.a₁ ^ 4 * (W.a₁ ^ 3 * x * y + x ^ 4 + x ^ 2 * W.a₄ + W.a₄ ^ 2) * h2
    · linear_combination hy + (-(x ^ 2) - W.a₂ * x) * h2
    · linear_combination hx + (y + W.a₃) * h2
  · have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hδ : -W.b₂ ^ 3 * W.b₆ + W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 -
        108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆ = 0 := by
      rw [Δ] at hd
      linear_combination 4 * hd + W.b₂ ^ 2 * W.b_relation
    let x := (18 * W.b₆ - W.b₂ * W.b₄) / W.c₄
    let y := -(W.a₁ * x + W.a₃) / 2
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by unfold y; field_simp; ring
    have hf : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆) * hδ
    have hg : 6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination -18 * hδ
    refine ⟨x, y, ?_, ?_, hy⟩
    · apply mul_left_cancel₀ h4
      rw [mul_zero]
      simp only [b₂, b₄, b₆] at hf
      linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - hf
    · apply mul_left_cancel₀ h2
      rw [mul_zero]
      simp only [b₂, b₄] at hg
      linear_combination W.a₁ * hy - hg

private structure Frame (W : WeierstrassCurve K) (x₀ y₀ α : K) : Prop where
  he : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ - (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 0
  hFX : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = 0
  hFY : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0
  hα : α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂) = 0

private lemma exists_frame [IsAlgClosed K] (W : WeierstrassCurve K)
    (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y α : K, Frame W x y α ∧ α ≠ -W.a₁ - α := by
  obtain ⟨x, y, he, hx, hy⟩ := singular_coordinates W hd hu
  let q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C W.a₁ * Polynomial.X -
    Polynomial.C (3 * x + W.a₂)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  have ha : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0 := by simpa [q] using hα
  refine ⟨x, y, α, ⟨he, hx, hy, ha⟩, ?_⟩
  intro h
  have hb : W.b₂ + 12 * x = 0 := by
    rw [b₂]
    linear_combination (2 * α + W.a₁) * h - 4 * ha
  have hc : W.c₄ = (W.b₂ + 12 * x) ^ 2 := by
    simp only [c₄, b₂, b₄]
    linear_combination 48 * hx - 24 * W.a₁ * hy
  exact hu (by rw [hc, hb]; norm_num)

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {W : WeierstrassCurve K} {x₀ y₀ α : K}

private noncomputable def tc (W : WeierstrassCurve K) (x₀ y₀ α : K) : W.toAffine.Point → K
  | .zero => 1
  | .some x y _ => (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀))

private lemma tc_zero : tc W x₀ y₀ α 0 = 1 := rfl

private lemma tc_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    tc W x₀ y₀ α (.some x y h) =
      (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀)) := rfl

variable (hd : Frame W x₀ y₀ α)
include hd

private lemma factor_eq {x y : K} (h : W.toAffine.Equation x y) :
    (y - y₀ - α * (x - x₀)) * (y - y₀ - (-W.a₁ - α) * (x - x₀)) = (x - x₀) ^ 3 := by
  simp only [equation_iff, toAffine] at h
  linear_combination h - hd.he - (x - x₀) * hd.hFX - (y - y₀) * hd.hFY -
    (x - x₀) ^ 2 * hd.hα

private lemma x_ne {x y : K} (h : W.toAffine.Nonsingular x y) : x ≠ x₀ := by
  intro hx
  have hf := factor_eq hd h.1
  simp only [hx, sub_self, mul_zero, sub_zero, zero_pow (by decide : 3 ≠ 0)] at hf
  have hy := sub_eq_zero.mp (mul_self_eq_zero.mp hf)
  rw [hx, hy, nonsingular_iff'] at h
  exact h.2.elim (fun e => e hd.hFX) (fun e => e hd.hFY)

private lemma factors_ne_zero {x y : K} (h : W.toAffine.Nonsingular x y) :
    y - y₀ - α * (x - x₀) ≠ 0 ∧ y - y₀ - (-W.a₁ - α) * (x - x₀) ≠ 0 := by
  rw [← mul_ne_zero_iff, factor_eq hd h.1]
  exact pow_ne_zero _ (sub_ne_zero.mpr (x_ne hd h))

private lemma tc_ne_zero (P : W.toAffine.Point) : tc W x₀ y₀ α P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact one_ne_zero
  · obtain ⟨h₁, h₂⟩ := factors_ne_zero hd h
    exact div_ne_zero h₁ h₂

private lemma eq_zero_of_tc_eq_one (hαβ : α ≠ -W.a₁ - α) (P : W.toAffine.Point)
    (hP : tc W x₀ y₀ α P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [tc_some, div_eq_one_iff_eq (factors_ne_zero hd h).2] at hP
    exfalso
    apply mul_ne_zero (sub_ne_zero.mpr hαβ) (sub_ne_zero.mpr (x_ne hd h))
    linear_combination -hP

variable [DecidableEq K]

private lemma tc_neg (P : W.toAffine.Point) : tc W x₀ y₀ α (-P) = (tc W x₀ y₀ α P)⁻¹ := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, _root_.neg_zero, tc_zero, inv_one]
  · rw [neg_some, tc_some, tc_some, negY, inv_div]
    have eA : -y - W.a₁ * x - W.a₃ - y₀ - α * (x - x₀) = -(y - y₀ - (-W.a₁ - α) * (x - x₀)) := by
      linear_combination -hd.hFY
    have eB : -y - W.a₁ * x - W.a₃ - y₀ - (-W.a₁ - α) * (x - x₀) = -(y - y₀ - α * (x - x₀)) := by
      linear_combination -hd.hFY
    rw [eA, eB, neg_div_neg_eq]

private lemma tc_add (P Q : W.toAffine.Point) :
    tc W x₀ y₀ α (P + Q) = tc W x₀ y₀ α P * tc W x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← zero_def, zero_add, tc_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← zero_def, add_zero, tc_zero, mul_one]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · have e := add_of_Y_eq (h₁ := h₁) (h₂ := h₂) hxy.1 hxy.2
    rw [e, tc_zero, eq_neg_of_add_eq_zero_left e, tc_neg hd, inv_mul_cancel₀ (tc_ne_zero hd _)]
  rw [add_some hxy]
  set L := W.toAffine.slope x₁ x₂ y₁ y₂ with hL
  set x₃ := W.toAffine.addX x₁ x₂ L with hx₃
  set μ := y₁ - L * x₁ with hμ
  have hcubic : Cubic.mk (1 : K) (-L ^ 2 - W.a₁ * L + W.a₂)
      (2 * x₁ * L ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * L + (-W.a₁ * y₁ + W.a₄))
      (-x₁ ^ 2 * L ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * L - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆)) =
      Cubic.mk 1 (-(x₁ + x₂ + x₃)) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) (-(x₁ * x₂ * x₃)) := by
    have key := addPolynomial_slope h₁.left h₂.left hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at key
    exact key
  simp only [Cubic.mk.injEq, true_and] at hcubic
  obtain ⟨hv₁, hv₂, hv₃⟩ := hcubic
  set ν := L * x₀ + μ - y₀ with hν
  have hs₁ : -L ^ 2 - W.a₁ * L + (3 * x₀ + W.a₂) = -((x₁ - x₀) + (x₂ - x₀) + (x₃ - x₀)) := by
    linear_combination hv₁
  have hs₂ : -(2 * L + W.a₁) * ν =
      (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (x₃ - x₀) + (x₂ - x₀) * (x₃ - x₀) := by
    linear_combination hv₂ + 2 * x₀ * hv₁ + L * hd.hFY + hd.hFX
  have hs₃ : -ν ^ 2 = -((x₁ - x₀) * (x₂ - x₀) * (x₃ - x₀)) := by
    linear_combination hv₃ + x₀ * hv₂ + x₀ ^ 2 * hv₁ + ν * hd.hFY + hd.he
  have hy₂ : y₂ = L * x₂ + μ := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁.left h₂.left hx hy
      rw [hμ, ← hx, this]; ring
    · have hL' : L * (x₁ - x₂) = y₁ - y₂ := by
        rw [hL, slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      rw [hμ]
      linear_combination hL'
  have h₃ : W.toAffine.Nonsingular x₃ (W.toAffine.negAddY x₁ x₂ y₁ L) :=
    nonsingular_negAdd h₁ h₂ hxy
  have hneg : W.toAffine.negAddY x₁ x₂ y₁ L = L * x₃ + μ := by
    simp only [negAddY, hμ]; ring
  have hy₁ : y₁ = L * x₁ + μ := by rw [hμ]; ring
  have hprod (t : K) (ht : t ^ 2 + W.a₁ * t - (3 * x₀ + W.a₂) = 0) :
      (y₁ - y₀ - t * (x₁ - x₀)) * (y₂ - y₀ - t * (x₂ - x₀)) *
        (W.toAffine.negAddY x₁ x₂ y₁ L - y₀ - t * (x₃ - x₀)) = ν ^ 3 := by
    rw [hneg, hy₂, hy₁]
    linear_combination (L - t) ^ 3 * hs₃ - ((L - t) ^ 2 * ν) * hs₂ +
      ((L - t) * ν ^ 2) * hs₁ + (ν ^ 2 * (L - t)) * ht
  have hβ : (-W.a₁ - α) ^ 2 + W.a₁ * (-W.a₁ - α) - (3 * x₀ + W.a₂) = 0 := by
    linear_combination hd.hα
  change tc W x₀ y₀ α (-Affine.Point.some _ _ h₃) = _
  rw [tc_neg hd, tc_some, tc_some, tc_some, inv_div, div_mul_div_comm,
    div_eq_div_iff (factors_ne_zero hd h₃).1
      (mul_ne_zero (factors_ne_zero hd h₁).2 (factors_ne_zero hd h₂).2)]
  linear_combination hprod _ hβ - hprod _ hd.hα

private lemma tc_nsmul (P : W.toAffine.Point) (n : ℕ) :
    tc W x₀ y₀ α (n • P) = tc W x₀ y₀ α P ^ n := by
  induction n with
  | zero => rw [zero_smul, tc_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, tc_add hd, ih, pow_succ]

private lemma bound_of_frame (hαβ : α ≠ -W.a₁ - α) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite ∧ {P : W.toAffine.Point | n • P = 0}.ncard ≤ n := by
  let S := {P : W.toAffine.Point | n • P = 0}
  have hinj : Set.InjOn (tc W x₀ y₀ α) S := by
    intro P _ Q _ hPQ
    apply sub_eq_zero.mp
    apply eq_zero_of_tc_eq_one hd hαβ
    rw [sub_eq_add_neg, tc_add hd, tc_neg hd, hPQ, mul_inv_cancel₀ (tc_ne_zero hd Q)]
  let T := (Polynomial.nthRoots n (1 : K)).toFinset
  have himage : tc W x₀ y₀ α '' S ⊆ ↑T := by
    rintro _ ⟨P, hP, rfl⟩
    change n • P = 0 at hP
    unfold T
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← tc_nsmul hd,
      hP, tc_zero]
  refine ⟨Set.Finite.of_finite_image (T.finite_toSet.subset himage) hinj, ?_⟩
  calc S.ncard = (tc W x₀ y₀ α '' S).ncard := (hinj.ncard_image).symm
    _ ≤ (↑T : Set K).ncard := Set.ncard_le_ncard himage T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : K)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

end

theorem bound (k : Type) [Field k] [DecidableEq k] (E : WeierstrassCurve k)
    (hd : E.Δ = 0) (hu : E.c₄ ≠ 0) (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) :
    {P : E.toAffine.Point | l • P = 0}.Finite ∧ {P : E.toAffine.Point | l • P = 0}.ncard ≤ l := by
  classical
  let K := AlgebraicClosure k
  let W := E.baseChange K
  have hΔ : W.Δ = 0 := by simp [W, WeierstrassCurve.baseChange, hd]
  have hc : W.c₄ ≠ 0 := by
    rw [show W = E.map (algebraMap k K) from rfl, map_c₄]
    exact fun h => hu ((algebraMap k K).injective (h.trans (map_zero _).symm))
  obtain ⟨x, y, α, hf, hα⟩ := exists_frame W hΔ hc
  have hpos : 0 < l := Nat.pos_of_ne_zero fun h => hl (by rw [h, Nat.cast_zero])
  obtain ⟨hfin, hcard⟩ := bound_of_frame hf hα hpos
  let g : E.toAffine.Point →+ W.toAffine.Point := Affine.Point.baseChange (W' := E.toAffine) k K
  have hg : Function.Injective g :=
    Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId k K)
  have himage : g '' {P : E.toAffine.Point | l • P = 0} ⊆ {P | l • P = 0} := by
    rintro _ ⟨P, hP, rfl⟩
    rw [Set.mem_setOf_eq] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hinj : Set.InjOn g {P : E.toAffine.Point | l • P = 0} := hg.injOn
  refine ⟨Set.Finite.of_finite_image (hfin.subset himage) hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard himage hfin).trans hcard

end NodeCard

namespace NodeCusp

open WeierstrassCurve

private def cusp (k : Type) [Field k] : Affine k := ⟨0, 0, 0, 0, 0⟩

section
variable {k : Type} [Field k]

private lemma parametrise {x y : k} (h : (cusp k).Nonsingular x y) :
    ∃ r : k, r ≠ 0 ∧ x = r ^ 2 ∧ y = r ^ 3 := by
  have he : y ^ 2 = x ^ 3 := by
    simpa [cusp] using (Affine.equation_iff x y).mp h.1
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa using he
    subst y
    simp [cusp] at h
  have hr : (y / x) ^ 2 = x := by
    rw [div_pow, he, show x ^ 3 = x * x ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  refine ⟨y / x, ?_, hr.symm, ?_⟩
  · intro e
    apply hx
    rw [← hr, e, zero_pow (by decide)]
  · rw [pow_succ, hr, mul_div_cancel₀ y hx]

private lemma power_ratio {r : k} (hr : r ≠ 0) : r ^ 2 / r ^ 3 = 1 / r := by
  rw [div_eq_div_iff (pow_ne_zero 3 hr) hr, one_mul, ← pow_succ]

-- If the line has slope m, its third intersection has parameter m - r - s.
private lemma sum_parameter {r s m : k} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : m * (r + s) = r ^ 2 + r * s + s ^ 2) :
    (cusp k).addX (r ^ 2) (s ^ 2) m / (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m =
      r ^ 2 / r ^ 3 + s ^ 2 / s ^ 3 := by
  let p := r + s - m
  have hps : p * (r + s) = r * s := by
    unfold p
    linear_combination -hm
  have hp : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at hps
    exact mul_ne_zero hr hs hps.symm
  have hx : (cusp k).addX (r ^ 2) (s ^ 2) m = p ^ 2 := by
    simp only [p, cusp, Affine.addX]
    linear_combination 2 * hm
  have hy : (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m = p ^ 3 := by
    simp only [p, cusp, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    linear_combination (2 * r + s - 3 * m) * hm
  rw [hx, hy, power_ratio hp, power_ratio hr, power_ratio hs, one_div_add_one_div hr hs,
    div_eq_div_iff hp (mul_ne_zero hr hs), one_mul, mul_comm (r + s), hps]

variable [DecidableEq k]

private lemma slope_relation {r s : k} (hr : r ≠ 0)
    (h : ¬ (r ^ 2 = s ^ 2 ∧ r ^ 3 = (cusp k).negY (s ^ 2) (s ^ 3))) :
    (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) * (r + s) =
      r ^ 2 + r * s + s ^ 2 := by
  by_cases hx : r ^ 2 = s ^ 2
  · have hy : r ^ 3 ≠ (cusp k).negY (s ^ 2) (s ^ 3) := fun e => h ⟨hx, e⟩
    have hrs : r = s := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right
      intro e
      apply hy
      rw [e]
      simp only [Affine.negY, cusp]
      ring
    subst s
    have ht : (cusp k).slope (r ^ 2) (r ^ 2) (r ^ 3) (r ^ 3) *
        (r ^ 3 - (cusp k).negY (r ^ 2) (r ^ 3)) = 3 * (r ^ 2) ^ 2 := by
      rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      simp [cusp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [Affine.negY, cusp] at ht ⊢
    linear_combination ht
  · have hc : (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) *
        (r ^ 2 - s ^ 2) = r ^ 3 - s ^ 3 := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hne : r ≠ s := fun e => hx (congrArg (· ^ 2) e)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc

private def coordinate : (cusp k).Point → k
  | .zero => 0
  | .some x y _ => x / y

end

private noncomputable def chart (k : Type) [Field k] [DecidableEq k] : (cusp k).Point →+ k where
  toFun := coordinate
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, a⟩) (_ | ⟨z, w, b⟩)
    · exact (zero_add (0 : k)).symm
    · exact (zero_add (z / w)).symm
    · exact (add_zero (x / y)).symm
    · by_cases h : x = z ∧ y = (cusp k).negY z w
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change 0 = x / y + z / w
        rw [h.1, h.2]
        simp [cusp, div_neg]
      · obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
        obtain ⟨s, hs, rfl, rfl⟩ := parametrise b
        rw [Affine.Point.add_some h]
        exact sum_parameter hr hs (slope_relation hr h)

theorem trivial_torsion (k : Type) [Field k] [DecidableEq k] (l : ℕ) (hl : (l : k) ≠ 0) :
    let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 0⟩
    ∀ P : E.toAffine.Point, l • P = 0 → P = 0 := by
  change ∀ P : (cusp k).Point, l • P = 0 → P = 0
  intro P h
  have hm := congrArg (chart k) h
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left hl
  cases P with
  | zero => rfl
  | some x y a =>
    change x / y = 0 at hz
    obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
    exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hr) hz).elim

end NodeCusp

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private lemma red_neg {P : (W.map R.subtype).Point} {Q : (W.map φ).Point}
    (h : Red W φ P Q) : Red W φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨neg_zero, neg_zero⟩
  rw [Affine.Point.neg_some, Affine.Point.neg_some]
  exact red_of_values x (W.negY x y) rfl (Affine.map_negY (W' := W) R.subtype x y)
    rfl (Affine.map_negY (W' := W) φ x y)

private theorem smooth_group {V : Type} [AddCommGroup V]
    (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (T : V →+ (W.map R.subtype).Point) (ht : Function.Injective T)
    (hc : ∀ i : V, ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      T i = Affine.Point.some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup V) (r : U →+ (W.map φ).Point), Function.Injective r ∧
      ∀ i ∉ U, ∀ (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ (W.map φ).Nonsingular (φ x) (φ y) := by
  have hsum {i j : V} {P Q : (W.map φ).Point}
      (hp : Red W φ (T i) P) (hq : Red W φ (T j) Q) :
      Red W φ (T (i + j)) (P + Q) := by
    rw [map_add]
    refine red_add hi hp hq ?_
    intro x y a he
    exact (hc (i+j) x y a (by rw [map_add, he])).1
  let U : AddSubgroup V :=
    { carrier := {i | ∃ Q, Red W φ (T i) Q}
      zero_mem' := ⟨0,Or.inl ⟨map_zero T,rfl⟩⟩
      add_mem' := by
        rintro i j ⟨P,hp⟩ ⟨Q,hq⟩
        exact ⟨P+Q, hsum hp hq⟩
      neg_mem' := by
        rintro i ⟨P,hp⟩
        exact ⟨-P, by rw [map_neg]; exact red_neg hp⟩ }
  have hred (i : U) : ∃ Q, Red W φ (T i.val) Q := i.property
  choose f hf using hred
  let r : U →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨map_zero T,rfl⟩)
      map_add' := fun i j => red_unique (hf (i+j)) (hsum (hf i) (hf j)) }
  refine ⟨U, r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro i e
    rcases hf i with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext (ht (h.trans (map_zero T).symm))
    · change f i = 0 at e
      rw [h] at e
      cases e
  · intro i hi x y a he b
    exact hi ⟨Affine.Point.some _ _ b, Or.inr ⟨x,y,a,b,he,rfl⟩⟩

end IntegralSubgroup

namespace TorsionReduction

open WeierstrassCurve
open scoped WithZero

private lemma killed {k : Type} [Field k] [DecidableEq k] {l : ℕ}
    {U : AddSubgroup (Fin 2 → ZMod l)} {D : WeierstrassCurve k}
    (r : U →+ D.toAffine.Point) (i : U) : l • r i = 0 := by
  have hi : l • i = 0 := Subtype.ext (ZModModule.char_nsmul_eq_zero l i.val)
  rw [← map_nsmul, hi, map_zero]

/-- On the cuspidal equation a singular affine point has zero abscissa. -/
private lemma cusp_zero {k : Type} [Field k] (x y : k)
    (he : (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Equation x y)
    (hs : ¬ (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y) :
    x = 0 := by
  have hy : 2*y = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inr (by simpa using h)⟩
  have hx : 3*x^2 = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inl (by simpa using h)⟩
  have h := (Affine.equation_iff ..).mp he
  simp at h
  apply (pow_eq_zero_iff three_ne_zero).mp
  linear_combination x * hx - y * hy + 2 * h

end TorsionReduction

open WeierstrassCurve IntegralSubgroup TorsionReduction
open scoped WithZero

set_option maxHeartbeats 1200000 in
private theorem smooth :
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) →
    ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → v (l : K) = 1 →
    ∀ T : (Fin 2 → ZMod l) →+ E.toAffine.Point, Function.Injective T →
    (∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    ((∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x < 1) →
      ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h → v x ≠ 1) ∧
    (v E.Δ < 1 → v E.c₄ = 1 →
      ∃ U : AddSubgroup (Fin 2 → ZMod l), Nat.card U ≤ l ∧
      ∀ i ∉ U, ∀ (x y : K) (h : E.toAffine.Nonsingular x y), T i = .some x y h →
        v (2*y + E.a₁*x + E.a₃) < 1 ∧ v (3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y) < 1) := by
  intro K _ _ _ v E hE
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : K) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩
  have e : E = W.map R.subtype := rfl
  rw [e]
  intro l _ _ hl T ht hc
  have hl' : (l : k) ≠ 0 := by
    rw [← map_natCast φ, ne_eq, hz, Subring.coe_natCast]
    exact hl.not_lt
  let D := W.map φ
  obtain ⟨U,r,hr,ho⟩ := smooth_group W.toAffine φ hi T ht hc
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  constructor
  · intro hsmall i x y h he hx
    have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
      ext <;> apply (hz _).mpr <;> apply hsmall <;> simp
    have hnot : i ∉ U := by
      intro hmem
      let j : U := ⟨i,hmem⟩
      have htriv : ∀ P : D.toAffine.Point, l • P = 0 → P = 0 := by
        rw [heD]
        exact NodeCusp.trivial_torsion k l hl'
      have hj : j = 0 := hr ((htriv _ (killed r j)).trans (map_zero r).symm)
      have h0 : i = 0 := congrArg Subtype.val hj
      rw [h0, map_zero] at he
      cases he
    obtain ⟨a,b⟩ := hc i x y h he
    let X : R := ⟨x,a⟩
    let Y : R := ⟨y,b⟩
    have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hnot X Y h he
    have hEq := eqn X Y h
    rw [heD] at hn hEq
    exact hx.not_lt ((hz X).mp (cusp_zero _ _ hEq hn))
  · intro hd hu
    have hd' : D.Δ = 0 := by
      rw [show D = W.map φ from rfl, map_Δ, hz]
      rwa [map_Δ] at hd
    have hu' : D.c₄ ≠ 0 := by
      rw [show D = W.map φ from rfl, map_c₄, ne_eq, hz]
      rw [map_c₄] at hu
      exact hu.not_lt
    obtain ⟨hf,hb⟩ := NodeCard.bound k D hd' hu' l hl'
    have hsize : Nat.card U ≤ l := by
      have ht' := Set.ncard_le_ncard_of_injOn (s := Set.univ) r
        (fun i _ => killed r i) hr.injOn hf
      rw [Set.ncard_univ] at ht'
      exact ht'.trans hb
    refine ⟨U,hsize,?_⟩
    intro i hi x y h he
    obtain ⟨a,b⟩ := hc i x y h he
    let X : R := ⟨x,a⟩
    let Y : R := ⟨y,b⟩
    have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hi X Y h he
    have hs := eqn X Y h
    constructor
    · apply (hz (2*Y + W.a₁*X + W.a₃)).mp
      by_contra h'
      simp only [map_add, map_mul, map_ofNat] at h'
      exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inr h'⟩)
    · have eq : φ (3*X^2 + 2*W.a₂*X + W.a₄ - W.a₁*Y) = 0 := by
        by_contra h'
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h'
        exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inl (sub_ne_zero.mpr
          (sub_ne_zero.mp h').symm)⟩)
      have small (z : R) (h : φ z = 0) : v (R.subtype z) < 1 := (hz z).mp h
      have hh := small _ eq
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hh
      exact hh

private lemma outside_line (l : ℕ) [Fact l.Prime] (U : AddSubgroup (Fin 2 → ZMod l))
    (hu : Nat.card U ≤ l) :
    ∃ f : ZMod l →+ (Fin 2 → ZMod l), Function.Injective f ∧ ∀ i ≠ 0, f i ∉ U := by
  have hi : ∃ i, i ∉ U := by
    by_contra! h
    have eq : U = ⊤ := eq_top_iff.mpr fun i _ => h i
    rw [eq] at hu
    have e : Nat.card (⊤ : AddSubgroup (Fin 2 → ZMod l)) = l^2 := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [e, sq] at hu
    have hl := (Fact.out : l.Prime)
    exact (lt_mul_of_one_lt_right hl.pos hl.one_lt).not_ge hu
  obtain ⟨x, hx⟩ := hi
  have hne : x ≠ 0 := fun h => hx (h.symm ▸ U.zero_mem)
  let f : ZMod l →+ (Fin 2 → ZMod l) :=
    { toFun := fun i => i • x
      map_zero' := zero_smul _ _
      map_add' := fun i j => add_smul i j x }
  refine ⟨f, smul_left_injective _ hne, fun i hi h => hx ?_⟩
  have h' := ZMod.smul_mem (K := U) h i⁻¹
  change i⁻¹ • i • x ∈ U at h'
  rwa [inv_smul_smul₀ hi] at h'

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]


set_option maxHeartbeats 1050000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro E hΔ v R M k p hm
  let F := v.adicCompletion ℚ
  let w₀ := (maximalIdeal R).valuation F
  let b := 2 * (WithZero.log (w₀ M.Δ)).natAbs + 4
  refine ⟨max p b,?_⟩
  intro l _ hl L _ _ _ _ Q _ _ ρ T₀ hinj ha
  by_contra! hu
  have hp : 0 < p := by
    rw [show p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) from residueField_card_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.pos
  obtain ⟨K,kf,kc,de,w,ι,T,hlw,hbase,ht⟩ := plane_descent E v L Q l hp (show p < l by omega)
    T₀ hinj (by intro σ hσ i; rw [ha, hu σ hσ, Matrix.one_mulVec])
  have h5 : 5 ≤ l := by unfold b at hl; omega
  let W := M.map ι
  have hM : M.Δ ≠ 0 := by
    unfold M minimal
    rw [variableChange_Δ, WeierstrassCurve.baseChange, map_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
      ((map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hΔ)
  have hw : W.Δ ≠ 0 := by
    unfold W
    rw [map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hM
  have he : w W.Δ = w₀ M.Δ := by unfold W; rw [map_Δ]; exact hbase _
  have hbad : w W.Δ < 1 := he.trans_lt hm.badReduction
  have hunit : w W.c₄ = 1 := by
    unfold W
    rw [map_c₄, hbase]
    exact hm.multiplicativeReduction
  have hi : ∀ x ∈ ({W.a₁,W.a₂,W.a₃,W.a₄,W.a₆} : Set K), w x ≤ 1 := by
    have hv (x : R) : w (ι (algebraMap R F x)) ≤ 1 := by
      rw [hbase]
      exact (maximalIdeal R).valuation_le_one x
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    unfold W at hx
    rw [← baseChange_integralModel_eq R M] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hv _
  have ht' : ∀ (i : Fin 2 → ZMod l) (x y : K) (h : W.toAffine.Nonsingular x y),
      T i = .some x y h → w x ≤ 1 ∧ w y ≤ 1 := by
    by_contra h
    obtain ⟨D, U, hu, hd', ha, i, x, y, hxy, hu', hx⟩ := NodeScale.scale K w W hi hw l T ht h
    exact (smooth K w D (fun z hz => (hd' z hz).le) l h5 hlw U hu ha).1 hd' i x y hxy hu' hx
  obtain ⟨U, hU, hs⟩ := (smooth K w W hi l h5 hlw T ht ht').2 hbad hunit
  obtain ⟨g, hg, hline⟩ := outside_line l U hU
  have hle := NodeDepth.depth K w W hi hw hbad hunit l h5 (T.comp g) (ht.comp hg) (by
    intro i hi x y h hxy
    exact ⟨(ht' _ _ _ h hxy).1, (ht' _ _ _ h hxy).2, hs _ (hline i hi) x y h hxy⟩)
  rw [he] at hle
  unfold b at hl
  omega
