import OMAStatements.S_mo_315306

open OMA.S_mo_315306 Real

namespace OMA.P_mo_315306

variable {g : Type*} [NormedAddCommGroup g] [NormedSpace ℝ g]

lemma loop_hasDerivAt {X : ℝ → g} (hX : IsLoop X) (θ : ℝ) :
    HasDerivAt X (deriv X θ) θ :=
  ((hX.1.differentiable one_ne_zero) θ).hasDerivAt

lemma loop_contDeriv {X : ℝ → g} (hX : IsLoop X) : Continuous (deriv X) := by
  exact hX.1.continuous_deriv le_rfl

lemma loop_cont {X : ℝ → g} (hX : IsLoop X) : Continuous X :=
  hX.1.continuous

/-- The integral over a period of the derivative of a periodic function vanishes. -/
lemma integral_deriv_periodic {F F' : ℝ → ℝ} (hF : ∀ θ, HasDerivAt F (F' θ) θ)
    (hc : Continuous F') (hp : Function.Periodic F (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), F' θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hc.intervalIntegrable _ _)]
  have := hp 0
  rw [zero_add] at this
  rw [this, sub_self]

lemma bil_hasDerivAt {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {u : ℝ → E} {v : ℝ → F} {u' : E} {v' : F} {θ : ℝ}
    (hu : HasDerivAt u u' θ) (hv : HasDerivAt v v' θ) :
    HasDerivAt (fun x => B (u x) (v x)) (B (u θ) v' + B u' (v θ)) θ := by
  have h1 : HasDerivAt (fun x => B (u x)) (B u') θ := B.hasFDerivAt.comp_hasDerivAt θ hu
  have h2 := h1.clm_apply hv
  convert h2 using 1
  exact add_comm _ _

lemma pair_cont {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (κ : g →L[ℝ] g →L[ℝ] G) {u v : ℝ → g} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun θ => κ (u θ) (v θ)) :=
  (κ.continuous.comp hu).clm_apply hv

end OMA.P_mo_315306

open OMA.P_mo_315306

theorem OMA.solution : type_of% @OMA.S_mo_315306.main := by
  intro g _ _ β κ hβ _hjac hsym hinv
  have hbr : ∀ X Y : ℝ → g, IsLoop X → IsLoop Y → IsLoop (loopBracket β X Y) := by
    intro X Y hX hY
    refine ⟨(β.contDiff.comp hX.1).clm_apply hY.1, fun θ => ?_⟩
    simp only [loopBracket, hX.2 θ, hY.2 θ]
  refine ⟨hbr, ?_, ?_, ?_, ?_⟩
  · -- antisymmetry
    intro X Y hX hY
    have c1 := pair_cont κ (loop_cont hX) (loop_contDeriv hY)
    have c2 := pair_cont κ (loop_cont hY) (loop_contDeriv hX)
    have key : ∫ θ in (0 : ℝ)..(2 * π),
        (κ (X θ) (deriv Y θ) + κ (Y θ) (deriv X θ)) = 0 := by
      apply integral_deriv_periodic (F := fun θ => κ (X θ) (Y θ))
      · intro θ
        refine (bil_hasDerivAt κ (loop_hasDerivAt hX θ) (loop_hasDerivAt hY θ)).congr_deriv ?_
        rw [hsym (Y θ) (deriv X θ)]
      · exact c1.add c2
      · intro θ
        simp only [hX.2 θ, hY.2 θ]
    have h12 := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0) (b := 2 * π)
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    unfold kmCocycle
    linear_combination (2 * π)⁻¹ * (key - h12)
  · -- cocycle identity
    intro X Y Z hX hY hZ
    have cXY := pair_cont β (loop_cont hX) (loop_cont hY)
    have i1 := (pair_cont κ cXY (loop_contDeriv hZ))
    have i2 := (pair_cont κ (pair_cont β (loop_cont hY) (loop_cont hZ)) (loop_contDeriv hX))
    have i3 := (pair_cont κ (pair_cont β (loop_cont hZ) (loop_cont hX)) (loop_contDeriv hY))
    have key : ∫ θ in (0 : ℝ)..(2 * π),
        (κ (β (X θ) (Y θ)) (deriv Z θ) + κ (β (Y θ) (Z θ)) (deriv X θ) +
          κ (β (Z θ) (X θ)) (deriv Y θ)) = 0 := by
      apply integral_deriv_periodic (F := fun θ => κ (β (X θ) (Y θ)) (Z θ))
      · intro θ
        have hb := bil_hasDerivAt β (loop_hasDerivAt hX θ) (loop_hasDerivAt hY θ)
        have h := bil_hasDerivAt κ hb (loop_hasDerivAt hZ θ)
        refine h.congr_deriv ?_
        have e1 : κ (β (Y θ) (Z θ)) (deriv X θ) = κ (β (deriv X θ) (Y θ)) (Z θ) := by
          rw [hsym, hinv]
        have e2 : κ (β (Z θ) (X θ)) (deriv Y θ) = κ (β (X θ) (deriv Y θ)) (Z θ) := by
          rw [hinv, hsym]
        rw [e1, e2, map_add, ContinuousLinearMap.add_apply]
        ring
      · exact (i1.add i2).add i3
      · intro θ
        simp only [hX.2 θ, hY.2 θ, hZ.2 θ]
    have hA : IntervalIntegrable (fun θ => κ (β (X θ) (Y θ)) (deriv Z θ) +
        κ (β (Y θ) (Z θ)) (deriv X θ)) MeasureTheory.volume 0 (2 * π) :=
      (i1.add i2).intervalIntegrable _ _
    have h12 := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0) (b := 2 * π)
      (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)
    have h123 := intervalIntegral.integral_add hA (i3.intervalIntegrable _ _)
    unfold kmCocycle loopBracket
    linear_combination (2 * π)⁻¹ * (key - h123 - h12)
  · -- constant loops
    intro X c
    unfold kmCocycle
    simp
  · -- nontriviality
    intro hκ ⟨φ, hφ⟩
    obtain ⟨a, ha⟩ : ∃ a : g, κ a a ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hκ
      ext x y
      have h1 := hne (x + y)
      simp only [map_add, ContinuousLinearMap.add_apply, hne x, hne y, hsym y x] at h1
      simp only [ContinuousLinearMap.zero_apply]
      linarith
    let X : ℝ → g := fun θ => Real.cos θ • a
    let Y : ℝ → g := fun θ => Real.sin θ • a
    have hX : IsLoop X := ⟨Real.contDiff_cos.smul contDiff_const, fun θ => by
      simp only [X, Real.cos_periodic θ]⟩
    have hY : IsLoop Y := ⟨Real.contDiff_sin.smul contDiff_const, fun θ => by
      simp only [Y, Real.sin_periodic θ]⟩
    have h := hφ X Y hX hY
    have hb : loopBracket β X Y = 0 := by
      funext θ
      simp [loopBracket, X, Y, hβ]
    rw [hb, map_zero] at h
    have hdY : ∀ θ, deriv Y θ = Real.cos θ • a := fun θ =>
      ((Real.hasDerivAt_sin θ).smul_const a).deriv
    have hint : ∫ θ in (0 : ℝ)..(2 * π), κ (X θ) (deriv Y θ) = π * κ a a := by
      have e : (fun θ => κ (X θ) (deriv Y θ)) = fun θ => κ a a * Real.cos θ ^ 2 := by
        funext θ
        rw [hdY θ]
        simp only [X, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [e, intervalIntegral.integral_const_mul, integral_cos_sq]
      simp
      ring
    unfold kmCocycle at h
    rw [hint] at h
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp at h
    exact ha (by linarith)
