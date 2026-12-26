import OMAStatements.S_mo_407628

/-!
# Proof of MO 407628: Regularity of fiber integration between complex analytic spaces

Resolves https://mathoverflow.net/questions/407628 in full:
1. Disproves the general flat-morphism claim using `f(z₀, z₁) = z₀² : ℂ² → ℂ`.
2. Proves the smooth-morphism follow-up for arbitrary reduced pure-dimensional
   complex analytic spaces via smooth product charts, Euclidean `ContDiffBump` gluing,
   fiber integration (`continuous_of_dominated`), biholomorphic change of variables,
   Fubini, and Lelong finite-local-volume summability.
-/

namespace OMA_P_mo_407628

open scoped BigOperators
open MeasureTheory OMA.S_mo_407628

local instance {d : ℕ} (Z : ReducedComplexSpace d) : TopologicalSpace Z.carrier := Z.top
local instance {d : ℕ} (Z : ReducedComplexSpace d) : T2Space Z.carrier := Z.t2
local instance {d : ℕ} (Z : ReducedComplexSpace d) : LocallyCompactSpace Z.carrier :=
  Z.locallyCompact

/-! ## Section 1: Ambient `(p, q)`-form algebra and pullback calculus -/

private lemma jacobianEntry_id {N : ℕ} (x : Fin N → ℂ) (k l : Fin N) :
    jacobianEntry (id : (Fin N → ℂ) → (Fin N → ℂ)) x k l = if k = l then 1 else 0 := by
  unfold jacobianEntry
  rw [fderiv_id]
  simp only [ContinuousLinearMap.id_apply, Pi.single_apply]

private lemma jacobianEntry_congr {M N : ℕ} {F G : (Fin M → ℂ) → (Fin N → ℂ)}
    {x : Fin M → ℂ} (h : F =ᶠ[nhds x] G) (k : Fin N) (l : Fin M) :
    jacobianEntry F x k l = jacobianEntry G x k l := by
  unfold jacobianEntry
  rw [Filter.EventuallyEq.fderiv_eq h]

private lemma jacobianEntry_comp {L M N : ℕ}
    {F : (Fin L → ℂ) → (Fin M → ℂ)} {G : (Fin M → ℂ) → (Fin N → ℂ)} {x : Fin L → ℂ}
    (hG : DifferentiableAt ℂ G (F x)) (hF : DifferentiableAt ℂ F x)
    (k : Fin N) (l : Fin L) :
    jacobianEntry (G ∘ F) x k l =
      ∑ m : Fin M, jacobianEntry G (F x) k m * jacobianEntry F x m l := by
  unfold jacobianEntry
  rw [fderiv_comp x hG hF, ContinuousLinearMap.comp_apply]
  set v : Fin M → ℂ := fderiv ℂ F x (Pi.single l 1)
  have hv : v = ∑ m : Fin M, v m • Pi.single m (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma pullbackForm_id {N p q : ℕ}
    (ω : (Fin N → ℂ) → FormCoeff N p q) (x : Fin N → ℂ) :
    pullbackForm id ω x = ω x := by
  funext K L
  unfold pullbackForm
  have h1 : ∀ I : Fin p → Fin N,
      (∏ a : Fin p, jacobianEntry id x (I a) (K a)) = if I = K then 1 else 0 := by
    intro I
    by_cases hIK : I = K
    · subst hIK
      simp [jacobianEntry_id]
    · simp only [hIK, ite_false]
      have ⟨a, ha⟩ : ∃ a, I a ≠ K a := Function.ne_iff.mp hIK
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [jacobianEntry_id, ha])
  have h2 : ∀ J : Fin q → Fin N,
      (∏ b : Fin q, starRingEnd ℂ (jacobianEntry id x (J b) (L b))) =
        if J = L then 1 else 0 := by
    intro J
    by_cases hJL : J = L
    · subst hJL
      simp [jacobianEntry_id]
    · simp only [hJL, ite_false]
      have ⟨b, hb⟩ : ∃ b, J b ≠ L b := Function.ne_iff.mp hJL
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [jacobianEntry_id, hb])
  simp [h1, h2]

private lemma pullbackForm_congr {M N p q : ℕ}
    {F₁ F₂ : (Fin M → ℂ) → (Fin N → ℂ)}
    {ω₁ ω₂ : (Fin N → ℂ) → FormCoeff N p q} {x : Fin M → ℂ}
    (hF : F₁ =ᶠ[nhds x] F₂) (hω : ω₁ (F₁ x) = ω₂ (F₂ x)) :
    pullbackForm F₁ ω₁ x = pullbackForm F₂ ω₂ x := by
  funext K L
  unfold pullbackForm
  rw [hω]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  have hj : ∀ k l, jacobianEntry F₁ x k l = jacobianEntry F₂ x k l :=
    fun k l => jacobianEntry_congr hF k l
  simp [hj]

private lemma pullbackForm_comp {L M N p q : ℕ}
    {F : (Fin L → ℂ) → (Fin M → ℂ)} {G : (Fin M → ℂ) → (Fin N → ℂ)}
    (ω : (Fin N → ℂ) → FormCoeff N p q) {x : Fin L → ℂ}
    (hG : DifferentiableAt ℂ G (F x)) (hF : DifferentiableAt ℂ F x) :
    pullbackForm (G ∘ F) ω x = pullbackForm F (pullbackForm G ω) x := by
  funext K L'
  unfold pullbackForm
  have hprod1 : ∀ I : Fin p → Fin N,
      (∏ a : Fin p, jacobianEntry (G ∘ F) x (I a) (K a)) =
        ∑ P : Fin p → Fin M,
          (∏ a : Fin p, jacobianEntry G (F x) (I a) (P a)) *
          (∏ a : Fin p, jacobianEntry F x (P a) (K a)) := by
    intro I
    simp_rw [jacobianEntry_comp hG hF, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hprod2 : ∀ J : Fin q → Fin N,
      (∏ b : Fin q, starRingEnd ℂ (jacobianEntry (G ∘ F) x (J b) (L' b))) =
        ∑ Q : Fin q → Fin M,
          (∏ b : Fin q, starRingEnd ℂ (jacobianEntry G (F x) (J b) (Q b))) *
          (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (Q b) (L' b))) := by
    intro J
    have hstep : ∀ b : Fin q,
        starRingEnd ℂ (jacobianEntry (G ∘ F) x (J b) (L' b)) =
          ∑ m : Fin M,
            starRingEnd ℂ (jacobianEntry G (F x) (J b) m) *
            starRingEnd ℂ (jacobianEntry F x m (L' b)) := by
      intro b
      rw [jacobianEntry_comp hG hF, map_sum]
      refine Finset.sum_congr rfl fun m _ => map_mul _ _ _
    simp_rw [hstep, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hprod1, hprod2, Finset.mul_sum, Finset.sum_mul]
  -- Both sides are 4-fold sums over `(I, J, P, Q)` vs `(P, Q, I, J)`; use `Fintype.sum_prod_type`.
  have hL :
      (∑ I : Fin p → Fin N, ∑ J : Fin q → Fin N, ∑ P : Fin p → Fin M, ∑ Q : Fin q → Fin M,
        ω (G (F x)) I J *
          ((∏ a : Fin p, jacobianEntry G (F x) (I a) (P a)) *
            (∏ a : Fin p, jacobianEntry F x (P a) (K a))) *
          ((∏ b : Fin q, starRingEnd ℂ (jacobianEntry G (F x) (J b) (Q b))) *
            (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (Q b) (L' b))))) =
      ∑ ij : (Fin p → Fin N) × (Fin q → Fin N),
        ∑ pq : (Fin p → Fin M) × (Fin q → Fin M),
          ω (G (F x)) ij.1 ij.2 *
            ((∏ a : Fin p, jacobianEntry G (F x) (ij.1 a) (pq.1 a)) *
              (∏ a : Fin p, jacobianEntry F x (pq.1 a) (K a))) *
            ((∏ b : Fin q, starRingEnd ℂ (jacobianEntry G (F x) (ij.2 b) (pq.2 b))) *
              (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (pq.2 b) (L' b)))) := by
    simp only [Fintype.sum_prod_type]
  have hR :
      (∑ P : Fin p → Fin M, ∑ Q : Fin q → Fin M, ∑ I : Fin p → Fin N, ∑ J : Fin q → Fin N,
        ω (G (F x)) I J * (∏ a : Fin p, jacobianEntry G (F x) (I a) (P a)) *
          (∏ b : Fin q, starRingEnd ℂ (jacobianEntry G (F x) (J b) (Q b))) *
          (∏ a : Fin p, jacobianEntry F x (P a) (K a)) *
          (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (Q b) (L' b)))) =
      ∑ pq : (Fin p → Fin M) × (Fin q → Fin M),
        ∑ ij : (Fin p → Fin N) × (Fin q → Fin N),
          ω (G (F x)) ij.1 ij.2 * (∏ a : Fin p, jacobianEntry G (F x) (ij.1 a) (pq.1 a)) *
            (∏ b : Fin q, starRingEnd ℂ (jacobianEntry G (F x) (ij.2 b) (pq.2 b))) *
            (∏ a : Fin p, jacobianEntry F x (pq.1 a) (K a)) *
            (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (pq.2 b) (L' b))) := by
    simp only [Fintype.sum_prod_type]
  simp only [Function.comp_apply]
  conv_lhs =>
    arg 2; ext I; arg 2; ext J
    rw [Finset.sum_comm]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun ij _ => ?_
  ring

private lemma pullbackForm_isAltForm {M N p q : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ)) (ω : (Fin N → ℂ) → FormCoeff N p q) (x : Fin M → ℂ)
    (hω : IsAltForm (ω (F x))) : IsAltForm (pullbackForm F ω x) := by
  constructor
  · intro σ K L
    unfold pullbackForm
    rw [Finset.mul_sum]
    refine Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hI : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) I = I ∘ σ := rfl
    rw [hI, hω.1 σ I J]
    have hprod : (∏ a : Fin p, jacobianEntry F x (I (σ a)) (K (σ a))) =
        ∏ a : Fin p, jacobianEntry F x (I a) (K a) :=
      Equiv.prod_comp σ (fun a => jacobianEntry F x (I a) (K a))
    simp only [Function.comp_apply]
    rw [hprod]
    ring
  · intro τ K L
    unfold pullbackForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N))) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJ : (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N))) J = J ∘ τ := rfl
    rw [hJ, hω.2 τ I J]
    have hprod : (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (J (τ b)) (L (τ b)))) =
        ∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (J b) (L b)) :=
      Equiv.prod_comp τ (fun b => starRingEnd ℂ (jacobianEntry F x (J b) (L b)))
    simp only [Function.comp_apply]
    rw [hprod]
    ring

private lemma pullbackForm_zero {M N p q : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ)) (x : Fin M → ℂ) :
    pullbackForm F (0 : (Fin N → ℂ) → FormCoeff N p q) x = 0 := by
  funext K L
  simp [pullbackForm]

private lemma pullbackForm_add {M N p q : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ))
    (ω₁ ω₂ : (Fin N → ℂ) → FormCoeff N p q) (x : Fin M → ℂ) :
    pullbackForm F (fun z => ω₁ z + ω₂ z) x = pullbackForm F ω₁ x + pullbackForm F ω₂ x := by
  funext K L
  simp only [pullbackForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pullbackForm_smul {M N p q : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (ω : (Fin N → ℂ) → FormCoeff N p q) (x : Fin M → ℂ) :
    pullbackForm F (fun z => c z • ω z) x = c (F x) • pullbackForm F ω x := by
  funext K L
  simp only [pullbackForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

/-- Continuity of the coordinate derivatives of any holomorphic map `F : ℂ^M → ℂ^N` on an open
set `V`, proved via the 1D Cauchy integral formula applied to `dslope`. -/
private lemma continuousOn_jacobianEntry {M N : ℕ}
    {F : (Fin M → ℂ) → (Fin N → ℂ)} {V : Set (Fin M → ℂ)}
    (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (k : Fin N) (l : Fin M) :
    ContinuousOn (fun x => jacobianEntry F x k l) V := by
  intro x₀ hx₀
  apply ContinuousAt.continuousWithinAt
  rcases Metric.isOpen_iff.mp hV x₀ hx₀ with ⟨R, hR, hballR⟩
  set r : ℝ := R / 3
  have hr : 0 < r := by positivity
  have hcl_sub : Metric.closedBall x₀ (2 * r) ⊆ V := by
    intro y hy
    apply hballR
    rw [Metric.mem_ball]
    have : dist y x₀ ≤ 2 * r := Metric.mem_closedBall.mp hy
    dsimp only [r] at this
    linarith
  have hF_cont_cl : ContinuousOn F (Metric.closedBall x₀ (2 * r)) :=
    hF.continuousOn.mono hcl_sub
  -- On `Metric.ball x₀ r`, express `jacobianEntry F x k l` as a Cauchy circle integral.
  have hslice_mem : ∀ x ∈ Metric.ball x₀ r, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      x + z • Pi.single l (1 : ℂ) ∈ Metric.closedBall x₀ (2 * r) := by
    intro x hx z hz
    rw [Metric.mem_closedBall]
    have h1 : dist x x₀ < r := Metric.mem_ball.mp hx
    have h2 : ‖z • Pi.single l (1 : ℂ)‖ ≤ r := by
      rw [norm_smul, Pi.norm_single, norm_one, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    calc dist (x + z • Pi.single l 1) x₀
        ≤ dist (x + z • Pi.single l 1) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖z • Pi.single l (1 : ℂ)‖ + dist x x₀ := by simp [dist_eq_norm]
      _ ≤ r + r := add_le_add h2 h1.le
      _ = 2 * r := by ring
  have hrepr : ∀ x ∈ Metric.ball x₀ r,
      jacobianEntry F x k l =
        (2 * ↑Real.pi * Complex.I)⁻¹ •
          ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ)⁻¹ *
                ((F (x + circleMap 0 r θ • Pi.single l 1) k - F x k) /
                  circleMap 0 r θ)) := by
    intro x hx
    let φ : ℂ → ℂ := fun z => F (x + z • Pi.single l 1) k
    have hφ_diff : DifferentiableOn ℂ φ (Metric.closedBall 0 r) := by
      intro z hz
      have hmem : x + z • Pi.single l 1 ∈ V := hcl_sub (hslice_mem x hx z hz)
      have hdF : DifferentiableAt ℂ F (x + z • Pi.single l 1) :=
        hF.differentiableAt (hV.mem_nhds hmem)
      have hdLine : DifferentiableAt ℂ (fun t : ℂ => x + t • Pi.single l (1 : ℂ)) z :=
        (differentiableAt_const x).add (differentiableAt_id.smul_const _)
      exact ((differentiableAt_apply k _).comp _ (hdF.comp z hdLine)).differentiableWithinAt
    have hjac : jacobianEntry F x k l = deriv φ 0 := by
      unfold jacobianEntry
      have hxV : x ∈ V := hcl_sub (by
        have := hslice_mem x hx 0 (Metric.mem_closedBall_self hr.le)
        simpa using this)
      have hdF : DifferentiableAt ℂ F x := hF.differentiableAt (hV.mem_nhds hxV)
      have hhas : HasDerivAt (fun t : ℂ => x + t • Pi.single l (1 : ℂ)) (Pi.single l 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single l (1 : ℂ)) |>.const_add x
      have hF0 : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • Pi.single l 1) := by
        simpa using hdF.hasFDerivAt
      have hcomp := hF0.comp_hasDerivAt 0 hhas
      have hcompk : HasDerivAt φ ((fderiv ℂ F x) (Pi.single l 1) k) 0 := by
        simpa [φ, Function.comp_def] using
          (ContinuousLinearMap.proj (R := ℂ) k).hasFDerivAt.comp_hasDerivAt 0 hcomp
      exact hcompk.deriv.symm
    rw [hjac]
    have hdiff_open : DifferentiableOn ℂ φ (Metric.ball 0 (R - dist x x₀)) := by
      intro z hz
      have hmem : x + z • Pi.single l 1 ∈ V := by
        apply hballR
        rw [Metric.mem_ball]
        have hnorm : ‖z • Pi.single l (1 : ℂ)‖ = ‖z‖ := by
          rw [norm_smul, Pi.norm_single, norm_one, mul_one]
        have hlt : ‖z‖ < R - dist x x₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        calc dist (x + z • Pi.single l 1) x₀
            ≤ dist (x + z • Pi.single l 1) x + dist x x₀ := dist_triangle _ _ _
          _ = ‖z‖ + dist x x₀ := by simp [dist_eq_norm, hnorm]
          _ < R := by linarith
      have hdF : DifferentiableAt ℂ F (x + z • Pi.single l 1) :=
        hF.differentiableAt (hV.mem_nhds hmem)
      have hdLine : DifferentiableAt ℂ (fun t : ℂ => x + t • Pi.single l (1 : ℂ)) z :=
        (differentiableAt_const x).add (differentiableAt_id.smul_const _)
      exact ((differentiableAt_apply k _).comp _ (hdF.comp z hdLine)).differentiableWithinAt
    have hsub_open : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (R - dist x x₀) := by
      intro z hz
      rw [Metric.mem_ball]
      have h1 : dist x x₀ < r := Metric.mem_ball.mp hx
      have h2 : dist z 0 ≤ r := Metric.mem_closedBall.mp hz
      dsimp only [r] at h1 h2
      linarith
    have hcont_dslope : ContinuousOn (dslope φ 0) (Metric.closedBall 0 r) := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hd0 : DifferentiableAt ℂ φ 0 :=
          hdiff_open.differentiableAt (Metric.isOpen_ball.mem_nhds
            (hsub_open (Metric.mem_closedBall_self hr.le)))
        exact (continuousAt_dslope_same.mpr hd0).continuousWithinAt
      · have hd : DifferentiableAt ℂ φ z :=
          hdiff_open.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_open hz))
        have hev : dslope φ 0 =ᶠ[nhds z] fun t => (φ t - φ 0) / t := by
          filter_upwards [isOpen_ne.mem_nhds hz0] with t ht
          simp [dslope_of_ne _ ht, slope_def_field]
        have hc : ContinuousAt (fun t => (φ t - φ 0) / t) z :=
          (hd.continuousAt.sub continuousAt_const).div continuousAt_id hz0
        exact (hc.congr hev.symm).continuousWithinAt
    have hdiff_off : ∀ z ∈ Metric.ball (0 : ℂ) r \ ({0} : Set ℂ),
        DifferentiableAt ℂ (dslope φ 0) z := by
      intro z ⟨hzb, hz0⟩
      have hne : z ≠ 0 := hz0
      have hd : DifferentiableAt ℂ φ z :=
        hdiff_open.differentiableAt (Metric.isOpen_ball.mem_nhds
          (hsub_open (Metric.ball_subset_closedBall hzb)))
      have hev : dslope φ 0 =ᶠ[nhds z] fun t => (φ t - φ 0) / t := by
        filter_upwards [isOpen_ne.mem_nhds hne] with t ht
        simp [dslope_of_ne _ ht, slope_def_field]
      have hdq : DifferentiableAt ℂ (fun t => (φ t - φ 0) / t) z :=
        (hd.sub (differentiableAt_const _)).div differentiableAt_id hne
      exact hdq.congr_of_eventuallyEq hev
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (Set.countable_singleton (0 : ℂ)) (Metric.mem_ball_self hr) hcont_dslope hdiff_off
    have h0eq : dslope φ 0 0 = deriv φ 0 := dslope_same φ 0
    rw [h0eq] at hcauchy
    have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsolve : deriv φ 0 =
        (2 * ↑Real.pi * Complex.I)⁻¹ • ∮ z in C(0, r), (z - 0)⁻¹ • dslope φ 0 z := by
      rw [hcauchy, inv_smul_smul₀ h2pi]
    rw [hsolve]
    congr 1
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    have hne : circleMap 0 r θ ≠ 0 := by
      simp [circleMap, hr.ne', Complex.exp_ne_zero]
    simp only [sub_zero, dslope_of_ne _ hne, slope_def_field, smul_eq_mul, φ]
    have h0 : x + (0 : ℂ) • Pi.single l 1 = x := by simp
    rw [h0]
  -- Continuity of the parameter-dependent integral on `Metric.ball x₀ r`.
  let G : (Fin M → ℂ) → ℝ → ℂ := fun x θ =>
    deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ)⁻¹ *
        ((F (x + circleMap 0 r θ • Pi.single l 1) k - F x k) /
          circleMap 0 r θ))
  have hcomp_K : IsCompact (Metric.closedBall x₀ (2 * r)) := isCompact_closedBall x₀ (2 * r)
  rcases hcomp_K.exists_bound_of_continuousOn hF_cont_cl with ⟨C, hC⟩
  have hG_cont : ContinuousOn (fun x => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G x θ)
      (Metric.ball x₀ r) := by
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hcont_sub : Continuous (fun (x : Metric.ball x₀ r) => ∫ θ, G x.1 θ ∂μ) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun _ => 2 * C / r) ?_ ?_ ?_ ?_
      · intro x
        have hc : ContinuousOn (fun θ => G x.1 θ) (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
          intro θ _
          have hmem1 : x.1 + circleMap 0 r θ • Pi.single l 1 ∈ Metric.closedBall x₀ (2 * r) :=
            hslice_mem x.1 x.2 _ (by simp [Metric.mem_closedBall, dist_zero_right, circleMap,
              abs_of_pos hr])
          have hmem2 : x.1 ∈ Metric.closedBall x₀ (2 * r) := by
            have := hslice_mem x.1 x.2 0 (Metric.mem_closedBall_self hr.le)
            simpa using this
          have hne : circleMap 0 r θ ≠ 0 := by simp [circleMap, hr.ne', Complex.exp_ne_zero]
          have hF1 : ContinuousAt (fun t => F (x.1 + circleMap 0 r t • Pi.single l 1) k) θ := by
            have hd : ContinuousAt F (x.1 + circleMap 0 r θ • Pi.single l 1) :=
              hF.continuousOn.continuousAt (hV.mem_nhds (hcl_sub hmem1))
            have hline : ContinuousAt (fun t => x.1 + circleMap 0 r t • Pi.single l (1 : ℂ)) θ := by
              fun_prop
            have hcompF : ContinuousAt (fun t => F (x.1 + circleMap 0 r t • Pi.single l 1)) θ :=
              ContinuousAt.comp_of_eq hd hline rfl
            exact (continuous_apply k).continuousAt.comp hcompF
          have hderiv_c : Continuous (fun t => deriv (circleMap 0 r) t) := by
            have : (fun t => deriv (circleMap 0 r) t) = fun t => circleMap 0 r t * Complex.I := by
              ext t; exact deriv_circleMap 0 r t
            rw [this]
            exact (continuous_circleMap 0 r).mul continuous_const
          refine (ContinuousAt.fun_smul hderiv_c.continuousAt ?_).continuousWithinAt
          have hsub_c : ContinuousAt
              (fun t => F (x.1 + circleMap 0 r t • Pi.single l 1) k - F x.1 k) θ :=
            ContinuousAt.fun_sub hF1 continuousAt_const
          have hdiv_c : ContinuousAt
              (fun t => (F (x.1 + circleMap 0 r t • Pi.single l 1) k - F x.1 k) /
                circleMap 0 r t) θ := by
            simpa [div_eq_mul_inv] using
              ContinuousAt.fun_mul hsub_c ((continuous_circleMap 0 r).continuousAt.inv₀ hne)
          exact ContinuousAt.fun_mul ((continuous_circleMap 0 r).continuousAt.inv₀ hne) hdiv_c
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · intro x
        refine (ae_restrict_mem measurableSet_Ioc).mono fun θ _ => ?_
        have hcm_norm : ‖circleMap 0 r θ‖ = r := by
          simp [circleMap, abs_of_pos hr]
        have hderiv_norm : ‖deriv (circleMap 0 r) θ‖ = r := by
          rw [deriv_circleMap, norm_mul, hcm_norm, Complex.norm_I, mul_one]
        have hmem1 : x.1 + circleMap 0 r θ • Pi.single l 1 ∈ Metric.closedBall x₀ (2 * r) :=
          hslice_mem x.1 x.2 _ (by simp [Metric.mem_closedBall, dist_zero_right, hcm_norm])
        have hmem2 : x.1 ∈ Metric.closedBall x₀ (2 * r) := by
          have := hslice_mem x.1 x.2 0 (Metric.mem_closedBall_self hr.le)
          simpa using this
        have hFk1 : ‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k‖ ≤ C :=
          (norm_le_pi_norm _ k).trans (hC _ hmem1)
        have hFk2 : ‖F x.1 k‖ ≤ C := (norm_le_pi_norm _ k).trans (hC _ hmem2)
        have hsub : ‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k - F x.1 k‖ ≤ 2 * C := by
          calc ‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k - F x.1 k‖
              ≤ ‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k‖ + ‖F x.1 k‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add hFk1 hFk2
            _ = 2 * C := by ring
        simp only [G, smul_eq_mul, norm_mul, norm_inv, norm_div, hderiv_norm, hcm_norm]
        have hrne : r ≠ 0 := hr.ne'
        calc r * (r⁻¹ * (‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k - F x.1 k‖ / r))
            = ‖F (x.1 + circleMap 0 r θ • Pi.single l 1) k - F x.1 k‖ / r := by field_simp [hrne]
          _ ≤ 2 * C / r := div_le_div_of_nonneg_right hsub hr.le
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · refine Filter.Eventually.of_forall fun θ => ?_
        have hne : circleMap 0 r θ ≠ 0 := by simp [circleMap, hr.ne', Complex.exp_ne_zero]
        have hF1 : Continuous (fun x : Metric.ball x₀ r =>
            F (x.1 + circleMap 0 r θ • Pi.single l 1) k) := by
          rw [continuous_iff_continuousAt]
          intro x
          have hmem : x.1 + circleMap 0 r θ • Pi.single l 1 ∈ V :=
            hcl_sub (hslice_mem x.1 x.2 _ (by simp [Metric.mem_closedBall, dist_zero_right,
              circleMap, abs_of_pos hr]))
          have hcF : ContinuousAt F (x.1 + circleMap 0 r θ • Pi.single l 1) :=
            hF.continuousOn.continuousAt (hV.mem_nhds hmem)
          have hadd : ContinuousAt
              (fun y : Metric.ball x₀ r => y.1 + circleMap 0 r θ • Pi.single l (1 : ℂ)) x := by
            fun_prop
          have hcompF : ContinuousAt
              (fun y : Metric.ball x₀ r => F (y.1 + circleMap 0 r θ • Pi.single l 1)) x :=
            ContinuousAt.comp_of_eq hcF hadd rfl
          exact (continuous_apply k).continuousAt.comp hcompF
        have hF2 : Continuous (fun x : Metric.ball x₀ r => F x.1 k) := by
          rw [continuous_iff_continuousAt]
          intro x
          have hmem : x.1 ∈ V := hcl_sub (by
            have := hslice_mem x.1 x.2 0 (Metric.mem_closedBall_self hr.le)
            simpa using this)
          exact (continuous_apply k).continuousAt.comp
            ((hF.continuousOn.continuousAt (hV.mem_nhds hmem)).comp
              continuous_subtype_val.continuousAt)
        exact Continuous.fun_smul continuous_const
          (Continuous.fun_mul continuous_const ((Continuous.fun_sub hF1 hF2).div_const _))
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hcont_rhs : ContinuousAt
      (fun x => (2 * ↑Real.pi * Complex.I)⁻¹ •
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G x θ) x₀ :=
    ContinuousAt.fun_smul continuousAt_const (hG_cont.continuousAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr)))
  exact hcont_rhs.congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr)) fun x hx => (hrepr x hx).symm)

private lemma continuousOn_pullbackForm {M N p q : ℕ}
    {F : (Fin M → ℂ) → (Fin N → ℂ)} {V : Set (Fin M → ℂ)} {W : Set (Fin N → ℂ)}
    {ω : (Fin N → ℂ) → FormCoeff N p q}
    (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hmaps : Set.MapsTo F V W)
    (hω : ContinuousOn ω W) :
    ContinuousOn (pullbackForm F ω) V := by
  rw [continuousOn_pi]
  intro K
  rw [continuousOn_pi]
  intro L
  refine continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ => ?_
  have hωIJ : ContinuousOn (fun x => ω (F x) I J) V := by
    have hcomp : ContinuousOn (fun x => ω (F x)) V :=
      hω.comp hF.continuousOn hmaps
    exact ((continuous_apply J).comp (continuous_apply I)).comp_continuousOn hcomp
  have hp1 : ContinuousOn (fun x => ∏ a : Fin p, jacobianEntry F x (I a) (K a)) V :=
    continuousOn_finsetProd _ fun a _ => continuousOn_jacobianEntry hV hF (I a) (K a)
  have hp2 : ContinuousOn
      (fun x => ∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (J b) (L b))) V :=
    continuousOn_finsetProd _ fun b _ =>
      Complex.continuous_conj.comp_continuousOn (continuousOn_jacobianEntry hV hF (J b) (L b))
  exact (hωIJ.mul hp1).mul hp2

private lemma wedgeForm_isAltForm {N p₁ q₁ p₂ q₂ : ℕ}
    (α : FormCoeff N p₁ q₁) (β : FormCoeff N p₂ q₂) :
    IsAltForm (wedgeForm α β) := by
  constructor
  · intro ρ I J
    unfold wedgeForm
    have hmul :
        (Equiv.Perm.sign ρ : ℂ) *
          (((-1 : ℂ) ^ (q₁ * p₂) /
            ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)) *
            ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
              (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
                α (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
                β (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) =
        (((-1 : ℂ) ^ (q₁ * p₂) /
          ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
            (Equiv.Perm.sign (ρ * σ) : ℂ) * (Equiv.Perm.sign τ : ℂ) *
              α (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
              β (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) := by
      rw [← mul_assoc, mul_comm (Equiv.Perm.sign ρ : ℂ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_mul, Units.val_mul, Int.cast_mul]
      ring
    rw [hmul]
    congr 1
    refine Equiv.sum_comp (Equiv.mulLeft ρ⁻¹) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : (Equiv.Perm.sign ρ)⁻¹ = Equiv.Perm.sign ρ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
    have hsign : (Equiv.Perm.sign (ρ⁻¹ * σ) : ℂ) = (Equiv.Perm.sign (ρ * σ) : ℂ) := by
      rw [map_mul, map_mul, map_inv, hinv]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change (Equiv.Perm.sign (ρ⁻¹ * σ) : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        α (fun a => I (ρ ((ρ⁻¹ * σ) (Fin.castAdd p₂ a)))) _ *
        β (fun a => I (ρ ((ρ⁻¹ * σ) (Fin.natAdd p₁ a)))) _ = _
    rw [hsign]
    simp [Equiv.Perm.mul_apply]
  · intro ρ I J
    unfold wedgeForm
    have hmul :
        (Equiv.Perm.sign ρ : ℂ) *
          (((-1 : ℂ) ^ (q₁ * p₂) /
            ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)) *
            ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
              (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
                α (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
                β (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) =
        (((-1 : ℂ) ^ (q₁ * p₂) /
          ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
            (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign (ρ * τ) : ℂ) *
              α (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
              β (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) := by
      rw [← mul_assoc, mul_comm (Equiv.Perm.sign ρ : ℂ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_mul, Units.val_mul, Int.cast_mul]
      ring
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Equiv.sum_comp (Equiv.mulLeft ρ⁻¹) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hinv : (Equiv.Perm.sign ρ)⁻¹ = Equiv.Perm.sign ρ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
    have hsign : (Equiv.Perm.sign (ρ⁻¹ * τ) : ℂ) = (Equiv.Perm.sign (ρ * τ) : ℂ) := by
      rw [map_mul, map_mul, map_inv, hinv]
    change (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign (ρ⁻¹ * τ) : ℂ) *
        α _ (fun b => J (ρ ((ρ⁻¹ * τ) (Fin.castAdd q₂ b)))) *
        β _ (fun b => J (ρ ((ρ⁻¹ * τ) (Fin.natAdd q₁ b)))) = _
    rw [hsign]
    simp [Equiv.Perm.mul_apply]

private lemma pullbackForm_wedgeForm {M N p₁ q₁ p₂ q₂ : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ))
    (α : (Fin N → ℂ) → FormCoeff N p₁ q₁)
    (β : (Fin N → ℂ) → FormCoeff N p₂ q₂) (x : Fin M → ℂ) :
    pullbackForm F (fun z => wedgeForm (α z) (β z)) x =
      wedgeForm (pullbackForm F α x) (pullbackForm F β x) := by
  funext K L
  unfold pullbackForm wedgeForm
  set c : ℂ := ((-1 : ℂ) ^ (q₁ * p₂)) /
    ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)
  have hLHS :
      (∑ I : Fin (p₁ + p₂) → Fin N, ∑ J : Fin (q₁ + q₂) → Fin N,
        (c * ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
            α (F x) (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
            β (F x) (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) *
          (∏ a : Fin (p₁ + p₂), jacobianEntry F x (I a) (K a)) *
          (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (J b) (L b)))) =
      c * ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (∑ I : Fin (p₁ + p₂) → Fin N, ∑ J : Fin (q₁ + q₂) → Fin N,
            α (F x) (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
            β (F x) (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b))) *
            (∏ a : Fin (p₁ + p₂), jacobianEntry F x (I a) (K a)) *
            (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (J b) (L b)))) := by
    have hL1 :
        (∑ I : Fin (p₁ + p₂) → Fin N, ∑ J : Fin (q₁ + q₂) → Fin N,
          (c * ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
            (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
              α (F x) (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
              β (F x) (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))) *
            (∏ a : Fin (p₁ + p₂), jacobianEntry F x (I a) (K a)) *
            (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (J b) (L b)))) =
        c * ∑ ij : (Fin (p₁ + p₂) → Fin N) × (Fin (q₁ + q₂) → Fin N),
          ∑ st : Equiv.Perm (Fin (p₁ + p₂)) × Equiv.Perm (Fin (q₁ + q₂)),
            (Equiv.Perm.sign st.1 : ℂ) * (Equiv.Perm.sign st.2 : ℂ) *
              α (F x) (fun a => ij.1 (st.1 (Fin.castAdd p₂ a)))
                (fun b => ij.2 (st.2 (Fin.castAdd q₂ b))) *
              β (F x) (fun a => ij.1 (st.1 (Fin.natAdd p₁ a)))
                (fun b => ij.2 (st.2 (Fin.natAdd q₁ b))) *
              (∏ a : Fin (p₁ + p₂), jacobianEntry F x (ij.1 a) (K a)) *
              (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (ij.2 b) (L b))) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      ring
    have hR1 :
        (c * ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
            (∑ I : Fin (p₁ + p₂) → Fin N, ∑ J : Fin (q₁ + q₂) → Fin N,
              α (F x) (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
              β (F x) (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b))) *
              (∏ a : Fin (p₁ + p₂), jacobianEntry F x (I a) (K a)) *
              (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (J b) (L b))))) =
        c * ∑ st : Equiv.Perm (Fin (p₁ + p₂)) × Equiv.Perm (Fin (q₁ + q₂)),
          ∑ ij : (Fin (p₁ + p₂) → Fin N) × (Fin (q₁ + q₂) → Fin N),
            (Equiv.Perm.sign st.1 : ℂ) * (Equiv.Perm.sign st.2 : ℂ) *
              α (F x) (fun a => ij.1 (st.1 (Fin.castAdd p₂ a)))
                (fun b => ij.2 (st.2 (Fin.castAdd q₂ b))) *
              β (F x) (fun a => ij.1 (st.1 (Fin.natAdd p₁ a)))
                (fun b => ij.2 (st.2 (Fin.natAdd q₁ b))) *
              (∏ a : Fin (p₁ + p₂), jacobianEntry F x (ij.1 a) (K a)) *
              (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (ij.2 b) (L b))) := by
      congr 1
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      ring
    rw [hL1, hR1, Finset.sum_comm]
  rw [hLHS]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hrhs_assoc :
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ I : Fin p₁ → Fin N, ∑ J : Fin q₁ → Fin N,
          α (F x) I J *
            (∏ a : Fin p₁, jacobianEntry F x (I a) (K (σ (Fin.castAdd p₂ a)))) *
            (∏ b : Fin q₁, starRingEnd ℂ (jacobianEntry F x (J b) (L (τ (Fin.castAdd q₂ b)))))) *
        (∑ I : Fin p₂ → Fin N, ∑ J : Fin q₂ → Fin N,
          β (F x) I J *
            (∏ a : Fin p₂, jacobianEntry F x (I a) (K (σ (Fin.natAdd p₁ a)))) *
            (∏ b : Fin q₂, starRingEnd ℂ (jacobianEntry F x (J b) (L (τ (Fin.natAdd q₁ b)))))) =
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        ((∑ I : Fin p₁ → Fin N, ∑ J : Fin q₁ → Fin N,
          α (F x) I J *
            (∏ a : Fin p₁, jacobianEntry F x (I a) (K (σ (Fin.castAdd p₂ a)))) *
            (∏ b : Fin q₁, starRingEnd ℂ (jacobianEntry F x (J b) (L (τ (Fin.castAdd q₂ b)))))) *
        (∑ I : Fin p₂ → Fin N, ∑ J : Fin q₂ → Fin N,
          β (F x) I J *
            (∏ a : Fin p₂, jacobianEntry F x (I a) (K (σ (Fin.natAdd p₁ a)))) *
            (∏ b : Fin q₂,
              starRingEnd ℂ (jacobianEntry F x (J b) (L (τ (Fin.natAdd q₁ b))))))) := by
    ring
  rw [hrhs_assoc]
  congr 1
  let eP : (Fin p₁ → Fin N) × (Fin p₂ → Fin N) ≃ (Fin (p₁ + p₂) → Fin N) :=
    { toFun := fun p => Fin.addCases p.1 p.2 ∘ σ.symm
      invFun := fun I =>
        (fun a => I (σ (Fin.castAdd p₂ a)), fun a => I (σ (Fin.natAdd p₁ a)))
      left_inv := fun p => by
        ext a <;> simp [Fin.addCases_left, Fin.addCases_right]
      right_inv := fun I => by
        funext k
        simp only [Function.comp_apply]
        have hk := Fin.addCases
          (motive := fun m => Fin.addCases (fun a => I (σ (Fin.castAdd p₂ a)))
            (fun a => I (σ (Fin.natAdd p₁ a))) m = I (σ m))
          (fun a => by simp [Fin.addCases_left])
          (fun a => by simp [Fin.addCases_right])
          (σ.symm k)
        simpa using hk }
  let eQ : (Fin q₁ → Fin N) × (Fin q₂ → Fin N) ≃ (Fin (q₁ + q₂) → Fin N) :=
    { toFun := fun p => Fin.addCases p.1 p.2 ∘ τ.symm
      invFun := fun J =>
        (fun b => J (τ (Fin.castAdd q₂ b)), fun b => J (τ (Fin.natAdd q₁ b)))
      left_inv := fun p => by
        ext b <;> simp [Fin.addCases_left, Fin.addCases_right]
      right_inv := fun J => by
        funext k
        simp only [Function.comp_apply]
        have hk := Fin.addCases
          (motive := fun m => Fin.addCases (fun b => J (τ (Fin.castAdd q₂ b)))
            (fun b => J (τ (Fin.natAdd q₁ b))) m = J (τ m))
          (fun b => by simp [Fin.addCases_left])
          (fun b => by simp [Fin.addCases_right])
          (τ.symm k)
        simpa using hk }
  rw [← Equiv.sum_comp eP]
  conv_lhs =>
    arg 2; ext p
    rw [← Equiv.sum_comp eQ]
  simp only [Fintype.sum_prod_type]
  have hsplitP : ∀ (I₁ : Fin p₁ → Fin N) (I₂ : Fin p₂ → Fin N),
      (∏ a : Fin (p₁ + p₂), jacobianEntry F x (eP (I₁, I₂) a) (K a)) =
        (∏ a : Fin p₁, jacobianEntry F x (I₁ a) (K (σ (Fin.castAdd p₂ a)))) *
        (∏ a : Fin p₂, jacobianEntry F x (I₂ a) (K (σ (Fin.natAdd p₁ a)))) := by
    intro I₁ I₂
    rw [← Equiv.prod_comp σ (fun a => jacobianEntry F x (eP (I₁, I₂) a) (K a))]
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      simp [eP, Fin.addCases_left]
    · refine Finset.prod_congr rfl fun a _ => ?_
      simp [eP, Fin.addCases_right]
  have hsplitQ : ∀ (J₁ : Fin q₁ → Fin N) (J₂ : Fin q₂ → Fin N),
      (∏ b : Fin (q₁ + q₂), starRingEnd ℂ (jacobianEntry F x (eQ (J₁, J₂) b) (L b))) =
        (∏ b : Fin q₁,
          starRingEnd ℂ (jacobianEntry F x (J₁ b) (L (τ (Fin.castAdd q₂ b))))) *
        (∏ b : Fin q₂,
          starRingEnd ℂ (jacobianEntry F x (J₂ b) (L (τ (Fin.natAdd q₁ b))))) := by
    intro J₁ J₂
    rw [← Equiv.prod_comp τ
      (fun b => starRingEnd ℂ (jacobianEntry F x (eQ (J₁, J₂) b) (L b)))]
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp [eQ, Fin.addCases_left]
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp [eQ, Fin.addCases_right]
  simp only [hsplitP, hsplitQ]
  have heP1 : ∀ I₁ I₂, (fun a => eP (I₁, I₂) (σ (Fin.castAdd p₂ a))) = I₁ := by
    intro I₁ I₂; ext a; simp [eP, Fin.addCases_left]
  have heP2 : ∀ I₁ I₂, (fun a => eP (I₁, I₂) (σ (Fin.natAdd p₁ a))) = I₂ := by
    intro I₁ I₂; ext a; simp [eP, Fin.addCases_right]
  have heQ1 : ∀ J₁ J₂, (fun b => eQ (J₁, J₂) (τ (Fin.castAdd q₂ b))) = J₁ := by
    intro J₁ J₂; ext b; simp [eQ, Fin.addCases_left]
  have heQ2 : ∀ J₁ J₂, (fun b => eQ (J₁, J₂) (τ (Fin.natAdd q₁ b))) = J₂ := by
    intro J₁ J₂; ext b; simp [eQ, Fin.addCases_right]
  simp only [heP1, heP2, heQ1, heQ2]
  have hLHS2 :
      (∑ I₁ : Fin p₁ → Fin N, ∑ I₂ : Fin p₂ → Fin N, ∑ J₁ : Fin q₁ → Fin N, ∑ J₂ : Fin q₂ → Fin N,
        α (F x) I₁ J₁ * β (F x) I₂ J₂ *
          ((∏ a : Fin p₁, jacobianEntry F x (I₁ a) (K (σ (Fin.castAdd p₂ a)))) *
            (∏ a : Fin p₂, jacobianEntry F x (I₂ a) (K (σ (Fin.natAdd p₁ a))))) *
          ((∏ b : Fin q₁, starRingEnd ℂ (jacobianEntry F x (J₁ b) (L (τ (Fin.castAdd q₂ b))))) *
            (∏ b : Fin q₂, starRingEnd ℂ (jacobianEntry F x (J₂ b) (L (τ (Fin.natAdd q₁ b))))))) =
      ∑ I₁ : Fin p₁ → Fin N, ∑ J₁ : Fin q₁ → Fin N, ∑ I₂ : Fin p₂ → Fin N, ∑ J₂ : Fin q₂ → Fin N,
        (α (F x) I₁ J₁ *
          (∏ a : Fin p₁, jacobianEntry F x (I₁ a) (K (σ (Fin.castAdd p₂ a)))) *
          (∏ b : Fin q₁, starRingEnd ℂ (jacobianEntry F x (J₁ b) (L (τ (Fin.castAdd q₂ b)))))) *
        (β (F x) I₂ J₂ *
          (∏ a : Fin p₂, jacobianEntry F x (I₂ a) (K (σ (Fin.natAdd p₁ a)))) *
          (∏ b : Fin q₂, starRingEnd ℂ (jacobianEntry F x (J₂ b) (L (τ (Fin.natAdd q₁ b)))))) := by
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun I₂ _ =>
      Finset.sum_congr rfl fun J₂ _ => by ring
  rw [hLHS2]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma isAltForm_eq_zero_of_not_injective_left {N p q : ℕ} {ω : FormCoeff N p q}
    (hω : IsAltForm ω) {I : Fin p → Fin N} {J : Fin q → Fin N}
    (hI : ¬ Function.Injective I) : ω I J = 0 := by
  rw [Function.Injective] at hI
  push Not at hI
  rcases hI with ⟨a, b, hab, hne⟩
  have hswap := hω.1 (Equiv.swap a b) I J
  have hcomp : I ∘ Equiv.swap a b = I := by
    ext k
    simp only [Function.comp_apply]
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
  rw [hcomp, Equiv.Perm.sign_swap hne] at hswap
  have : ω I J = -ω I J := by simpa using hswap
  have h2 : (2 : ℂ) * ω I J = 0 := by
    calc (2 : ℂ) * ω I J = ω I J + ω I J := by ring
      _ = ω I J + (-ω I J) := by nth_rw 2 [this]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma isAltForm_eq_zero_of_not_injective_right {N p q : ℕ} {ω : FormCoeff N p q}
    (hω : IsAltForm ω) {I : Fin p → Fin N} {J : Fin q → Fin N}
    (hJ : ¬ Function.Injective J) : ω I J = 0 := by
  rw [Function.Injective] at hJ
  push Not at hJ
  rcases hJ with ⟨a, b, hab, hne⟩
  have hswap := hω.2 (Equiv.swap a b) I J
  have hcomp : J ∘ Equiv.swap a b = J := by
    ext k
    simp only [Function.comp_apply]
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
  rw [hcomp, Equiv.Perm.sign_swap hne] at hswap
  have : ω I J = -ω I J := by simpa using hswap
  have h2 : (2 : ℂ) * ω I J = 0 := by
    calc (2 : ℂ) * ω I J = ω I J + ω I J := by ring
      _ = ω I J + (-ω I J) := by nth_rw 2 [this]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma pullbackForm_top_eq_normSq_det {d : ℕ}
    (F : (Fin d → ℂ) → (Fin d → ℂ)) (η : (Fin d → ℂ) → FormCoeff d d d) (x : Fin d → ℂ)
    (hη : IsAltForm (η (F x))) :
    pullbackForm F η x id id =
      (Complex.normSq (Matrix.det (Matrix.of (jacobianEntry F x))) : ℂ) * η (F x) id id := by
  unfold pullbackForm
  have hsum1 : ∀ (f : (Fin d → Fin d) → ℂ),
      (∀ I, ¬ Function.Injective I → f I = 0) →
      ∑ I : Fin d → Fin d, f I = ∑ σ : Equiv.Perm (Fin d), f σ := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      (fun σ : Equiv.Perm (Fin d) => (σ : Fin d → Fin d))))]
    · rw [Finset.sum_image]
      intro σ _ τ _ h
      exact Equiv.coe_fn_injective h
    · intro I _ hI
      apply hf I
      intro hinj
      apply hI
      rw [Finset.mem_image]
      exact ⟨Equiv.ofBijective I (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
  rw [hsum1]
  · simp only [id_eq]
    have hinner : ∀ σ : Equiv.Perm (Fin d),
        (∑ J : Fin d → Fin d,
          η (F x) σ J * (∏ a : Fin d, jacobianEntry F x (σ a) a) *
            (∏ b : Fin d, starRingEnd ℂ (jacobianEntry F x (J b) b))) =
        ∑ τ : Equiv.Perm (Fin d),
          η (F x) σ τ * (∏ a : Fin d, jacobianEntry F x (σ a) a) *
            (∏ b : Fin d, starRingEnd ℂ (jacobianEntry F x (τ b) b)) := by
      intro σ
      exact hsum1 _ fun J hJ => by rw [isAltForm_eq_zero_of_not_injective_right hη hJ]; simp
    simp_rw [hinner]
    have hterm : ∀ σ τ : Equiv.Perm (Fin d),
        η (F x) σ τ * (∏ a : Fin d, jacobianEntry F x (σ a) a) *
          (∏ b : Fin d, starRingEnd ℂ (jacobianEntry F x (τ b) b)) =
        ((Equiv.Perm.sign σ : ℂ) * ∏ a : Fin d, jacobianEntry F x (σ a) a) *
        (starRingEnd ℂ ((Equiv.Perm.sign τ : ℂ) * ∏ b : Fin d, jacobianEntry F x (τ b) b)) *
        η (F x) id id := by
      intro σ τ
      have h1 : η (F x) σ τ =
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) * η (F x) id id := by
        have ha := hη.1 σ id τ
        have hb := hη.2 τ id id
        rw [show (id ∘ ⇑τ : Fin d → Fin d) = ⇑τ from rfl] at hb
        rw [show (id ∘ ⇑σ : Fin d → Fin d) = ⇑σ from rfl] at ha
        rw [ha, hb, mul_assoc]
      rw [h1, map_mul, map_prod]
      have hsignConj : starRingEnd ℂ (Equiv.Perm.sign τ : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [hsignConj]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    have hdet : Matrix.det (Matrix.of (jacobianEntry F x)) =
        ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin d, jacobianEntry F x (σ a) a := by
      rw [Matrix.det_apply']
      rfl
    rw [← map_sum, ← hdet, ← Finset.sum_mul, ← hdet]
    have hns : (Complex.normSq (Matrix.det (Matrix.of (jacobianEntry F x))) : ℂ) =
        Matrix.det (Matrix.of (jacobianEntry F x)) *
          starRingEnd ℂ (Matrix.det (Matrix.of (jacobianEntry F x))) := by
      rw [Complex.mul_conj]
    rw [hns]
  · intro I hI
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [isAltForm_eq_zero_of_not_injective_left hη hI]
    simp

private lemma topWedgeCoeff_pullback {d p q : ℕ} (h : p + q = d)
    (F : (Fin d → ℂ) → (Fin d → ℂ))
    (ω₁ : (Fin d → ℂ) → FormCoeff d p p)
    (ω₂ : (Fin d → ℂ) → FormCoeff d q q) (x : Fin d → ℂ) :
    topWedgeCoeff h (pullbackForm F ω₁ x) (pullbackForm F ω₂ x) =
      (Complex.normSq (Matrix.det (Matrix.of (jacobianEntry F x))) : ℂ) *
        topWedgeCoeff h (ω₁ (F x)) (ω₂ (F x)) := by
  subst h
  unfold topWedgeCoeff
  simp only [Fin.cast_refl]
  rw [← pullbackForm_wedgeForm F ω₁ ω₂ x]
  exact pullbackForm_top_eq_normSq_det F (fun z => wedgeForm (ω₁ z) (ω₂ z)) x
    (wedgeForm_isAltForm (ω₁ (F x)) (ω₂ (F x)))

private lemma abs_det_fderiv_real_eq_normSq_det_complex {d : ℕ}
    {F : (Fin d → ℂ) → (Fin d → ℂ)} {x : Fin d → ℂ} :
    |((fderiv ℂ F x).restrictScalars ℝ).det| =
      Complex.normSq (Matrix.det (Matrix.of (jacobianEntry F x))) := by
  have h1 : ((fderiv ℂ F x).restrictScalars ℝ).det =
      LinearMap.det ((fderiv ℂ F x).toLinearMap.restrictScalars ℝ) := rfl
  rw [h1, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have h2 : LinearMap.det (fderiv ℂ F x).toLinearMap =
      Matrix.det (Matrix.of (jacobianEntry F x)) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin d))]
    congr 1
  rw [h2, abs_of_nonneg (Complex.normSq_nonneg _)]

/-! ## Section 2: Counterexample disproving `FlatFiberIntegrationContinuous` -/

private lemma germ_compTendsto_zero {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l₁ l₂) :
    (0 : Filter.Germ l₂ ℂ).compTendsto f hf = 0 := rfl

private lemma germ_compTendsto_one {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l₁ l₂) :
    (1 : Filter.Germ l₂ ℂ).compTendsto f hf = 1 := rfl

private lemma germ_compTendsto_neg {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l₁ l₂) (g : Filter.Germ l₂ ℂ) :
    (-g).compTendsto f hf = -(g.compTendsto f hf) := by
  induction g using Filter.Germ.inductionOn with
  | h φ => rfl

private lemma germ_compTendsto_mul {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    (f : α → β) (hf : Filter.Tendsto f l₁ l₂) (g₁ g₂ : Filter.Germ l₂ ℂ) :
    (g₁ * g₂).compTendsto f hf = g₁.compTendsto f hf * g₂.compTendsto f hf := by
  induction g₁ using Filter.Germ.inductionOn with
  | h φ₁ =>
    induction g₂ using Filter.Germ.inductionOn with
    | h φ₂ => rfl

/-- The smooth affine complex space `ℂ^d` as a `ReducedComplexSpace d`. -/
private noncomputable abbrev complexAffineSpace (d : ℕ) : ReducedComplexSpace d where
  carrier := Fin d → ℂ
  top := inferInstance
  t2 := inferInstance
  locallyCompact := inferInstance
  ModelIdx := Unit
  modelDim := fun _ => d
  modelOpen := fun _ => Set.univ
  modelAmb := fun _ => Set.univ
  modelEmb := fun _ => id
  isOpen_modelOpen := fun _ => isOpen_univ
  isOpen_modelAmb := fun _ => isOpen_univ
  modelEmb_mapsTo := fun _ _ _ => Set.mem_univ _
  modelEmb_injOn := fun _ => Set.injOn_id _
  modelEmb_continuousOn := fun _ => continuousOn_id
  modelEmb_isOpen_image := fun _ U _ hU => ⟨U, hU, by simp⟩
  modelEmb_closed_in_amb := fun _ => ⟨Set.univ, isClosed_univ, by simp⟩
  modelEmb_analytic_zero := fun _ w _ =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ w, Set.Subset.rfl, 0, Fin.elim0,
      fun a => Fin.elim0 a, by ext z; simp⟩
  model_cover := fun _ => ⟨(), Set.mem_univ _⟩
  model_compat := fun _ _ z _ _ =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ z, Set.Subset.rfl, id,
      differentiableOn_id, fun _ _ => Set.mem_univ _, fun _ _ _ => rfl⟩
  regLocus := Set.univ
  isOpen_regLocus := isOpen_univ
  dense_regLocus := dense_univ
  regChartOpen := fun k => if k = 0 then Set.univ else ∅
  regChartTarget := fun k => if k = 0 then Set.univ else ∅
  regChartMap := fun _ => id
  regChartInv := fun _ => id
  isOpen_regChartOpen := fun k => by split_ifs <;> simp [isOpen_univ, isOpen_empty]
  isOpen_regChartTarget := fun k => by split_ifs <;> simp [isOpen_univ, isOpen_empty]
  regChartOpen_subset := fun _ => Set.subset_univ _
  regChart_cover := fun z _ => Set.mem_iUnion.mpr ⟨0, by simp⟩
  regChartMap_mapsTo := fun k z hz => by simpa using hz
  regChartInv_mapsTo := fun k w hw => by simpa using hw
  regChart_left_inv := fun _ _ _ => rfl
  regChart_right_inv := fun _ _ _ => rfl
  regChartMap_continuousOn := fun _ => continuousOn_id
  regChartInv_continuousOn := fun _ => continuousOn_id
  regChart_holomorphic_transition := fun _ _ => differentiableOn_id
  regChart_model_holomorphic := fun _ _ => differentiableOn_id
  regChart_model_retract := fun _ _ z _ _ =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ z, Set.Subset.rfl, id,
      differentiableOn_id, fun _ _ _ => rfl⟩
  lelong_integrable := fun _ K hK _ k => by
    by_cases hk : k = 0
    · subst hk
      have hconst : wirtingerVolDensity (id ∘ (id : (Fin d → ℂ) → (Fin d → ℂ))) =
          fun _ => ((d.factorial : ℕ) : ℝ) := by
        funext z
        unfold wirtingerVolDensity
        have hdet : ∀ I : Fin d → Fin d,
            ‖Matrix.det (Matrix.of fun a b => jacobianEntry id z (I a) b)‖ ^ 2 =
              if Function.Injective I then (1 : ℝ) else 0 := by
          intro I
          by_cases hI : Function.Injective I
          · simp only [hI, ite_true]
            let σ : Equiv.Perm (Fin d) :=
              Equiv.ofBijective I (Finite.injective_iff_bijective.mp hI)
            have hM : (Matrix.of fun a b => jacobianEntry id z (I a) b) =
                Matrix.submatrix (1 : Matrix (Fin d) (Fin d) ℂ) σ id := by
              ext a b
              simp [jacobianEntry_id, Matrix.one_apply, σ]
            rw [hM, Matrix.det_permute, Matrix.det_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          · simp only [hI, ite_false]
            rw [Function.Injective] at hI
            push Not at hI
            rcases hI with ⟨a, b, hab, hne⟩
            have hzero : Matrix.det (Matrix.of fun i j => jacobianEntry id z (I i) j) = 0 :=
              Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
            simp [hzero]
        simp_rw [Function.comp_id, hdet]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun I : Fin d → Fin d => Function.Injective I)).card =
            d.factorial := by
          have : (Finset.univ.filter (fun I : Fin d → Fin d => Function.Injective I)) =
              Finset.univ.image (fun σ : Equiv.Perm (Fin d) => (σ : Fin d → Fin d)) := by
            ext I
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hI
              exact ⟨Equiv.ofBijective I (Finite.injective_iff_bijective.mp hI), rfl⟩
            · rintro ⟨σ, rfl⟩
              exact σ.injective
          rw [this, Finset.card_image_of_injective _ Equiv.coe_fn_injective,
            Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast hcard
      rw [hconst]
      have hsub : id '' (disjointPiece (fun k => if k = 0 then Set.univ else ∅) 0 ∩
          Set.univ ∩ id ⁻¹' K) = K := by
        ext z
        simp [disjointPiece]
      rw [hsub]
      exact integrableOn_const (hs := hK.measure_lt_top.ne)
    · have hemp : id '' (disjointPiece (fun k => if k = 0 then Set.univ else ∅) k ∩
          Set.univ ∩ id ⁻¹' K) = ∅ := by
        ext z
        simp [disjointPiece, hk]
      rw [hemp]
      exact integrableOn_empty
  lelong_summable := fun _ K _ _ => by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    have hemp : id '' (disjointPiece (fun k => if k = 0 then Set.univ else ∅) k ∩
        Set.univ ∩ id ⁻¹' K) = ∅ := by
      ext z
      simp [disjointPiece, hk0]
    rw [hemp, Measure.restrict_empty, integral_zero_measure]

/-- The squaring projection `f(z₀, z₁) = z₀² : ℂ² → ℂ`. -/
private noncomputable def sqMap :
    HolomorphicMap (complexAffineSpace 2) (complexAffineSpace 1) where
  toFun := fun z _ => (z 0) ^ 2
  continuous_toFun := by fun_prop
  holomorphic := fun x _ _ _ _ =>
    ⟨Set.univ, isOpen_univ, Set.mem_univ x, Set.Subset.rfl, fun z _ => (z 0) ^ 2,
      differentiableOn_pi.mpr fun _ =>
        ((differentiableOn_apply (0 : Fin 2) Set.univ).pow 2),
      fun _ _ => Set.mem_univ _, fun _ _ _ _ => rfl⟩

private lemma sqMap_surjective : Function.Surjective sqMap.toFun := by
  intro w
  by_cases hw : (w : Fin 1 → ℂ) 0 = 0
  · refine ⟨(0 : Fin 2 → ℂ), ?_⟩
    funext i
    fin_cases i
    simp [sqMap, hw]
  · refine ⟨(fun i : Fin 2 => if i = 0 then Complex.exp (Complex.log ((w : Fin 1 → ℂ) 0) / 2)
      else 0), ?_⟩
    funext i
    fin_cases i
    simp only [sqMap, ite_true]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
    rfl

private lemma isHolomorphicGerm_affine_iff {d : ℕ} (z : Fin d → ℂ)
    (g : Filter.Germ (nhds z) ℂ) :
    IsHolomorphicGerm (complexAffineSpace d) z g ↔
      ∃ h : (Fin d → ℂ) → ℂ, (h : Filter.Germ (nhds z) ℂ) = g ∧
        ∃ U, IsOpen U ∧ z ∈ U ∧ DifferentiableOn ℂ h U := by
  constructor
  · rintro ⟨h, rfl, U, hU, hzU, hhol⟩
    rcases hhol z hzU () (Set.mem_univ z) with ⟨V, hV, hzV, _, H, hH, hH_eq⟩
    refine ⟨H, ?_, U ∩ V, hU.inter hV, ⟨hzU, hzV⟩, hH.mono Set.inter_subset_right⟩
    apply Filter.Germ.coe_eq.mpr
    refine Filter.eventually_of_mem ((hU.inter hV).mem_nhds ⟨hzU, hzV⟩) fun x hx => ?_
    exact hH_eq x ⟨hx.1, Set.mem_univ _⟩ hx.2
  · rintro ⟨h, rfl, U, hU, hzU, hdiff⟩
    refine ⟨h, rfl, U, hU, hzU, fun x hx _ _ => ?_⟩
    exact ⟨U, hU, hx, Set.subset_univ _, h, hdiff, fun _ _ _ => rfl⟩

private lemma analyticAt_of_isHolomorphicGerm_one (w₀ : Fin 1 → ℂ)
    {g : Filter.Germ (nhds w₀) ℂ}
    (hg : IsHolomorphicGerm (complexAffineSpace 1) w₀ g) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (w₀ 0) ∧
      ((fun w : Fin 1 → ℂ => h (w 0)) : Filter.Germ (nhds w₀) ℂ) = g := by
  rcases (isHolomorphicGerm_affine_iff w₀ g).mp hg with ⟨H, rfl, U, hU, hwU, hH⟩
  let h : ℂ → ℂ := fun t => H (fun _ => t)
  have hcomp : DifferentiableOn ℂ h ((fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U) := by
    have hlin : Differentiable ℂ (fun t : ℂ => (fun _ : Fin 1 => t)) :=
      differentiable_pi.mpr fun _ => differentiable_id
    exact hH.comp hlin.differentiableOn (Set.mapsTo_preimage _ U)
  have hopen : IsOpen ((fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U) :=
    hU.preimage (continuous_pi fun _ => continuous_id)
  have hmem : w₀ 0 ∈ (fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U := by
    have : (fun _ : Fin 1 => w₀ 0) = w₀ := by funext i; fin_cases i; rfl
    simpa [Set.mem_preimage, this] using hwU
  refine ⟨h, hcomp.analyticAt (hopen.mem_nhds hmem), ?_⟩
  apply Filter.Germ.coe_eq.mpr
  refine Filter.Eventually.of_forall fun w => ?_
  have hw : (fun _ : Fin 1 => w 0) = w := by funext i; fin_cases i; rfl
  simp [h, hw]

private lemma isLocallyIrreducible_complexAffineSpace_one :
    IsLocallyIrreducible (complexAffineSpace 1) := by
  intro w₀ g₁ g₂ hg₁ hg₂ hmul
  change IsHolomorphicGerm (complexAffineSpace 1) (w₀ : Fin 1 → ℂ) g₁ at hg₁
  change IsHolomorphicGerm (complexAffineSpace 1) (w₀ : Fin 1 → ℂ) g₂ at hg₂
  rcases analyticAt_of_isHolomorphicGerm_one w₀ hg₁ with ⟨h₁, hh₁, rfl⟩
  rcases analyticAt_of_isHolomorphicGerm_one w₀ hg₂ with ⟨h₂, hh₂, rfl⟩
  rcases hh₁.eventually_eq_zero_or_eventually_ne_zero with hz₁ | hne₁
  · left
    apply Filter.Germ.coe_eq.mpr
    exact (continuous_apply (0 : Fin 1)).continuousAt.eventually hz₁
  · rcases hh₂.eventually_eq_zero_or_eventually_ne_zero with hz₂ | hne₂
    · right
      apply Filter.Germ.coe_eq.mpr
      exact (continuous_apply (0 : Fin 1)).continuousAt.eventually hz₂
    · exfalso
      have hprod_ne : ∀ᶠ t in nhdsWithin ((w₀ : Fin 1 → ℂ) 0) {(w₀ : Fin 1 → ℂ) 0}ᶜ,
          h₁ t * h₂ t ≠ 0 := by
        filter_upwards [hne₁, hne₂] with t ht₁ ht₂
        exact mul_ne_zero ht₁ ht₂
      have hprod_zero : ∀ᶠ w : Fin 1 → ℂ in nhds w₀, h₁ (w 0) * h₂ (w 0) = 0 :=
        Filter.Germ.coe_eq.mp hmul
      have hprod_zero_1d : ∀ᶠ t in nhds ((w₀ : Fin 1 → ℂ) 0), h₁ t * h₂ t = 0 := by
        have hc : Continuous (fun t : ℂ => (fun _ : Fin 1 => t)) :=
          continuous_pi fun _ => continuous_id
        have hEq : (fun _ : Fin 1 => (w₀ : Fin 1 → ℂ) 0) = w₀ := by funext i; fin_cases i; rfl
        have := (hc.continuousAt (x := (w₀ : Fin 1 → ℂ) 0)).eventually (hEq ▸ hprod_zero)
        simpa using this
      have hbot : ∀ᶠ t in nhdsWithin ((w₀ : Fin 1 → ℂ) 0) {(w₀ : Fin 1 → ℂ) 0}ᶜ, False := by
        filter_upwards [hprod_ne, nhdsWithin_le_nhds hprod_zero_1d] with t h1 h2
        exact h1 h2
      have hnebot : (nhdsWithin ((w₀ : Fin 1 → ℂ) 0) ({(w₀ : Fin 1 → ℂ) 0}ᶜ : Set ℂ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(w₀ : Fin 1 → ℂ) 0 + ε / 2, ?_, ?_⟩
        · simp [show (ε : ℂ) / 2 ≠ 0 by exact_mod_cast (half_pos hε).ne']
        · simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hε.le]
          linarith
      exact hnebot.ne (Filter.eventually_false_iff_eq_bot.mp hbot)

private lemma isHolomorphicGerm_one_of_analyticAt (w₀ : Fin 1 → ℂ) {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h (w₀ 0)) :
    IsHolomorphicGerm (complexAffineSpace 1) w₀
      ((fun w : Fin 1 → ℂ => h (w 0)) : Filter.Germ (nhds w₀) ℂ) := by
  rw [isHolomorphicGerm_affine_iff]
  rcases Metric.eventually_nhds_iff.mp hh.eventually_analyticAt with ⟨r, hr, hball⟩
  let U : Set (Fin 1 → ℂ) := (fun w : Fin 1 → ℂ => w 0) ⁻¹' Metric.ball (w₀ 0) r
  refine ⟨fun w => h (w 0), rfl, U,
    Metric.isOpen_ball.preimage (continuous_apply 0),
    by simp [U, Metric.mem_ball, hr], ?_⟩
  intro w hw
  have hd : DifferentiableAt ℂ h (w 0) := (hball hw).differentiableAt
  exact (hd.comp w (differentiableAt_apply 0 w)).differentiableWithinAt

private lemma sqMap_germ_torsionFree (x : Fin 2 → ℂ)
    {r : Filter.Germ (nhds (sqMap.toFun x : Fin 1 → ℂ)) ℂ}
    {g : Filter.Germ (nhds x) ℂ}
    (hr : IsHolomorphicGerm (complexAffineSpace 1) (sqMap.toFun x) r)
    (hg : IsHolomorphicGerm (complexAffineSpace 2) x g)
    (hr_ne : r ≠ 0)
    (hmul : r.compTendsto sqMap.toFun sqMap.continuous_toFun.continuousAt * g = 0) :
    g = 0 := by
  rcases analyticAt_of_isHolomorphicGerm_one (sqMap.toFun x) hr with ⟨hR, hhR, rfl⟩
  rcases (isHolomorphicGerm_affine_iff x g).mp hg with ⟨hG, rfl, U, hU, hxU, hGdiff⟩
  have hR_ne : ∀ᶠ t in nhdsWithin ((x 0) ^ 2) {(x 0) ^ 2}ᶜ, hR t ≠ 0 := by
    rcases hhR.eventually_eq_zero_or_eventually_ne_zero with hz | hne
    · exfalso
      apply hr_ne
      apply Filter.Germ.coe_eq.mpr
      exact (continuous_apply (0 : Fin 1)).continuousAt.eventually hz
    · exact hne
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hR_ne) with
    ⟨δ, hδ, hR_pos⟩
  have hprod : ∀ᶠ z : Fin 2 → ℂ in nhds x, hR ((z 0) ^ 2) * hG z = 0 :=
    Filter.Germ.coe_eq.mp hmul
  rcases Metric.eventually_nhds_iff.mp hprod with ⟨ε₁, hε₁, hprod_ball⟩
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε₂, hε₂, hU_ball⟩
  have hcont_sq : ContinuousAt (fun z : Fin 2 → ℂ => (z 0) ^ 2) x :=
    ((continuous_apply (0 : Fin 2)).pow 2).continuousAt
  rcases Metric.eventually_nhds_iff.mp
      (hcont_sq.eventually (Metric.ball_mem_nhds _ hδ)) with ⟨ε₃, hε₃, hsq_ball⟩
  set ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  apply Filter.Germ.coe_eq.mpr
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun z hz => ?_⟩
  by_contra hGz
  have hz_U : z ∈ U := hU_ball (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hG_cont : ContinuousAt hG z := hGdiff.continuousOn.continuousAt (hU.mem_nhds hz_U)
  rcases Metric.eventually_nhds_iff.mp (hG_cont.eventually_ne hGz) with ⟨η₁, hη₁, hG_ne⟩
  have hη : 0 < min η₁ (ε - dist z x) := lt_min hη₁ (sub_pos.mpr hz)
  set η : ℝ := min η₁ (ε - dist z x)
  have hpick : ∃ t : ℂ, dist t (z 0) < η ∧ t ≠ x 0 ∧ t ≠ -x 0 := by
    by_cases h1 : z 0 + η / 4 ≠ x 0 ∧ z 0 + η / 4 ≠ -x 0
    · refine ⟨z 0 + η / 4, ?_, h1.1, h1.2⟩
      have hnorm : ‖(η : ℂ) / 4‖ = η / 4 := by
        have : (η : ℂ) / 4 = ((η / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [dist_eq_norm, add_sub_cancel_left, hnorm]
      linarith
    · by_cases h2 : z 0 + η / 2 ≠ x 0 ∧ z 0 + η / 2 ≠ -x 0
      · refine ⟨z 0 + η / 2, ?_, h2.1, h2.2⟩
        have hnorm : ‖(η : ℂ) / 2‖ = η / 2 := by
          have : (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [dist_eq_norm, add_sub_cancel_left, hnorm]
        linarith
      · refine ⟨z 0 + 3 * η / 4, ?_, ?_, ?_⟩
        · have h34 : (0 : ℝ) < 3 * η / 4 := by linarith
          have hnorm : ‖(3 : ℂ) * (η : ℂ) / 4‖ = 3 * η / 4 := by
            have : (3 : ℂ) * (η : ℂ) / 4 = ((3 * η / 4 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg h34.le]
          rw [dist_eq_norm, add_sub_cancel_left, hnorm]
          linarith
        · intro heq
          have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
          push Not at h1 h2
          by_cases ha : z 0 + η / 4 = x 0
          · have : (η : ℂ) / 2 = 0 := by linear_combination heq - ha
            exact hηc (by linear_combination 2 * this)
          · have hb := h1 ha
            by_cases hc : z 0 + η / 2 = x 0
            · have : (η : ℂ) / 4 = 0 := by linear_combination heq - hc
              exact hηc (by linear_combination 4 * this)
            · have hd := h2 hc
              have : (η : ℂ) / 4 = 0 := by linear_combination hd - hb
              exact hηc (by linear_combination 4 * this)
        · intro heq
          have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
          push Not at h1 h2
          by_cases ha : z 0 + η / 4 = x 0
          · by_cases hc : z 0 + η / 2 = x 0
            · have : (η : ℂ) / 4 = 0 := by linear_combination hc - ha
              exact hηc (by linear_combination 4 * this)
            · have hd := h2 hc
              have : (η : ℂ) / 4 = 0 := by linear_combination heq - hd
              exact hηc (by linear_combination 4 * this)
          · have hb := h1 ha
            have : (η : ℂ) / 2 = 0 := by linear_combination heq - hb
            exact hηc (by linear_combination 2 * this)
  rcases hpick with ⟨t, ht_dist, ht1, ht2⟩
  let z' : Fin 2 → ℂ := fun i => if i = 0 then t else z i
  have hz'_z : dist z' z < η := by
    rw [dist_pi_lt_iff hη]
    intro i
    fin_cases i
    · simpa [z'] using ht_dist
    · simpa [z'] using hη
  have hz'_x : dist z' x < ε :=
    lt_of_le_of_lt (dist_triangle z' z x) (by linarith [min_le_right η₁ (ε - dist z x)])
  have hz'_ne : (z' 0) ^ 2 ≠ (x 0) ^ 2 := by
    intro hsq
    have : (z' 0 - x 0) * (z' 0 + x 0) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · exact ht1 (by simpa [z'] using sub_eq_zero.mp h)
    · exact ht2 (by simpa [z'] using eq_neg_of_add_eq_zero_left h)
  have hR_z' : hR ((z' 0) ^ 2) ≠ 0 := by
    apply hR_pos
    · exact hsq_ball (lt_of_lt_of_le hz'_x (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact hz'_ne
  have hG_z' : hG z' ≠ 0 := hG_ne (lt_of_lt_of_le hz'_z (min_le_left _ _))
  have hprod_z' : hR ((z' 0) ^ 2) * hG z' = 0 :=
    hprod_ball (lt_of_lt_of_le hz'_x (min_le_left _ _))
  exact mul_ne_zero hR_z' hG_z' hprod_z'

private lemma sqMap_isFlat : IsFlatMorphism sqMap := by
  intro x_car k r g hr hg hsum
  let x : Fin 2 → ℂ := x_car
  let wx : Fin 1 → ℂ := sqMap.toFun x
  have hcont : Filter.Tendsto sqMap.toFun (nhds x) (nhds wx) :=
    sqMap.continuous_toFun.continuousAt
  by_cases hall : ∀ a : Fin k, r a = 0
  · refine ⟨k, fun a b => if a = b then 1 else 0, g, ?_, hg, ?_, ?_⟩
    · intro a b
      by_cases hab : a = b
      · simp only [hab, ite_true]
        exact isHolomorphicGerm_one_of_analyticAt wx analyticAt_const
      · simp only [hab, ite_false]
        exact isHolomorphicGerm_one_of_analyticAt wx analyticAt_const
    · intro a
      have h1 : ∀ b, (if a = b then (1 : Filter.Germ (nhds wx) ℂ) else 0).compTendsto
          sqMap.toFun hcont * g b = if a = b then g b else 0 := by
        intro b
        split_ifs
        · rw [germ_compTendsto_one, one_mul]
        · rw [germ_compTendsto_zero, zero_mul]
      simp [h1]
    · intro b
      simp [hall]
  · push Not at hall
    let w₀ : ℂ := (x 0) ^ 2
    have hfac : ∀ a : Fin k, r a ≠ 0 →
        ∃ (n : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u w₀ ∧ u w₀ ≠ 0 ∧
          ((fun w : Fin 1 → ℂ => (w 0 - w₀) ^ n * u (w 0)) :
            Filter.Germ (nhds wx) ℂ) = r a := by
      intro a ha
      rcases analyticAt_of_isHolomorphicGerm_one wx (hr a) with ⟨hR, hhR, hEq⟩
      have hnot : ¬ ∀ᶠ t in nhds w₀, hR t = 0 := by
        intro hz
        apply ha
        rw [← hEq]
        apply Filter.Germ.coe_eq.mpr
        exact ((continuous_apply (0 : Fin 1)).continuousAt (x := wx)).eventually hz
      rcases (hhR.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot with ⟨n, u, hu, hu0, hev⟩
      refine ⟨n, u, hu, hu0, ?_⟩
      rw [← hEq]
      apply Filter.Germ.coe_eq.mpr
      have h1 := ((continuous_apply (0 : Fin 1)).continuousAt (x := wx)).eventually hev
      filter_upwards [h1] with w hw
      change hR (w 0) = (w 0 - w₀) ^ n • u (w 0) at hw
      simpa [smul_eq_mul] using hw.symm
    classical
    let ord : Fin k → ℕ := fun a =>
      if h : r a ≠ 0 then (hfac a h).choose else 0
    let S : Finset (Fin k) := Finset.univ.filter (fun a => r a ≠ 0)
    have hS : S.Nonempty := by
      rcases hall with ⟨a, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    rcases Finset.exists_min_image S ord hS with ⟨a₀, ha₀S, ha₀min⟩
    have ha₀ : r a₀ ≠ 0 := (Finset.mem_filter.mp ha₀S).2
    have hq_exists : ∀ a : Fin k,
        ∃ q : Filter.Germ (nhds wx) ℂ,
          IsHolomorphicGerm (complexAffineSpace 1) wx q ∧
          r a = q * r a₀ ∧ (a = a₀ → q = 1) := by
      intro a
      by_cases ha0_eq : a = a₀
      · subst ha0_eq
        refine ⟨1, isHolomorphicGerm_one_of_analyticAt wx analyticAt_const, (one_mul _).symm,
          fun _ => rfl⟩
      · by_cases ha : r a = 0
        · refine ⟨0, isHolomorphicGerm_one_of_analyticAt wx analyticAt_const, by simp [ha],
            fun h => absurd h ha0_eq⟩
        · have hle : ord a₀ ≤ ord a := ha₀min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
          have hn₀_eq : ord a₀ = (hfac a₀ ha₀).choose := dif_pos ha₀
          have hn₁_eq : ord a = (hfac a ha).choose := dif_pos ha
          set n₀ := ord a₀
          set u₀ := (hfac a₀ ha₀).choose_spec.choose
          have hu₀ : AnalyticAt ℂ u₀ w₀ := (hfac a₀ ha₀).choose_spec.choose_spec.1
          have hu₀0 : u₀ w₀ ≠ 0 := (hfac a₀ ha₀).choose_spec.choose_spec.2.1
          have hr₀ : ((fun w : Fin 1 → ℂ => (w 0 - w₀) ^ n₀ * u₀ (w 0)) :
              Filter.Germ (nhds wx) ℂ) = r a₀ := by
            simpa [n₀, hn₀_eq] using (hfac a₀ ha₀).choose_spec.choose_spec.2.2
          set n₁ := ord a
          set u₁ := (hfac a ha).choose_spec.choose
          have hu₁ : AnalyticAt ℂ u₁ w₀ := (hfac a ha).choose_spec.choose_spec.1
          have hr₁ : ((fun w : Fin 1 → ℂ => (w 0 - w₀) ^ n₁ * u₁ (w 0)) :
              Filter.Germ (nhds wx) ℂ) = r a := by
            simpa [n₁, hn₁_eq] using (hfac a ha).choose_spec.choose_spec.2.2
          let qFun : ℂ → ℂ := fun t => (t - w₀) ^ (n₁ - n₀) * (u₁ t / u₀ t)
          have hqA : AnalyticAt ℂ qFun w₀ :=
            ((analyticAt_id.sub analyticAt_const).pow (n₁ - n₀)).mul (hu₁.div hu₀ hu₀0)
          refine ⟨((fun w : Fin 1 → ℂ => qFun (w 0)) : Filter.Germ (nhds wx) ℂ),
            isHolomorphicGerm_one_of_analyticAt wx hqA, ?_, fun h => absurd h ha0_eq⟩
          rw [← hr₁, ← hr₀]
          apply Filter.Germ.coe_eq.mpr
          have hu₀_ne : ∀ᶠ t in nhds w₀, u₀ t ≠ 0 := hu₀.continuousAt.eventually_ne hu₀0
          filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.eventually hu₀_ne] with w hw
          simp only [qFun]
          have hpow : (w 0 - w₀) ^ (n₁ - n₀) * (w 0 - w₀) ^ n₀ = (w 0 - w₀) ^ n₁ := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          calc (w 0 - w₀) ^ n₁ * u₁ (w 0)
              = (w 0 - w₀) ^ (n₁ - n₀) * (w 0 - w₀) ^ n₀ * u₁ (w 0) := by rw [hpow]
            _ = (w 0 - w₀) ^ (n₁ - n₀) * (u₁ (w 0) / u₀ (w 0)) *
                  ((w 0 - w₀) ^ n₀ * u₀ (w 0)) := by
                field_simp [hw]
    let q : Fin k → Filter.Germ (nhds wx) ℂ := fun a => (hq_exists a).choose
    have hq_hol : ∀ a, IsHolomorphicGerm (complexAffineSpace 1) wx (q a) :=
      fun a => (hq_exists a).choose_spec.1
    have hq_eq : ∀ a, r a = q a * r a₀ :=
      fun a => (hq_exists a).choose_spec.2.1
    have hq_a₀ : q a₀ = 1 := (hq_exists a₀).choose_spec.2.2 rfl
    have hsum_qg :
        ∑ a : Fin k, (q a).compTendsto sqMap.toFun hcont * g a = 0 := by
      have hfact :
          (r a₀).compTendsto sqMap.toFun hcont *
            (∑ a : Fin k, (q a).compTendsto sqMap.toFun hcont * g a) = 0 := by
        rw [Finset.mul_sum]
        have hstep : ∀ a : Fin k,
            (r a₀).compTendsto sqMap.toFun hcont *
              ((q a).compTendsto sqMap.toFun hcont * g a) =
            (r a).compTendsto sqMap.toFun hcont * g a := by
          intro a
          rw [hq_eq a, germ_compTendsto_mul]
          ring
        simp_rw [hstep]
        exact hsum
      have hhol_sum : IsHolomorphicGerm (complexAffineSpace 2) x
          (∑ a : Fin k, (q a).compTendsto sqMap.toFun hcont * g a) := by
        have hterm_hol : ∀ a : Fin k, IsHolomorphicGerm (complexAffineSpace 2) x
            ((q a).compTendsto sqMap.toFun hcont * g a) := by
          intro a
          rw [isHolomorphicGerm_affine_iff]
          rcases (isHolomorphicGerm_affine_iff wx (q a)).mp (hq_hol a) with
            ⟨hQ, hQ_eq, UQ, hUQ, hQmem, hQdiff⟩
          rcases (isHolomorphicGerm_affine_iff x (g a)).mp (hg a) with
            ⟨hG, hG_eq, UG, hUG, hGmem, hGdiff⟩
          let U := sqMap.toFun ⁻¹' UQ ∩ UG
          refine ⟨fun z => hQ (sqMap.toFun z) * hG z, ?_, U,
            (hUQ.preimage sqMap.continuous_toFun).inter hUG, ⟨hQmem, hGmem⟩, ?_⟩
          · rw [← hQ_eq, ← hG_eq]
            rfl
          · have hsq_diff : DifferentiableOn ℂ (sqMap.toFun : (Fin 2 → ℂ) → (Fin 1 → ℂ)) U :=
              differentiableOn_pi.mpr fun _ => (differentiableOn_apply (0 : Fin 2) U).pow 2
            exact (hQdiff.comp hsq_diff (fun z hz => hz.1)).mul
              (hGdiff.mono Set.inter_subset_right)
        have hsum_hol : ∀ (s : Finset (Fin k))
            (F : Fin k → Filter.Germ (nhds x) ℂ),
            (∀ a ∈ s, IsHolomorphicGerm (complexAffineSpace 2) x (F a)) →
            IsHolomorphicGerm (complexAffineSpace 2) x (∑ a ∈ s, F a) := by
          intro s F hF
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, isHolomorphicGerm_affine_iff]
            exact ⟨fun _ => 0, rfl, Set.univ, isOpen_univ, Set.mem_univ x,
              differentiableOn_const 0⟩
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha]
            rcases (isHolomorphicGerm_affine_iff x (F a)).mp
              (hF a (Finset.mem_insert_self a s)) with ⟨h1, h1e, U1, hU1, hm1, hd1⟩
            rcases (isHolomorphicGerm_affine_iff x (∑ b ∈ s, F b)).mp
              (ih fun b hb => hF b (Finset.mem_insert_of_mem hb)) with ⟨h2, h2e, U2, hU2, hm2, hd2⟩
            rw [isHolomorphicGerm_affine_iff]
            refine ⟨fun z => h1 z + h2 z, ?_, U1 ∩ U2, hU1.inter hU2, ⟨hm1, hm2⟩,
              (hd1.mono Set.inter_subset_left).add (hd2.mono Set.inter_subset_right)⟩
            rw [← h1e, ← h2e]
            rfl
        exact hsum_hol Finset.univ _ (fun a _ => hterm_hol a)
      exact sqMap_germ_torsionFree x (hr a₀) hhol_sum ha₀ hfact
    let c : Fin k → Fin k → Filter.Germ (nhds wx) ℂ := fun a b =>
      if a = a₀ then (if b = a₀ then 0 else -q b)
      else (if a = b then 1 else 0)
    refine ⟨k, c, g, ?_, hg, ?_, ?_⟩
    · intro a b
      simp only [c]
      split_ifs
      · exact isHolomorphicGerm_one_of_analyticAt wx analyticAt_const
      · rcases analyticAt_of_isHolomorphicGerm_one wx (hq_hol b) with ⟨hQ, hhQ, hEq⟩
        rw [← hEq]
        exact isHolomorphicGerm_one_of_analyticAt wx hhQ.neg
      · exact isHolomorphicGerm_one_of_analyticAt wx analyticAt_const
      · exact isHolomorphicGerm_one_of_analyticAt wx analyticAt_const
    · intro a
      by_cases ha : a = a₀
      · subst a
        have hstep : ∀ b : Fin k,
            (c a₀ b).compTendsto sqMap.toFun hcont * g b =
              if b = a₀ then 0
              else -((q b).compTendsto sqMap.toFun hcont * g b) := by
          intro b
          by_cases hb : b = a₀
          · simp only [c, hb, ite_true, germ_compTendsto_zero, zero_mul]
          · simp only [c, hb, ite_true, ite_false, germ_compTendsto_neg, neg_mul]
        simp_rw [hstep]
        have hsplit :
            g a₀ + ∑ b : Fin k, (if b = a₀ then (0 : Filter.Germ (nhds x) ℂ)
              else (q b).compTendsto sqMap.toFun hcont * g b) = 0 := by
          have : ∑ b : Fin k, (if b = a₀ then (0 : Filter.Germ (nhds x) ℂ)
              else (q b).compTendsto sqMap.toFun hcont * g b) +
              (q a₀).compTendsto sqMap.toFun hcont * g a₀ =
            ∑ b : Fin k, (q b).compTendsto sqMap.toFun hcont * g b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
            simp only [ite_true, zero_add]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun b hb => ?_
            simp [(Finset.mem_erase.mp hb).1]
          rw [hq_a₀, germ_compTendsto_one, one_mul] at this
          rw [add_comm, this, hsum_qg]
        have hneg :
            (∑ b : Fin k, if b = a₀ then (0 : Filter.Germ (nhds x) ℂ)
              else -((q b).compTendsto sqMap.toFun hcont * g b)) =
            -(∑ b : Fin k, if b = a₀ then (0 : Filter.Germ (nhds x) ℂ)
              else (q b).compTendsto sqMap.toFun hcont * g b) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
        rw [hneg]
        exact eq_neg_of_add_eq_zero_left hsplit
      · have hstep : ∀ b : Fin k,
            (c a b).compTendsto sqMap.toFun hcont * g b = if a = b then g b else 0 := by
          intro b
          by_cases hab : a = b
          · subst b
            simp only [c, ha, ite_false, ite_true, germ_compTendsto_one, one_mul]
          · simp only [c, ha, hab, ite_false, germ_compTendsto_zero, zero_mul]
        simp [hstep]
    · intro b
      by_cases hb : b = a₀
      · subst b
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a = a₀ <;> simp [c, ha]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have h1 : r a₀ * c a₀ b = -r b := by
          simp only [c, ite_true, hb, ite_false, mul_neg]
          rw [mul_comm, ← hq_eq b]
        have h2 : ∑ a ∈ Finset.univ.erase a₀, r a * c a b = r b := by
          have hmem : b ∈ Finset.univ.erase a₀ :=
            Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have hzero : ∑ a ∈ (Finset.univ.erase a₀).erase b, r a * c a b = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            have ha1 : a ≠ b := (Finset.mem_erase.mp ha).1
            have ha2 : a ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [c, ha1, ha2]
          rw [hzero, add_zero]
          simp [c, hb]
        rw [h1, h2, neg_add_cancel]

/-- Standard volume `(2, 2)`-form coefficient on `ℂ²`. -/
private def vol2Coeff : FormCoeff 2 2 2 :=
  fun I J =>
    (if I 0 = 0 ∧ I 1 = 1 then (1 : ℂ) else if I 0 = 1 ∧ I 1 = 0 then -1 else 0) *
    (if J 0 = 0 ∧ J 1 = 1 then (1 : ℂ) else if J 0 = 1 ∧ J 1 = 0 then -1 else 0)

private lemma vol2Coeff_isAltForm : IsAltForm vol2Coeff := by
  have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    match x with
    | 0 => left; rfl
    | 1 => right; rfl
  have h1 : ∀ (σ : Equiv.Perm (Fin 2)) (I : Fin 2 → Fin 2),
      (if I (σ 0) = 0 ∧ I (σ 1) = 1 then (1 : ℂ)
        else if I (σ 0) = 1 ∧ I (σ 1) = 0 then -1 else 0) =
      (Equiv.Perm.sign σ : ℂ) *
        (if I 0 = 0 ∧ I 1 = 1 then (1 : ℂ)
          else if I 0 = 1 ∧ I 1 = 0 then -1 else 0) := by
    intro σ I
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, one_mul]
      rfl
    · have hswap : σ = Equiv.swap (0 : Fin 2) 1 := by
        ext i
        have h0 : σ 0 ≠ 0 := by
          intro h0
          apply hσ
          ext j
          match j with
          | 0 => simpa using congrArg Fin.val h0
          | 1 =>
            have hne := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
            rw [h0] at hne
            have h11 : σ 1 = 1 := (fin2_cases (σ 1)).resolve_left hne
            simpa using congrArg Fin.val h11
        have h01 : σ 0 = 1 := (fin2_cases (σ 0)).resolve_left h0
        have h10 : σ 1 = 0 := by
          have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          rw [h01] at this
          exact (fin2_cases (σ 1)).resolve_right this
        match i with
        | 0 => simp [h01]
        | 1 => simp [h10]
      subst hswap
      have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℂ) = -1 := by
        simp
      rw [hsign]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases fin2_cases (I 0) with h0 | h0 <;>
        rcases fin2_cases (I 1) with h1 | h1 <;> simp [h0, h1]
  constructor
  · intro σ I J
    simp only [vol2Coeff, Function.comp_apply, h1 σ I]
    ring
  · intro τ I J
    simp only [vol2Coeff, Function.comp_apply, h1 τ J]
    ring

private lemma vol2Coeff_id : vol2Coeff id id = 1 := by
  simp [vol2Coeff]

private noncomputable def bump12 : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def counterexampleForm :
    SpaceForm (complexAffineSpace 2) 2 2 where
  chartForm := fun k z =>
    if k = 0 then ((bump12 (z 0) * bump12 (z 1) : ℝ) : ℂ) • vol2Coeff else 0
  alt := fun k z _ => by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      constructor <;> intro σ I J <;>
        simp [Pi.smul_apply, smul_eq_mul, vol2Coeff_isAltForm.1, vol2Coeff_isAltForm.2] <;> ring
    · simp only [hk, ite_false]
      constructor <;> intro _ _ _ <;> simp
  compat := fun k l z hk hl => by
    have hk0 : k = 0 := by by_contra h; simp [h] at hk
    have hl0 : l = 0 := by by_contra h; simp [h] at hl
    subst hk0; subst hl0
    dsimp only [complexAffineSpace, Function.comp_id, id_eq]
    rw [pullbackForm_id]

private lemma counterexampleForm_smooth :
    IsSmoothForm (complexAffineSpace 2) counterexampleForm := by
  intro z _ _
  let ωAmb : (Fin 2 → ℂ) → FormCoeff 2 2 2 :=
    fun w => ((bump12 (w 0) * bump12 (w 1) : ℝ) : ℂ) • vol2Coeff
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ z, Set.Subset.rfl, ωAmb, ?_, ?_, ?_⟩
  · have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℂ => bump12 (w 0)) :=
      bump12.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 2))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℂ => bump12 (w 1)) :=
      bump12.contDiff.comp (contDiff_apply ℝ ℂ (1 : Fin 2))
    have hmul : ContDiff ℝ (⊤ : ℕ∞)
        (fun w : Fin 2 → ℂ => ((bump12 (w 0) * bump12 (w 1) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (h0.mul h1)
    exact (hmul.smul contDiff_const).contDiffOn
  · intro v _
    constructor <;> intro σ I J <;>
      simp [ωAmb, Pi.smul_apply, smul_eq_mul, vol2Coeff_isAltForm.1, vol2Coeff_isAltForm.2] <;> ring
  · intro k w hw _ _
    have hk0 : k = 0 := by by_contra h; simp [h] at hw
    subst hk0
    dsimp only [counterexampleForm, complexAffineSpace, ite_true, Function.comp_id]
    exact (pullbackForm_id ωAmb w).symm

private lemma counterexampleForm_compactSupport :
    HasCompactSupportForm (complexAffineSpace 2) counterexampleForm := by
  let K : Set (Fin 2 → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 2
  refine ⟨K, isCompact_univ_pi fun _ => isCompact_closedBall 0 2, ?_⟩
  intro k w hw hwK
  have hk0 : k = 0 := by by_contra h; simp [h] at hw
  subst hk0
  have hnot : ¬ (w 0 ∈ Metric.closedBall (0 : ℂ) 2 ∧ w 1 ∈ Metric.closedBall (0 : ℂ) 2) := by
    intro ⟨h0, h1⟩
    apply hwK
    intro i _
    match i with
    | 0 => exact h0
    | 1 => exact h1
  simp only [counterexampleForm, ite_true]
  by_cases h0 : w 0 ∈ Metric.closedBall (0 : ℂ) 2
  · have h1 : w 1 ∉ Metric.ball (0 : ℂ) 2 := fun hb => hnot ⟨h0, Metric.ball_subset_closedBall hb⟩
    have hb1 : bump12 (w 1) = 0 := by
      have : w 1 ∉ Function.support (bump12 : ℂ → ℝ) := by
        rw [bump12.support_eq]
        exact h1
      exact Function.notMem_support.mp this
    simp [hb1]
  · have h0' : w 0 ∉ Metric.ball (0 : ℂ) 2 := fun hb => h0 (Metric.ball_subset_closedBall hb)
    have hb0 : bump12 (w 0) = 0 := by
      have : w 0 ∉ Function.support (bump12 : ℂ → ℝ) := by
        rw [bump12.support_eq]
        exact h0'
      exact Function.notMem_support.mp this
    simp [hb0]

private lemma topWedgeCoeff_zero_left {d : ℕ} (h : 0 + d = d)
    (α : FormCoeff d 0 0) (β : FormCoeff d d d) (hβ : IsAltForm β) :
    topWedgeCoeff h α β = α Fin.elim0 Fin.elim0 * β id id := by
  unfold topWedgeCoeff wedgeForm
  have h0 : ∀ f : Fin 0 → Fin d, f = Fin.elim0 := fun f => funext fun a => Fin.elim0 a
  have hterm : ∀ σ τ : Equiv.Perm (Fin (0 + d)),
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        α (fun a => Fin.cast h (σ (Fin.castAdd d a)))
          (fun b => Fin.cast h (τ (Fin.castAdd d b))) *
        β (fun a => Fin.cast h (σ (Fin.natAdd 0 a)))
          (fun b => Fin.cast h (τ (Fin.natAdd 0 b))) =
      α Fin.elim0 Fin.elim0 * β id id := by
    intro σ τ
    let σ' : Equiv.Perm (Fin d) := Equiv.permCongr (finCongr h) σ
    let τ' : Equiv.Perm (Fin d) := Equiv.permCongr (finCongr h) τ
    have hσeq : (fun a => Fin.cast h (σ (Fin.natAdd 0 a))) = id ∘ σ' := by
      ext a
      simp [σ', Equiv.permCongr_apply, finCongr]
    have hτeq : (fun b => Fin.cast h (τ (Fin.natAdd 0 b))) = id ∘ τ' := by
      ext b
      simp [τ', Equiv.permCongr_apply, finCongr]
    have hsignσ : Equiv.Perm.sign σ' = Equiv.Perm.sign σ :=
      Equiv.Perm.sign_permCongr (finCongr h) σ
    have hsignτ : Equiv.Perm.sign τ' = Equiv.Perm.sign τ :=
      Equiv.Perm.sign_permCongr (finCongr h) τ
    rw [h0 (fun a => _), h0 (fun b => _), hσeq, hτeq, hβ.1 σ' id _, hβ.2 τ' id id,
      hsignσ, hsignτ]
    have hs1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    have hs2 : (Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign τ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
    calc (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) * α Fin.elim0 Fin.elim0 *
          ((Equiv.Perm.sign σ : ℂ) * ((Equiv.Perm.sign τ : ℂ) * β id id))
        = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) *
          ((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          (α Fin.elim0 Fin.elim0 * β id id) := by ring
      _ = α Fin.elim0 Fin.elim0 * β id id := by rw [hs1, hs2, one_mul, one_mul]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, zero_mul, pow_zero, Nat.factorial_zero, one_mul, Nat.zero_add]
  have hfac : ((d.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  push_cast
  field_simp [hfac]

private lemma not_flatFiberIntegrationContinuous : ¬ FlatFiberIntegrationContinuous := by
  intro hFlat
  rcases hFlat 0 1 1 (complexAffineSpace 2) (complexAffineSpace 1) sqMap
      isLocallyIrreducible_complexAffineSpace_one sqMap_surjective sqMap_isFlat
      counterexampleForm counterexampleForm_smooth counterexampleForm_compactSupport with
    ⟨β, hβ_cont, hβ_rep⟩
  let g : ℂ → ℂ := fun w => β.chartForm 0 (fun _ => w) id id
  have hg_all : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rcases hβ_cont (fun _ => w₀) () (Set.mem_univ _) with
      ⟨V, hV, hwV, _, βAmb, hβAmb_cont, _, hβAmb_eq⟩
    have hev : g =ᶠ[nhds w₀] (fun w => βAmb (fun _ => w) id id) := by
      have hopen : IsOpen ((fun w : ℂ => (fun _ : Fin 1 => w)) ⁻¹' V) :=
        hV.preimage (continuous_pi fun _ => continuous_id)
      refine Filter.eventually_of_mem (hopen.mem_nhds hwV) fun w hw => ?_
      have hEq' := hβAmb_eq 0 (fun _ => w) (by simp) (Set.mem_univ _) hw
      simp only [g, hEq', Function.comp_id, pullbackForm_id]
    have hc : ContinuousAt (fun w : ℂ => βAmb (fun _ => w) id id) w₀ := by
      have hwV' : (fun _ : Fin 1 => w₀) ∈ V := hwV
      have h1 : ContinuousAt (fun w : ℂ => βAmb (fun _ => w)) w₀ :=
        ContinuousAt.comp (f := fun w : ℂ => (fun _ : Fin 1 => w))
          (hβAmb_cont.continuousAt (hV.mem_nhds hwV'))
          (continuous_pi fun _ => continuous_id).continuousAt
      exact ((continuous_apply (id : Fin 1 → Fin 1)).comp
        (continuous_apply (id : Fin 1 → Fin 1))).continuousAt.comp h1
    exact hc.congr hev.symm
  set M : ℝ := ‖g 0‖ + 1
  have hM_pos : 0 < M := by positivity
  have hbound_nhds : ∀ᶠ w in nhds (0 : ℂ), ‖g w‖ ≤ M := by
    have hlt : ‖g 0‖ < M := by dsimp [M]; linarith
    exact (hg_all.continuousAt.norm.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  rcases Metric.eventually_nhds_iff.mp hbound_nhds with ⟨δ₀, hδ₀, hδ₀_bound⟩
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_bound : ∀ w : ℂ, ‖w‖ ≤ δ → ‖g w‖ ≤ M := by
    intro w hw
    apply hδ₀_bound
    rw [dist_zero_right]
    exact lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
  set ε : ℝ := min δ (1 / (4 * M))
  have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_bound : M * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have hne : M ≠ 0 := hM_pos.ne'
    calc M * ε ≤ M * (1 / (4 * M)) := this
      _ = 1 / 4 := by field_simp [hne]
  let φBump : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let φ : SpaceForm (complexAffineSpace 1) 0 0 :=
    { chartForm := fun k w _ _ => if k = 0 then (φBump (w 0) : ℂ) else 0
      alt := fun _ _ _ => ⟨fun σ _ _ => by simp [Subsingleton.elim σ 1],
        fun τ _ _ => by simp [Subsingleton.elim τ 1]⟩
      compat := fun k l w hk hl => by
        have hk0 : k = 0 := by by_contra h; simp [h] at hk
        have hl0 : l = 0 := by by_contra h; simp [h] at hl
        subst hk0; subst hl0
        dsimp only [complexAffineSpace, Function.comp_id, id_eq]
        rw [pullbackForm_id] }
  let ψ : SpaceForm (complexAffineSpace 2) 0 0 :=
    { chartForm := fun k z _ _ => if k = 0 then (φBump ((z 0) ^ 2) : ℂ) else 0
      alt := fun _ _ _ => ⟨fun σ _ _ => by simp [Subsingleton.elim σ 1],
        fun τ _ _ => by simp [Subsingleton.elim τ 1]⟩
      compat := fun k l z hk hl => by
        have hk0 : k = 0 := by by_contra h; simp [h] at hk
        have hl0 : l = 0 := by by_contra h; simp [h] at hl
        subst hk0; subst hl0
        dsimp only [complexAffineSpace, Function.comp_id, id_eq]
        rw [pullbackForm_id] }
  have hφ_smooth : IsSmoothForm (complexAffineSpace 1) φ := by
    intro w _ _
    let φAmb : (Fin 1 → ℂ) → FormCoeff 1 0 0 := fun u _ _ => (φBump (u 0) : ℂ)
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ w, Set.Subset.rfl, φAmb, ?_, ?_, ?_⟩
    · rw [contDiffOn_pi]
      intro _
      rw [contDiffOn_pi]
      intro _
      exact (Complex.ofRealCLM.contDiff.comp
        (φBump.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 1)))).contDiffOn
    · intro _ _
      exact ⟨fun σ _ _ => by simp [Subsingleton.elim σ 1],
        fun τ _ _ => by simp [Subsingleton.elim τ 1]⟩
    · intro k u hu _ _
      have hk0 : k = 0 := by by_contra h; simp [h] at hu
      subst hk0
      dsimp only [φ, complexAffineSpace, ite_true, Function.comp_id]
      exact (pullbackForm_id φAmb u).symm
  have hφ_compact : HasCompactSupportForm (complexAffineSpace 1) φ := by
    let K : Set (Fin 1 → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) ε
    refine ⟨K, isCompact_univ_pi fun _ => isCompact_closedBall 0 ε, ?_⟩
    intro k w hw hwK
    have hk0 : k = 0 := by by_contra h; simp [h] at hw
    subst hk0
    have hnot : w 0 ∉ Metric.ball (0 : ℂ) ε := by
      intro hb
      apply hwK
      intro i _
      fin_cases i
      exact Metric.ball_subset_closedBall hb
    have hzero : φBump (w 0) = 0 := by
      have : w 0 ∉ Function.support (φBump : ℂ → ℝ) := by
        rw [φBump.support_eq]
        exact hnot
      exact Function.notMem_support.mp this
    funext I J
    simp [φ, hzero]
  have hψ_pb : IsPullbackForm sqMap φ ψ := by
    intro x k _ hk _ V φAmb _ hxV _ _ _ hφ_eq
    have hk0 : k = 0 := by by_contra h; simp [h] at hk
    subst hk0
    funext K L
    have h1 := hφ_eq 0 (sqMap.toFun x) (by simp) (Set.mem_univ _) hxV
    have h2 : φAmb (sqMap.toFun x) Fin.elim0 Fin.elim0 = (φBump (((x : Fin 2 → ℂ) 0) ^ 2) : ℂ) := by
      have := congrFun (congrFun h1 Fin.elim0) Fin.elim0
      simpa [φ, Function.comp_id, pullbackForm_id, sqMap] using this.symm
    have hK : K = Fin.elim0 := funext fun a => Fin.elim0 a
    have hL : L = Fin.elim0 := funext fun b => Fin.elim0 b
    dsimp only [ψ, complexAffineSpace, pullbackForm, Function.comp_id, Function.id_comp, id_eq]
    simp only [ite_true, Fintype.sum_unique]
    have hprod0 : ∀ (f : Fin 0 → ℂ), (∏ a : Fin 0, f a) = 1 := fun _ => Finset.prod_empty
    rw [hprod0, hprod0, mul_one, mul_one]
    have hdef : (@default (Fin 0 → Fin 1) Unique.instInhabited) = Fin.elim0 :=
      funext fun a => Fin.elim0 a
    rw [hdef, h2]
  have hEq := hβ_rep φ ψ hφ_smooth hφ_compact hψ_pb
  have hLHS :
      integrateTopWedge (complexAffineSpace 2) (Nat.add_assoc 0 1 1).symm ψ counterexampleForm =
      ∫ z : Fin 2 → ℂ, ((φBump ((z 0) ^ 2) * (bump12 (z 0) * bump12 (z 1)) : ℝ) : ℂ) := by
    unfold integrateTopWedge
    rw [tsum_eq_single 0]
    · have hdom : (complexAffineSpace 2).regChartMap 0 ''
          disjointPiece (complexAffineSpace 2).regChartOpen 0 = Set.univ := by
        ext z; simp [disjointPiece]
      rw [hdom, Measure.restrict_univ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [topWedgeCoeff_zero_left _ _ _ (counterexampleForm.alt 0 z (by simp))]
      simp [ψ, counterexampleForm, vol2Coeff_id, Complex.ofReal_mul]
    · intro k hk
      have hemp : (complexAffineSpace 2).regChartMap k ''
          disjointPiece (complexAffineSpace 2).regChartOpen k = ∅ := by
        ext z; simp [disjointPiece, hk]
      rw [hemp, Measure.restrict_empty, integral_zero_measure]
  have hRHS :
      integrateTopWedge (complexAffineSpace 1) rfl φ β =
      ∫ w : Fin 1 → ℂ, (φBump (w 0) : ℂ) * g (w 0) := by
    unfold integrateTopWedge
    rw [tsum_eq_single 0]
    · have hdom : (complexAffineSpace 1).regChartMap 0 ''
          disjointPiece (complexAffineSpace 1).regChartOpen 0 = Set.univ := by
        ext w; simp [disjointPiece]
      rw [hdom, Measure.restrict_univ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [topWedgeCoeff_zero_left _ _ _ (β.alt 0 w (by simp))]
      have hw : (fun _ : Fin 1 => w 0) = w := by funext i; fin_cases i; rfl
      simp [φ, g, hw]
    · intro k hk
      have hemp : (complexAffineSpace 1).regChartMap k ''
          disjointPiece (complexAffineSpace 1).regChartOpen k = ∅ := by
        ext w; simp [disjointPiece, hk]
      rw [hemp, Measure.restrict_empty, integral_zero_measure]
  rw [hLHS, hRHS] at hEq
  let fL : (Fin 2 → ℂ) → ℝ := fun z => φBump ((z 0) ^ 2) * (bump12 (z 0) * bump12 (z 1))
  have hfL_nonneg : ∀ z, 0 ≤ fL z := fun z =>
    mul_nonneg φBump.nonneg (mul_nonneg bump12.nonneg bump12.nonneg)
  have hfL_int : Integrable fL volume := by
    have hcont : Continuous fL := by
      have hc0 : Continuous (fun z : Fin 2 → ℂ => (z 0) ^ 2) := by fun_prop
      exact (φBump.continuous.comp hc0).mul
        ((bump12.continuous.comp (continuous_apply 0)).mul
          (bump12.continuous.comp (continuous_apply 1)))
    have hsupp : HasCompactSupport fL := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ : Fin 2 => isCompact_closedBall (0 : ℂ) 2) ?_
      intro z hz i _
      have hz' := Function.mem_support.mp hz
      match i with
      | 0 =>
        have hne : bump12 (z 0) ≠ 0 := by intro h; apply hz'; simp [fL, h]
        refine Metric.ball_subset_closedBall ?_
        change z 0 ∈ Metric.ball (0 : ℂ) bump12.rOut
        rw [← bump12.support_eq]
        exact hne
      | 1 =>
        have hne : bump12 (z 1) ≠ 0 := by intro h; apply hz'; simp [fL, h]
        refine Metric.ball_subset_closedBall ?_
        change z 1 ∈ Metric.ball (0 : ℂ) bump12.rOut
        rw [← bump12.support_eq]
        exact hne
    exact hcont.integrable_of_hasCompactSupport hsupp
  let box : Set (Fin 2 → ℂ) :=
    Set.pi Set.univ (fun i => if i = 0 then Metric.closedBall (0 : ℂ) (Real.sqrt (ε / 2))
      else Metric.closedBall (0 : ℂ) 1)
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i => by split_ifs <;> exact Metric.isClosed_closedBall.measurableSet
  have hbox_vol : volume.real box = Real.pi * (ε / 2) * Real.pi := by
    have hvol : volume box =
        ∏ i : Fin 2, volume (if i = 0 then Metric.closedBall (0 : ℂ) (Real.sqrt (ε / 2))
          else Metric.closedBall (0 : ℂ) 1) := by
      simpa [box] using (MeasureTheory.volume_pi_pi
        (fun i : Fin 2 => if i = 0 then Metric.closedBall (0 : ℂ) (Real.sqrt (ε / 2))
          else Metric.closedBall (0 : ℂ) 1))
    rw [Measure.real, hvol, Fin.prod_univ_two]
    simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
      Complex.volume_closedBall]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal zero_le_one,
      Real.sq_sqrt (half_pos hε_pos).le, ENNReal.coe_toReal]
    have hpi_coe : (NNReal.pi : ℝ) = Real.pi := rfl
    rw [hpi_coe]
    ring
  have hLHS_lower : Real.pi * (ε / 2) * Real.pi ≤ ‖∫ z : Fin 2 → ℂ, (fL z : ℂ)‖ := by
    have hofReal : (∫ z : Fin 2 → ℂ, (fL z : ℂ)) = ((∫ z : Fin 2 → ℂ, fL z : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hfL_int
    rw [hofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hfL_nonneg)]
    calc Real.pi * (ε / 2) * Real.pi
        = volume.real box := hbox_vol.symm
      _ = ∫ _ in box, (1 : ℝ) := by simp
      _ ≤ ∫ z in box, fL z := by
          refine setIntegral_mono_on (integrableOn_const (hs := by
            have hc : IsCompact box :=
              isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_closedBall _ _
            exact hc.measure_lt_top.ne)) hfL_int.integrableOn hbox_meas fun z hz => ?_
          have hz0 : z 0 ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (ε / 2)) := by
            simpa [box] using hz 0 (Set.mem_univ 0)
          have hz1 : z 1 ∈ Metric.closedBall (0 : ℂ) 1 := by
            simpa [box] using hz 1 (Set.mem_univ 1)
          have hsqrt_le_one : Real.sqrt (ε / 2) ≤ 1 := by
            rw [Real.sqrt_le_one]
            linarith [hε_le_δ, hδ_lt_one]
          have hφ1 : φBump ((z 0) ^ 2) = 1 := by
            apply φBump.one_of_mem_closedBall
            rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
            have hnz : ‖z 0‖ ≤ Real.sqrt (ε / 2) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hz0
            calc ‖z 0‖ ^ 2 ≤ (Real.sqrt (ε / 2)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hnz 2
              _ = ε / 2 := Real.sq_sqrt (half_pos hε_pos).le
          have hb0 : bump12 (z 0) = 1 := by
            apply bump12.one_of_mem_closedBall
            exact Metric.closedBall_subset_closedBall hsqrt_le_one hz0
          have hb1 : bump12 (z 1) = 1 := bump12.one_of_mem_closedBall hz1
          simp [fL, hφ1, hb0, hb1]
      _ ≤ ∫ z, fL z := setIntegral_le_integral hfL_int (Filter.Eventually.of_forall hfL_nonneg)
  let ball1 : Set (Fin 1 → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) ε
  have hball1_meas : MeasurableSet ball1 :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hball1_vol : volume.real ball1 = Real.pi * ε ^ 2 := by
    have hvol : volume ball1 = ∏ _ : Fin 1, volume (Metric.closedBall (0 : ℂ) ε) := by
      simpa [ball1] using (MeasureTheory.volume_pi_pi
        (fun _ : Fin 1 => Metric.closedBall (0 : ℂ) ε))
    rw [Measure.real, hvol, Fin.prod_univ_one, Complex.volume_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε_pos.le,
      ENNReal.coe_toReal]
    have hpi_coe : (NNReal.pi : ℝ) = Real.pi := rfl
    rw [hpi_coe, mul_comm]
  have hRHS_upper :
      ‖∫ w : Fin 1 → ℂ, (φBump (w 0) : ℂ) * g (w 0)‖ ≤ M * (Real.pi * ε ^ 2) := by
    have hsupp_eq : (∫ w : Fin 1 → ℂ, (φBump (w 0) : ℂ) * g (w 0)) =
        ∫ w in ball1, (φBump (w 0) : ℂ) * g (w 0) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro w hw
      have hnot : w 0 ∉ Metric.ball (0 : ℂ) ε := by
        intro hb
        apply hw
        intro i _
        fin_cases i
        exact Metric.ball_subset_closedBall hb
      have hzero : φBump (w 0) = 0 := by
        have : w 0 ∉ Function.support (φBump : ℂ → ℝ) := by
          rw [φBump.support_eq]
          exact hnot
        exact Function.notMem_support.mp this
      simp [hzero]
    rw [hsupp_eq]
    calc ‖∫ w in ball1, (φBump (w 0) : ℂ) * g (w 0)‖
        ≤ ∫ w in ball1, ‖(φBump (w 0) : ℂ) * g (w 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball1, M := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := by
            have hc : IsCompact ball1 := isCompact_univ_pi fun _ => isCompact_closedBall 0 ε
            exact hc.measure_lt_top.ne)) hball1_meas fun w hw => ?_
          · have hcont_norm : Continuous (fun w : Fin 1 → ℂ => ‖(φBump (w 0) : ℂ) * g (w 0)‖) :=
              ((Complex.continuous_ofReal.comp (φBump.continuous.comp (continuous_apply 0))).mul
                (hg_all.comp (continuous_apply 0))).norm
            have hc : IsCompact ball1 := isCompact_univ_pi fun _ => isCompact_closedBall 0 ε
            exact hcont_norm.continuousOn.integrableOn_compact hc
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg φBump.nonneg]
            have hw0 : ‖w 0‖ ≤ ε := by
              simpa [ball1, Metric.mem_closedBall, dist_zero_right] using hw 0 (Set.mem_univ 0)
            calc φBump (w 0) * ‖g (w 0)‖
                ≤ 1 * M := mul_le_mul φBump.le_one (hδ_bound (w 0) (hw0.trans hε_le_δ))
                  (norm_nonneg _) zero_le_one
              _ = M := one_mul M
      _ = M * (Real.pi * ε ^ 2) := by
          simp [hball1_vol, mul_comm]
  have hcmp : Real.pi * (ε / 2) * Real.pi ≤ M * (Real.pi * ε ^ 2) := by
    have hL : (∫ z : Fin 2 → ℂ, (fL z : ℂ)) = ∫ w : Fin 1 → ℂ, (φBump (w 0) : ℂ) * g (w 0) := hEq
    exact hLHS_lower.trans (hL ▸ hRHS_upper)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / 2 ≤ M * ε := by
    have hpe : 0 < Real.pi * ε := mul_pos hpi hε_pos
    nlinarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-! ## Section 3: Fiber contraction, Wirtinger bound, and biholomorphic change of variables -/

private def fiberContract {N r d : ℕ} (s : ℕ)
    (α : FormCoeff (N + d) (r + d) (r + d)) : FormCoeff N r r :=
  fun I J =>
    ((-1 : ℂ) ^ (s * d)) *
      α (Fin.addCases (Fin.castAdd d ∘ I) (Fin.natAdd N))
        (Fin.addCases (Fin.castAdd d ∘ J) (Fin.natAdd N))

private lemma fiberContract_add {N r d : ℕ} (s : ℕ)
    (α₁ α₂ : FormCoeff (N + d) (r + d) (r + d)) :
    fiberContract s (α₁ + α₂) = fiberContract s α₁ + fiberContract s α₂ := by
  funext I J
  simp [fiberContract, mul_add]

private lemma fiberContract_smul {N r d : ℕ} (s : ℕ) (c : ℂ)
    (α : FormCoeff (N + d) (r + d) (r + d)) :
    fiberContract s (c • α) = c • fiberContract s α := by
  funext I J
  simp only [fiberContract, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fiberContract_zero {N r d : ℕ} (s : ℕ) :
    fiberContract (N := N) (r := r) (d := d) s 0 = 0 := by
  funext I J
  simp [fiberContract]

private lemma fiberContract_isAltForm {N r d : ℕ} (s : ℕ)
    {α : FormCoeff (N + d) (r + d) (r + d)} (hα : IsAltForm α) :
    IsAltForm (fiberContract s α) := by
  have hlift : ∀ (σ : Equiv.Perm (Fin r)) (I : Fin r → Fin N),
      let σ' : Equiv.Perm (Fin (r + d)) :=
        Equiv.permCongr finSumFinEquiv (σ.sumCongr (Equiv.refl (Fin d)))
      (Fin.addCases (Fin.castAdd d ∘ (I ∘ σ)) (Fin.natAdd N)) =
        (Fin.addCases (Fin.castAdd d ∘ I) (Fin.natAdd N)) ∘ σ' ∧
      Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    intro σ I
    dsimp only
    constructor
    · funext k
      simp only [Function.comp_apply, Equiv.permCongr_apply]
      cases k using Fin.addCases with
      | left a =>
        have hsym : finSumFinEquiv.symm (Fin.castAdd d a) = Sum.inl a := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
        rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
          Fin.addCases_left, Fin.addCases_left]
        rfl
      | right b =>
        have hsym : finSumFinEquiv.symm (Fin.natAdd r b) = Sum.inr b := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
          finSumFinEquiv_apply_right, Fin.addCases_right, Fin.addCases_right]
    · rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      simp
  constructor
  · intro σ I J
    rcases hlift σ I with ⟨heq, hsign⟩
    simp only [fiberContract]
    rw [heq, hα.1 _ _ _, hsign]
    ring
  · intro τ I J
    rcases hlift τ J with ⟨heq, hsign⟩
    simp only [fiberContract]
    rw [heq, hα.2 _ _ _, hsign]
    ring

private lemma continuous_fiberContract {N r d : ℕ} (s : ℕ) :
    Continuous (fiberContract (N := N) (r := r) (d := d) s) := by
  refine continuous_pi fun I => continuous_pi fun J => ?_
  exact continuous_const.mul
    ((continuous_apply _).comp (continuous_apply _))

/-- Product holomorphic map `G(u, v) = (g u, v)` on `Fin (n + d) → ℂ`. -/
private def prodMap {n N d : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ)) :
    (Fin (n + d) → ℂ) → (Fin (N + d) → ℂ) :=
  fun z => joinCoords (g (splitCoords z).1) (splitCoords z).2

private lemma splitCoords_joinCoords {N d : ℕ} (y : Fin N → ℂ) (v : Fin d → ℂ) :
    splitCoords (joinCoords y v) = (y, v) := by
  ext a
  · simp [splitCoords, joinCoords, Fin.addCases_left]
  · simp [splitCoords, joinCoords, Fin.addCases_right]

private lemma joinCoords_splitCoords {N d : ℕ} (z : Fin (N + d) → ℂ) :
    joinCoords (splitCoords z).1 (splitCoords z).2 = z := by
  funext k
  refine Fin.addCases (motive := fun m =>
    joinCoords (splitCoords z).1 (splitCoords z).2 m = z m) ?_ ?_ k
  · intro a; simp [joinCoords, splitCoords, Fin.addCases_left]
  · intro b; simp [joinCoords, splitCoords, Fin.addCases_right]

private lemma differentiableAt_prodMap {n N d : ℕ} {g : (Fin n → ℂ) → (Fin N → ℂ)}
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u) :
    DifferentiableAt ℂ (prodMap (d := d) g) (joinCoords u v) := by
  rw [differentiableAt_pi]
  intro k
  refine Fin.addCases (motive := fun m =>
    DifferentiableAt ℂ (fun z => prodMap (d := d) g z m) (joinCoords u v)) ?_ ?_ k
  · intro a
    have hfun : (fun z => prodMap (d := d) g z (Fin.castAdd d a)) =
        fun z => g (fun i => z (Fin.castAdd d i)) a := by
      funext z; simp [prodMap, joinCoords, splitCoords, Fin.addCases_left]
    rw [hfun]
    have hpr : DifferentiableAt ℂ (fun z : Fin (n + d) → ℂ => fun i : Fin n => z (Fin.castAdd d i))
        (joinCoords u v) := differentiableAt_pi.mpr fun i => differentiableAt_apply _ _
    have hg' : DifferentiableAt ℂ g ((fun z : Fin (n + d) → ℂ =>
        fun i : Fin n => z (Fin.castAdd d i)) (joinCoords u v)) := by
      dsimp only
      have heq : (fun i : Fin n => joinCoords u v (Fin.castAdd d i)) = u := by
        funext i; simp [joinCoords, Fin.addCases_left]
      rwa [heq]
    exact (differentiableAt_apply a _).comp _ (hg'.comp (joinCoords u v) hpr)
  · intro b
    have hfun : (fun z => prodMap (d := d) g z (Fin.natAdd N b)) =
        fun z => z (Fin.natAdd n b) := by
      funext z; simp [prodMap, joinCoords, splitCoords, Fin.addCases_right]
    rw [hfun]
    exact differentiableAt_apply _ _

private lemma jacobianEntry_prodMap_cast_cast {n N d : ℕ} {g : (Fin n → ℂ) → (Fin N → ℂ)}
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u)
    (k : Fin N) (l : Fin n) :
    jacobianEntry (prodMap (d := d) g) (joinCoords u v) (Fin.castAdd d k) (Fin.castAdd d l) =
      jacobianEntry g u k l := by
  unfold jacobianEntry
  have hG := differentiableAt_prodMap (d := d) (v := v) hg
  have hline : HasDerivAt (fun t : ℂ => joinCoords u v + t • Pi.single (Fin.castAdd d l) 1)
      (Pi.single (Fin.castAdd d l) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single (Fin.castAdd d l) (1 : ℂ))).const_add (joinCoords u v)
  have hG0 : HasFDerivAt (prodMap (d := d) g) (fderiv ℂ (prodMap (d := d) g) (joinCoords u v))
      (joinCoords u v + (0 : ℂ) • Pi.single (Fin.castAdd d l) 1) := by
    simpa using hG.hasFDerivAt
  have hL : HasDerivAt (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.castAdd d l) 1) (Fin.castAdd d k))
      (fderiv ℂ (prodMap (d := d) g) (joinCoords u v) (Pi.single (Fin.castAdd d l) 1)
        (Fin.castAdd d k)) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd d k)).hasFDerivAt.comp_hasDerivAt 0
        (hG0.comp_hasDerivAt 0 hline)
  have hline2 : HasDerivAt (fun t : ℂ => u + t • Pi.single l (1 : ℂ)) (Pi.single l 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single l (1 : ℂ))).const_add u
  have hg0 : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • Pi.single l 1) := by
    simpa using hg.hasFDerivAt
  have hR : HasDerivAt (fun t : ℂ => g (u + t • Pi.single l 1) k)
      (fderiv ℂ g u (Pi.single l 1) k) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) k).hasFDerivAt.comp_hasDerivAt 0
        (hg0.comp_hasDerivAt 0 hline2)
  have hfeq : (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.castAdd d l) 1) (Fin.castAdd d k)) =
      fun t : ℂ => g (u + t • Pi.single l 1) k := by
    funext t
    simp only [prodMap, joinCoords, splitCoords, Fin.addCases_left, Pi.add_apply, Pi.smul_apply]
    congr 1
    funext i
    simp [Pi.single_apply, Fin.castAdd_inj]
  rw [hfeq] at hL
  exact hL.unique hR

private lemma jacobianEntry_prodMap_cast_nat {n N d : ℕ} {g : (Fin n → ℂ) → (Fin N → ℂ)}
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u)
    (k : Fin N) (l : Fin d) :
    jacobianEntry (prodMap (d := d) g) (joinCoords u v) (Fin.castAdd d k) (Fin.natAdd n l) = 0 := by
  unfold jacobianEntry
  have hG := differentiableAt_prodMap (d := d) (v := v) hg
  have hline : HasDerivAt (fun t : ℂ => joinCoords u v + t • Pi.single (Fin.natAdd n l) 1)
      (Pi.single (Fin.natAdd n l) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single (Fin.natAdd n l) (1 : ℂ))).const_add (joinCoords u v)
  have hG0 : HasFDerivAt (prodMap (d := d) g) (fderiv ℂ (prodMap (d := d) g) (joinCoords u v))
      (joinCoords u v + (0 : ℂ) • Pi.single (Fin.natAdd n l) 1) := by
    simpa using hG.hasFDerivAt
  have hL : HasDerivAt (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.natAdd n l) 1) (Fin.castAdd d k))
      (fderiv ℂ (prodMap (d := d) g) (joinCoords u v) (Pi.single (Fin.natAdd n l) 1)
        (Fin.castAdd d k)) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd d k)).hasFDerivAt.comp_hasDerivAt 0
        (hG0.comp_hasDerivAt 0 hline)
  have hfeq : (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.natAdd n l) 1) (Fin.castAdd d k)) =
      fun _ => g u k := by
    funext t
    simp only [prodMap, joinCoords, splitCoords, Fin.addCases_left, Pi.add_apply, Pi.smul_apply]
    congr 1
    funext i
    have hne : Fin.castAdd d i ≠ Fin.natAdd n l := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  rw [hfeq] at hL
  exact hL.unique (hasDerivAt_const (0 : ℂ) (g u k))

private lemma jacobianEntry_prodMap_nat_cast {n N d : ℕ} {g : (Fin n → ℂ) → (Fin N → ℂ)}
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u)
    (k : Fin d) (l : Fin n) :
    jacobianEntry (prodMap (d := d) g) (joinCoords u v) (Fin.natAdd N k) (Fin.castAdd d l) = 0 := by
  unfold jacobianEntry
  have hG := differentiableAt_prodMap (d := d) (v := v) hg
  have hline : HasDerivAt (fun t : ℂ => joinCoords u v + t • Pi.single (Fin.castAdd d l) 1)
      (Pi.single (Fin.castAdd d l) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single (Fin.castAdd d l) (1 : ℂ))).const_add (joinCoords u v)
  have hG0 : HasFDerivAt (prodMap (d := d) g) (fderiv ℂ (prodMap (d := d) g) (joinCoords u v))
      (joinCoords u v + (0 : ℂ) • Pi.single (Fin.castAdd d l) 1) := by
    simpa using hG.hasFDerivAt
  have hL : HasDerivAt (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.castAdd d l) 1) (Fin.natAdd N k))
      (fderiv ℂ (prodMap (d := d) g) (joinCoords u v) (Pi.single (Fin.castAdd d l) 1)
        (Fin.natAdd N k)) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd N k)).hasFDerivAt.comp_hasDerivAt 0
        (hG0.comp_hasDerivAt 0 hline)
  have hfeq : (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.castAdd d l) 1) (Fin.natAdd N k)) =
      fun _ => v k := by
    funext t
    have hne : Fin.natAdd n k ≠ Fin.castAdd d l := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [prodMap, joinCoords, splitCoords, Fin.addCases_right, Pi.single_apply, hne]
  rw [hfeq] at hL
  exact hL.unique (hasDerivAt_const (0 : ℂ) (v k))

private lemma jacobianEntry_prodMap_nat_nat {n N d : ℕ} {g : (Fin n → ℂ) → (Fin N → ℂ)}
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u)
    (k l : Fin d) :
    jacobianEntry (prodMap (d := d) g) (joinCoords u v) (Fin.natAdd N k) (Fin.natAdd n l) =
      if k = l then 1 else 0 := by
  unfold jacobianEntry
  have hG := differentiableAt_prodMap (d := d) (v := v) hg
  have hline : HasDerivAt (fun t : ℂ => joinCoords u v + t • Pi.single (Fin.natAdd n l) 1)
      (Pi.single (Fin.natAdd n l) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single (Fin.natAdd n l) (1 : ℂ))).const_add (joinCoords u v)
  have hG0 : HasFDerivAt (prodMap (d := d) g) (fderiv ℂ (prodMap (d := d) g) (joinCoords u v))
      (joinCoords u v + (0 : ℂ) • Pi.single (Fin.natAdd n l) 1) := by
    simpa using hG.hasFDerivAt
  have hL : HasDerivAt (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.natAdd n l) 1) (Fin.natAdd N k))
      (fderiv ℂ (prodMap (d := d) g) (joinCoords u v) (Pi.single (Fin.natAdd n l) 1)
        (Fin.natAdd N k)) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd N k)).hasFDerivAt.comp_hasDerivAt 0
        (hG0.comp_hasDerivAt 0 hline)
  have hfeq : (fun t : ℂ =>
      prodMap (d := d) g (joinCoords u v + t • Pi.single (Fin.natAdd n l) 1) (Fin.natAdd N k)) =
      fun t => v k + (if k = l then t else 0) := by
    funext t
    simp [prodMap, joinCoords, splitCoords, Fin.addCases_right, Pi.single_apply, Fin.natAdd_inj]
  rw [hfeq] at hL
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true] at hL ⊢
    exact hL.unique ((hasDerivAt_id (0 : ℂ)).const_add (v k))
  · simp only [hkl, ite_false, add_zero] at hL ⊢
    exact hL.unique (hasDerivAt_const (0 : ℂ) (v k))

private lemma fiberContract_pullback_prodMap {n N r d : ℕ} (s : ℕ)
    {g : (Fin n → ℂ) → (Fin N → ℂ)}
    (α : (Fin (N + d) → ℂ) → FormCoeff (N + d) (r + d) (r + d))
    {u : Fin n → ℂ} {v : Fin d → ℂ} (hg : DifferentiableAt ℂ g u) :
    fiberContract s (pullbackForm (prodMap (d := d) g) α (joinCoords u v)) =
      pullbackForm g (fun w => fiberContract s (α (joinCoords w v))) u := by
  funext K L
  unfold fiberContract pullbackForm
  rw [Finset.mul_sum]
  -- Split the `I : Fin (r + d) → Fin (N + d)` sum: only `I = addCases (castAdd ∘ I') natAdd`
  -- survives.
  have hprodI : ∀ (K' : Fin r → Fin n) (I : Fin (r + d) → Fin (N + d)),
      (∏ a : Fin (r + d), jacobianEntry (prodMap (d := d) g) (joinCoords u v) (I a)
        (Fin.addCases (Fin.castAdd d ∘ K') (Fin.natAdd n) a)) =
      if h : (∀ a : Fin r, (I (Fin.castAdd d a)).val < N) ∧
          (∀ b : Fin d, I (Fin.natAdd r b) = Fin.natAdd N b) then
        ∏ a : Fin r, jacobianEntry g u ⟨(I (Fin.castAdd d a)).val, h.1 a⟩ (K' a)
      else 0 := by
    intro K' I
    rw [Fin.prod_univ_add]
    by_cases h : (∀ a : Fin r, (I (Fin.castAdd d a)).val < N) ∧
        (∀ b : Fin d, I (Fin.natAdd r b) = Fin.natAdd N b)
    · rw [dif_pos h]
      have h2 : (∏ b : Fin d, jacobianEntry (prodMap (d := d) g) (joinCoords u v)
          (I (Fin.natAdd r b))
          (Fin.addCases (Fin.castAdd d ∘ K') (Fin.natAdd n) (Fin.natAdd r b))) = 1 := by
        refine Finset.prod_eq_one fun b _ => ?_
        rw [Fin.addCases_right, h.2 b, jacobianEntry_prodMap_nat_nat hg]
        simp
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fin.addCases_left]
      have hcast : I (Fin.castAdd d a) = Fin.castAdd d ⟨(I (Fin.castAdd d a)).val, h.1 a⟩ := by
        ext; rfl
      conv_lhs => rw [hcast]
      exact jacobianEntry_prodMap_cast_cast hg _ (K' a)
    · rw [dif_neg h]
      by_cases h1 : ∀ a : Fin r, (I (Fin.castAdd d a)).val < N
      · have h2 : ¬ ∀ b : Fin d, I (Fin.natAdd r b) = Fin.natAdd N b := fun h2 => h ⟨h1, h2⟩
        push Not at h2
        rcases h2 with ⟨b, hb⟩
        have hz : (∏ x : Fin d, jacobianEntry (prodMap (d := d) g) (joinCoords u v)
            (I (Fin.natAdd r x))
            (Fin.addCases (Fin.castAdd d ∘ K') (Fin.natAdd n) (Fin.natAdd r x))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
          rw [Fin.addCases_right]
          refine Fin.addCases (motive := fun m => m ≠ Fin.natAdd N b →
            jacobianEntry (prodMap (d := d) g) (joinCoords u v) m (Fin.natAdd n b) = 0)
            (fun k _ => jacobianEntry_prodMap_cast_nat hg k b)
            (fun k hk => by
              rw [jacobianEntry_prodMap_nat_nat hg]
              have : k ≠ b := fun hkb => hk (hkb ▸ rfl)
              simp [this])
            (I (Fin.natAdd r b)) hb
        rw [hz, mul_zero]
      · push Not at h1
        rcases h1 with ⟨a, ha⟩
        have hz : (∏ x : Fin r, jacobianEntry (prodMap (d := d) g) (joinCoords u v)
            (I (Fin.castAdd d x))
            (Fin.addCases (Fin.castAdd d ∘ K') (Fin.natAdd n) (Fin.castAdd d x))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          rw [Fin.addCases_left]
          have hnat : I (Fin.castAdd d a) =
              Fin.natAdd N ⟨(I (Fin.castAdd d a)).val - N, by omega⟩ := by
            ext; simp; omega
          rw [hnat]
          exact jacobianEntry_prodMap_nat_cast hg _ (K' a)
        rw [hz, zero_mul]
  have hprodJ : ∀ J : Fin (r + d) → Fin (N + d),
      (∏ b : Fin (r + d), starRingEnd ℂ (jacobianEntry (prodMap (d := d) g) (joinCoords u v) (J b)
        (Fin.addCases (Fin.castAdd d ∘ L) (Fin.natAdd n) b))) =
      if h : (∀ b : Fin r, (J (Fin.castAdd d b)).val < N) ∧
          (∀ c : Fin d, J (Fin.natAdd r c) = Fin.natAdd N c) then
        ∏ b : Fin r, starRingEnd ℂ (jacobianEntry g u ⟨(J (Fin.castAdd d b)).val, h.1 b⟩ (L b))
      else 0 := by
    intro J
    rw [← map_prod, hprodI L J]
    split_ifs
    · exact map_prod _ _ _
    · exact map_zero _
  let emb : (Fin r → Fin N) → (Fin (r + d) → Fin (N + d)) :=
    fun I' => Fin.addCases (Fin.castAdd d ∘ I') (Fin.natAdd N)
  have hemb_inj : Function.Injective emb := by
    intro I₁ I₂ hEq
    funext a
    have := congrFun hEq (Fin.castAdd d a)
    simp only [emb, Fin.addCases_left, Function.comp_apply] at this
    exact Fin.castAdd_injective N d this
  have hsum_collapse : ∀ (F : (Fin (r + d) → Fin (N + d)) → ℂ),
      (∀ I, ¬ ((∀ a : Fin r, (I (Fin.castAdd d a)).val < N) ∧
          (∀ b : Fin d, I (Fin.natAdd r b) = Fin.natAdd N b)) → F I = 0) →
      ∑ I : Fin (r + d) → Fin (N + d), F I = ∑ I' : Fin r → Fin N, F (emb I') := by
    intro F hF
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · exact Finset.sum_image fun _ _ _ _ h => hemb_inj h
    · intro I _ hI
      apply hF I
      intro ⟨h1, h2⟩
      apply hI
      rw [Finset.mem_image]
      refine ⟨fun a => ⟨(I (Fin.castAdd d a)).val, h1 a⟩, Finset.mem_univ _, ?_⟩
      funext k
      refine Fin.addCases (motive := fun m => emb _ m = I m) ?_ ?_ k
      · intro a; simp [emb, Fin.addCases_left]
      · intro b; simp [emb, Fin.addCases_right, h2 b]
  have hgu : prodMap (d := d) g (joinCoords u v) = joinCoords (g u) v := by
    simp [prodMap, splitCoords_joinCoords]
  rw [hsum_collapse]
  · refine Finset.sum_congr rfl fun I' _ => ?_
    rw [Finset.mul_sum, hsum_collapse]
    · refine Finset.sum_congr rfl fun J' _ => ?_
      have hI' : (∀ a : Fin r, (emb I' (Fin.castAdd d a)).val < N) ∧
          (∀ b : Fin d, emb I' (Fin.natAdd r b) = Fin.natAdd N b) :=
        ⟨fun a => by simp [emb, Fin.addCases_left], fun b => by simp [emb, Fin.addCases_right]⟩
      have hJ' : (∀ b : Fin r, (emb J' (Fin.castAdd d b)).val < N) ∧
          (∀ c : Fin d, emb J' (Fin.natAdd r c) = Fin.natAdd N c) :=
        ⟨fun b => by simp [emb, Fin.addCases_left], fun c => by simp [emb, Fin.addCases_right]⟩
      rw [hprodI K (emb I'), hprodJ (emb J'), dif_pos hI', dif_pos hJ', hgu]
      have hI_val : ∀ a : Fin r, (⟨(emb I' (Fin.castAdd d a)).val, hI'.1 a⟩ : Fin N) = I' a := by
        intro a; ext; simp [emb, Fin.addCases_left]
      have hJ_val : ∀ b : Fin r, (⟨(emb J' (Fin.castAdd d b)).val, hJ'.1 b⟩ : Fin N) = J' b := by
        intro b; ext; simp [emb, Fin.addCases_left]
      simp only [hI_val, hJ_val, emb]
      ring
    · intro J hJ
      rw [hprodJ J, dif_neg hJ]
      simp
  · intro I hI
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [hprodI K I, dif_neg hI]
    simp

/-- Helper permutation bijection for `topWedgeCoeff_product_eq_fiberContract`. -/
private lemma sum_perm_split {s r d : ℕ}
    (F : (Fin s → Fin (s + r)) → (Fin (r + d) → Fin (s + r + d)) → ℂ)
    (hF_alt : ∀ I J (π : Equiv.Perm (Fin (r + d))),
      F I (J ∘ π) = (Equiv.Perm.sign π : ℂ) * F I J) :
    (∑ σ : Equiv.Perm (Fin (s + (r + d))),
      if h : ∀ a : Fin s,
          (Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val < s + r then
        (Equiv.Perm.sign σ : ℂ) *
          F (fun a => ⟨(Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val, h a⟩)
            (fun b => Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.natAdd s b)))
      else 0) =
    (((r + d).factorial : ℕ) : ℂ) / ((r.factorial : ℕ) : ℂ) *
      ∑ σn : Equiv.Perm (Fin (s + r)),
        (Equiv.Perm.sign σn : ℂ) *
          F (fun a => σn (Fin.castAdd r a))
            (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a))) (Fin.natAdd (s + r))) := by
  have hr_ne : ((r.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  -- Define `μ : Perm (Fin (s + r)) × Perm (Fin (r + d)) → Perm (Fin (s + (r + d)))`
  -- by `μ (σn, π) = cast((σn ⊕ id_d)) * (id_s ⊕ π)`.
  let cAssoc : Fin (s + (r + d)) ≃ Fin (s + r + d) := finCongr (Nat.add_assoc s r d).symm
  let liftL : Equiv.Perm (Fin (s + r)) → Equiv.Perm (Fin (s + (r + d))) := fun σn =>
    Equiv.permCongr cAssoc.symm
      (Equiv.permCongr finSumFinEquiv (σn.sumCongr (Equiv.refl (Fin d))))
  let liftR : Equiv.Perm (Fin (r + d)) → Equiv.Perm (Fin (s + (r + d))) := fun π =>
    Equiv.permCongr finSumFinEquiv ((Equiv.refl (Fin s)).sumCongr π)
  let μ : Equiv.Perm (Fin (s + r)) × Equiv.Perm (Fin (r + d)) →
      Equiv.Perm (Fin (s + (r + d))) := fun p => liftL p.1 * liftR p.2
  have hliftL_cast : ∀ σn (a : Fin (s + r)),
      cAssoc (liftL σn (cAssoc.symm (Fin.castAdd d a))) = Fin.castAdd d (σn a) := by
    intro σn a
    simp only [liftL, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hsym : finSumFinEquiv.symm (Fin.castAdd d a) = Sum.inl a := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
  have hliftL_nat : ∀ σn (b : Fin d),
      cAssoc (liftL σn (cAssoc.symm (Fin.natAdd (s + r) b))) = Fin.natAdd (s + r) b := by
    intro σn b
    simp only [liftL, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hsym : finSumFinEquiv.symm (Fin.natAdd (s + r) b) = Sum.inr b := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right]
  have hliftR_cast : ∀ π (a : Fin s), liftR π (Fin.castAdd (r + d) a) = Fin.castAdd (r + d) a := by
    intro π a
    simp only [liftR, Equiv.permCongr_apply]
    have hsym : finSumFinEquiv.symm (Fin.castAdd (r + d) a) = Sum.inl a := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, finSumFinEquiv_apply_left]
  have hliftR_nat : ∀ π (b : Fin (r + d)),
      liftR π (Fin.natAdd s b) = Fin.natAdd s (π b) := by
    intro π b
    simp only [liftR, Equiv.permCongr_apply]
    have hsym : finSumFinEquiv.symm (Fin.natAdd s b) = Sum.inr b := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  have hμ_cast : ∀ p (a : Fin s),
      cAssoc (μ p (Fin.castAdd (r + d) a)) = Fin.castAdd d (p.1 (Fin.castAdd r a)) := by
    intro p a
    simp only [μ, Equiv.Perm.mul_apply, hliftR_cast]
    have h1 : Fin.castAdd (r + d) a = cAssoc.symm (Fin.castAdd d (Fin.castAdd r a)) := by
      ext; simp [cAssoc]
    rw [h1, hliftL_cast]
  have hμ_nat : ∀ p (b : Fin (r + d)),
      cAssoc (μ p (Fin.natAdd s b)) =
        Fin.addCases (fun a => Fin.castAdd d (p.1 (Fin.natAdd s a))) (Fin.natAdd (s + r))
          (p.2 b) := by
    intro p b
    simp only [μ, Equiv.Perm.mul_apply, hliftR_nat]
    refine Fin.addCases (motive := fun m =>
      cAssoc (liftL p.1 (Fin.natAdd s m)) =
        Fin.addCases (fun a => Fin.castAdd d (p.1 (Fin.natAdd s a))) (Fin.natAdd (s + r)) m)
      ?_ ?_ (p.2 b)
    · intro a
      have h1 : Fin.natAdd s (Fin.castAdd d a) = cAssoc.symm (Fin.castAdd d (Fin.natAdd s a)) := by
        ext; simp [cAssoc]
      rw [h1, hliftL_cast, Fin.addCases_left]
    · intro c
      have h1 : Fin.natAdd s (Fin.natAdd r c) = cAssoc.symm (Fin.natAdd (s + r) c) := by
        ext; simp [cAssoc]; omega
      rw [h1, hliftL_nat, Fin.addCases_right]
  have hsign_μ : ∀ p, Equiv.Perm.sign (μ p) = Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by
    intro p
    simp [μ, liftL, liftR, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  -- Evaluate the sum of the LHS integrand composed with `μ`.
  let G : Equiv.Perm (Fin (s + (r + d))) → ℂ := fun σ =>
    if h : ∀ a : Fin s, (cAssoc (σ (Fin.castAdd (r + d) a))).val < s + r then
      (Equiv.Perm.sign σ : ℂ) *
        F (fun a => ⟨(cAssoc (σ (Fin.castAdd (r + d) a))).val, h a⟩)
          (fun b => cAssoc (σ (Fin.natAdd s b)))
    else 0
  have hG_μ : ∀ p : Equiv.Perm (Fin (s + r)) × Equiv.Perm (Fin (r + d)),
      G (μ p) = (Equiv.Perm.sign p.1 : ℂ) *
        F (fun a => p.1 (Fin.castAdd r a))
          (Fin.addCases (fun a => Fin.castAdd d (p.1 (Fin.natAdd s a))) (Fin.natAdd (s + r))) := by
    intro p
    have hcond : ∀ a : Fin s, (cAssoc (μ p (Fin.castAdd (r + d) a))).val < s + r := by
      intro a; rw [hμ_cast]; exact (p.1 (Fin.castAdd r a)).isLt
    dsimp only [G]
    rw [dif_pos hcond, hsign_μ, Units.val_mul, Int.cast_mul]
    have hI : (fun a : Fin s =>
        (⟨(cAssoc (μ p (Fin.castAdd (r + d) a))).val, hcond a⟩ : Fin (s + r))) =
        fun a => p.1 (Fin.castAdd r a) := by
      funext a; ext; simp [hμ_cast]
    have hJ : (fun b : Fin (r + d) => cAssoc (μ p (Fin.natAdd s b))) =
        Fin.addCases (fun a => Fin.castAdd d (p.1 (Fin.natAdd s a))) (Fin.natAdd (s + r)) ∘
          p.2 := by
      funext b; exact hμ_nat p b
    rw [hI, hJ, hF_alt]
    have hs2 : (Equiv.Perm.sign p.2 : ℂ) * (Equiv.Perm.sign p.2 : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h | h <;> simp [h]
    calc (Equiv.Perm.sign p.1 : ℂ) * (Equiv.Perm.sign p.2 : ℂ) *
          ((Equiv.Perm.sign p.2 : ℂ) * F _ _)
        = (Equiv.Perm.sign p.1 : ℂ) *
          ((Equiv.Perm.sign p.2 : ℂ) * (Equiv.Perm.sign p.2 : ℂ)) * F _ _ := by ring
      _ = (Equiv.Perm.sign p.1 : ℂ) * F _ _ := by rw [hs2, mul_one]
  -- Sum `G (μ p)` over `p`: equals `(r + d)! * ∑ σn, ...` directly!
  have hsum_μ : ∑ p : Equiv.Perm (Fin (s + r)) × Equiv.Perm (Fin (r + d)), G (μ p) =
      (((r + d).factorial : ℕ) : ℂ) *
        ∑ σn : Equiv.Perm (Fin (s + r)),
          (Equiv.Perm.sign σn : ℂ) *
            F (fun a => σn (Fin.castAdd r a))
              (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a)))
                (Fin.natAdd (s + r))) := by
    simp_rw [hG_μ]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  -- On the other hand, group `∑ p, G (μ p)` by fibers of `μ`: every valid `σ` has fiber size `r!`,
  -- and every invalid `σ` has `G σ = 0` and empty fiber.
  have hfiber_card : ∀ σ : Equiv.Perm (Fin (s + (r + d))),
      (∀ a : Fin s, (cAssoc (σ (Fin.castAdd (r + d) a))).val < s + r) →
      (Finset.univ.filter fun p => μ p = σ).card = r.factorial := by
    intro σ hσ
    -- Pick one `σn₀ ∈ Perm (Fin (s + r))` agreeing with `σ` on `0..s-1`.
    let S_img : Finset (Fin (s + r)) :=
      Finset.univ.image fun a : Fin s =>
        (⟨(cAssoc (σ (Fin.castAdd (r + d) a))).val, hσ a⟩ : Fin (s + r))
    have hS_inj : Function.Injective (fun a : Fin s =>
        (⟨(cAssoc (σ (Fin.castAdd (r + d) a))).val, hσ a⟩ : Fin (s + r))) := by
      intro a₁ a₂ hEq
      have hval : (cAssoc (σ (Fin.castAdd (r + d) a₁))).val =
          (cAssoc (σ (Fin.castAdd (r + d) a₂))).val :=
        congrArg (Fin.val : Fin (s + r) → ℕ) hEq
      have h1 : cAssoc (σ (Fin.castAdd (r + d) a₁)) = cAssoc (σ (Fin.castAdd (r + d) a₂)) :=
        Fin.ext hval
      exact Fin.castAdd_injective s (r + d) (σ.injective (cAssoc.injective h1))
    have hS_card : S_img.card = s := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
    have hC_card : (Finset.univ \ S_img).card = r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
      omega
    let eC : Fin r ≃ (Finset.univ \ S_img : Finset (Fin (s + r))) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card])).symm
    let f₀ : Fin (s + r) → Fin (s + r) :=
      Fin.addCases (fun a => ⟨(cAssoc (σ (Fin.castAdd (r + d) a))).val, hσ a⟩) (fun b => (eC b).1)
    have hf₀_inj : Function.Injective f₀ := by
      intro x₁ x₂ hx
      refine Fin.addCases (motive := fun m₁ => f₀ m₁ = f₀ x₂ → m₁ = x₂) ?_ ?_ x₁ hx
      · intro a₁ hx
        refine Fin.addCases (motive := fun m₂ => f₀ (Fin.castAdd r a₁) = f₀ m₂ →
            Fin.castAdd r a₁ = m₂) ?_ ?_ x₂ hx
        · intro a₂ hEq
          simp only [f₀, Fin.addCases_left] at hEq
          rw [hS_inj hEq]
        · intro b₂ hEq
          simp only [f₀, Fin.addCases_left, Fin.addCases_right] at hEq
          exfalso
          have hmem : (eC b₂).1 ∈ Finset.univ \ S_img := (eC b₂).2
          have hmemS : (eC b₂).1 ∈ S_img := by
            rw [← hEq, Finset.mem_image]; exact ⟨a₁, Finset.mem_univ _, rfl⟩
          exact (Finset.mem_sdiff.mp hmem).2 hmemS
      · intro b₁ hx
        refine Fin.addCases (motive := fun m₂ => f₀ (Fin.natAdd s b₁) = f₀ m₂ →
            Fin.natAdd s b₁ = m₂) ?_ ?_ x₂ hx
        · intro a₂ hEq
          simp only [f₀, Fin.addCases_left, Fin.addCases_right] at hEq
          exfalso
          have hmem : (eC b₁).1 ∈ Finset.univ \ S_img := (eC b₁).2
          have hmemS : (eC b₁).1 ∈ S_img := by
            rw [hEq, Finset.mem_image]; exact ⟨a₂, Finset.mem_univ _, rfl⟩
          exact (Finset.mem_sdiff.mp hmem).2 hmemS
        · intro b₂ hEq
          simp only [f₀, Fin.addCases_right] at hEq
          rw [eC.injective (Subtype.ext hEq)]
    let σn₀ : Equiv.Perm (Fin (s + r)) :=
      Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
    -- Show `(liftL σn₀)⁻¹ * σ` fixes `Fin.castAdd (r + d) a` for all `a : Fin s`, hence lies in
    -- `range liftR`.
    let δ : Equiv.Perm (Fin (s + (r + d))) := (liftL σn₀)⁻¹ * σ
    have hδ_fix : ∀ a : Fin s, δ (Fin.castAdd (r + d) a) = Fin.castAdd (r + d) a := by
      intro a
      simp only [δ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [Equiv.symm_apply_eq]
      apply cAssoc.injective
      have h1 : Fin.castAdd (r + d) a = cAssoc.symm (Fin.castAdd d (Fin.castAdd r a)) := by
        ext; simp [cAssoc]
      rw [h1, hliftL_cast, ← h1]
      ext
      simp [σn₀, f₀, Fin.addCases_left]
    have hδ_gt : ∀ b : Fin (r + d), s ≤ (δ (Fin.natAdd s b)).val := by
      intro b
      by_contra hlt
      push Not at hlt
      let a : Fin s := ⟨(δ (Fin.natAdd s b)).val, hlt⟩
      have hEq : δ (Fin.natAdd s b) = δ (Fin.castAdd (r + d) a) := by
        rw [hδ_fix a]; ext; rfl
      have := δ.injective hEq
      have := congrArg Fin.val this
      simp at this
      omega
    let π₀Fun : Fin (r + d) → Fin (r + d) := fun b =>
      ⟨(δ (Fin.natAdd s b)).val - s, by
        have hlt := (δ (Fin.natAdd s b)).isLt
        have hge := hδ_gt b
        omega⟩
    have hπ₀_inj : Function.Injective π₀Fun := by
      intro b₁ b₂ hEq
      have hval : (δ (Fin.natAdd s b₁)).val = (δ (Fin.natAdd s b₂)).val := by
        have := congrArg Fin.val hEq
        have h1 := hδ_gt b₁; have h2 := hδ_gt b₂
        dsimp [π₀Fun] at this; omega
      exact Fin.natAdd_injective (r + d) s (δ.injective (Fin.ext hval))
    let π₀ : Equiv.Perm (Fin (r + d)) :=
      Equiv.ofBijective π₀Fun (Finite.injective_iff_bijective.mp hπ₀_inj)
    have hμ₀ : μ (σn₀, π₀) = σ := by
      ext k
      simp only [μ, Equiv.Perm.mul_apply]
      have hRδ : liftR π₀ k = δ k := by
        refine Fin.addCases (motive := fun m => liftR π₀ m = δ m) ?_ ?_ k
        · intro a; rw [hliftR_cast, hδ_fix]
        · intro b
          rw [hliftR_nat]
          ext
          have := hδ_gt b
          simp [π₀, π₀Fun]
          omega
      rw [hRδ]
      simp [δ]
    -- Biject `Equiv.Perm (Fin r)` onto `{p | μ p = σ}` via
    -- `ρ ↦ (σn₀ * (id_s ⊕ ρ), (ρ⁻¹ ⊕ id_d) * π₀)`.
    let midL : Equiv.Perm (Fin r) → Equiv.Perm (Fin (s + r)) := fun ρ =>
      Equiv.permCongr finSumFinEquiv ((Equiv.refl (Fin s)).sumCongr ρ)
    let midR : Equiv.Perm (Fin r) → Equiv.Perm (Fin (r + d)) := fun ρ =>
      Equiv.permCongr finSumFinEquiv (ρ.sumCongr (Equiv.refl (Fin d)))
    have hmid_compat : ∀ ρ : Equiv.Perm (Fin r), liftL (midL ρ) = liftR (midR ρ) := by
      intro ρ
      ext k
      have hk : cAssoc (liftL (midL ρ) k) = cAssoc (liftR (midR ρ) k) := by
        refine Fin.addCases (motive := fun m =>
          cAssoc (liftL (midL ρ) m) = cAssoc (liftR (midR ρ) m)) ?_ ?_ k
        · intro a
          rw [hliftR_cast]
          have h1 : Fin.castAdd (r + d) a = cAssoc.symm (Fin.castAdd d (Fin.castAdd r a)) := by
            ext; simp [cAssoc]
          rw [h1, hliftL_cast]
          have hmid_a : midL ρ (Fin.castAdd r a) = Fin.castAdd r a := by
            simp only [midL, Equiv.permCongr_apply]
            have hsym : finSumFinEquiv.symm (Fin.castAdd r a) = Sum.inl a := by
              apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
            rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
              finSumFinEquiv_apply_left]
          rw [hmid_a]; ext; simp [cAssoc]
        · intro b
          rw [hliftR_nat]
          refine Fin.addCases (motive := fun m =>
            cAssoc (liftL (midL ρ) (Fin.natAdd s m)) = cAssoc (Fin.natAdd s (midR ρ m))) ?_ ?_ b
          · intro a
            have h1 : Fin.natAdd s (Fin.castAdd d a) =
                cAssoc.symm (Fin.castAdd d (Fin.natAdd s a)) := by ext; simp [cAssoc]
            rw [h1, hliftL_cast]
            have hmidL_a : midL ρ (Fin.natAdd s a) = Fin.natAdd s (ρ a) := by
              simp only [midL, Equiv.permCongr_apply]
              have hsym : finSumFinEquiv.symm (Fin.natAdd s a) = Sum.inr a := by
                apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
              rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
            have hmidR_a : midR ρ (Fin.castAdd d a) = Fin.castAdd d (ρ a) := by
              simp only [midR, Equiv.permCongr_apply]
              have hsym : finSumFinEquiv.symm (Fin.castAdd d a) = Sum.inl a := by
                apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
              rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
            rw [hmidL_a, hmidR_a]; ext; simp [cAssoc]
          · intro c
            have h1 : Fin.natAdd s (Fin.natAdd r c) =
                cAssoc.symm (Fin.natAdd (s + r) c) := by ext; simp [cAssoc]; omega
            rw [h1, hliftL_nat]
            have hmidR_c : midR ρ (Fin.natAdd r c) = Fin.natAdd r c := by
              simp only [midR, Equiv.permCongr_apply]
              have hsym : finSumFinEquiv.symm (Fin.natAdd r c) = Sum.inr c := by
                apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
              rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
                finSumFinEquiv_apply_right]
            rw [hmidR_c]; ext; simp [cAssoc]; omega
      exact congrArg Fin.val (cAssoc.injective hk)
    have hliftL_mul : ∀ a b, liftL (a * b) = liftL a * liftL b := by
      intro a b
      ext k
      simp only [liftL, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      cases finSumFinEquiv.symm (cAssoc k) <;> simp
    have hliftR_mul : ∀ a b, liftR (a * b) = liftR a * liftR b := by
      intro a b
      ext k
      simp only [liftR, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      cases finSumFinEquiv.symm k <;> simp
    have hliftR_one : liftR 1 = 1 := by
      ext k
      simp only [liftR, Equiv.Perm.coe_one, id_eq, Equiv.permCongr_apply]
      cases h : finSumFinEquiv.symm k with
      | inl a =>
        have hk : k = finSumFinEquiv (Sum.inl a) := by rw [← h, Equiv.apply_symm_apply]
        simp [hk]
      | inr b =>
        have hk : k = finSumFinEquiv (Sum.inr b) := by rw [← h, Equiv.apply_symm_apply]
        simp [hk]
    have hliftR_inv : ∀ π, liftR π⁻¹ = (liftR π)⁻¹ := by
      intro π
      exact eq_inv_of_mul_eq_one_left (by rw [← hliftR_mul, inv_mul_cancel, hliftR_one])
    have hmidR_mul : ∀ a b, midR (a * b) = midR a * midR b := by
      intro a b
      ext k
      simp only [midR, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      cases finSumFinEquiv.symm k <;> simp
    have hmidR_one : midR 1 = 1 := by
      ext k
      simp only [midR, Equiv.Perm.coe_one, id_eq, Equiv.permCongr_apply]
      cases h : finSumFinEquiv.symm k with
      | inl a =>
        have hk : k = finSumFinEquiv (Sum.inl a) := by rw [← h, Equiv.apply_symm_apply]
        simp [hk]
      | inr b =>
        have hk : k = finSumFinEquiv (Sum.inr b) := by rw [← h, Equiv.apply_symm_apply]
        simp [hk]
    have hmidR_inv : ∀ ρ, midR ρ⁻¹ = (midR ρ)⁻¹ := by
      intro ρ
      exact eq_inv_of_mul_eq_one_left (by rw [← hmidR_mul, inv_mul_cancel, hmidR_one])
    let embFib : Equiv.Perm (Fin r) → Equiv.Perm (Fin (s + r)) × Equiv.Perm (Fin (r + d)) :=
      fun ρ => (σn₀ * midL ρ, midR ρ⁻¹ * π₀)
    have hembFib_inj : Function.Injective embFib := by
      intro ρ₁ ρ₂ hEq
      have h1 : midL ρ₁ = midL ρ₂ := mul_left_cancel (congrArg Prod.fst hEq)
      ext a
      have := congrFun (congrArg DFunLike.coe h1) (Fin.natAdd s a)
      simp only [midL, Equiv.permCongr_apply] at this
      have hsym : finSumFinEquiv.symm (Fin.natAdd s a) = Sum.inr a := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
      rw [hsym, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inr,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_right] at this
      exact congrArg Fin.val (Fin.natAdd_injective r s this)
    have hset_eq : (Finset.univ.filter fun p => μ p = σ) = Finset.univ.image embFib := by
      ext ⟨σn, π⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hμp
        -- `σn₀⁻¹ * σn` fixes `0..s-1`, so it equals `midL ρ` for some `ρ : Perm (Fin r)`.
        let η := σn₀⁻¹ * σn
        have hη_fix : ∀ a : Fin s, η (Fin.castAdd r a) = Fin.castAdd r a := by
          intro a
          simp only [η, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          rw [Equiv.symm_apply_eq]
          apply Fin.castAdd_injective (s + r) d
          rw [← hμ_cast (σn, π) a, ← hμ_cast (σn₀, π₀) a, hμp, hμ₀]
        have hη_gt : ∀ b : Fin r, s ≤ (η (Fin.natAdd s b)).val := by
          intro b
          by_contra hlt; push Not at hlt
          let a : Fin s := ⟨(η (Fin.natAdd s b)).val, hlt⟩
          have := η.injective (show η (Fin.natAdd s b) = η (Fin.castAdd r a) by
            rw [hη_fix a]; ext; rfl)
          have := congrArg Fin.val this; simp at this; omega
        let ρFun : Fin r → Fin r := fun b =>
          ⟨(η (Fin.natAdd s b)).val - s, by
            have hlt := (η (Fin.natAdd s b)).isLt
            have hge := hη_gt b
            omega⟩
        have hρ_inj : Function.Injective ρFun := by
          intro b₁ b₂ hEq
          have hval : (η (Fin.natAdd s b₁)).val = (η (Fin.natAdd s b₂)).val := by
            have := congrArg Fin.val hEq
            have h1 := hη_gt b₁; have h2 := hη_gt b₂
            dsimp [ρFun] at this; omega
          exact Fin.natAdd_injective r s (η.injective (Fin.ext hval))
        let ρ : Equiv.Perm (Fin r) :=
          Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρ_inj)
        have hmidL_eq : midL ρ = η := by
          ext k
          refine Fin.addCases (motive := fun m => (midL ρ m).val = (η m).val) ?_ ?_ k
          · intro a
            have hsym : finSumFinEquiv.symm (Fin.castAdd r a) = Sum.inl a := by
              apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
            simp [midL, Equiv.permCongr_apply, hsym, finSumFinEquiv_apply_left, hη_fix]
          · intro b
            have hsym : finSumFinEquiv.symm (Fin.natAdd s b) = Sum.inr b := by
              apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
            have := hη_gt b
            simp [midL, Equiv.permCongr_apply, hsym, finSumFinEquiv_apply_right, ρ, ρFun]
            omega
        refine ⟨ρ, ?_⟩
        have hσn_eq : σn₀ * midL ρ = σn := by rw [hmidL_eq]; simp [η]
        have hπ_eq : midR ρ⁻¹ * π₀ = π := by
          have hliftR_eq : liftR (midR ρ⁻¹ * π₀) = liftR π := by
            have h1 : liftL σn₀ * liftL (midL ρ) * liftR π = liftL σn₀ * liftR π₀ := by
              rw [← hliftL_mul, hσn_eq]; exact hμp.trans hμ₀.symm
            have h2 : liftL (midL ρ) * liftR π = liftR π₀ :=
              mul_left_cancel (by rwa [mul_assoc] at h1)
            rw [hmid_compat ρ] at h2
            rw [hliftR_mul, hmidR_inv, hliftR_inv, ← h2, inv_mul_cancel_left]
          ext b
          have := congrFun (congrArg DFunLike.coe hliftR_eq) (Fin.natAdd s b)
          rw [hliftR_nat, hliftR_nat] at this
          exact congrArg Fin.val (Fin.natAdd_injective (r + d) s this)
        exact Prod.ext hσn_eq hπ_eq
      · rintro ⟨ρ, hEq⟩
        rw [← hEq]
        simp only [embFib, μ]
        rw [hliftL_mul, hliftR_mul, hmid_compat ρ, hmidR_inv, hliftR_inv,
          mul_assoc, ← mul_assoc (liftR (midR ρ)), mul_inv_cancel, one_mul]
        exact hμ₀
    rw [hset_eq, Finset.card_image_of_injective _ hembFib_inj, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  have hfiber_sum : ∑ p : Equiv.Perm (Fin (s + r)) × Equiv.Perm (Fin (r + d)), G (μ p) =
      ((r.factorial : ℕ) : ℂ) * ∑ σ : Equiv.Perm (Fin (s + (r + d))), G σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := μ)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hconst : ∑ p ∈ Finset.univ.filter (fun p => μ p = σ), G (μ p) =
        ∑ _p ∈ Finset.univ.filter (fun p => μ p = σ), G σ :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    by_cases hσ : ∀ a : Fin s, (cAssoc (σ (Fin.castAdd (r + d) a))).val < s + r
    · rw [hfiber_card σ hσ]
    · have hG0 : G σ = 0 := dif_neg hσ
      simp [hG0]
  have hmul_eq : ((r.factorial : ℕ) : ℂ) * ∑ σ : Equiv.Perm (Fin (s + (r + d))), G σ =
      (((r + d).factorial : ℕ) : ℂ) *
        ∑ σn : Equiv.Perm (Fin (s + r)),
          (Equiv.Perm.sign σn : ℂ) *
            F (fun a => σn (Fin.castAdd r a))
              (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a))) (Fin.natAdd (s + r))) :=
    hfiber_sum.symm.trans hsum_μ
  change (∑ σ : Equiv.Perm (Fin (s + (r + d))), G σ) = _
  rw [div_mul_eq_mul_div, eq_div_iff hr_ne, mul_comm]
  exact hmul_eq

private lemma topWedgeCoeff_product_eq_fiberContract {s r d : ℕ}
    (φ : FormCoeff (s + r) s s) (α : FormCoeff (s + r + d) (r + d) (r + d))
    (hα : IsAltForm α) (z : Fin (s + r + d) → ℂ) :
    topWedgeCoeff (Nat.add_assoc s r d).symm
      (pullbackForm (fun w : Fin (s + r + d) → ℂ => (splitCoords w).1) (fun _ => φ) z) α =
    topWedgeCoeff rfl φ (fiberContract s α) := by
  let pr₁ : (Fin (s + r + d) → ℂ) → (Fin (s + r) → ℂ) := fun w => (splitCoords w).1
  have hjac : ∀ (k : Fin (s + r)) (l : Fin (s + r + d)),
      jacobianEntry pr₁ z k l = if l = Fin.castAdd d k then 1 else 0 := by
    intro k l
    unfold jacobianEntry
    let L : (Fin (s + r + d) → ℂ) →L[ℂ] (Fin (s + r) → ℂ) :=
      ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd d a)
    have hpr : pr₁ = L := rfl
    rw [hpr, L.fderiv]
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      eq_comm]
  have hpb : ∀ (K L : Fin s → Fin (s + r + d)),
      pullbackForm pr₁ (fun _ => φ) z K L =
        if hK : ∀ a : Fin s, (K a).val < s + r then
          if hL : ∀ b : Fin s, (L b).val < s + r then
            φ (fun a => ⟨(K a).val, hK a⟩) (fun b => ⟨(L b).val, hL b⟩)
          else 0
        else 0 := by
    intro K L
    unfold pullbackForm
    have hprod1 : ∀ I : Fin s → Fin (s + r),
        (∏ a : Fin s, jacobianEntry pr₁ z (I a) (K a)) =
          if K = Fin.castAdd d ∘ I then 1 else 0 := by
      intro I
      by_cases hKI : K = Fin.castAdd d ∘ I
      · subst hKI; simp [hjac]
      · simp only [hKI, ite_false]
        have ⟨a, ha⟩ : ∃ a, K a ≠ Fin.castAdd d (I a) := Function.ne_iff.mp hKI
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hjac, ha])
    have hprod2 : ∀ J : Fin s → Fin (s + r),
        (∏ b : Fin s, starRingEnd ℂ (jacobianEntry pr₁ z (J b) (L b))) =
          if L = Fin.castAdd d ∘ J then 1 else 0 := by
      intro J
      by_cases hLJ : L = Fin.castAdd d ∘ J
      · subst hLJ; simp [hjac]
      · simp only [hLJ, ite_false]
        have ⟨b, hb⟩ : ∃ b, L b ≠ Fin.castAdd d (J b) := Function.ne_iff.mp hLJ
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hjac, hb])
    simp_rw [hprod1, hprod2]
    by_cases hK : ∀ a : Fin s, (K a).val < s + r
    · rw [dif_pos hK]
      let K' : Fin s → Fin (s + r) := fun a => ⟨(K a).val, hK a⟩
      have hK_eq : ∀ I : Fin s → Fin (s + r), (K = Fin.castAdd d ∘ I) ↔ I = K' := by
        intro I
        constructor
        · intro h; funext a; ext; have := congrFun h a; simpa [K'] using congrArg Fin.val this.symm
        · intro h; subst h; funext a; ext; rfl
      simp_rw [hK_eq]
      by_cases hL : ∀ b : Fin s, (L b).val < s + r
      · rw [dif_pos hL]
        let L' : Fin s → Fin (s + r) := fun b => ⟨(L b).val, hL b⟩
        have hL_eq : ∀ J : Fin s → Fin (s + r), (L = Fin.castAdd d ∘ J) ↔ J = L' := by
          intro J
          constructor
          · intro h; funext b; ext
            have := congrFun h b; simpa [L'] using congrArg Fin.val this.symm
          · intro h; subst h; funext b; ext; rfl
        simp_rw [hL_eq]
        rw [Finset.sum_eq_single K']
        · rw [Finset.sum_eq_single L']
          · simp only [ite_true, mul_one]; rfl
          · intro J _ hJL; simp [hJL]
          · intro h; exact absurd (Finset.mem_univ L') h
        · intro I _ hIK
          refine Finset.sum_eq_zero fun J _ => ?_
          simp [hIK]
        · intro h; exact absurd (Finset.mem_univ K') h
      · rw [dif_neg hL]
        refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => ?_
        have hne : L ≠ Fin.castAdd d ∘ J := by
          intro hEq; apply hL; intro b; rw [hEq]; exact (J b).isLt
        simp [hne]
    · rw [dif_neg hK]
      refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => ?_
      have hne : K ≠ Fin.castAdd d ∘ I := by
        intro hEq; apply hK; intro a; rw [hEq]; exact (I a).isLt
      simp [hne]
  change topWedgeCoeff (Nat.add_assoc s r d).symm (pullbackForm pr₁ (fun _ => φ) z) α = _
  unfold topWedgeCoeff wedgeForm
  simp_rw [hpb]
  -- Apply `sum_perm_split` first to the inner `τ` sum, then to the outer `σ` sum.
  have hinner : ∀ σ : Equiv.Perm (Fin (s + (r + d))),
      (∑ τ : Equiv.Perm (Fin (s + (r + d))),
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (if hK : ∀ a : Fin s,
              (Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val < s + r then
            if hL : ∀ b : Fin s,
                (Fin.cast (Nat.add_assoc s r d).symm (τ (Fin.castAdd (r + d) b))).val < s + r then
              φ (fun a =>
                  ⟨(Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val, hK a⟩)
                (fun b =>
                  ⟨(Fin.cast (Nat.add_assoc s r d).symm (τ (Fin.castAdd (r + d) b))).val, hL b⟩)
            else 0
          else 0) *
          α (fun a => Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.natAdd s a)))
            (fun b => Fin.cast (Nat.add_assoc s r d).symm (τ (Fin.natAdd s b)))) =
      if hK : ∀ a : Fin s,
          (Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val < s + r then
        (Equiv.Perm.sign σ : ℂ) *
          ((((r + d).factorial : ℕ) : ℂ) / ((r.factorial : ℕ) : ℂ) *
            ∑ τn : Equiv.Perm (Fin (s + r)),
              (Equiv.Perm.sign τn : ℂ) *
                (φ (fun a =>
                    ⟨(Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val, hK a⟩)
                  (fun b => τn (Fin.castAdd r b)) *
                α (fun a => Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.natAdd s a)))
                  (Fin.addCases (fun b => Fin.castAdd d (τn (Fin.natAdd s b)))
                    (Fin.natAdd (s + r)))))
      else 0 := by
    intro σ
    by_cases hK : ∀ a : Fin s,
        (Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val < s + r
    · simp_rw [dif_pos hK]
      rw [← sum_perm_split (fun J₁ J₂ =>
        φ (fun a =>
            ⟨(Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.castAdd (r + d) a))).val, hK a⟩) J₁ *
          α (fun a => Fin.cast (Nat.add_assoc s r d).symm (σ (Fin.natAdd s a))) J₂)
        (fun J₁ J₂ π => by rw [hα.2 π _ J₂]; ring)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hL : ∀ b : Fin s,
          (Fin.cast (Nat.add_assoc s r d).symm (τ (Fin.castAdd (r + d) b))).val < s + r
      · rw [dif_pos hL, dif_pos hL]; ring
      · rw [dif_neg hL, dif_neg hL]; ring
    · simp_rw [dif_neg hK]
      simp
  simp_rw [hinner]
  have houter := sum_perm_split
    (fun I₁ I₂ =>
      (((r + d).factorial : ℕ) : ℂ) / ((r.factorial : ℕ) : ℂ) *
        ∑ τn : Equiv.Perm (Fin (s + r)),
          (Equiv.Perm.sign τn : ℂ) *
            (φ I₁ (fun b => τn (Fin.castAdd r b)) *
              α I₂ (Fin.addCases (fun b => Fin.castAdd d (τn (Fin.natAdd s b)))
                (Fin.natAdd (s + r)))))
    (fun I₁ I₂ π => by
      rw [← mul_assoc, mul_comm (Equiv.Perm.sign π : ℂ), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τn _ => ?_
      rw [hα.1 π I₂ _]
      ring)
  rw [houter]
  -- Cancel factorial ratios and align the sign `(-1)^(s*(r+d)) = (-1)^(s*r) * (-1)^(s*d)`.
  have hfact_ne1 : ((s.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  have hfact_ne2 : (((r + d).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (r + d)).ne'
  have hfact_ne3 : ((r.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  simp only [fiberContract, Fin.cast_refl, id_eq]
  have hpull :
      (∑ σn : Equiv.Perm (Fin (s + r)),
        (Equiv.Perm.sign σn : ℂ) *
          ((((r + d).factorial : ℕ) : ℂ) / ((r.factorial : ℕ) : ℂ) *
            ∑ τn : Equiv.Perm (Fin (s + r)),
              (Equiv.Perm.sign τn : ℂ) *
                (φ (fun a => σn (Fin.castAdd r a)) (fun b => τn (Fin.castAdd r b)) *
                  α (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a)))
                      (Fin.natAdd (s + r)))
                    (Fin.addCases (fun b => Fin.castAdd d (τn (Fin.natAdd s b)))
                      (Fin.natAdd (s + r)))))) =
      (((r + d).factorial : ℕ) : ℂ) / ((r.factorial : ℕ) : ℂ) *
        ∑ σn : Equiv.Perm (Fin (s + r)), ∑ τn : Equiv.Perm (Fin (s + r)),
          (Equiv.Perm.sign σn : ℂ) * (Equiv.Perm.sign τn : ℂ) *
            φ (fun a => σn (Fin.castAdd r a)) (fun b => τn (Fin.castAdd r b)) *
            α (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a))) (Fin.natAdd (s + r)))
              (Fin.addCases (fun b => Fin.castAdd d (τn (Fin.natAdd s b)))
                (Fin.natAdd (s + r))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σn _ => ?_
    rw [← mul_assoc, mul_comm (Equiv.Perm.sign σn : ℂ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τn _ => by ring
  rw [hpull]
  conv_rhs =>
    arg 2
    rw [show (∑ σ : Equiv.Perm (Fin (s + r)), ∑ τ : Equiv.Perm (Fin (s + r)),
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
            φ (fun a => σ (Fin.castAdd r a)) (fun b => τ (Fin.castAdd r b)) *
            ((-1 : ℂ) ^ (s * d) *
              α (Fin.addCases (Fin.castAdd d ∘ fun a => σ (Fin.natAdd s a)) (Fin.natAdd (s + r)))
                (Fin.addCases (Fin.castAdd d ∘ fun b => τ (Fin.natAdd s b))
                  (Fin.natAdd (s + r))))) =
        (-1 : ℂ) ^ (s * d) *
          ∑ σn : Equiv.Perm (Fin (s + r)), ∑ τn : Equiv.Perm (Fin (s + r)),
            (Equiv.Perm.sign σn : ℂ) * (Equiv.Perm.sign τn : ℂ) *
              φ (fun a => σn (Fin.castAdd r a)) (fun b => τn (Fin.castAdd r b)) *
              α (Fin.addCases (fun a => Fin.castAdd d (σn (Fin.natAdd s a))) (Fin.natAdd (s + r)))
                (Fin.addCases (fun b => Fin.castAdd d (τn (Fin.natAdd s b)))
                  (Fin.natAdd (s + r))) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σn _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τn _ => ?_
      dsimp only [Function.comp_def]
      ring]
  have hpow : (-1 : ℂ) ^ (s * (r + d)) = (-1 : ℂ) ^ (s * r) * (-1 : ℂ) ^ (s * d) := by
    rw [mul_add, pow_add]
  rw [hpow]
  push_cast
  field_simp [hfact_ne1, hfact_ne2, hfact_ne3]

/-- Wirtinger dominance bound for pulling back an alternating `(n, n)`-form along
`g : ℂ^n → ℂ^N`. -/
private lemma norm_pullbackForm_top_le_wirtinger {n N : ℕ}
    (g : (Fin n → ℂ) → (Fin N → ℂ)) (η : FormCoeff N n n) (u : Fin n → ℂ)
    (hη : IsAltForm η) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ I J, ‖η I J‖ ≤ C) :
    ‖pullbackForm g (fun _ => η) u id id‖ ≤
      C * ((N ^ n : ℕ) : ℝ) * wirtingerVolDensity g u := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ge_one : (1 : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  -- Antisymmetrize over `σ, τ : Perm (Fin n)` to form `det(Dg_I) * conj(det(Dg_J))`.
  have hanti : ((n.factorial : ℕ) : ℂ) * ((n.factorial : ℕ) : ℂ) *
      pullbackForm g (fun _ => η) u id id =
      ∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N,
        η I J * Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b) *
          starRingEnd ℂ (Matrix.det (Matrix.of fun a b => jacobianEntry g u (J a) b)) := by
    have hstep : ∀ σ τ : Equiv.Perm (Fin n),
        pullbackForm g (fun _ => η) u id id =
          ∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N,
            η I J *
              ((Equiv.Perm.sign σ : ℂ) * ∏ a : Fin n, jacobianEntry g u (I (σ a)) a) *
              starRingEnd ℂ ((Equiv.Perm.sign τ : ℂ) *
                ∏ b : Fin n, jacobianEntry g u (J (τ b)) b) := by
      intro σ τ
      unfold pullbackForm
      rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N)))]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hI : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) I = I ∘ σ := rfl
      have hJ : (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N))) J = J ∘ τ := rfl
      dsimp only
      rw [hI, hJ, hη.1 σ I _, hη.2 τ I J, map_mul, map_prod]
      have hsignConj : starRingEnd ℂ (Equiv.Perm.sign τ : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [hsignConj]
      simp only [Function.comp_apply, id_eq]
      ring
    have hsum_st :
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          pullbackForm g (fun _ => η) u id id =
        ((n.factorial : ℕ) : ℂ) * ((n.factorial : ℕ) : ℂ) *
          pullbackForm g (fun _ => η) u id id := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    rw [← hsum_st]
    have hrew :
        (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          pullbackForm g (fun _ => η) u id id) =
        ∑ st : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ ij : (Fin n → Fin N) × (Fin n → Fin N),
            η ij.1 ij.2 *
              ((Equiv.Perm.sign st.1 : ℂ) * ∏ a : Fin n, jacobianEntry g u (ij.1 (st.1 a)) a) *
              starRingEnd ℂ ((Equiv.Perm.sign st.2 : ℂ) *
                ∏ b : Fin n, jacobianEntry g u (ij.2 (st.2 b)) b) := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hstep σ τ
    rw [hrew, Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have hdetI : Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b) =
        ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin n, jacobianEntry g u (I (σ a)) a := by
      rw [Matrix.det_apply']; rfl
    have hdetJ : Matrix.det (Matrix.of fun a b => jacobianEntry g u (J a) b) =
        ∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : ℂ) * ∏ b : Fin n, jacobianEntry g u (J (τ b)) b := by
      rw [Matrix.det_apply']; rfl
    rw [hdetI, hdetJ, map_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hnorm_anti : (n.factorial : ℝ) ^ 2 * ‖pullbackForm g (fun _ => η) u id id‖ ≤
      C * ((N ^ n : ℕ) : ℝ) * wirtingerVolDensity g u := by
    have hL : (n.factorial : ℝ) ^ 2 * ‖pullbackForm g (fun _ => η) u id id‖ =
        ‖((n.factorial : ℕ) : ℂ) * ((n.factorial : ℕ) : ℂ) *
          pullbackForm g (fun _ => η) u id id‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, sq]
    rw [hL, hanti]
    calc ‖∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N,
          η I J * Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b) *
            starRingEnd ℂ (Matrix.det (Matrix.of fun a b => jacobianEntry g u (J a) b))‖
        ≤ ∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N,
            ‖η I J * Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b) *
              starRingEnd ℂ (Matrix.det (Matrix.of fun a b => jacobianEntry g u (J a) b))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N,
            C * ((‖Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b)‖ ^ 2 +
              ‖Matrix.det (Matrix.of fun a b => jacobianEntry g u (J a) b)‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          set a := ‖Matrix.det (Matrix.of fun k l => jacobianEntry g u (I k) l)‖
          set b := ‖Matrix.det (Matrix.of fun k l => jacobianEntry g u (J k) l)‖
          have ham : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
          calc ‖η I J‖ * a * b = ‖η I J‖ * (a * b) := mul_assoc _ _ _
            _ ≤ C * ((a ^ 2 + b ^ 2) / 2) :=
                mul_le_mul (hC I J) ham (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC0
      _ = C * ((N ^ n : ℕ) : ℝ) * wirtingerVolDensity g u := by
          unfold wirtingerVolDensity
          set D : (Fin n → Fin N) → ℝ := fun I =>
            ‖Matrix.det (Matrix.of fun a b => jacobianEntry g u (I a) b)‖ ^ 2
          have hcard : (Finset.univ : Finset (Fin n → Fin N)).card = N ^ n := by
            simp [Fintype.card_fin]
          have h1 : (∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N, C * ((D I + D J) / 2)) =
              C * ((N ^ n : ℕ) : ℝ) * ∑ I : Fin n → Fin N, D I := by
            calc (∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N, C * ((D I + D J) / 2))
                = ∑ I : Fin n → Fin N, ∑ J : Fin n → Fin N, (C / 2 * D I + C / 2 * D J) := by
                    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
              _ = (∑ I : Fin n → Fin N, ∑ _J : Fin n → Fin N, (C / 2 * D I)) +
                    (∑ _I : Fin n → Fin N, ∑ J : Fin n → Fin N, (C / 2 * D J)) := by
                    simp_rw [Finset.sum_add_distrib]
              _ = ((N ^ n : ℕ) : ℝ) * (C / 2 * ∑ I : Fin n → Fin N, D I) +
                    ((N ^ n : ℕ) : ℝ) * (C / 2 * ∑ J : Fin n → Fin N, D J) := by
                    simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
              _ = C * ((N ^ n : ℕ) : ℝ) * ∑ I : Fin n → Fin N, D I := by ring
          exact h1
  calc ‖pullbackForm g (fun _ => η) u id id‖
      = 1 * ‖pullbackForm g (fun _ => η) u id id‖ := (one_mul _).symm
    _ ≤ (n.factorial : ℝ) ^ 2 * ‖pullbackForm g (fun _ => η) u id id‖ :=
        mul_le_mul_of_nonneg_right hfac_ge_one (norm_nonneg _)
    _ ≤ C * ((N ^ n : ℕ) : ℝ) * wirtingerVolDensity g u := hnorm_anti

/-- `joinCoords` as a measurable equivalence `(Fin n → ℂ) × (Fin d → ℂ) ≃ᵐ (Fin (n + d) → ℂ)`
preserving Lebesgue measure. -/
private def joinCoordsMeasEquiv (n d : ℕ) :
    (Fin n → ℂ) × (Fin d → ℂ) ≃ᵐ (Fin (n + d) → ℂ) where
  toFun := fun p => joinCoords p.1 p.2
  invFun := splitCoords
  left_inv := fun p => splitCoords_joinCoords p.1 p.2
  right_inv := joinCoords_splitCoords
  measurable_toFun := by
    refine measurable_pi_lambda _ fun k => ?_
    refine Fin.addCases (motive := fun m =>
      Measurable (fun p : (Fin n → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2 m)) ?_ ?_ k
    · intro a
      have : (fun p : (Fin n → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2 (Fin.castAdd d a)) =
          fun p => p.1 a := by funext p; simp [joinCoords, Fin.addCases_left]
      rw [this]; exact (measurable_pi_apply a).comp measurable_fst
    · intro b
      have : (fun p : (Fin n → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2 (Fin.natAdd n b)) =
          fun p => p.2 b := by funext p; simp [joinCoords, Fin.addCases_right]
      rw [this]; exact (measurable_pi_apply b).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun a => measurable_pi_apply (Fin.castAdd d a)).prodMk
      (measurable_pi_lambda _ fun b => measurable_pi_apply (Fin.natAdd n b))

private lemma volume_preserving_joinCoords (n d : ℕ) :
    MeasurePreserving (joinCoordsMeasEquiv n d) volume volume := by
  induction d with
  | zero =>
    -- `(Fin n → ℂ) × (Fin 0 → ℂ) ≃ᵐ (Fin n → ℂ)` since `Fin 0 → ℂ` has Dirac unit volume.
    have hvol0 : (volume : Measure (Fin 0 → ℂ)) = Measure.dirac Fin.elim0 := by
      have h1 : (volume : Measure (Fin 0 → ℂ)) =
          Measure.pi (fun _ : Fin 0 => (volume : Measure ℂ)) := rfl
      rw [h1, Measure.pi_of_empty]
      congr 1
    refine ⟨(joinCoordsMeasEquiv n 0).measurable, ?_⟩
    have hprod : (volume : Measure ((Fin n → ℂ) × (Fin 0 → ℂ))) =
        (volume : Measure (Fin n → ℂ)).prod (Measure.dirac Fin.elim0) := by
      change (volume : Measure (Fin n → ℂ)).prod (volume : Measure (Fin 0 → ℂ)) = _
      rw [hvol0]
    rw [hprod]
    have hmap : (joinCoordsMeasEquiv n 0 : (Fin n → ℂ) × (Fin 0 → ℂ) → Fin (n + 0) → ℂ) =
        Prod.fst := by
      funext ⟨y, v⟩ k
      change joinCoords y v k = y k
      have hk : k = Fin.castAdd 0 k := rfl
      rw [hk, joinCoords, Fin.addCases_left]
      rfl
    rw [hmap, Measure.map_fst_prod]
    simp
  | succ d ih =>
    have hprodAssoc : ∀ {α β γ : Type} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
        [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
        [SigmaFinite (volume : Measure γ)],
        MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)) volume volume := by
      intro α β γ _ _ _ _ _ _
      refine ⟨MeasurableEquiv.prodAssoc.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      have hpre : MeasurableSet (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t) : Set ((α × β) × γ)) :=
        MeasurableEquiv.prodAssoc.measurable (hs.prod ht)
      rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs.prod ht)]
      change (((volume : Measure α).prod (volume : Measure β)).prod (volume : Measure γ))
        (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)) = _
      have hmeas_sec : Measurable (fun x : α × β =>
          (volume : Measure γ) (Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)))) := by
        have h1 : (fun x : α × β =>
            (volume : Measure γ) (Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)))) =
            fun x => ∫⁻ c : γ,
              (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t) : Set ((α × β) × γ)).indicator
              (fun _ => (1 : ENNReal)) (x, c) ∂volume := by
          funext x
          rw [← lintegral_indicator_one (hpre.preimage measurable_prodMk_left)]
          exact lintegral_congr fun c => by
            by_cases h : (x, c) ∈ (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t) : Set ((α × β) × γ)) <;>
              simp [Set.indicator, h]
        rw [h1]
        exact (measurable_const.indicator hpre).lintegral_prod_right'
      rw [Measure.prod_apply hpre, MeasureTheory.lintegral_prod _ hmeas_sec.aemeasurable]
      have hinner : ∀ a : α,
          (∫⁻ b : β, (volume : Measure γ) (Prod.mk (a, b) ⁻¹'
              (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t))) ∂volume) =
          s.indicator (fun _ => (volume : Measure (β × γ)) t) a := by
        intro a
        by_cases ha : a ∈ s
        · rw [Set.indicator_of_mem ha]
          change _ = ((volume : Measure β).prod (volume : Measure γ)) t
          rw [Measure.prod_apply ht]
          refine lintegral_congr fun b => ?_
          congr 1; ext c; simp [MeasurableEquiv.prodAssoc, ha]
        · rw [Set.indicator_of_notMem ha]
          have hzero : ∀ b : β, (volume : Measure γ) (Prod.mk (a, b) ⁻¹'
              (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t))) = 0 := by
            intro b
            have hemp : Prod.mk (a, b) ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)) = ∅ := by
              ext c; simp [MeasurableEquiv.prodAssoc, ha]
            rw [hemp, measure_empty]
          simp [hzero]
      simp_rw [hinner, lintegral_indicator hs, setLIntegral_const, mul_comm]
    let eLast : (Fin (n + d + 1) → ℂ) ≃ᵐ ℂ × (Fin (n + d) → ℂ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) (Fin.last (n + d))
    let eLastD : (Fin (d + 1) → ℂ) ≃ᵐ ℂ × (Fin d → ℂ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) (Fin.last d)
    have hmp1 : MeasurePreserving eLast.symm volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + d + 1) => ℂ)
        (Fin.last (n + d))).symm
    have hmp2 : MeasurePreserving eLastD volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℂ) (Fin.last d)
    let eStep1 : (Fin n → ℂ) × (Fin (d + 1) → ℂ) ≃ᵐ (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) :=
      (MeasurableEquiv.refl (Fin n → ℂ)).prodCongr eLastD
    let eStep2 : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) ≃ᵐ ℂ × ((Fin n → ℂ) × (Fin d → ℂ)) :=
      MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin d → ℂ))).trans
          MeasurableEquiv.prodAssoc)
    let eStep3 : ℂ × ((Fin n → ℂ) × (Fin d → ℂ)) ≃ᵐ ℂ × (Fin (n + d) → ℂ) :=
      (MeasurableEquiv.refl ℂ).prodCongr (joinCoordsMeasEquiv n d)
    have hmpS1 : MeasurePreserving eStep1 volume volume :=
      (MeasurePreserving.id volume).prod hmp2
    have hmpS2 : MeasurePreserving eStep2 volume volume := by
      have ha : MeasurePreserving
          (MeasurableEquiv.prodAssoc (α := Fin n → ℂ) (β := ℂ) (γ := Fin d → ℂ)).symm
          volume volume := hprodAssoc.symm
      have hb : MeasurePreserving
          ((MeasurableEquiv.prodComm (α := Fin n → ℂ) (β := ℂ)).prodCongr
            (MeasurableEquiv.refl (Fin d → ℂ))) volume volume :=
        MeasureTheory.Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
      have hc : MeasurePreserving
          (MeasurableEquiv.prodAssoc (α := ℂ) (β := Fin n → ℂ) (γ := Fin d → ℂ))
          volume volume := hprodAssoc
      exact hc.comp (hb.comp ha)
    have hmpS3 : MeasurePreserving eStep3 volume volume :=
      (MeasurePreserving.id volume).prod ih
    have hcomp := hmp1.comp (hmpS3.comp (hmpS2.comp hmpS1))
    have hfun : (eLast.symm ∘ eStep3 ∘ eStep2 ∘ eStep1 :
        (Fin n → ℂ) × (Fin (d + 1) → ℂ) → Fin (n + d + 1) → ℂ) =
        joinCoordsMeasEquiv n (d + 1) := by
      funext ⟨y, v⟩ k
      change Fin.insertNth (α := fun _ => ℂ) (Fin.last (n + d)) (v (Fin.last d))
        (joinCoords y (fun i => v ((Fin.last d).succAbove i))) k =
        joinCoords y v k
      by_cases hk : k = Fin.last (n + d)
      · subst hk
        rw [Fin.insertNth_apply_same]
        have hlast : Fin.last (n + d) = Fin.natAdd n (Fin.last d) := by ext; simp
        rw [hlast, joinCoords, Fin.addCases_right]
      · have hlt : k.val < n + d := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (by
          intro heq; apply hk; ext; exact heq)
        let k' : Fin (n + d) := ⟨k.val, hlt⟩
        have hk_eq : k = (Fin.last (n + d)).succAbove k' := by
          ext; simp [Fin.succAbove, k', Fin.lt_def, hlt]
        rw [hk_eq, Fin.insertNth_apply_succAbove]
        refine Fin.addCases (motive := fun m =>
          joinCoords y (fun i => v ((Fin.last d).succAbove i)) m =
            joinCoords y v ((Fin.last (n + d)).succAbove m)) ?_ ?_ k'
        · intro a
          have heq1 : (Fin.last (n + d)).succAbove (Fin.castAdd d a) = Fin.castAdd (d + 1) a := by
            ext
            have ha : (a : ℕ) < n + d := Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n d)
            simp [Fin.succAbove, Fin.lt_def, ha]
          rw [heq1, joinCoords, joinCoords, Fin.addCases_left, Fin.addCases_left]
        · intro b
          have heq1 : (Fin.last (n + d)).succAbove (Fin.natAdd n b) =
              Fin.natAdd n ((Fin.last d).succAbove b) := by
            ext
            have hb : n + (b : ℕ) < n + d := Nat.add_lt_add_left b.isLt n
            simp [Fin.succAbove, Fin.lt_def, hb, b.isLt]
          rw [heq1, joinCoords, joinCoords, Fin.addCases_right, Fin.addCases_right]
    rwa [← hfun]

/-- Biholomorphic change of variables for top-degree wedge integrals, norm integrals, and
integrability on open subsets of `ℂ^m`. -/
private lemma integral_biholomorphic_change {m p q : ℕ} (h : p + q = m)
    {O : Set (Fin m → ℂ)} {E : Set (Fin m → ℂ)}
    {Φ : (Fin m → ℂ) → (Fin m → ℂ)}
    (hO : IsOpen O) (hEO : E ⊆ O) (hE : MeasurableSet E)
    (hΦ : DifferentiableOn ℂ Φ O) (hinj : Set.InjOn Φ E)
    (ω₁ : (Fin m → ℂ) → FormCoeff m p p)
    (ω₂ : (Fin m → ℂ) → FormCoeff m q q) :
    (∫ z in Φ '' E, topWedgeCoeff h (ω₁ z) (ω₂ z)) =
      (∫ w in E, topWedgeCoeff h (pullbackForm Φ ω₁ w) (pullbackForm Φ ω₂ w)) ∧
    (∫ z in Φ '' E, ‖topWedgeCoeff h (ω₁ z) (ω₂ z)‖) =
      (∫ w in E, ‖topWedgeCoeff h (pullbackForm Φ ω₁ w) (pullbackForm Φ ω₂ w)‖) ∧
    (IntegrableOn (fun z => topWedgeCoeff h (ω₁ z) (ω₂ z)) (Φ '' E) volume ↔
      IntegrableOn (fun w => topWedgeCoeff h (pullbackForm Φ ω₁ w) (pullbackForm Φ ω₂ w))
        E volume) := by
  have hf' : ∀ w ∈ E, HasFDerivWithinAt Φ ((fderiv ℂ Φ w).restrictScalars ℝ) E w := fun w hw =>
    ((hΦ.differentiableAt (hO.mem_nhds (hEO hw))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hpoint : ∀ w, |((fderiv ℂ Φ w).restrictScalars ℝ).det| •
      topWedgeCoeff h (ω₁ (Φ w)) (ω₂ (Φ w)) =
      topWedgeCoeff h (pullbackForm Φ ω₁ w) (pullbackForm Φ ω₂ w) := by
    intro w
    rw [abs_det_fderiv_real_eq_normSq_det_complex, topWedgeCoeff_pullback, Complex.real_smul]
  have hpoint_norm : ∀ w, |((fderiv ℂ Φ w).restrictScalars ℝ).det| •
      ‖topWedgeCoeff h (ω₁ (Φ w)) (ω₂ (Φ w))‖ =
      ‖topWedgeCoeff h (pullbackForm Φ ω₁ w) (pullbackForm Φ ω₂ w)‖ := by
    intro w
    rw [← hpoint w, norm_smul, Real.norm_of_nonneg (abs_nonneg _), smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hE hf' hinj]
    simp_rw [hpoint]
  · rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hE hf' hinj]
    simp_rw [hpoint_norm]
  · rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hE hf' hinj]
    simp_rw [hpoint]

/-! ## Section 4: Cutoffs, Euclidean partitions of unity, and `SpaceForm` operations -/

private lemma isOpen_preimage_inter {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s : Set α} {t : Set β}
    (hf : ContinuousOn f s) (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (f ⁻¹' t ∩ s) := by
  rw [Set.inter_comm]
  exact hf.isOpen_inter_preimage hs ht

private lemma continuous_joinCoords (N d : ℕ) :
    Continuous (fun p : (Fin N → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2) := by
  refine continuous_pi fun k => ?_
  cases k using Fin.addCases with
  | left a =>
    have : (fun p : (Fin N → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2 (Fin.castAdd d a)) =
        fun p => p.1 a := by funext p; simp [joinCoords, Fin.addCases_left]
    rw [this]; exact (continuous_apply a).comp continuous_fst
  | right b =>
    have : (fun p : (Fin N → ℂ) × (Fin d → ℂ) => joinCoords p.1 p.2 (Fin.natAdd N b)) =
        fun p => p.2 b := by funext p; simp [joinCoords, Fin.addCases_right]
    rw [this]; exact (continuous_apply b).comp continuous_snd

private lemma continuous_splitCoords (N d : ℕ) :
    Continuous (splitCoords (N := N) (d := d)) :=
  (continuous_pi fun a => continuous_apply (Fin.castAdd d a)).prodMk
    (continuous_pi fun b => continuous_apply (Fin.natAdd N b))

private lemma joinCoords_integrableOn_iff {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : (Fin (N + d) → ℂ) → E} {S : Set ((Fin N → ℂ) × (Fin d → ℂ))} (hS : MeasurableSet S) :
    IntegrableOn g (joinCoordsMeasEquiv N d '' S) volume ↔
      IntegrableOn (fun p => g (joinCoords p.1 p.2)) S volume := by
  let e := joinCoordsMeasEquiv N d
  have hmp := volume_preserving_joinCoords N d
  have heS : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  rw [← integrable_indicator_iff heS, ← integrable_indicator_iff hS]
  have hcomp : ((e '' S).indicator g) ∘ e = S.indicator (fun p => g (joinCoords p.1 p.2)) := by
    funext p
    have hep : e p = joinCoords p.1 p.2 := rfl
    by_cases hp : p ∈ S
    · simp only [Function.comp_apply]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_image_of_mem e hp), hep]
    · have hnot : e p ∉ e '' S := by rwa [e.injective.mem_set_image]
      simp only [Function.comp_apply, Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]
  rw [← hcomp]
  exact (hmp.integrable_comp_emb e.measurableEmbedding).symm

private lemma joinCoords_setIntegral_eq {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin (N + d) → ℂ) → E}
    {S : Set ((Fin N → ℂ) × (Fin d → ℂ))} (hS : MeasurableSet S) :
    (∫ z in joinCoordsMeasEquiv N d '' S, g z) = ∫ p in S, g (joinCoords p.1 p.2) := by
  let e := joinCoordsMeasEquiv N d
  have hmp := volume_preserving_joinCoords N d
  have heS : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  rw [← integral_indicator heS, ← integral_indicator hS,
    ← hmp.integral_comp e.measurableEmbedding ((e '' S).indicator g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hep : e p = joinCoords p.1 p.2 := rfl
  change (e '' S).indicator g (e p) = S.indicator (fun p => g (joinCoords p.1 p.2)) p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_image_of_mem e hp), hep]
  · have hnot : e p ∉ e '' S := by rwa [e.injective.mem_set_image]
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]

private lemma isOpen_regChartMap_image {d : ℕ} (Z : ReducedComplexSpace d) (k : ℕ)
    {S : Set Z.carrier} (hS : S ⊆ Z.regChartOpen k) (hSo : IsOpen S) :
    IsOpen (Z.regChartMap k '' S) := by
  have h1 := isOpen_preimage_inter (Z.regChartInv_continuousOn k) (Z.isOpen_regChartTarget k) hSo
  have heq : Z.regChartMap k '' S = Z.regChartInv k ⁻¹' S ∩ Z.regChartTarget k := by
    ext u
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨by simpa [Z.regChart_left_inv k y (hS hyS)] using hyS,
        Z.regChartMap_mapsTo k (hS hyS)⟩
    · rintro ⟨huS, hut⟩
      exact ⟨Z.regChartInv k u, huS, Z.regChart_right_inv k u hut⟩
  rwa [heq]

private lemma measurableSet_regChartMap_disjointPiece {d : ℕ} (Z : ReducedComplexSpace d) (k : ℕ) :
    MeasurableSet (Z.regChartMap k '' disjointPiece Z.regChartOpen k) := by
  have hdiff : Z.regChartMap k '' disjointPiece Z.regChartOpen k =
      Z.regChartMap k '' Z.regChartOpen k \
        Z.regChartMap k '' ((⋃ m < k, Z.regChartOpen m) ∩ Z.regChartOpen k) := by
    ext w
    constructor
    · rintro ⟨x', ⟨hxk, hxnot⟩, rfl⟩
      refine ⟨⟨x', hxk, rfl⟩, ?_⟩
      rintro ⟨x'', ⟨h1, hx''k⟩, hxeq⟩
      have heq : x'' = x' := by
        have := congrArg (Z.regChartInv k) hxeq
        rwa [Z.regChart_left_inv k x'' hx''k, Z.regChart_left_inv k x' hxk] at this
      exact hxnot (heq ▸ h1)
    · rintro ⟨⟨x', hxk, rfl⟩, hnot⟩
      exact ⟨x', ⟨hxk, fun h1 => hnot ⟨x', ⟨h1, hxk⟩, rfl⟩⟩, rfl⟩
  rw [hdiff]
  exact (isOpen_regChartMap_image Z k Set.Subset.rfl (Z.isOpen_regChartOpen k)).measurableSet.diff
    (isOpen_regChartMap_image Z k Set.inter_subset_right
      ((isOpen_biUnion fun m _ => Z.isOpen_regChartOpen m).inter
        (Z.isOpen_regChartOpen k))).measurableSet

private lemma measurableSet_regChartMap_disjointPiece_inter {d : ℕ} (Z : ReducedComplexSpace d)
    (l : ℕ) {U : Set Z.carrier} (hU : IsOpen U) :
    MeasurableSet (Z.regChartMap l '' (disjointPiece Z.regChartOpen l ∩ U)) := by
  have hdiff : Z.regChartMap l '' (disjointPiece Z.regChartOpen l ∩ U) =
      Z.regChartMap l '' (Z.regChartOpen l ∩ U) \
        Z.regChartMap l '' ((⋃ m < l, Z.regChartOpen m) ∩ Z.regChartOpen l) := by
    ext u
    constructor
    · rintro ⟨y, ⟨⟨hyl, hynot⟩, hyU⟩, rfl⟩
      refine ⟨⟨y, ⟨hyl, hyU⟩, rfl⟩, ?_⟩
      rintro ⟨y', ⟨hy'u, hy'l⟩, hy'eq⟩
      have heq : y' = y := by
        have := congrArg (Z.regChartInv l) hy'eq
        rwa [Z.regChart_left_inv l y' hy'l, Z.regChart_left_inv l y hyl] at this
      exact hynot (heq ▸ hy'u)
    · rintro ⟨⟨y, ⟨hyl, hyU⟩, rfl⟩, hnot⟩
      exact ⟨y, ⟨⟨hyl, fun hyu => hnot ⟨y, ⟨hyu, hyl⟩, rfl⟩⟩, hyU⟩, rfl⟩
  rw [hdiff]
  exact (isOpen_regChartMap_image Z l Set.inter_subset_left
      ((Z.isOpen_regChartOpen l).inter hU)).measurableSet.diff
    (isOpen_regChartMap_image Z l Set.inter_subset_right
      ((isOpen_biUnion fun m _ => Z.isOpen_regChartOpen m).inter
        (Z.isOpen_regChartOpen l))).measurableSet

private lemma measurableSet_regChartMap_lelongSet {d : ℕ} (Z : ReducedComplexSpace d)
    (j : Z.ModelIdx) (l : ℕ) {K_Y : Set (Fin (Z.modelDim j) → ℂ)} (hKY : IsClosed K_Y) :
    MeasurableSet (Z.regChartMap l ''
      (disjointPiece Z.regChartOpen l ∩ Z.modelOpen j ∩ Z.modelEmb j ⁻¹' K_Y)) := by
  have hOpenM : IsOpen (Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j)) :=
    isOpen_regChartMap_image Z l Set.inter_subset_left
      ((Z.isOpen_regChartOpen l).inter (Z.isOpen_modelOpen j))
  have hcont_g : ContinuousOn (Z.modelEmb j ∘ Z.regChartInv l)
      (Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j)) :=
    (Z.modelEmb_continuousOn j).comp
      ((Z.regChartInv_continuousOn l).mono fun u ⟨y, ⟨hyl, _⟩, hy⟩ =>
        hy ▸ Z.regChartMap_mapsTo l hyl)
      (fun u ⟨y, ⟨hyl, hym⟩, hy⟩ => by rw [← hy, Z.regChart_left_inv l y hyl]; exact hym)
  have hopen_c := isOpen_preimage_inter hcont_g hOpenM hKY.isOpen_compl
  have hmeas_K : MeasurableSet ((Z.modelEmb j ∘ Z.regChartInv l) ⁻¹' K_Y ∩
      Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j)) := by
    have heq : (Z.modelEmb j ∘ Z.regChartInv l) ⁻¹' K_Y ∩
          Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j) =
        Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j) \
          ((Z.modelEmb j ∘ Z.regChartInv l) ⁻¹' K_Yᶜ ∩
            Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff]
      tauto
    rw [heq]
    exact hOpenM.measurableSet.diff hopen_c.measurableSet
  have hEq : Z.regChartMap l ''
        (disjointPiece Z.regChartOpen l ∩ Z.modelOpen j ∩ Z.modelEmb j ⁻¹' K_Y) =
      ((Z.modelEmb j ∘ Z.regChartInv l) ⁻¹' K_Y ∩
        Z.regChartMap l '' (Z.regChartOpen l ∩ Z.modelOpen j)) \
      Z.regChartMap l '' ((⋃ m < l, Z.regChartOpen m) ∩ Z.regChartOpen l) := by
    ext u
    constructor
    · rintro ⟨y, ⟨⟨⟨hyl, hynot⟩, hym⟩, hyK⟩, rfl⟩
      refine ⟨⟨by simpa [Function.comp_apply, Z.regChart_left_inv l y hyl] using hyK,
        ⟨y, ⟨hyl, hym⟩, rfl⟩⟩, ?_⟩
      rintro ⟨y', ⟨hy'u, hy'l⟩, hy'eq⟩
      have heq : y' = y := by
        have := congrArg (Z.regChartInv l) hy'eq
        rwa [Z.regChart_left_inv l y' hy'l, Z.regChart_left_inv l y hyl] at this
      exact hynot (heq ▸ hy'u)
    · rintro ⟨⟨huK, ⟨y, ⟨hyl, hym⟩, rfl⟩⟩, hnot⟩
      refine ⟨y, ⟨⟨⟨hyl, fun hyu => hnot ⟨y, ⟨hyu, hyl⟩, rfl⟩⟩, hym⟩, ?_⟩, rfl⟩
      simpa [Function.comp_apply, Z.regChart_left_inv l y hyl] using huK
  rw [hEq]
  exact hmeas_K.diff (isOpen_regChartMap_image Z l Set.inter_subset_right
    ((isOpen_biUnion fun m _ => Z.isOpen_regChartOpen m).inter
      (Z.isOpen_regChartOpen l))).measurableSet

private noncomputable def bumpCutoff0 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩

private noncomputable def smoothInvCutoff (u : ℝ) : ℝ :=
  (1 - bumpCutoff0 u) / u

private lemma smoothInvCutoff_continuous : Continuous smoothInvCutoff := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hev : smoothInvCutoff =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)] with t ht
      have hmem : t ∈ Metric.closedBall (0 : ℝ) bumpCutoff0.rIn :=
        Metric.ball_subset_closedBall ht
      simp [smoothInvCutoff, bumpCutoff0.one_of_mem_closedBall hmem]
    exact continuousAt_const.congr hev.symm
  · exact ContinuousAt.div (continuousAt_const.sub bumpCutoff0.continuous.continuousAt)
      continuousAt_id hu

private lemma smoothInvCutoff_eq_inv {u : ℝ} (hu : 1 ≤ u) :
    smoothInvCutoff u = u⁻¹ := by
  have hnot : u ∉ Metric.ball (0 : ℝ) bumpCutoff0.rOut := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬ |u| < 2 / 3
    rw [abs_of_pos (by linarith)]
    linarith
  have hb0 : bumpCutoff0 u = 0 := by
    have : u ∉ Function.support (bumpCutoff0 : ℝ → ℝ) := by
      rw [bumpCutoff0.support_eq]; exact hnot
    exact Function.notMem_support.mp this
  simp [smoothInvCutoff, hb0, one_div]

private lemma smoothInvCutoff_zero : smoothInvCutoff 0 = 0 := by
  simp [smoothInvCutoff]

/-- Multiply a locally continuous ambient form `ω` on open `V` by a globally continuous real
function `ζ` vanishing outside `V`, obtaining a globally continuous alternating form. -/
private lemma continuous_mul_ambientForm {M p q : ℕ}
    {V : Set (Fin M → ℂ)} {ω : (Fin M → ℂ) → FormCoeff M p q} {ζ : (Fin M → ℂ) → ℝ}
    (hV : IsOpen V) (hω : ContinuousOn ω V) (hζ : Continuous ζ)
    (_hsupp : ∀ v, v ∉ V → ζ v = 0)
    (hclosed : ∃ K, IsCompact K ∧ K ⊆ V ∧ ∀ v, v ∉ K → ζ v = 0) :
    Continuous (fun v => (ζ v : ℂ) • ω v) := by
  rcases hclosed with ⟨K, hK, hKV, hKzero⟩
  rw [continuous_iff_continuousAt]
  intro v₀
  by_cases hv₀ : v₀ ∈ K
  · have hω_at : ContinuousAt ω v₀ := hω.continuousAt (hV.mem_nhds (hKV hv₀))
    exact ContinuousAt.fun_smul (Complex.continuous_ofReal.comp hζ).continuousAt hω_at
  · have hev : (fun v => (ζ v : ℂ) • ω v) =ᶠ[nhds v₀] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hv₀] with v hv
      simp [hKzero v hv]
    exact continuousAt_const.congr hev.symm

/-- `SpaceForm` algebraic operations: zero, addition, real scalar-function multiplication,
and finite sums. -/
private def spaceFormZero {d : ℕ} (Z : ReducedComplexSpace d) (p q : ℕ) : SpaceForm Z p q where
  chartForm := fun _ _ => 0
  alt := fun _ _ _ => ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  compat := fun k l z _ _ => (pullbackForm_zero _ _).symm

private def spaceFormAdd {d p q : ℕ} {Z : ReducedComplexSpace d}
    (ω₁ ω₂ : SpaceForm Z p q) : SpaceForm Z p q where
  chartForm := fun k w => ω₁.chartForm k w + ω₂.chartForm k w
  alt := fun k w hw =>
    ⟨fun σ I J => by
        simp only [Pi.add_apply, (ω₁.alt k w hw).1, (ω₂.alt k w hw).1]; ring,
      fun τ I J => by
        simp only [Pi.add_apply, (ω₁.alt k w hw).2, (ω₂.alt k w hw).2]; ring⟩
  compat := fun k l z hk hl => by
    rw [ω₁.compat k l z hk hl, ω₂.compat k l z hk hl]
    exact (pullbackForm_add _ _ _ _).symm

private def spaceFormSmulFun {d p q : ℕ} {Z : ReducedComplexSpace d}
    (ρ : Z.carrier → ℝ) (ω : SpaceForm Z p q) : SpaceForm Z p q where
  chartForm := fun k w => (ρ (Z.regChartInv k w) : ℂ) • ω.chartForm k w
  alt := fun k w hw =>
    ⟨fun σ I J => by
        simp only [Pi.smul_apply, smul_eq_mul, (ω.alt k w hw).1]; ring,
      fun τ I J => by
        simp only [Pi.smul_apply, smul_eq_mul, (ω.alt k w hw).2]; ring⟩
  compat := fun k l z hk hl => by
    have h1 : Z.regChartInv k (Z.regChartMap k z) = z := Z.regChart_left_inv k z hk
    have h2 : Z.regChartInv l (Z.regChartMap l z) = z := Z.regChart_left_inv l z hl
    rw [h1, ω.compat k l z hk hl]
    have hsmul := pullbackForm_smul (Z.regChartMap l ∘ Z.regChartInv k)
      (fun u => (ρ (Z.regChartInv l u) : ℂ)) (ω.chartForm l) (Z.regChartMap k z)
    simp only [Function.comp_apply, h1, h2] at hsmul
    exact hsmul.symm

private lemma isContinuousForm_zero {d p q : ℕ} (Z : ReducedComplexSpace d) :
    IsContinuousForm Z (spaceFormZero Z p q) := by
  intro z i hi
  refine ⟨Z.modelAmb i, Z.isOpen_modelAmb i, Z.modelEmb_mapsTo i hi, Set.Subset.rfl,
    0, continuousOn_const, fun _ _ => ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩,
    fun k w _ _ _ => (pullbackForm_zero _ w).symm⟩

private lemma isContinuousForm_add {d p q : ℕ} {Z : ReducedComplexSpace d}
    {ω₁ ω₂ : SpaceForm Z p q}
    (h₁ : IsContinuousForm Z ω₁) (h₂ : IsContinuousForm Z ω₂) :
    IsContinuousForm Z (spaceFormAdd ω₁ ω₂) := by
  intro z i hi
  rcases h₁ z i hi with ⟨V₁, hV₁, hz₁, hsub₁, ωAmb₁, hc₁, ha₁, heq₁⟩
  rcases h₂ z i hi with ⟨V₂, hV₂, hz₂, hsub₂, ωAmb₂, hc₂, ha₂, heq₂⟩
  refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hz₁, hz₂⟩, Set.inter_subset_left.trans hsub₁,
    fun v => ωAmb₁ v + ωAmb₂ v,
    (hc₁.mono Set.inter_subset_left).add (hc₂.mono Set.inter_subset_right),
    fun v hv => ⟨fun σ I J => by simp [(ha₁ v hv.1).1, (ha₂ v hv.2).1, mul_add],
      fun τ I J => by simp [(ha₁ v hv.1).2, (ha₂ v hv.2).2, mul_add]⟩, ?_⟩
  intro k w hw hwm hv
  simp only [spaceFormAdd]
  rw [heq₁ k w hw hwm hv.1, heq₂ k w hw hwm hv.2, pullbackForm_add]

private lemma wedgeForm_add_right {N p₁ q₁ p₂ q₂ : ℕ}
    (α : FormCoeff N p₁ q₁) (β₁ β₂ : FormCoeff N p₂ q₂) :
    wedgeForm α (β₁ + β₂) = wedgeForm α β₁ + wedgeForm α β₂ := by
  funext I J
  unfold wedgeForm
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma wedgeForm_zero_right {N p₁ q₁ p₂ q₂ : ℕ} (α : FormCoeff N p₁ q₁) :
    wedgeForm α (0 : FormCoeff N p₂ q₂) = 0 := by
  funext I J
  simp [wedgeForm]

private lemma topWedgeCoeff_add_right {d p q : ℕ} (h : p + q = d)
    (α : FormCoeff d p p) (β₁ β₂ : FormCoeff d q q) :
    topWedgeCoeff h α (β₁ + β₂) = topWedgeCoeff h α β₁ + topWedgeCoeff h α β₂ := by
  unfold topWedgeCoeff
  rw [wedgeForm_add_right]
  rfl

private lemma topWedgeCoeff_zero_right {d p q : ℕ} (h : p + q = d) (α : FormCoeff d p p) :
    topWedgeCoeff h α 0 = 0 := by
  unfold topWedgeCoeff
  rw [wedgeForm_zero_right]
  rfl

/-- Compactness of a preimage `{z ∈ U | emb z ∈ K}` under a closed local analytic embedding
into an ambient open set `ΩU`. -/
private lemma isCompact_preimage_modelEmb {d : ℕ} (Z : ReducedComplexSpace d)
    (j : Z.ModelIdx) {U : Set Z.carrier} {ΩU K : Set (Fin (Z.modelDim j) → ℂ)}
    (hU : IsOpen U) (hUj : U ⊆ Z.modelOpen j) (_hΩU : IsOpen ΩU) (hΩUj : ΩU ⊆ Z.modelAmb j)
    (hU_eq : Z.modelEmb j '' U = ΩU ∩ (Z.modelEmb j '' Z.modelOpen j))
    (hK : IsCompact K) (hKΩ : K ⊆ ΩU) :
    IsCompact {y ∈ U | Z.modelEmb j y ∈ K} := by
  rcases Z.modelEmb_closed_in_amb j with ⟨C, hC_closed, hC_eq⟩
  have hKC_compact : IsCompact (K ∩ C) := hK.inter_right hC_closed
  have hKC_img : K ∩ C = Z.modelEmb j '' {y ∈ U | Z.modelEmb j y ∈ K} := by
    ext w
    constructor
    · rintro ⟨hwK, hwC⟩
      have hwΩ : w ∈ ΩU := hKΩ hwK
      have hwM : w ∈ Z.modelEmb j '' Z.modelOpen j := by
        rw [hC_eq]; exact ⟨hwC, hΩUj hwΩ⟩
      have hwU : w ∈ Z.modelEmb j '' U := by rw [hU_eq]; exact ⟨hwΩ, hwM⟩
      rcases hwU with ⟨y, hyU, rfl⟩
      exact ⟨y, ⟨hyU, hwK⟩, rfl⟩
    · rintro ⟨y, ⟨hyU, hyK⟩, rfl⟩
      have hmem : Z.modelEmb j y ∈ C ∩ Z.modelAmb j := by
        rw [← hC_eq]; exact ⟨y, hUj hyU, rfl⟩
      exact ⟨hyK, hmem.1⟩
  -- Use `isCompact_iff_finite_subcover` directly via `modelEmb_isOpen_image`.
  rw [isCompact_iff_finite_subcover]
  intro ι O hO hcov
  have hV_ex : ∀ a : ι, ∃ Va : Set (Fin (Z.modelDim j) → ℂ),
      IsOpen Va ∧ Z.modelEmb j '' (O a ∩ U) = Va ∩ (Z.modelEmb j '' Z.modelOpen j) := fun a =>
    Z.modelEmb_isOpen_image j (O a ∩ U) (Set.inter_subset_right.trans hUj) ((hO a).inter hU)
  choose V hV_open hV_eq using hV_ex
  have hVcov : K ∩ C ⊆ ⋃ a : ι, V a := by
    intro w hw
    rw [hKC_img] at hw
    rcases hw with ⟨y, ⟨hyU, hyK⟩, rfl⟩
    rcases Set.mem_iUnion.mp (hcov ⟨hyU, hyK⟩) with ⟨a, hya⟩
    have hmem : Z.modelEmb j y ∈ Z.modelEmb j '' (O a ∩ U) := ⟨y, ⟨hya, hyU⟩, rfl⟩
    rw [hV_eq a] at hmem
    exact Set.mem_iUnion.mpr ⟨a, hmem.1⟩
  rcases hKC_compact.elim_finite_subcover V hV_open hVcov with ⟨S, hScov⟩
  refine ⟨S, fun y ⟨hyU, hyK⟩ => ?_⟩
  have hmemKC : Z.modelEmb j y ∈ K ∩ C := by rw [hKC_img]; exact ⟨y, ⟨hyU, hyK⟩, rfl⟩
  have hmemS := hScov hmemKC
  simp only [Set.mem_iUnion] at hmemS ⊢
  rcases hmemS with ⟨a, haS, hyaV⟩
  have hmem_img : Z.modelEmb j y ∈ Z.modelEmb j '' (O a ∩ U) := by
    rw [hV_eq a]; exact ⟨hyaV, ⟨y, hUj hyU, rfl⟩⟩
  rcases hmem_img with ⟨y', ⟨hy'O, hy'U⟩, hy'eq⟩
  have heq : y' = y := Z.modelEmb_injOn j (hUj hy'U) (hUj hyU) hy'eq
  exact ⟨a, haS, heq ▸ hy'O⟩

/-! ## Section 5: Single-chart fiber integration and proof of `SmoothFiberIntegrationContinuous` -/

/-- Glue local smooth ambient representatives of a smooth form `φ` on `Y` into a single globally
continuous alternating ambient form `φAmb` agreeing with `φ` over `{y ∈ U | modelEmb j y ∈ K_Y}`. -/
private lemma glue_smooth_form_on_compact {s r : ℕ} {Y : ReducedComplexSpace (s + r)}
    (j : Y.ModelIdx) {U : Set Y.carrier} {ΩU K_Y : Set (Fin (Y.modelDim j) → ℂ)}
    (hUj : U ⊆ Y.modelOpen j) (hΩU : IsOpen ΩU) (hΩUj : ΩU ⊆ Y.modelAmb j)
    (hU_eq : Y.modelEmb j '' U = ΩU ∩ (Y.modelEmb j '' Y.modelOpen j))
    (hKY : IsCompact K_Y) (hKYΩ : K_Y ⊆ ΩU)
    {φ : SpaceForm Y s s} (hφ_smooth : IsSmoothForm Y φ) :
    ∃ φAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) s s,
      Continuous φAmb ∧ (∀ v, IsAltForm (φAmb v)) ∧
      (∀ (l : ℕ) (u : Fin (s + r) → ℂ), u ∈ Y.regChartTarget l →
        Y.regChartInv l u ∈ U → Y.modelEmb j (Y.regChartInv l u) ∈ K_Y →
        φ.chartForm l u = pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φAmb u) := by
  classical
  rcases Y.modelEmb_closed_in_amb j with ⟨CY, hCY_closed, hCY_eq⟩
  have hKYC_compact : IsCompact (K_Y ∩ CY) := hKY.inter_right hCY_closed
  have hφ_loc : ∀ w ∈ K_Y ∩ CY,
      ∃ Vw, IsOpen Vw ∧ w ∈ Vw ∧ Vw ⊆ ΩU ∧
        ∃ φw : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) s s,
          ContinuousOn φw Vw ∧ (∀ v ∈ Vw, IsAltForm (φw v)) ∧
          (∀ (l : ℕ) (u : Fin (s + r) → ℂ), u ∈ Y.regChartTarget l →
            Y.regChartInv l u ∈ Y.modelOpen j → Y.modelEmb j (Y.regChartInv l u) ∈ Vw →
            φ.chartForm l u = pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φw u) := by
    intro w ⟨hwK, hwC⟩
    have hwU : w ∈ Y.modelEmb j '' U := by
      rw [hU_eq]; exact ⟨hKYΩ hwK, by rw [hCY_eq]; exact ⟨hwC, hΩUj (hKYΩ hwK)⟩⟩
    rcases hwU with ⟨y, hyU, rfl⟩
    rcases hφ_smooth y j (hUj hyU) with ⟨Vy, hVy, hyv, _, φy, hφy_cd, hφy_alt, hφy_eq⟩
    refine ⟨Vy ∩ ΩU, hVy.inter hΩU, ⟨hyv, hKYΩ hwK⟩, Set.inter_subset_right,
      φy, hφy_cd.continuousOn.mono Set.inter_subset_left,
      fun v hv => hφy_alt v hv.1,
      fun l u hul hum hv => hφy_eq l u hul hum hv.1⟩
  have hball : ∀ w ∈ K_Y ∩ CY,
      ∃ (Vw : Set (Fin (Y.modelDim j) → ℂ))
        (φw : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) s s) (bw : ContDiffBump w),
        IsOpen Vw ∧ Vw ⊆ ΩU ∧ ContinuousOn φw Vw ∧ (∀ v ∈ Vw, IsAltForm (φw v)) ∧
        Metric.closedBall w bw.rOut ⊆ Vw ∧
        (∀ (l : ℕ) (u : Fin (s + r) → ℂ), u ∈ Y.regChartTarget l →
          Y.regChartInv l u ∈ Y.modelOpen j → Y.modelEmb j (Y.regChartInv l u) ∈ Vw →
          φ.chartForm l u = pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φw u) := by
    intro w hw
    rcases hφ_loc w hw with ⟨Vw, hVw, hww, hVO, φw, hφc, hφa, hφeq⟩
    rcases Metric.isOpen_iff.mp hVw w hww with ⟨R, hR, hRb⟩
    let bw : ContDiffBump w := ⟨R / 4, R / 2, by positivity, by linarith⟩
    refine ⟨Vw, φw, bw, hVw, hVO, hφc, hφa, fun v hv => hRb ?_, hφeq⟩
    rw [Metric.mem_ball]
    have hdist : dist v w ≤ R / 2 := Metric.mem_closedBall.mp hv
    linarith
  choose Vw φw bw hVw_o hVw_s hφw_c hφw_a hbw_s hφw_eq using hball
  have hcov : K_Y ∩ CY ⊆ ⋃ p : (K_Y ∩ CY : Set _), Metric.ball p.1 (bw p.1 p.2).rIn :=
    fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (bw w hw).rIn_pos⟩
  rcases hKYC_compact.elim_finite_subcover (fun p : (K_Y ∩ CY : Set _) =>
      Metric.ball p.1 (bw p.1 p.2).rIn) (fun _ => Metric.isOpen_ball) hcov with ⟨S, hScov⟩
  let Ssum : (Fin (Y.modelDim j) → ℂ) → ℝ := fun v => ∑ p ∈ S, (bw p.1 p.2) v
  let ζ : (K_Y ∩ CY : Set _) → (Fin (Y.modelDim j) → ℂ) → ℝ :=
    fun p v => (bw p.1 p.2) v * smoothInvCutoff (Ssum v)
  let φAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) s s :=
    fun v => ∑ p ∈ S, (ζ p v : ℂ) • φw p.1 p.2 v
  refine ⟨φAmb, ?_, ?_, ?_⟩
  · refine continuous_finsetSum S fun p _ => ?_
    refine continuous_mul_ambientForm (hVw_o p.1 p.2) (hφw_c p.1 p.2) ?_ ?_ ?_
    · exact (bw p.1 p.2).continuous.mul (smoothInvCutoff_continuous.comp
        (continuous_finsetSum S fun p' _ => (bw p'.1 p'.2).continuous))
    · intro v hv
      have hnot : v ∉ Metric.ball p.1 (bw p.1 p.2).rOut := fun hb =>
        hv (hbw_s p.1 p.2 (Metric.ball_subset_closedBall hb))
      have hb0 : (bw p.1 p.2) v = 0 :=
        Function.notMem_support.mp (by rw [(bw p.1 p.2).support_eq]; exact hnot)
      simp [ζ, hb0]
    · refine ⟨Metric.closedBall p.1 (bw p.1 p.2).rOut, isCompact_closedBall _ _,
        hbw_s p.1 p.2, fun v hv => ?_⟩
      have hnot : v ∉ Metric.ball p.1 (bw p.1 p.2).rOut := fun hb =>
        hv (Metric.ball_subset_closedBall hb)
      have hb0 : (bw p.1 p.2) v = 0 :=
        Function.notMem_support.mp (by rw [(bw p.1 p.2).support_eq]; exact hnot)
      simp [ζ, hb0]
  · intro v
    have hterm_alt : ∀ p ∈ S, IsAltForm ((ζ p v : ℂ) • φw p.1 p.2 v) := by
      intro p _
      by_cases hv : v ∈ Vw p.1 p.2
      · constructor <;> intro σ I J <;>
          simp [Pi.smul_apply, smul_eq_mul, (hφw_a p.1 p.2 v hv).1, (hφw_a p.1 p.2 v hv).2] <;> ring
      · have hnot : v ∉ Metric.ball p.1 (bw p.1 p.2).rOut := fun hb =>
          hv (hbw_s p.1 p.2 (Metric.ball_subset_closedBall hb))
        have hb0 : (bw p.1 p.2) v = 0 :=
          Function.notMem_support.mp (by rw [(bw p.1 p.2).support_eq]; exact hnot)
        have hζ0 : ζ p v = 0 := by simp [ζ, hb0]
        rw [hζ0]; simp; exact ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
    constructor
    · intro σ I J
      simp only [φAmb, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => (hterm_alt p hp).1 σ I J
    · intro τ I J
      simp only [φAmb, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => (hterm_alt p hp).2 τ I J
  · intro l u hul huU huKY
    have huC : Y.modelEmb j (Y.regChartInv l u) ∈ CY := by
      have : Y.modelEmb j (Y.regChartInv l u) ∈ CY ∩ Y.modelAmb j := by
        rw [← hCY_eq]; exact ⟨Y.regChartInv l u, hUj huU, rfl⟩
      exact this.1
    have hsum1 : ∑ p ∈ S, ζ p (Y.modelEmb j (Y.regChartInv l u)) = 1 := by
      have hmem := hScov ⟨huKY, huC⟩
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨p₀, hp₀S, hp₀b⟩
      have hb1 : (bw p₀.1 p₀.2) (Y.modelEmb j (Y.regChartInv l u)) = 1 :=
        (bw p₀.1 p₀.2).one_of_mem_closedBall (Metric.ball_subset_closedBall hp₀b)
      have hSge : 1 ≤ Ssum (Y.modelEmb j (Y.regChartInv l u)) := by
        calc (1 : ℝ) = (bw p₀.1 p₀.2) (Y.modelEmb j (Y.regChartInv l u)) := hb1.symm
          _ ≤ ∑ p ∈ S, (bw p.1 p.2) (Y.modelEmb j (Y.regChartInv l u)) :=
              Finset.single_le_sum (fun p _ => (bw p.1 p.2).nonneg) hp₀S
      have hSne : Ssum (Y.modelEmb j (Y.regChartInv l u)) ≠ 0 := by linarith
      simp only [ζ, smoothInvCutoff_eq_inv hSge, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hSne
    have hpb_sum : pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φAmb u =
        ∑ p ∈ S, (ζ p (Y.modelEmb j (Y.regChartInv l u)) : ℂ) •
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) (φw p.1 p.2) u := by
      funext K L
      simp only [φAmb, pullbackForm, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun I _ =>
        Finset.sum_congr rfl fun J _ => by ring
    rw [hpb_sum]
    have hterm : ∀ p ∈ S, (ζ p (Y.modelEmb j (Y.regChartInv l u)) : ℂ) •
        pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) (φw p.1 p.2) u =
        (ζ p (Y.modelEmb j (Y.regChartInv l u)) : ℂ) • φ.chartForm l u := by
      intro p _
      by_cases hv : Y.modelEmb j (Y.regChartInv l u) ∈ Vw p.1 p.2
      · rw [← hφw_eq p.1 p.2 l u hul (hUj huU) hv]
      · have hnot : Y.modelEmb j (Y.regChartInv l u) ∉ Metric.ball p.1 (bw p.1 p.2).rOut :=
          fun hb => hv (hbw_s p.1 p.2 (Metric.ball_subset_closedBall hb))
        have hb0 : (bw p.1 p.2) (Y.modelEmb j (Y.regChartInv l u)) = 0 :=
          Function.notMem_support.mp (by rw [(bw p.1 p.2).support_eq]; exact hnot)
        have hζ0 : ζ p (Y.modelEmb j (Y.regChartInv l u)) = 0 := by simp [ζ, hb0]
        simp [hζ0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hsum1c : (∑ p ∈ S, (ζ p (Y.modelEmb j (Y.regChartInv l u)) : ℂ)) = 1 := by
      exact_mod_cast hsum1
    rw [hsum1c, one_smul]

open scoped Classical in
/-- Construct the fiber-integrated continuous form `β` on `Y` from an ambient form `γAmb` on
`ΩU × V` supported in `K_Y × K_V`. -/
private lemma singleChartBeta_build {s r d : ℕ} {Y : ReducedComplexSpace (s + r)}
    (j : Y.ModelIdx) {U : Set Y.carrier} {ΩU K_Y : Set (Fin (Y.modelDim j) → ℂ)}
    {K_V : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hUj : U ⊆ Y.modelOpen j)
    (hΩU : IsOpen ΩU) (hΩUj : ΩU ⊆ Y.modelAmb j)
    (hU_eq : Y.modelEmb j '' U = ΩU ∩ (Y.modelEmb j '' Y.modelOpen j))
    (γAmb : (Fin (Y.modelDim j + d) → ℂ) → FormCoeff (Y.modelDim j + d) (r + d) (r + d))
    (hKY : IsCompact K_Y) (hKYΩ : K_Y ⊆ ΩU) (hKV : IsCompact K_V)
    (hγAmb_cont : Continuous γAmb) (hγAmb_alt : ∀ z, IsAltForm (γAmb z))
    (hγAmb_supp : ∀ z, (splitCoords z).1 ∉ K_Y ∨ (splitCoords z).2 ∉ K_V → γAmb z = 0) :
    let βAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) r r :=
      fun w => ∫ v : Fin d → ℂ, fiberContract s (γAmb (joinCoords w v))
    ∃ β : SpaceForm Y r r,
      IsContinuousForm Y β ∧
      (∀ w, Integrable (fun v : Fin d → ℂ => fiberContract s (γAmb (joinCoords w v))) volume) ∧
      (∀ l u, β.chartForm l u =
        if u ∈ Y.regChartTarget l ∧ Y.regChartInv l u ∈ U then
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) βAmb u
        else 0) := by
  classical
  dsimp only
  let βAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) r r :=
    fun w => ∫ v : Fin d → ℂ, fiberContract s (γAmb (joinCoords w v))
  have hfc_cont : Continuous (fun p : (Fin (Y.modelDim j) → ℂ) × (Fin d → ℂ) =>
      fiberContract s (γAmb (joinCoords p.1 p.2))) :=
    (continuous_fiberContract s).comp (hγAmb_cont.comp (continuous_joinCoords _ _))
  have hKprod_compact : IsCompact (K_Y ×ˢ K_V) := hKY.prod hKV
  rcases hKprod_compact.exists_bound_of_continuousOn hfc_cont.continuousOn with ⟨C₀, hC₀⟩
  set C_γ : ℝ := max C₀ 0
  have hCγ_nonneg : 0 ≤ C_γ := le_max_right _ _
  have hfc_bound : ∀ w v, ‖fiberContract s (γAmb (joinCoords w v))‖ ≤
      K_V.indicator (fun _ => C_γ) v := by
    intro w v
    by_cases hv : v ∈ K_V
    · rw [Set.indicator_of_mem hv]
      by_cases hw : w ∈ K_Y
      · exact (hC₀ (w, v) ⟨hw, hv⟩).trans (le_max_left _ _)
      · have h0 : γAmb (joinCoords w v) = 0 :=
          hγAmb_supp _ (Or.inl (by simpa [splitCoords_joinCoords] using hw))
        rw [h0, fiberContract_zero, norm_zero]
        exact hCγ_nonneg
    · rw [Set.indicator_of_notMem hv]
      have h0 : γAmb (joinCoords w v) = 0 :=
        hγAmb_supp _ (Or.inr (by simpa [splitCoords_joinCoords] using hv))
      rw [h0, fiberContract_zero, norm_zero]
  have hbound_int : Integrable (K_V.indicator (fun _ => C_γ)) (volume : Measure (Fin d → ℂ)) :=
    (integrableOn_const (hs := hKV.measure_lt_top.ne)).integrable_indicator
      hKV.isClosed.measurableSet
  have hβAmb_cont : Continuous βAmb := by
    refine MeasureTheory.continuous_of_dominated (bound := K_V.indicator (fun _ => C_γ)) ?_ ?_
      hbound_int ?_
    · intro w
      exact (hfc_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro w
      exact Filter.Eventually.of_forall (hfc_bound w)
    · exact Filter.Eventually.of_forall fun v =>
        hfc_cont.comp (continuous_id.prodMk continuous_const)
  have hfc_int : ∀ w, Integrable (fun v : Fin d → ℂ => fiberContract s (γAmb (joinCoords w v)))
      volume := fun w =>
    hbound_int.mono' (hfc_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hfc_bound w))
  have hβAmb_eval : ∀ w I J,
      βAmb w I J = ∫ v : Fin d → ℂ, fiberContract s (γAmb (joinCoords w v)) I J := by
    intro w I J
    let ev : FormCoeff (Y.modelDim j) r r →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r → Fin (Y.modelDim j) => ℂ) J).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin r → Fin (Y.modelDim j) => (Fin r → Fin (Y.modelDim j)) → ℂ) I)
    exact (ev.integral_comp_comm (hfc_int w)).symm
  have hβAmb_alt : ∀ w, IsAltForm (βAmb w) := by
    intro w
    constructor
    · intro σ I J
      rw [hβAmb_eval, hβAmb_eval]
      have hpt : ∀ v, fiberContract s (γAmb (joinCoords w v)) (I ∘ σ) J =
          (Equiv.Perm.sign σ : ℂ) * fiberContract s (γAmb (joinCoords w v)) I J := fun v =>
        (fiberContract_isAltForm s (hγAmb_alt (joinCoords w v))).1 σ I J
      simp_rw [hpt, integral_const_mul]
    · intro τ I J
      rw [hβAmb_eval, hβAmb_eval]
      have hpt : ∀ v, fiberContract s (γAmb (joinCoords w v)) I (J ∘ τ) =
          (Equiv.Perm.sign τ : ℂ) * fiberContract s (γAmb (joinCoords w v)) I J := fun v =>
        (fiberContract_isAltForm s (hγAmb_alt (joinCoords w v))).2 τ I J
      simp_rw [hpt, integral_const_mul]
  have hβAmb_supp : ∀ w, w ∉ K_Y → βAmb w = 0 := by
    intro w hw
    have h0 : (fun v : Fin d → ℂ => fiberContract s (γAmb (joinCoords w v))) = 0 := by
      funext v
      have hz : γAmb (joinCoords w v) = 0 :=
        hγAmb_supp _ (Or.inl (by simpa [splitCoords_joinCoords] using hw))
      simp [hz, fiberContract_zero]
    simp [βAmb, h0]
  let β : SpaceForm Y r r :=
    { chartForm := fun l u =>
        if u ∈ Y.regChartTarget l ∧ Y.regChartInv l u ∈ U then
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) βAmb u
        else 0
      alt := fun l u _ => by
        by_cases h : u ∈ Y.regChartTarget l ∧ Y.regChartInv l u ∈ U
        · rw [if_pos h]
          exact pullbackForm_isAltForm _ _ _ (hβAmb_alt _)
        · rw [if_neg h]
          exact ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
      compat := fun l₁ l₂ y hy₁ hy₂ => by
        have hu₁ : Y.regChartMap l₁ y ∈ Y.regChartTarget l₁ := Y.regChartMap_mapsTo l₁ hy₁
        have hu₂ : Y.regChartMap l₂ y ∈ Y.regChartTarget l₂ := Y.regChartMap_mapsTo l₂ hy₂
        have hinv₁ : Y.regChartInv l₁ (Y.regChartMap l₁ y) = y := Y.regChart_left_inv l₁ y hy₁
        have hinv₂ : Y.regChartInv l₂ (Y.regChartMap l₂ y) = y := Y.regChart_left_inv l₂ y hy₂
        by_cases hyU : y ∈ U
        · rw [if_pos ⟨hu₁, hinv₁.symm ▸ hyU⟩]
          have hOpenO : IsOpen {u ∈ Y.regChartTarget l₁ |
              Y.regChartInv l₁ u ∈ Y.regChartOpen l₂ ∩ U} := by
            have h1 : IsOpen ((Y.regChartInv l₁) ⁻¹' (Y.regChartOpen l₂ ∩ U) ∩
                Y.regChartTarget l₁) :=
              isOpen_preimage_inter (Y.regChartInv_continuousOn l₁)
                (Y.isOpen_regChartTarget l₁) ((Y.isOpen_regChartOpen l₂).inter hU)
            have heq : {u ∈ Y.regChartTarget l₁ | Y.regChartInv l₁ u ∈ Y.regChartOpen l₂ ∩ U} =
                (Y.regChartInv l₁) ⁻¹' (Y.regChartOpen l₂ ∩ U) ∩ Y.regChartTarget l₁ := by
              ext u; simp [and_comm]
            rwa [heq]
          have hmemO : Y.regChartMap l₁ y ∈ {u ∈ Y.regChartTarget l₁ |
              Y.regChartInv l₁ u ∈ Y.regChartOpen l₂ ∩ U} := ⟨hu₁, hinv₁.symm ▸ ⟨hy₂, hyU⟩⟩
          have hcomp_eq : (Y.modelEmb j ∘ Y.regChartInv l₁) =ᶠ[nhds (Y.regChartMap l₁ y)]
              (Y.modelEmb j ∘ Y.regChartInv l₂) ∘ (Y.regChartMap l₂ ∘ Y.regChartInv l₁) := by
            filter_upwards [hOpenO.mem_nhds hmemO] with u hu
            simp only [Function.comp_apply, Y.regChart_left_inv l₂ _ hu.2.1]
          have hd_tr : DifferentiableAt ℂ (Y.regChartMap l₂ ∘ Y.regChartInv l₁)
              (Y.regChartMap l₁ y) := by
            have hOpenTr : IsOpen {u ∈ Y.regChartTarget l₁ |
                Y.regChartInv l₁ u ∈ Y.regChartOpen l₂} := by
              have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l₁)
                (Y.isOpen_regChartTarget l₁) (Y.isOpen_regChartOpen l₂)
              have heq : {u ∈ Y.regChartTarget l₁ | Y.regChartInv l₁ u ∈ Y.regChartOpen l₂} =
                  Y.regChartInv l₁ ⁻¹' Y.regChartOpen l₂ ∩ Y.regChartTarget l₁ := by
                ext u; simp [and_comm]
              rwa [heq]
            exact (Y.regChart_holomorphic_transition l₁ l₂).differentiableAt
              (hOpenTr.mem_nhds ⟨hu₁, hinv₁.symm ▸ hy₂⟩)
          have hd_mod : DifferentiableAt ℂ (Y.modelEmb j ∘ Y.regChartInv l₂)
              ((Y.regChartMap l₂ ∘ Y.regChartInv l₁) (Y.regChartMap l₁ y)) := by
            have hOpenM : IsOpen {u ∈ Y.regChartTarget l₂ |
                Y.regChartInv l₂ u ∈ Y.modelOpen j} := by
              have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l₂)
                (Y.isOpen_regChartTarget l₂) (Y.isOpen_modelOpen j)
              have heq : {u ∈ Y.regChartTarget l₂ | Y.regChartInv l₂ u ∈ Y.modelOpen j} =
                  Y.regChartInv l₂ ⁻¹' Y.modelOpen j ∩ Y.regChartTarget l₂ := by
                ext u; simp [and_comm]
              rwa [heq]
            simp only [Function.comp_apply, hinv₁]
            exact (Y.regChart_model_holomorphic l₂ j).differentiableAt
              (hOpenM.mem_nhds ⟨hu₂, hinv₂.symm ▸ hUj hyU⟩)
          rw [pullbackForm_congr hcomp_eq (by rw [hcomp_eq.eq_of_nhds]),
            pullbackForm_comp βAmb hd_mod hd_tr]
          refine pullbackForm_congr Filter.EventuallyEq.rfl ?_
          simp only [Function.comp_apply, hinv₁, hu₂, hinv₂, hyU, and_self, ite_true]
        · rw [if_neg (by simp [hinv₁, hyU])]
          have hval0 : (if Y.regChartMap l₂ (Y.regChartInv l₁ (Y.regChartMap l₁ y)) ∈
                Y.regChartTarget l₂ ∧
              Y.regChartInv l₂ (Y.regChartMap l₂ (Y.regChartInv l₁ (Y.regChartMap l₁ y))) ∈ U then
              pullbackForm (Y.modelEmb j ∘ Y.regChartInv l₂) βAmb
                (Y.regChartMap l₂ (Y.regChartInv l₁ (Y.regChartMap l₁ y))) else 0) = 0 := by
            simp [hinv₁, hinv₂, hyU]
          exact (pullbackForm_congr Filter.EventuallyEq.rfl hval0).trans
            (pullbackForm_zero _ _) |>.symm }
  have hKY_Y_compact : IsCompact {y ∈ U | Y.modelEmb j y ∈ K_Y} :=
    isCompact_preimage_modelEmb Y j hU hUj hΩU hΩUj hU_eq hKY hKYΩ
  let KY_Y : Set Y.carrier := {y ∈ U | Y.modelEmb j y ∈ K_Y}
  have hβ_cont : IsContinuousForm Y β := by
    intro y j' hyj'
    by_cases hyK : y ∈ KY_Y
    · have hyU : y ∈ U := hyK.1
      rcases Y.model_compat j' j y hyj' (hUj hyU) with
        ⟨V₁, hV₁, hyv₁, hV₁sub, Φ, hΦdiff, hΦmaps, hΦeq⟩
      rcases Y.modelEmb_isOpen_image j' (U ∩ Y.modelOpen j') Set.inter_subset_right
          (hU.inter (Y.isOpen_modelOpen j')) with ⟨V₂, hV₂, hV₂eq⟩
      have hyv₂ : Y.modelEmb j' y ∈ V₂ := by
        have : Y.modelEmb j' y ∈ Y.modelEmb j' '' (U ∩ Y.modelOpen j') := ⟨y, ⟨hyU, hyj'⟩, rfl⟩
        rw [hV₂eq] at this; exact this.1
      refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hyv₁, hyv₂⟩, Set.inter_subset_left.trans hV₁sub,
        pullbackForm Φ βAmb,
        continuousOn_pullbackForm (hV₁.inter hV₂) (hΦdiff.mono Set.inter_subset_left)
          (Set.mapsTo_univ _ _) hβAmb_cont.continuousOn,
        fun v _ => pullbackForm_isAltForm Φ βAmb v (hβAmb_alt _), ?_⟩
      intro l u hul hu_mj' hu_V
      have huU : Y.regChartInv l u ∈ U := by
        have hmem : Y.modelEmb j' (Y.regChartInv l u) ∈ Y.modelEmb j' '' (U ∩ Y.modelOpen j') := by
          rw [hV₂eq]; exact ⟨hu_V.2, ⟨Y.regChartInv l u, hu_mj', rfl⟩⟩
        rcases hmem with ⟨y', ⟨hy'U, hy'j'⟩, hy'eq⟩
        exact (Y.modelEmb_injOn j' hy'j' hu_mj' hy'eq) ▸ hy'U
      simp only [β, hul, huU, and_self, ite_true]
      have hOpenO : IsOpen {u' ∈ Y.regChartTarget l |
          Y.regChartInv l u' ∈ U ∩ Y.modelOpen j' ∧ Y.modelEmb j' (Y.regChartInv l u') ∈ V₁} := by
        have h1 : IsOpen (Y.regChartInv l ⁻¹' (U ∩ Y.modelOpen j') ∩ Y.regChartTarget l) :=
          isOpen_preimage_inter (Y.regChartInv_continuousOn l) (Y.isOpen_regChartTarget l)
            (hU.inter (Y.isOpen_modelOpen j'))
        have h2 : ContinuousOn (Y.modelEmb j' ∘ Y.regChartInv l)
            (Y.regChartInv l ⁻¹' (U ∩ Y.modelOpen j') ∩ Y.regChartTarget l) :=
          (Y.modelEmb_continuousOn j').comp
            ((Y.regChartInv_continuousOn l).mono Set.inter_subset_right)
            (fun _ hu' => hu'.1.2)
        have h3 := isOpen_preimage_inter h2 h1 hV₁
        have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ U ∩ Y.modelOpen j' ∧
              Y.modelEmb j' (Y.regChartInv l u') ∈ V₁} =
            (Y.modelEmb j' ∘ Y.regChartInv l) ⁻¹' V₁ ∩
              (Y.regChartInv l ⁻¹' (U ∩ Y.modelOpen j') ∩ Y.regChartTarget l) := by
          ext u'; simp [and_assoc, and_left_comm, and_comm]
        rwa [heq]
      have hcomp_eq : (Y.modelEmb j ∘ Y.regChartInv l) =ᶠ[nhds u]
          Φ ∘ (Y.modelEmb j' ∘ Y.regChartInv l) := by
        filter_upwards [hOpenO.mem_nhds ⟨hul, ⟨huU, hu_mj'⟩, hu_V.1⟩] with u' hu'
        exact (hΦeq (Y.regChartInv l u') ⟨hu'.2.1.2, hUj hu'.2.1.1⟩ hu'.2.2).symm
      have hd_g : DifferentiableAt ℂ (Y.modelEmb j' ∘ Y.regChartInv l) u := by
        have hOpenM : IsOpen {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j'} := by
          have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
            (Y.isOpen_regChartTarget l) (Y.isOpen_modelOpen j')
          have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j'} =
              Y.regChartInv l ⁻¹' Y.modelOpen j' ∩ Y.regChartTarget l := by
            ext u'; simp [and_comm]
          rwa [heq]
        exact (Y.regChart_model_holomorphic l j').differentiableAt (hOpenM.mem_nhds ⟨hul, hu_mj'⟩)
      have hd_Φ : DifferentiableAt ℂ Φ ((Y.modelEmb j' ∘ Y.regChartInv l) u) :=
        hΦdiff.differentiableAt (hV₁.mem_nhds hu_V.1)
      rw [pullbackForm_congr hcomp_eq (by rw [hcomp_eq.eq_of_nhds]),
        pullbackForm_comp βAmb hd_Φ hd_g]
    · have hopen_c : IsOpen (KY_Yᶜ ∩ Y.modelOpen j') :=
        hKY_Y_compact.isClosed.isOpen_compl.inter (Y.isOpen_modelOpen j')
      rcases Y.modelEmb_isOpen_image j' (KY_Yᶜ ∩ Y.modelOpen j') Set.inter_subset_right
          hopen_c with ⟨V₀, hV₀, hV₀eq⟩
      have hyv₀ : Y.modelEmb j' y ∈ V₀ ∩ Y.modelAmb j' := by
        have : Y.modelEmb j' y ∈ Y.modelEmb j' '' (KY_Yᶜ ∩ Y.modelOpen j') := ⟨y, ⟨hyK, hyj'⟩, rfl⟩
        rw [hV₀eq] at this
        exact ⟨this.1, Y.modelEmb_mapsTo j' hyj'⟩
      refine ⟨V₀ ∩ Y.modelAmb j', hV₀.inter (Y.isOpen_modelAmb j'), hyv₀,
        Set.inter_subset_right, 0, continuousOn_const,
        fun _ _ => ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
      intro l u hul hu_mj' huV
      rw [pullbackForm_zero]
      have hu_notK : Y.regChartInv l u ∉ KY_Y := by
        have hmem : Y.modelEmb j' (Y.regChartInv l u) ∈
            Y.modelEmb j' '' (KY_Yᶜ ∩ Y.modelOpen j') := by
          rw [hV₀eq]; exact ⟨huV.1, ⟨Y.regChartInv l u, hu_mj', rfl⟩⟩
        rcases hmem with ⟨y', ⟨hy'c, hy'j'⟩, hy'eq⟩
        exact (Y.modelEmb_injOn j' hy'j' hu_mj' hy'eq) ▸ hy'c
      by_cases huU : Y.regChartInv l u ∈ U
      · simp only [β, hul, huU, and_self, ite_true]
        have hnotKY : Y.modelEmb j (Y.regChartInv l u) ∉ K_Y := fun hk => hu_notK ⟨huU, hk⟩
        exact (pullbackForm_congr Filter.EventuallyEq.rfl
          (hβAmb_supp _ hnotKY)).trans (pullbackForm_zero _ _)
      · simp [β, huU]
  exact ⟨β, hβ_cont, hfc_int, fun _ _ => rfl⟩

/-- Fiber integration on a single smooth product chart `W ≅ U × V`: given a form `γ` on `X`
supported in `W` and represented on `ΩU × V` by a globally continuous compactly supported
ambient form `γAmb`, constructs a globally continuous form `β` on `Y` representing `f_*[γ]`
together with the per-chart integrability and summability bounds needed for finite sums. -/
private lemma singleSmoothChart_fiber_integrate {s r d : ℕ}
    {X : ReducedComplexSpace (s + r + d)} {Y : ReducedComplexSpace (s + r)}
    (f : HolomorphicMap X Y)
    (W : Set X.carrier) (j : Y.ModelIdx) (U : Set Y.carrier)
    (V : Set (Fin d → ℂ)) (ΩU : Set (Fin (Y.modelDim j) → ℂ))
    (ψV : X.carrier → (Fin d → ℂ)) (ψInv : Y.carrier → (Fin d → ℂ) → X.carrier)
    (hW : IsOpen W) (hU : IsOpen U) (hUj : U ⊆ Y.modelOpen j) (hV : IsOpen V)
    (hΩU : IsOpen ΩU) (hΩUj : ΩU ⊆ Y.modelAmb j)
    (hU_eq : Y.modelEmb j '' U = ΩU ∩ (Y.modelEmb j '' Y.modelOpen j))
    (hmapW : ∀ x' ∈ W, f.toFun x' ∈ U ∧ ψV x' ∈ V)
    (hinvUV : ∀ y ∈ U, ∀ v ∈ V, ψInv y v ∈ W ∧ f.toFun (ψInv y v) = y ∧ ψV (ψInv y v) = v)
    (hleft : ∀ x' ∈ W, ψInv (f.toFun x') (ψV x') = x')
    (hψV_cont : ContinuousOn ψV W)
    (hψInv_cont : ContinuousOn (fun p : Y.carrier × (Fin d → ℂ) => ψInv p.1 p.2) (U ×ˢ V))
    (hreg_iff : ∀ x' ∈ W, x' ∈ X.regLocus ↔ f.toFun x' ∈ Y.regLocus)
    (htrans : ∀ k l : ℕ,
      DifferentiableOn ℂ
        (fun w => joinCoords (Y.regChartMap l (f.toFun (X.regChartInv k w)))
          (ψV (X.regChartInv k w)))
        {w ∈ X.regChartTarget k |
          X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} ∧
      DifferentiableOn ℂ
        (fun z => X.regChartMap k
          (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
        {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U ∧
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ X.regChartOpen k})
    (γ : SpaceForm X (r + d) (r + d))
    (γAmb : (Fin (Y.modelDim j + d) → ℂ) → FormCoeff (Y.modelDim j + d) (r + d) (r + d))
    (K_Y : Set (Fin (Y.modelDim j) → ℂ)) (K_V : Set (Fin d → ℂ))
    (hKY : IsCompact K_Y) (hKYΩ : K_Y ⊆ ΩU)
    (hKV : IsCompact K_V) (hKVV : K_V ⊆ V)
    (hγAmb_cont : Continuous γAmb)
    (hγAmb_alt : ∀ z, IsAltForm (γAmb z))
    (hγAmb_supp : ∀ z, (splitCoords z).1 ∉ K_Y ∨ (splitCoords z).2 ∉ K_V → γAmb z = 0)
    (hγ_supp : ∀ k w, w ∈ X.regChartTarget k → X.regChartInv k w ∉ W → γ.chartForm k w = 0)
    (hγ_repr : ∀ (k l : ℕ) (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
      u ∈ Y.regChartTarget l → Y.regChartInv l u ∈ U → v ∈ V →
      ψInv (Y.regChartInv l u) v ∈ X.regChartOpen k →
      pullbackForm
        (fun z => X.regChartMap k
          (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
        (γ.chartForm k) (joinCoords u v) =
      pullbackForm (prodMap (d := d) (Y.modelEmb j ∘ Y.regChartInv l)) γAmb (joinCoords u v)) :
    ∃ β : SpaceForm Y r r,
      IsContinuousForm Y β ∧
      (∀ (φ : SpaceForm Y s s) (ψ : SpaceForm X s s),
        IsSmoothForm Y φ → HasCompactSupportForm Y φ → IsPullbackForm f φ ψ →
        (∀ k, IntegrableOn (fun w => topWedgeCoeff (Nat.add_assoc s r d).symm
            (ψ.chartForm k w) (γ.chartForm k w))
          (X.regChartMap k '' disjointPiece X.regChartOpen k) volume) ∧
        Summable (fun k => ∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
          topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)) ∧
        (∀ l, IntegrableOn (fun u => topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u))
          (Y.regChartMap l '' disjointPiece Y.regChartOpen l) volume) ∧
        Summable (fun l => ∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
          topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u)) ∧
        integrateTopWedge X (Nat.add_assoc s r d).symm ψ γ =
          integrateTopWedge Y rfl φ β) := by
  -- Steps 1 & 2: Construct `β : SpaceForm Y r r` via `singleChartBeta_build`.
  classical
  let βAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) r r :=
    fun w => ∫ v : Fin d → ℂ, fiberContract s (γAmb (joinCoords w v))
  have hfc_cont : Continuous (fun p : (Fin (Y.modelDim j) → ℂ) × (Fin d → ℂ) =>
      fiberContract s (γAmb (joinCoords p.1 p.2))) :=
    (continuous_fiberContract s).comp (hγAmb_cont.comp (continuous_joinCoords _ _))
  have hKprod_compact : IsCompact (K_Y ×ˢ K_V) := hKY.prod hKV
  rcases singleChartBeta_build (s := s) (r := r) (d := d) j hU hUj hΩU hΩUj hU_eq γAmb
      hKY hKYΩ hKV hγAmb_cont hγAmb_alt hγAmb_supp with ⟨β, hβ_cont, hfc_int, hβ_chart⟩
  -- Step 3: Push-forward identity and integrability/summability for smooth compactly supported `φ`.
  refine ⟨β, hβ_cont, fun φ ψ hφ_smooth _hφ_compact hψ_pb => ?_⟩
  rcases glue_smooth_form_on_compact j hUj hΩU hΩUj hU_eq hKY hKYΩ hφ_smooth with
    ⟨φAmb, hφAmb_cont, _hφAmb_alt, hφAmb_eq⟩
  -- Uniform bound on `wedgeForm (φAmb w) (fiberContract s (γAmb (joinCoords w v)))` on `K_Y × K_V`.
  let WAmb : (Fin (Y.modelDim j) → ℂ) → (Fin d → ℂ) →
      FormCoeff (Y.modelDim j) (s + r) (s + r) :=
    fun w v => wedgeForm (φAmb w) (fiberContract s (γAmb (joinCoords w v)))
  have hWAmb_cont : Continuous (fun p : (Fin (Y.modelDim j) → ℂ) × (Fin d → ℂ) =>
      WAmb p.1 p.2) := by
    refine continuous_pi fun I => continuous_pi fun J => ?_
    unfold WAmb wedgeForm
    refine continuous_const.mul (continuous_finsetSum _ fun σ _ =>
      continuous_finsetSum _ fun τ _ => ?_)
    have hc1 : Continuous (fun p : (Fin (Y.modelDim j) → ℂ) × (Fin d → ℂ) =>
        φAmb p.1 (fun a => I (σ (Fin.castAdd r a))) (fun b => J (τ (Fin.castAdd r b)))) :=
      ((continuous_apply _).comp ((continuous_apply _).comp (hφAmb_cont.comp continuous_fst)))
    have hc2 : Continuous (fun p : (Fin (Y.modelDim j) → ℂ) × (Fin d → ℂ) =>
        fiberContract s (γAmb (joinCoords p.1 p.2))
          (fun a => I (σ (Fin.natAdd s a))) (fun b => J (τ (Fin.natAdd s b)))) :=
      ((continuous_apply _).comp ((continuous_apply _).comp hfc_cont))
    exact (continuous_const.mul hc1).mul hc2
  rcases hKprod_compact.exists_bound_of_continuousOn hWAmb_cont.continuousOn with ⟨C₁, hC₁⟩
  set C_W : ℝ := max C₁ 0
  have hCW_nonneg : 0 ≤ C_W := le_max_right _ _
  have hWAmb_bound : ∀ w v I J, ‖WAmb w v I J‖ ≤ C_W := by
    intro w v I J
    by_cases hmem : (w, v) ∈ K_Y ×ˢ K_V
    · have h1 : ‖WAmb w v I J‖ ≤ ‖WAmb w v‖ :=
        (norm_le_pi_norm (WAmb w v I) J).trans (norm_le_pi_norm (WAmb w v) I)
      exact h1.trans ((hC₁ (w, v) hmem).trans (le_max_left _ _))
    · have hor : w ∉ K_Y ∨ v ∉ K_V := by
        by_contra h; push Not at h; exact hmem h
      have hz : γAmb (joinCoords w v) = 0 :=
        hγAmb_supp _ (by simpa [splitCoords_joinCoords] using hor)
      have hW0 : WAmb w v = 0 := by simp [WAmb, hz, fiberContract_zero, wedgeForm_zero_right]
      rw [hW0]; simp [hCW_nonneg]
  -- Define the `(k, l)` disjoint Borel pieces on `X` and on the product chart `(l, V)`.
  let DX : ℕ → Set X.carrier := disjointPiece X.regChartOpen
  let DY : ℕ → Set Y.carrier := disjointPiece Y.regChartOpen
  let Al : ℕ → Set (Fin (s + r) → ℂ) := fun l => Y.regChartMap l '' (DY l ∩ U)
  let Ekl : ℕ → ℕ → Set (Fin (s + r + d) → ℂ) := fun k l =>
    X.regChartMap k '' (DX k ∩ W ∩ f.toFun ⁻¹' (DY l ∩ U))
  let Pkl : ℕ → ℕ → Set (Fin (s + r + d) → ℂ) := fun k l =>
    {z | (splitCoords z).1 ∈ Al l ∧ (splitCoords z).2 ∈ V ∧
      ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ DX k}
  let Hkl : ℕ → ℕ → (Fin (s + r + d) → ℂ) → (Fin (s + r + d) → ℂ) := fun k l z =>
    X.regChartMap k (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2)
  let Okl : ℕ → ℕ → Set (Fin (s + r + d) → ℂ) := fun k l =>
    {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
      Y.regChartInv l (splitCoords z).1 ∈ U ∧
      ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ X.regChartOpen k}
  -- Basic measurability, disjointness, and bijection properties of `Al`, `Ekl`, `Pkl`, `Okl`.
  have hAl_meas : ∀ l, MeasurableSet (Al l) := fun l =>
    measurableSet_regChartMap_disjointPiece_inter Y l hU
  have hOkl_open : ∀ k l, IsOpen (Okl k l) := by
    intro k l
    have hsplit_cont : Continuous (splitCoords (N := s + r) (d := d)) :=
      (continuous_pi fun a => continuous_apply (Fin.castAdd d a)).prodMk
        (continuous_pi fun b => continuous_apply (Fin.natAdd (s + r) b))
    have h1 : IsOpen {z : Fin (s + r + d) → ℂ |
        (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} :=
      ((Y.isOpen_regChartTarget l).prod hV).preimage hsplit_cont
    have h2 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
        (Y.regChartInv l (splitCoords z).1, (splitCoords z).2))
        {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} :=
      ((Y.regChartInv_continuousOn l).comp (continuous_fst.comp hsplit_cont).continuousOn
        (fun _ hz => hz.1)).prodMk (continuous_snd.comp hsplit_cont).continuousOn
    have h3 : IsOpen {z : Fin (s + r + d) → ℂ |
        (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U} := by
      have := isOpen_preimage_inter h2 h1 (hU.prod hV)
      have heq : {z : Fin (s + r + d) → ℂ | (splitCoords z).1 ∈ Y.regChartTarget l ∧
            (splitCoords z).2 ∈ V ∧ Y.regChartInv l (splitCoords z).1 ∈ U} =
          (fun z => (Y.regChartInv l (splitCoords z).1, (splitCoords z).2)) ⁻¹' (U ×ˢ V) ∩
            {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} := by
        ext z; simp [and_assoc, and_left_comm, and_comm]
      rwa [heq]
    have h4 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
        ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2)
        {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U} :=
      hψInv_cont.comp (h2.mono fun _ hz => ⟨hz.1, hz.2.1⟩) (fun _ hz => ⟨hz.2.2, hz.2.1⟩)
    have h5 := isOpen_preimage_inter h4 h3 (X.isOpen_regChartOpen k)
    have heq : Okl k l = (fun z => ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2) ⁻¹'
        X.regChartOpen k ∩ {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U} := by
      ext z; simp [Okl, and_assoc, and_comm]
    rwa [heq]
  have hPkl_sub : ∀ k l, Pkl k l ⊆ Okl k l := by
    intro k l z ⟨⟨y, ⟨⟨hyl, _⟩, hyU⟩, hyu⟩, hv, hxk⟩
    have hut : (splitCoords z).1 ∈ Y.regChartTarget l := hyu ▸ Y.regChartMap_mapsTo l hyl
    have hinv : Y.regChartInv l (splitCoords z).1 = y := hyu ▸ Y.regChart_left_inv l y hyl
    exact ⟨hut, hv, hinv ▸ hyU, hxk.1⟩
  have hPkl_meas : ∀ k l, MeasurableSet (Pkl k l) := by
    intro k l
    have hsplit_cont : Continuous (splitCoords (N := s + r) (d := d)) :=
      (continuous_pi fun a => continuous_apply (Fin.castAdd d a)).prodMk
        (continuous_pi fun b => continuous_apply (Fin.natAdd (s + r) b))
    have h1 : MeasurableSet {z : Fin (s + r + d) → ℂ |
        (splitCoords z).1 ∈ Al l ∧ (splitCoords z).2 ∈ V} :=
      ((hAl_meas l).prod hV.measurableSet).preimage hsplit_cont.measurable
    have hOpenSub : IsOpen {z ∈ Okl k l |
        ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
          ⋃ m < k, X.regChartOpen m} := by
      have h2 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2) (Okl k l) :=
        hψInv_cont.comp (((Y.regChartInv_continuousOn l).comp
          (continuous_fst.comp hsplit_cont).continuousOn (fun _ hz => hz.1)).prodMk
          (continuous_snd.comp hsplit_cont).continuousOn) (fun _ hz => ⟨hz.2.2.1, hz.2.1⟩)
      have := isOpen_preimage_inter h2 (hOkl_open k l)
        (isOpen_biUnion (s := {m : ℕ | m < k}) fun m _ => X.isOpen_regChartOpen m)
      have heq : {z ∈ Okl k l |
            ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
              ⋃ m < k, X.regChartOpen m} =
          (fun z => ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2) ⁻¹'
            (⋃ m < k, X.regChartOpen m) ∩ Okl k l := by
        ext z; simp [and_comm]
      rwa [heq]
    have hEq : Pkl k l = ({z | (splitCoords z).1 ∈ Al l ∧ (splitCoords z).2 ∈ V} ∩ Okl k l) \
        {z ∈ Okl k l |
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
            ⋃ m < k, X.regChartOpen m} := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨⟨hz.1, hz.2.1⟩, hPkl_sub k l hz⟩, fun h => hz.2.2.2 h.2⟩
      · rintro ⟨⟨⟨ha, hv⟩, ho⟩, hnot⟩
        exact ⟨ha, hv, ⟨ho.2.2.2, fun hu => hnot ⟨ho, hu⟩⟩⟩
    rw [hEq]
    exact (h1.inter (hOkl_open k l).measurableSet).diff hOpenSub.measurableSet
  have hHkl_inj : ∀ k l, Set.InjOn (Hkl k l) (Okl k l) := by
    intro k l z₁ hz₁ z₂ hz₂ hEq
    have h1 := congrArg (X.regChartInv k) hEq
    simp only [Hkl] at h1
    rw [X.regChart_left_inv k _ hz₁.2.2.2, X.regChart_left_inv k _ hz₂.2.2.2] at h1
    have hf := congrArg f.toFun h1
    have hv := congrArg ψV h1
    rw [(hinvUV _ hz₁.2.2.1 _ hz₁.2.1).2.1, (hinvUV _ hz₂.2.2.1 _ hz₂.2.1).2.1] at hf
    rw [(hinvUV _ hz₁.2.2.1 _ hz₁.2.1).2.2, (hinvUV _ hz₂.2.2.1 _ hz₂.2.1).2.2] at hv
    have hu := congrArg (Y.regChartMap l) hf
    rw [Y.regChart_right_inv l _ hz₁.1, Y.regChart_right_inv l _ hz₂.1] at hu
    rw [← joinCoords_splitCoords z₁, ← joinCoords_splitCoords z₂, hu, hv]
  have hHkl_img : ∀ k l, Hkl k l '' Pkl k l = Ekl k l := by
    intro k l
    ext w
    constructor
    · rintro ⟨z, ⟨⟨y, ⟨hyl, hyU⟩, hyu⟩, hv, hxk⟩, rfl⟩
      set v := (splitCoords z).2
      have hinv : Y.regChartInv l (splitCoords z).1 = y := hyu ▸ Y.regChart_left_inv l y hyl.1
      refine ⟨ψInv y v, ?_, by simp [Hkl, hinv, v]⟩
      refine ⟨⟨by simpa [hinv] using hxk, (hinvUV y hyU v hv).1⟩, ?_⟩
      simp only [Set.mem_preimage, (hinvUV y hyU v hv).2.1]
      exact ⟨hyl, hyU⟩
    · rintro ⟨x', ⟨⟨hxk, hxW⟩, hfx⟩, rfl⟩
      let z := joinCoords (Y.regChartMap l (f.toFun x')) (ψV x')
      have hz_split : splitCoords z = (Y.regChartMap l (f.toFun x'), ψV x') :=
        splitCoords_joinCoords _ _
      refine ⟨z, ?_, ?_⟩
      · refine ⟨⟨f.toFun x', hfx, by simp [hz_split]⟩, ?_, ?_⟩
        · simp [hz_split, (hmapW x' hxW).2]
        · have hinv : Y.regChartInv l (splitCoords z).1 = f.toFun x' := by
            simp [hz_split, Y.regChart_left_inv l _ hfx.1.1]
          rw [hinv, hz_split, hleft x' hxW]
          exact hxk
      · dsimp only [Hkl]
        rw [hz_split, Y.regChart_left_inv l _ hfx.1.1, hleft x' hxW]
  -- Pointwise integrand identity on `Pkl k l`.
  let G_prod : ℕ → (Fin (s + r + d) → ℂ) → ℂ := fun l z =>
    topWedgeCoeff rfl (φ.chartForm l (splitCoords z).1)
      (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
        (fun w => fiberContract s (γAmb (joinCoords w (splitCoords z).2)))
        (splitCoords z).1)
  have hpoint_Pkl : ∀ k l, ∀ z ∈ Pkl k l,
      topWedgeCoeff (Nat.add_assoc s r d).symm
        (pullbackForm (Hkl k l) (ψ.chartForm k) z)
        (pullbackForm (Hkl k l) (γ.chartForm k) z) = G_prod l z := by
    intro k l z hz
    have hO := hPkl_sub k l hz
    set u := (splitCoords z).1
    set v := (splitCoords z).2
    have hzu : z = joinCoords u v := (joinCoords_splitCoords z).symm
    have hyU : Y.regChartInv l u ∈ U := hO.2.2.1
    have hyl : Y.regChartInv l u ∈ Y.regChartOpen l := Y.regChartInv_mapsTo l hO.1
    have hx'k : ψInv (Y.regChartInv l u) v ∈ X.regChartOpen k := hO.2.2.2
    have hx'W : ψInv (Y.regChartInv l u) v ∈ W := (hinvUV _ hyU _ hO.2.1).1
    -- Identify `pullbackForm (Hkl k l) (γ.chartForm k) z` via `hγ_repr`.
    have hγ_eq : pullbackForm (Hkl k l) (γ.chartForm k) z =
        pullbackForm (prodMap (d := d) (Y.modelEmb j ∘ Y.regChartInv l)) γAmb z := by
      rw [hzu]
      exact hγ_repr k l u v hO.1 hyU hO.2.1 hx'k
    -- Identify `pullbackForm (Hkl k l) (ψ.chartForm k) z` via `hψ_pb` + `pullbackForm_comp`.
    have hψ_eq : pullbackForm (Hkl k l) (ψ.chartForm k) z =
        pullbackForm (fun w : Fin (s + r + d) → ℂ => (splitCoords w).1)
          (fun _ => φ.chartForm l u) z := by
      -- Pick a local smooth ambient representative `φ_loc` of `φ` near `f x' = Y.regChartInv l u`.
      rcases hφ_smooth (Y.regChartInv l u) j (hUj hyU) with
        ⟨Vy, hVy, hyv, hVysub, φloc, hφloc_cd, hφloc_alt, hφloc_eq⟩
      have hfx' : f.toFun (ψInv (Y.regChartInv l u) v) = Y.regChartInv l u :=
        (hinvUV _ hyU _ hO.2.1).2.1
      have hψk : ψ.chartForm k (Hkl k l z) =
          pullbackForm (Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) φloc (Hkl k l z) := by
        simpa [Hkl, hfx'] using
          hψ_pb (ψInv (Y.regChartInv l u) v) k j hx'k (hfx'.symm ▸ hUj hyU)
            Vy φloc hVy (hfx'.symm ▸ hyv) hVysub hφloc_cd.continuousOn hφloc_alt hφloc_eq
      have h1 : pullbackForm (Hkl k l) (ψ.chartForm k) z =
          pullbackForm (Hkl k l)
            (pullbackForm (Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) φloc) z :=
        pullbackForm_congr Filter.EventuallyEq.rfl hψk
      have hd_H : DifferentiableAt ℂ (Hkl k l) z :=
        (htrans k l).2.differentiableAt ((hOkl_open k l).mem_nhds hO)
      have hd_F : DifferentiableAt ℂ (Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) (Hkl k l z) := by
        -- Use inverse transition `H_inv` on `X.regChartOpen k ∩ W ∩ f⁻¹(Y.regChartOpen l)`!
        let Hinv : (Fin (s + r + d) → ℂ) → (Fin (s + r + d) → ℂ) := fun w =>
          joinCoords (Y.regChartMap l (f.toFun (X.regChartInv k w))) (ψV (X.regChartInv k w))
        have hOpen_w : IsOpen {w ∈ X.regChartTarget k |
            X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} := by
          have h1 := isOpen_preimage_inter (X.regChartInv_continuousOn k)
            (X.isOpen_regChartTarget k)
            (hW.inter ((Y.isOpen_regChartOpen l).preimage f.continuous_toFun))
          have heq : {w ∈ X.regChartTarget k |
                X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} =
              X.regChartInv k ⁻¹' (W ∩ f.toFun ⁻¹' Y.regChartOpen l) ∩ X.regChartTarget k := by
            ext w; simp [and_assoc, and_comm]
          rwa [heq]
        have hmem_w : Hkl k l z ∈ {w ∈ X.regChartTarget k |
            X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} := by
          refine ⟨X.regChartMap_mapsTo k hx'k, ?_, ?_⟩
          · rw [X.regChart_left_inv k _ hx'k]; exact hx'W
          · rw [X.regChart_left_inv k _ hx'k, hfx']; exact hyl
        have hd_Hinv : DifferentiableAt ℂ Hinv (Hkl k l z) :=
          (htrans k l).1.differentiableAt (hOpen_w.mem_nhds hmem_w)
        have hHinv_val : Hinv (Hkl k l z) = z := by
          dsimp only [Hinv, Hkl]
          rw [X.regChart_left_inv k _ hx'k, hfx', Y.regChart_right_inv l _ hO.1,
            (hinvUV _ hyU _ hO.2.1).2.2, ← hzu]
        have hd_pr1 : DifferentiableAt ℂ (fun w : Fin (s + r + d) → ℂ => (splitCoords w).1) z :=
          differentiableAt_pi.mpr fun a => differentiableAt_apply (Fin.castAdd d a) z
        have hd_gl : DifferentiableAt ℂ (Y.modelEmb j ∘ Y.regChartInv l) u := by
          have hOpenM : IsOpen {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} := by
            have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
              (Y.isOpen_regChartTarget l) (Y.isOpen_modelOpen j)
            have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} =
                Y.regChartInv l ⁻¹' Y.modelOpen j ∩ Y.regChartTarget l := by
              ext u'; simp [and_comm]
            rwa [heq]
          exact (Y.regChart_model_holomorphic l j).differentiableAt
            (hOpenM.mem_nhds ⟨hO.1, hUj hyU⟩)
        have hd_pr1_Hinv : DifferentiableAt ℂ
            ((fun w => (splitCoords w).1) ∘ Hinv) (Hkl k l z) := by
          rw [← hHinv_val] at hd_pr1
          exact hd_pr1.comp (Hkl k l z) hd_Hinv
        have hcomp_d : DifferentiableAt ℂ
            ((Y.modelEmb j ∘ Y.regChartInv l) ∘ (fun w => (splitCoords w).1) ∘ Hinv)
            (Hkl k l z) := by
          have hval : ((fun w => (splitCoords w).1) ∘ Hinv) (Hkl k l z) = u := by
            simp [Function.comp_apply, hHinv_val, u]
          rw [← hval] at hd_gl
          exact hd_gl.comp (Hkl k l z) hd_pr1_Hinv
        have hev_F : (Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) =ᶠ[nhds (Hkl k l z)]
            (Y.modelEmb j ∘ Y.regChartInv l) ∘ (fun w => (splitCoords w).1) ∘ Hinv := by
          filter_upwards [hOpen_w.mem_nhds hmem_w] with w hw
          simp only [Function.comp_apply, Hinv, splitCoords_joinCoords,
            Y.regChart_left_inv l _ hw.2.2]
        exact hcomp_d.congr_of_eventuallyEq hev_F
      rw [h1, ← pullbackForm_comp φloc hd_F hd_H]
      have hev_comp : ((Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) ∘ Hkl k l) =ᶠ[nhds z]
          (Y.modelEmb j ∘ Y.regChartInv l) ∘ (fun w => (splitCoords w).1) := by
        filter_upwards [(hOkl_open k l).mem_nhds hO] with z' hz'
        simp only [Function.comp_apply, Hkl, X.regChart_left_inv k _ hz'.2.2.2,
          (hinvUV _ hz'.2.2.1 _ hz'.2.1).2.1]
      have hd_pr1 : DifferentiableAt ℂ (fun w : Fin (s + r + d) → ℂ => (splitCoords w).1) z :=
        differentiableAt_pi.mpr fun a => differentiableAt_apply (Fin.castAdd d a) z
      have hd_gl : DifferentiableAt ℂ (Y.modelEmb j ∘ Y.regChartInv l) u := by
        have hOpenM : IsOpen {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} := by
          have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
            (Y.isOpen_regChartTarget l) (Y.isOpen_modelOpen j)
          have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} =
              Y.regChartInv l ⁻¹' Y.modelOpen j ∩ Y.regChartTarget l := by
            ext u'; simp [and_comm]
          rwa [heq]
        exact (Y.regChart_model_holomorphic l j).differentiableAt
          (hOpenM.mem_nhds ⟨hO.1, hUj hyU⟩)
      rw [pullbackForm_congr hev_comp (by rw [hev_comp.eq_of_nhds]),
        pullbackForm_comp φloc hd_gl hd_pr1]
      refine pullbackForm_congr Filter.EventuallyEq.rfl ?_
      exact (hφloc_eq l u hO.1 (hUj hyU) hyv).symm
    -- Combine `hψ_eq` and `hγ_eq` via `topWedgeCoeff_product_eq_fiberContract` and
    -- `fiberContract_pullback_prodMap`.
    rw [hψ_eq, hγ_eq]
    have hγ_alt : IsAltForm
        (pullbackForm (prodMap (d := d) (Y.modelEmb j ∘ Y.regChartInv l)) γAmb z) :=
      pullbackForm_isAltForm _ _ _ (hγAmb_alt _)
    rw [topWedgeCoeff_product_eq_fiberContract _ _ hγ_alt z]
    have hd_gl : DifferentiableAt ℂ (Y.modelEmb j ∘ Y.regChartInv l) u := by
      have hOpenM : IsOpen {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} := by
        have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
          (Y.isOpen_regChartTarget l) (Y.isOpen_modelOpen j)
        have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} =
            Y.regChartInv l ⁻¹' Y.modelOpen j ∩ Y.regChartTarget l := by
          ext u'; simp [and_comm]
        rwa [heq]
      exact (Y.regChart_model_holomorphic l j).differentiableAt
        (hOpenM.mem_nhds ⟨hO.1, hUj hyU⟩)
    rw [hzu, fiberContract_pullback_prodMap s γAmb hd_gl]
    simp [G_prod, splitCoords_joinCoords, u, v]
  -- Lelong dominance bound on `G_prod l` over `joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V)`.
  let Bl : ℕ → Set (Fin (s + r) → ℂ) := fun l =>
    Y.regChartMap l '' (DY l ∩ Y.modelOpen j ∩ Y.modelEmb j ⁻¹' K_Y)
  have hGprod_bound : ∀ l (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
      u ∈ Al l → v ∈ V →
      ‖G_prod l (joinCoords u v)‖ ≤
        (if u ∈ Bl l ∧ v ∈ K_V then
          C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) *
            wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) u
        else 0) := by
    intro l u v huAl hvV
    rcases huAl with ⟨y, ⟨hyl, hyU⟩, rfl⟩
    have hinv : Y.regChartInv l (Y.regChartMap l y) = y := Y.regChart_left_inv l y hyl.1
    by_cases hmem : Y.modelEmb j y ∈ K_Y ∧ v ∈ K_V
    · have hBl : Y.regChartMap l y ∈ Bl l :=
        ⟨y, ⟨⟨hyl, hUj hyU⟩, hmem.1⟩, rfl⟩
      rw [if_pos ⟨hBl, hmem.2⟩]
      have hφ_eq : φ.chartForm l (Y.regChartMap l y) =
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φAmb (Y.regChartMap l y) :=
        hφAmb_eq l (Y.regChartMap l y) (Y.regChartMap_mapsTo l hyl.1)
          (hinv.symm ▸ hyU) (hinv.symm ▸ hmem.1)
      have hG_eq : G_prod l (joinCoords (Y.regChartMap l y) v) =
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
            (fun _ => WAmb (Y.modelEmb j y) v) (Y.regChartMap l y) id id := by
        simp only [G_prod, splitCoords_joinCoords, hφ_eq, topWedgeCoeff, Fin.cast_refl]
        change wedgeForm (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φAmb (Y.regChartMap l y))
          (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
            (fun w => fiberContract s (γAmb (joinCoords w v))) (Y.regChartMap l y)) id id = _
        rw [← pullbackForm_wedgeForm]
        have hcongr := pullbackForm_congr (F₁ := Y.modelEmb j ∘ Y.regChartInv l)
          (F₂ := Y.modelEmb j ∘ Y.regChartInv l)
          (ω₁ := fun w => wedgeForm (φAmb w) (fiberContract s (γAmb (joinCoords w v))))
          (ω₂ := fun _ => WAmb (Y.modelEmb j y) v)
          Filter.EventuallyEq.rfl (by dsimp only [WAmb, Function.comp_apply]; rw [hinv])
        exact congrFun (congrFun hcongr id) id
      rw [hG_eq]
      exact norm_pullbackForm_top_le_wirtinger _ _ _ (wedgeForm_isAltForm _ _) hCW_nonneg
        (hWAmb_bound (Y.modelEmb j y) v)
    · have hnot : ¬ (Y.regChartMap l y ∈ Bl l ∧ v ∈ K_V) := by
        rintro ⟨⟨y', ⟨⟨hy'l, _⟩, hy'K⟩, hy'eq⟩, hvK⟩
        have hy_eq : y' = y := by
          have := congrArg (Y.regChartInv l) hy'eq
          rwa [Y.regChart_left_inv l y' hy'l.1, Y.regChart_left_inv l y hyl.1] at this
        exact hmem ⟨hy_eq ▸ hy'K, hvK⟩
      rw [if_neg hnot]
      have hor : Y.modelEmb j y ∉ K_Y ∨ v ∉ K_V := by
        by_contra h; push Not at h; exact hmem h
      have h0 : γAmb (joinCoords (Y.modelEmb j y) v) = 0 :=
        hγAmb_supp _ (by simpa [splitCoords_joinCoords] using hor)
      have hpb0 : pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
          (fun w => fiberContract s (γAmb (joinCoords w v))) (Y.regChartMap l y) = 0 :=
        (pullbackForm_congr Filter.EventuallyEq.rfl
          (by simp [Function.comp_apply, hinv, h0, fiberContract_zero])).trans
          (pullbackForm_zero _ _)
      simp [G_prod, splitCoords_joinCoords, hpb0, topWedgeCoeff_zero_right]
  -- Continuity and integrability of `G_prod l` on `Al l ×ˢ V` and Fubini identity.
  have hGprod_int_prod : ∀ l,
      IntegrableOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => G_prod l (joinCoords p.1 p.2))
        (Al l ×ˢ V) volume := by
    intro l
    have hOpen_AU : IsOpen {u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} := by
      have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
        (Y.isOpen_regChartTarget l) hU
      have heq : {u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} =
          Y.regChartInv l ⁻¹' U ∩ Y.regChartTarget l := by ext u; simp [and_comm]
      rwa [heq]
    have hAl_sub : Al l ⊆ {u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} := by
      rintro u ⟨y, ⟨hyl, hyU⟩, rfl⟩
      exact ⟨Y.regChartMap_mapsTo l hyl.1, by rwa [Y.regChart_left_inv l y hyl.1]⟩
    -- Measurability of `G_prod l (joinCoords u v)` on `Al l ×ˢ V`: continuous on `hOpen_AU ×ˢ V`!
    have hG_cont_open : ContinuousOn
        (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => G_prod l (joinCoords p.1 p.2))
        ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) := by
      have hφ_cont_l : ContinuousOn (φ.chartForm l)
          {u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} := by
        intro u hu
        rcases hφ_smooth (Y.regChartInv l u) j (hUj hu.2) with
          ⟨Vy, hVy, hyv, _, φloc, hφloc_cd, _, hφloc_eq⟩
        have hOpen_loc : IsOpen {u' ∈ Y.regChartTarget l |
            Y.regChartInv l u' ∈ U ∧ Y.modelEmb j (Y.regChartInv l u') ∈ Vy} := by
          have hcont_g : ContinuousOn (Y.modelEmb j ∘ Y.regChartInv l)
              {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ U} :=
            (Y.modelEmb_continuousOn j).comp
              ((Y.regChartInv_continuousOn l).mono fun _ hu' => hu'.1)
              (fun _ hu' => hUj hu'.2)
          have h1 := isOpen_preimage_inter hcont_g hOpen_AU hVy
          have heq : {u' ∈ Y.regChartTarget l |
                Y.regChartInv l u' ∈ U ∧ Y.modelEmb j (Y.regChartInv l u') ∈ Vy} =
              (Y.modelEmb j ∘ Y.regChartInv l) ⁻¹' Vy ∩
                {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ U} := by
            ext u'; simp [and_assoc, and_left_comm, and_comm]
          rwa [heq]
        have hpb_c : ContinuousOn (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φloc)
            {u' ∈ Y.regChartTarget l |
              Y.regChartInv l u' ∈ U ∧ Y.modelEmb j (Y.regChartInv l u') ∈ Vy} :=
          continuousOn_pullbackForm hOpen_loc
            ((Y.regChart_model_holomorphic l j).mono fun _ hu' => ⟨hu'.1, hUj hu'.2.1⟩)
            (fun _ hu' => hu'.2.2) hφloc_cd.continuousOn
        have hev : φ.chartForm l =ᶠ[nhds u]
            pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φloc := by
          filter_upwards [hOpen_loc.mem_nhds ⟨hu.1, hu.2, hyv⟩] with u' hu'
          exact hφloc_eq l u' hu'.1 (hUj hu'.2.1) hu'.2.2
        exact ((hpb_c.continuousAt (hOpen_loc.mem_nhds ⟨hu.1, hu.2, hyv⟩)).congr
          hev.symm).continuousWithinAt
      have hjac_c : ∀ k' l', ContinuousOn
          (fun u => jacobianEntry (Y.modelEmb j ∘ Y.regChartInv l) u k' l')
          {u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} := fun k' l' =>
        continuousOn_jacobianEntry hOpen_AU
          ((Y.regChart_model_holomorphic l j).mono fun _ hu => ⟨hu.1, hUj hu.2⟩) k' l'
      have hpb_fc_c : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
          pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
            (fun w => fiberContract s (γAmb (joinCoords w p.2))) p.1)
          ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) := by
        rw [continuousOn_pi]; intro K; rw [continuousOn_pi]; intro L
        refine continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ => ?_
        have h1 : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
            fiberContract s (γAmb (joinCoords (Y.modelEmb j (Y.regChartInv l p.1)) p.2)) I J)
            ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) := by
          have hg : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
              (Y.modelEmb j (Y.regChartInv l p.1), p.2))
              ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) :=
            (((Y.modelEmb_continuousOn j).comp
              ((Y.regChartInv_continuousOn l).mono fun _ hu => hu.1)
              (fun _ hu => hUj hu.2)).comp continuousOn_fst
              (fun _ hp => hp.1)).prodMk continuousOn_snd
          exact ((continuous_apply J).comp
            ((continuous_apply I).comp hfc_cont)).comp_continuousOn hg
        have h2 : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
            ∏ a : Fin r, jacobianEntry (Y.modelEmb j ∘ Y.regChartInv l) p.1 (I a) (K a))
            ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) :=
          continuousOn_finsetProd _ fun a _ =>
            (hjac_c (I a) (K a)).comp continuousOn_fst (fun _ hp => hp.1)
        have h3 : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
            ∏ b : Fin r,
              starRingEnd ℂ (jacobianEntry (Y.modelEmb j ∘ Y.regChartInv l) p.1 (J b) (L b)))
            ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) :=
          continuousOn_finsetProd _ fun b _ =>
            Complex.continuous_conj.comp_continuousOn
              ((hjac_c (J b) (L b)).comp continuousOn_fst (fun _ hp => hp.1))
        exact (h1.mul h2).mul h3
      have htop_cont : Continuous (fun pq : FormCoeff (s + r) s s × FormCoeff (s + r) r r =>
          topWedgeCoeff rfl pq.1 pq.2) := by
        unfold topWedgeCoeff wedgeForm
        refine continuous_const.mul (continuous_finsetSum _ fun σ _ =>
          continuous_finsetSum _ fun τ _ => ?_)
        have hc1 : Continuous (fun pq : FormCoeff (s + r) s s × FormCoeff (s + r) r r =>
            pq.1 (fun a => Fin.cast rfl (σ (Fin.castAdd r a)))
              (fun b => Fin.cast rfl (τ (Fin.castAdd r b)))) :=
          (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
        have hc2 : Continuous (fun pq : FormCoeff (s + r) s s × FormCoeff (s + r) r r =>
            pq.2 (fun a => Fin.cast rfl (σ (Fin.natAdd s a)))
              (fun b => Fin.cast rfl (τ (Fin.natAdd s b)))) :=
          (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
        exact (continuous_const.mul hc1).mul hc2
      have hpair : ContinuousOn (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) =>
          (φ.chartForm l p.1, pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
            (fun w => fiberContract s (γAmb (joinCoords w p.2))) p.1))
          ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) :=
        (hφ_cont_l.comp continuousOn_fst (fun _ hp => hp.1)).prodMk hpb_fc_c
      have heq_on : Set.EqOn
          (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => G_prod l (joinCoords p.1 p.2))
          (fun p => topWedgeCoeff rfl (φ.chartForm l p.1)
            (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
              (fun w => fiberContract s (γAmb (joinCoords w p.2))) p.1))
          ({u ∈ Y.regChartTarget l | Y.regChartInv l u ∈ U} ×ˢ V) := fun p _ => by
        simp [G_prod, splitCoords_joinCoords]
      exact (htop_cont.comp_continuousOn hpair).congr heq_on
    have hmeas_G : AEStronglyMeasurable
        (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => G_prod l (joinCoords p.1 p.2))
        (volume.restrict (Al l ×ˢ V)) :=
      (hG_cont_open.mono (Set.prod_mono hAl_sub Set.Subset.rfl)).aestronglyMeasurable
        ((hAl_meas l).prod hV.measurableSet)
    -- Dominating function from `Y.lelong_integrable j K_Y`.
    have hBl_meas : MeasurableSet (Bl l) :=
      measurableSet_regChartMap_lelongSet Y j l hKY.isClosed
    let domU : (Fin (s + r) → ℂ) → ℝ :=
      (Bl l).indicator fun u =>
        C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) *
          wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) u
    have hdomU_int : Integrable domU volume :=
      IntegrableOn.integrable_indicator
        ((Y.lelong_integrable j K_Y hKY (hKYΩ.trans hΩUj) l).const_mul _) hBl_meas
    let domV : (Fin d → ℂ) → ℝ := K_V.indicator (fun _ => 1)
    have hdomV_int : Integrable domV volume :=
      (integrableOn_const (hs := hKV.measure_lt_top.ne)).integrable_indicator
        hKV.isClosed.measurableSet
    have hdom_prod : Integrable (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => domU p.1 * domV p.2)
        volume := hdomU_int.mul_prod hdomV_int
    refine hdom_prod.integrableOn.mono' hmeas_G ?_
    refine (ae_restrict_mem ((hAl_meas l).prod hV.measurableSet)).mono fun p hp => ?_
    have hb := hGprod_bound l p.1 p.2 hp.1 hp.2
    have hdom_eq : domU p.1 * domV p.2 =
        if p.1 ∈ Bl l ∧ p.2 ∈ K_V then
          C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) *
            wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) p.1
        else 0 := by
      by_cases h1 : p.1 ∈ Bl l <;> by_cases h2 : p.2 ∈ K_V <;>
        simp [domU, domV, h1, h2]
    rwa [hdom_eq]
  -- Transfer integrability to the image of `Al l ×ˢ V` and bound `∫ ‖G_prod l‖` by Lelong.
  have hGprod_int_img : ∀ l,
      IntegrableOn (G_prod l) (joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V)) volume := fun l =>
    (joinCoords_integrableOn_iff ((hAl_meas l).prod hV.measurableSet)).mpr (hGprod_int_prod l)
  have hGprod_norm_le : ∀ l,
      (∫ z in joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V), ‖G_prod l z‖) ≤
        C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) * volume.real K_V *
          (∫ u in Bl l, wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) u) := by
    intro l
    have hmeas : MeasurableSet (Al l ×ˢ V) := (hAl_meas l).prod hV.measurableSet
    rw [joinCoords_setIntegral_eq hmeas]
    have hBl_meas : MeasurableSet (Bl l) :=
      measurableSet_regChartMap_lelongSet Y j l hKY.isClosed
    let domU : (Fin (s + r) → ℂ) → ℝ :=
      (Bl l).indicator fun u =>
        C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) *
          wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) u
    let domV : (Fin d → ℂ) → ℝ := K_V.indicator (fun _ => 1)
    have hdomU_int : Integrable domU volume :=
      IntegrableOn.integrable_indicator
        ((Y.lelong_integrable j K_Y hKY (hKYΩ.trans hΩUj) l).const_mul _) hBl_meas
    have hdomV_int : Integrable domV volume :=
      (integrableOn_const (hs := hKV.measure_lt_top.ne)).integrable_indicator
        hKV.isClosed.measurableSet
    have hdom_prod : Integrable (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => domU p.1 * domV p.2)
        volume := hdomU_int.mul_prod hdomV_int
    calc (∫ p in Al l ×ˢ V, ‖G_prod l (joinCoords p.1 p.2)‖)
        ≤ ∫ p in Al l ×ˢ V, domU p.1 * domV p.2 := by
          refine setIntegral_mono_on (hGprod_int_prod l).norm hdom_prod.integrableOn hmeas
            fun p hp => ?_
          have hb := hGprod_bound l p.1 p.2 hp.1 hp.2
          have hdom_eq : domU p.1 * domV p.2 =
              if p.1 ∈ Bl l ∧ p.2 ∈ K_V then
                C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) *
                  wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) p.1
              else 0 := by
            by_cases h1 : p.1 ∈ Bl l <;> by_cases h2 : p.2 ∈ K_V <;> simp [domU, domV, h1, h2]
          rwa [hdom_eq]
      _ ≤ ∫ p : (Fin (s + r) → ℂ) × (Fin d → ℂ), domU p.1 * domV p.2 := by
          refine setIntegral_le_integral hdom_prod (Filter.Eventually.of_forall fun p => ?_)
          refine mul_nonneg ?_ ?_
          · unfold domU; by_cases h1 : p.1 ∈ Bl l
            · rw [Set.indicator_of_mem h1]
              exact mul_nonneg (mul_nonneg hCW_nonneg (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · rw [Set.indicator_of_notMem h1]
          · unfold domV; by_cases h2 : p.2 ∈ K_V <;> simp [h2]
      _ = (∫ u, domU u) * (∫ v, domV v) := integral_prod_mul domU domV
      _ = C_W * (((Y.modelDim j) ^ (s + r) : ℕ) : ℝ) * volume.real K_V *
            (∫ u in Bl l, wirtingerVolDensity (Y.modelEmb j ∘ Y.regChartInv l) u) := by
          rw [integral_indicator hBl_meas, integral_indicator hKV.isClosed.measurableSet,
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
          ring
  -- Fiber integral identity on `Al l` (shared by Fubini and `hY_int`).
  have hinner_Fubini : ∀ l, ∀ u ∈ Al l,
      (∫ v in V, G_prod l (joinCoords u v)) =
        topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u) := by
    intro l u huAl
    rcases huAl with ⟨y, ⟨hyl, hyU⟩, rfl⟩
    have hul : Y.regChartMap l y ∈ Y.regChartTarget l := Y.regChartMap_mapsTo l hyl.1
    have hinv : Y.regChartInv l (Y.regChartMap l y) = y := Y.regChart_left_inv l y hyl.1
    have hext : (∫ v in V, G_prod l (joinCoords (Y.regChartMap l y) v)) =
        ∫ v : Fin d → ℂ, G_prod l (joinCoords (Y.regChartMap l y) v) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      have hnotKV : v ∉ K_V := fun hk => hv (hKVV hk)
      have h0 : γAmb (joinCoords (Y.modelEmb j y) v) = 0 :=
        hγAmb_supp _ (Or.inr (by simpa [splitCoords_joinCoords] using hnotKV))
      have hpb0 : pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
          (fun w => fiberContract s (γAmb (joinCoords w v))) (Y.regChartMap l y) = 0 :=
        (pullbackForm_congr Filter.EventuallyEq.rfl
          (by simp [Function.comp_apply, hinv, h0, fiberContract_zero])).trans
          (pullbackForm_zero _ _)
      simp [G_prod, splitCoords_joinCoords, hpb0, topWedgeCoeff_zero_right]
    rw [hext]
    let L_u : FormCoeff (Y.modelDim j) r r →L[ℝ] ℂ :=
      { toLinearMap :=
        { toFun := fun η =>
            topWedgeCoeff rfl (φ.chartForm l (Y.regChartMap l y))
              (pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) (fun _ => η) (Y.regChartMap l y))
          map_add' := fun η₁ η₂ => by rw [pullbackForm_add, topWedgeCoeff_add_right]
          map_smul' := fun c η => by
            simp only [RingHom.id_apply]
            have hsm : pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
                (fun _ => (c : ℂ) • η) (Y.regChartMap l y) =
                (c : ℂ) • pullbackForm (Y.modelEmb j ∘ Y.regChartInv l)
                  (fun _ => η) (Y.regChartMap l y) :=
              pullbackForm_smul _ (fun _ => (c : ℂ)) (fun _ => η) _
            change topWedgeCoeff rfl _
              (pullbackForm _ (fun _ => (c : ℂ) • η) _) = (c : ℂ) * _
            rw [hsm]
            unfold topWedgeCoeff wedgeForm
            simp only [Pi.smul_apply, smul_eq_mul]
            conv_rhs => rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring }
        cont := by
          have hpb_c : Continuous (fun η : FormCoeff (Y.modelDim j) r r =>
              pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) (fun _ => η) (Y.regChartMap l y)) := by
            refine continuous_pi fun K => continuous_pi fun L => ?_
            unfold pullbackForm
            dsimp only
            exact continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun J _ => by
              have h1 : Continuous (fun η : FormCoeff (Y.modelDim j) r r => η I J) :=
                (continuous_apply J).comp (continuous_apply I)
              exact (h1.mul continuous_const).mul continuous_const
          unfold topWedgeCoeff wedgeForm
          exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
            continuous_finsetSum _ fun τ _ =>
              (continuous_const.mul ((continuous_apply _).comp
                ((continuous_apply _).comp hpb_c)))) }
    have hcomm := L_u.integral_comp_comm (hfc_int (Y.modelEmb j y))
    have hpt : ∀ v : Fin d → ℂ,
        G_prod l (joinCoords (Y.regChartMap l y) v) =
          L_u (fiberContract s (γAmb (joinCoords (Y.modelEmb j y) v))) := by
      intro v
      simp only [G_prod, splitCoords_joinCoords, L_u, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      exact pullbackForm_congr Filter.EventuallyEq.rfl (by simp [Function.comp_apply, hinv])
    simp_rw [hpt]
    rw [hcomm]
    simp only [L_u, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      hβ_chart, hul, hinv, hyU, and_self, ite_true]
    congr 1
    exact pullbackForm_congr Filter.EventuallyEq.rfl
      (by dsimp only [βAmb, Function.comp_apply]; rw [hinv])
  -- Fubini on `Al l ×ˢ V`: relate the product integral of `G_prod l` to `∫ u in DY_l, φ ∧ β`.
  have hFubini_l : ∀ l,
      (∫ z in joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V), G_prod l z) =
        ∫ u in Y.regChartMap l '' DY l, topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u) := by
    intro l
    have hmeas : MeasurableSet (Al l ×ˢ V) := (hAl_meas l).prod hV.measurableSet
    have h1 : (∫ z in joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V), G_prod l z) =
        ∫ p in Al l ×ˢ V, G_prod l (joinCoords p.1 p.2) :=
      joinCoords_setIntegral_eq hmeas
    have hprod_res : (volume : Measure ((Fin (s + r) → ℂ) × (Fin d → ℂ))).restrict (Al l ×ˢ V) =
        ((volume : Measure (Fin (s + r) → ℂ)).restrict (Al l)).prod
          ((volume : Measure (Fin d → ℂ)).restrict V) := by
      change ((volume : Measure (Fin (s + r) → ℂ)).prod (volume : Measure (Fin d → ℂ))).restrict
        (Al l ×ˢ V) = _
      exact (Measure.prod_restrict (Al l) V).symm
    rw [h1, hprod_res,
      MeasureTheory.integral_prod _ (by rw [← hprod_res]; exact hGprod_int_prod l),
      setIntegral_congr_fun (hAl_meas l) (hinner_Fubini l)]
    have hsub : Al l ⊆ Y.regChartMap l '' DY l :=
      Set.image_mono Set.inter_subset_left
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_regChartMap_disjointPiece Y l).nullMeasurableSet hsub ?_).symm
    refine Filter.Eventually.of_forall fun u hu => ?_
    rcases hu with ⟨⟨y, hyl, rfl⟩, huNotAl⟩
    have hyNotU : y ∉ U := fun hyU => huNotAl ⟨y, ⟨hyl, hyU⟩, rfl⟩
    have hinv : Y.regChartInv l (Y.regChartMap l y) = y := Y.regChart_left_inv l y hyl.1
    rw [hβ_chart, if_neg (by simp [hinv, hyNotU]), topWedgeCoeff_zero_right]
  -- Countable disjoint unions in `k` (fixed `l`) and in `l` (fixed `k`), plus double summability!
  have hPkl_disj : ∀ l, Pairwise (Function.onFun Disjoint fun k => Pkl k l) := by
    intro l k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hz₂.2.2.2 (Set.mem_biUnion hlt hz₁.2.2.1)
    · exact hz₁.2.2.2 (Set.mem_biUnion hgt hz₂.2.2.1)
  have hPkl_union : ∀ l, (⋃ k : ℕ, Pkl k l) = joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V) := by
    intro l
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hz⟩
      exact ⟨splitCoords z, ⟨hz.1, hz.2.1⟩, joinCoords_splitCoords z⟩
    · rintro ⟨⟨u, v⟩, ⟨huAl, hvV⟩, rfl⟩
      rcases huAl with ⟨y, ⟨hyl, hyU⟩, rfl⟩
      have hinv : Y.regChartInv l (Y.regChartMap l y) = y := Y.regChart_left_inv l y hyl.1
      have hxW : ψInv y v ∈ W := (hinvUV y hyU v hvV).1
      have hxreg : ψInv y v ∈ X.regLocus :=
        (hreg_iff _ hxW).mpr (by rw [(hinvUV y hyU v hvV).2.1]; exact Y.regChartOpen_subset l hyl.1)
      have hex : ∃ k, ψInv y v ∈ X.regChartOpen k := Set.mem_iUnion.mp (X.regChart_cover hxreg)
      let k₀ := Nat.find hex
      have hk₀ : ψInv y v ∈ DX k₀ :=
        ⟨Nat.find_spec hex, fun hu => by
          rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hxm⟩
          exact Nat.find_min hex hm hxm⟩
      refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
      change joinCoords (Y.regChartMap l y) v ∈ Pkl k₀ l
      simp only [Pkl, Set.mem_ofPred_eq, splitCoords_joinCoords, hinv]
      exact ⟨⟨y, ⟨hyl, hyU⟩, rfl⟩, hvV, hk₀⟩
  have hEkl_disj : ∀ k, Pairwise (Function.onFun Disjoint fun l => Ekl k l) := by
    intro k l₁ l₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w ⟨x₁, ⟨⟨hx₁k, _⟩, hfx₁⟩, h1⟩ ⟨x₂, ⟨⟨hx₂k, _⟩, hfx₂⟩, h2⟩
    have hx_eq : x₁ = x₂ := by
      have := congrArg (X.regChartInv k) (h1.trans h2.symm)
      rwa [X.regChart_left_inv k x₁ hx₁k.1, X.regChart_left_inv k x₂ hx₂k.1] at this
    subst hx_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfx₂.1.2 (Set.mem_biUnion hlt hfx₁.1.1)
    · exact hfx₁.1.2 (Set.mem_biUnion hgt hfx₂.1.1)
  have hEkl_union : ∀ k, (⋃ l : ℕ, Ekl k l) = X.regChartMap k '' (DX k ∩ W) := by
    intro k
    ext w
    constructor
    · rintro ⟨_, ⟨l, rfl⟩, ⟨x', ⟨hx', _⟩, rfl⟩⟩
      exact ⟨x', hx', rfl⟩
    · rintro ⟨x', ⟨hxk, hxW⟩, rfl⟩
      have hfxU : f.toFun x' ∈ U := (hmapW x' hxW).1
      have hfxreg : f.toFun x' ∈ Y.regLocus :=
        (hreg_iff x' hxW).mp (X.regChartOpen_subset k hxk.1)
      have hex : ∃ l, f.toFun x' ∈ Y.regChartOpen l := Set.mem_iUnion.mp (Y.regChart_cover hfxreg)
      let l₀ := Nat.find hex
      have hl₀ : f.toFun x' ∈ DY l₀ :=
        ⟨Nat.find_spec hex, fun hu => by
          rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
          exact Nat.find_min hex hm hym⟩
      exact Set.mem_iUnion.mpr ⟨l₀, ⟨x', ⟨⟨hxk, hxW⟩, ⟨hl₀, hfxU⟩⟩, rfl⟩⟩
  -- Change of variables on every `(k, l)` piece!
  let T : ℕ → ℕ → ℂ := fun k l =>
    ∫ w in Ekl k l,
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)
  let N_kl : ℕ → ℕ → ℝ := fun k l =>
    ∫ w in Ekl k l,
      ‖topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)‖
  have hcov_kl : ∀ k l,
      T k l = (∫ z in Pkl k l, G_prod l z) ∧
      N_kl k l = (∫ z in Pkl k l, ‖G_prod l z‖) ∧
      IntegrableOn (fun w => topWedgeCoeff (Nat.add_assoc s r d).symm
        (ψ.chartForm k w) (γ.chartForm k w)) (Ekl k l) volume := by
    intro k l
    have hchg := integral_biholomorphic_change (Nat.add_assoc s r d).symm
      (hOkl_open k l) (hPkl_sub k l) (hPkl_meas k l) (htrans k l).2
      ((hHkl_inj k l).mono (hPkl_sub k l)) (ψ.chartForm k) (γ.chartForm k)
    rw [hHkl_img k l] at hchg
    have hPkl_int : IntegrableOn (G_prod l) (Pkl k l) volume :=
      (hGprod_int_img l).mono_set
        (by rw [← hPkl_union l]; exact Set.subset_iUnion (fun k => Pkl k l) k)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [T]; rw [hchg.1]
      exact setIntegral_congr_fun (hPkl_meas k l) (hpoint_Pkl k l)
    · dsimp only [N_kl]; rw [hchg.2.1]
      exact setIntegral_congr_fun (hPkl_meas k l) fun z hz => by rw [hpoint_Pkl k l z hz]
    · rw [hchg.2.2]
      exact hPkl_int.congr_fun (fun z hz => (hpoint_Pkl k l z hz).symm) (hPkl_meas k l)
  -- Summability of `N_kl` over `ℕ × ℕ`!
  have hsum_N_l : ∀ l, Summable (fun k => N_kl k l) ∧
      (∑' k, N_kl k l) = ∫ z in joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V), ‖G_prod l z‖ := by
    intro l
    have hEq : (fun k => N_kl k l) = fun k => ∫ z in Pkl k l, ‖G_prod l z‖ :=
      funext fun k => (hcov_kl k l).2.1
    rw [hEq]
    have hint : IntegrableOn (fun z => ‖G_prod l z‖) (⋃ k, Pkl k l) volume := by
      rw [hPkl_union l]; exact (hGprod_int_img l).norm
    have hts := MeasureTheory.integral_iUnion (fun k => hPkl_meas k l) (hPkl_disj l) hint
    rw [hPkl_union l] at hts
    have hsum : Summable (fun k => ∫ z in Pkl k l, ‖G_prod l z‖) := by
      -- Nonnegative terms bounded by `∫_{⋃ k, Pkl k l} ‖G_prod l‖`!
      refine summable_of_sum_le
        (c := ∫ z in joinCoordsMeasEquiv (s + r) d '' (Al l ×ˢ V), ‖G_prod l z‖)
        (fun k => integral_nonneg fun _ => norm_nonneg _) fun F => ?_
      have hF : ∑ k ∈ F, ∫ z in Pkl k l, ‖G_prod l z‖ =
          ∫ z in ⋃ k ∈ F, Pkl k l, ‖G_prod l z‖ := by
        rw [MeasureTheory.integral_biUnion_finset F (fun k _ => hPkl_meas k l)
          (fun k₁ _ k₂ _ hne => hPkl_disj l hne)
          (fun k _ => ((hGprod_int_img l).mono_set
            (by rw [← hPkl_union l]; exact Set.subset_iUnion (fun k => Pkl k l) k)).norm)]
      rw [hF]
      exact setIntegral_mono_set (hGprod_int_img l).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun z hz => by
          rw [← hPkl_union l]
          rcases Set.mem_iUnion₂.mp hz with ⟨k, _, hzk⟩
          exact Set.mem_iUnion.mpr ⟨k, hzk⟩)
    exact ⟨hsum, hts.symm⟩
  have hsum_outer_N : Summable (fun l => ∑' k, N_kl k l) := by
    simp_rw [fun l => (hsum_N_l l).2]
    refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
      hGprod_norm_le ?_
    exact (Y.lelong_summable j K_Y hKY (hKYΩ.trans hΩUj)).mul_left _
  have hsum_double_N : Summable (Function.uncurry N_kl) := by
    have hswap : Summable (fun p : ℕ × ℕ => N_kl p.2 p.1) :=
      (summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mpr
        ⟨fun l => (hsum_N_l l).1, hsum_outer_N⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap
  have hsum_double_T : Summable (Function.uncurry T) := by
    refine Summable.of_norm_bounded hsum_double_N fun ⟨k, l⟩ => ?_
    exact norm_integral_le_integral_norm _
  -- Integrability on `DX k` (fixed `k`), and reassembly `∑' l, T k l = ∫_{DX k}`!
  have hEkl_meas : ∀ k l, MeasurableSet (Ekl k l) := by
    intro k l
    have hopen1 : IsOpen (X.regChartOpen k ∩ W ∩ f.toFun ⁻¹' (Y.regChartOpen l ∩ U)) :=
      ((X.isOpen_regChartOpen k).inter hW).inter
        (((Y.isOpen_regChartOpen l).inter hU).preimage f.continuous_toFun)
    have hopen2 : IsOpen (((⋃ m < k, X.regChartOpen m) ∪
        f.toFun ⁻¹' (⋃ m < l, Y.regChartOpen m)) ∩ X.regChartOpen k) :=
      ((isOpen_biUnion fun m _ => X.isOpen_regChartOpen m).union
        ((isOpen_biUnion fun m _ => Y.isOpen_regChartOpen m).preimage f.continuous_toFun)).inter
        (X.isOpen_regChartOpen k)
    have himg : ∀ S : Set X.carrier, S ⊆ X.regChartOpen k → IsOpen S →
        IsOpen (X.regChartMap k '' S) := by
      intro S hS hSo
      have h1 := isOpen_preimage_inter (X.regChartInv_continuousOn k)
        (X.isOpen_regChartTarget k) hSo
      have heq : X.regChartMap k '' S = X.regChartInv k ⁻¹' S ∩ X.regChartTarget k := by
        ext w
        constructor
        · rintro ⟨x', hxS, rfl⟩
          exact ⟨by simpa [X.regChart_left_inv k x' (hS hxS)] using hxS,
            X.regChartMap_mapsTo k (hS hxS)⟩
        · rintro ⟨hwS, hwt⟩
          exact ⟨X.regChartInv k w, hwS, X.regChart_right_inv k w hwt⟩
      rwa [heq]
    have hdiff : Ekl k l = X.regChartMap k ''
        (X.regChartOpen k ∩ W ∩ f.toFun ⁻¹' (Y.regChartOpen l ∩ U)) \
        X.regChartMap k '' (((⋃ m < k, X.regChartOpen m) ∪
          f.toFun ⁻¹' (⋃ m < l, Y.regChartOpen m)) ∩ X.regChartOpen k) := by
      ext w
      constructor
      · rintro ⟨x', ⟨⟨⟨hxk, hxnot⟩, hxW⟩, ⟨⟨hfxl, hfxnot⟩, hfxU⟩⟩, rfl⟩
        refine ⟨⟨x', ⟨⟨hxk, hxW⟩, ⟨hfxl, hfxU⟩⟩, rfl⟩, ?_⟩
        rintro ⟨x'', ⟨hbad, hx''k⟩, hxeq⟩
        have heq : x'' = x' := by
          have := congrArg (X.regChartInv k) hxeq
          rwa [X.regChart_left_inv k x'' hx''k, X.regChart_left_inv k x' hxk] at this
        rcases hbad with h1 | h2
        · exact hxnot (heq ▸ h1)
        · exact hfxnot (heq ▸ h2)
      · rintro ⟨⟨x', ⟨⟨hxk, hxW⟩, ⟨hfxl, hfxU⟩⟩, rfl⟩, hnot⟩
        refine ⟨x', ⟨⟨⟨hxk, ?_⟩, hxW⟩, ⟨⟨hfxl, ?_⟩, hfxU⟩⟩, rfl⟩
        · intro h1; exact hnot ⟨x', ⟨Or.inl h1, hxk⟩, rfl⟩
        · intro h2; exact hnot ⟨x', ⟨Or.inr h2, hxk⟩, rfl⟩
    rw [hdiff]
    exact (himg _ (Set.inter_subset_left.trans Set.inter_subset_left) hopen1).measurableSet.diff
      (himg _ Set.inter_subset_right hopen2).measurableSet
  have hX_int_W : ∀ k, IntegrableOn (fun w =>
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w))
      (X.regChartMap k '' (DX k ∩ W)) volume := by
    intro k
    rw [← hEkl_union k]
    refine MeasureTheory.integrableOn_iUnion_of_summable_integral_norm
      (fun l => (hcov_kl k l).2.2) ?_
    exact ((summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mp
      hsum_double_N).1 k
  have hX_int' : ∀ k, IntegrableOn (fun w =>
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w))
      (X.regChartMap k '' DX k) volume := by
    intro k
    have hmeas_W : MeasurableSet (X.regChartMap k '' (DX k ∩ W)) := by
      rw [← hEkl_union k]; exact MeasurableSet.iUnion (hEkl_meas k)
    have hzero : ∀ w ∈ X.regChartMap k '' DX k, w ∉ X.regChartMap k '' (DX k ∩ W) →
        topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w) = 0 := by
      rintro w ⟨x', hxk, rfl⟩ hnotW
      have hxnotW : x' ∉ W := fun hxW => hnotW ⟨x', ⟨hxk, hxW⟩, rfl⟩
      have hγ0 := hγ_supp k (X.regChartMap k x') (X.regChartMap_mapsTo k hxk.1)
        (by rwa [X.regChart_left_inv k x' hxk.1])
      rw [hγ0, topWedgeCoeff_zero_right]
    have hind : Integrable ((X.regChartMap k '' (DX k ∩ W)).indicator
        (fun w => topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)))
        volume := (hX_int_W k).integrable_indicator hmeas_W
    refine hind.integrableOn.congr_fun (fun w hw => ?_)
      (measurableSet_regChartMap_disjointPiece X k)
    · by_cases hwW : w ∈ X.regChartMap k '' (DX k ∩ W)
      · rw [Set.indicator_of_mem hwW]
      · rw [Set.indicator_of_notMem hwW, hzero w hw hwW]
  have hX_eq_sum : ∀ k,
      (∫ w in X.regChartMap k '' DX k,
        topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)) =
      ∑' l, T k l := by
    intro k
    have hmeas_W : MeasurableSet (X.regChartMap k '' (DX k ∩ W)) := by
      rw [← hEkl_union k]; exact MeasurableSet.iUnion (hEkl_meas k)
    have h1 : (∫ w in X.regChartMap k '' DX k,
          topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)) =
        ∫ w in X.regChartMap k '' (DX k ∩ W),
          topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_regChartMap_disjointPiece X k).nullMeasurableSet
        (Set.image_mono Set.inter_subset_left) ?_
      refine Filter.Eventually.of_forall fun w hw => ?_
      rcases hw with ⟨⟨x', hxk, rfl⟩, hnotW⟩
      have hxnotW : x' ∉ W := fun hxW => hnotW ⟨x', ⟨hxk, hxW⟩, rfl⟩
      have hγ0 := hγ_supp k (X.regChartMap k x') (X.regChartMap_mapsTo k hxk.1)
        (by rwa [X.regChart_left_inv k x' hxk.1])
      rw [hγ0, topWedgeCoeff_zero_right]
    rw [h1, ← hEkl_union k]
    exact MeasureTheory.integral_iUnion (hEkl_meas k) (hEkl_disj k)
      (by rw [hEkl_union k]; exact hX_int_W k)
  have hY_eq_sum : ∀ l,
      (∫ u in Y.regChartMap l '' DY l, topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u)) =
      ∑' k, T k l := by
    intro l
    rw [← hFubini_l l, ← hPkl_union l]
    have hts := MeasureTheory.integral_iUnion (fun k => hPkl_meas k l) (hPkl_disj l)
      (by rw [hPkl_union l]; exact hGprod_int_img l)
    rw [hts]
    refine tsum_congr fun k => ((hcov_kl k l).1).symm
  -- Integrability of `φ ∧ β` on `DY l`!
  have hY_int : ∀ l, IntegrableOn (fun u => topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u))
      (Y.regChartMap l '' DY l) volume := by
    intro l
    have hint_Al : IntegrableOn (fun u => topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u))
        (Al l) volume := by
      have hprod_res : (volume : Measure ((Fin (s + r) → ℂ) × (Fin d → ℂ))).restrict (Al l ×ˢ V) =
          ((volume : Measure (Fin (s + r) → ℂ)).restrict (Al l)).prod
            ((volume : Measure (Fin d → ℂ)).restrict V) := by
        change ((volume : Measure (Fin (s + r) → ℂ)).prod (volume : Measure (Fin d → ℂ))).restrict
          (Al l ×ˢ V) = _
        exact (Measure.prod_restrict (Al l) V).symm
      have h1 : IntegrableOn (fun u => ∫ v in V, G_prod l (joinCoords u v)) (Al l) volume := by
        have hint : Integrable
            (fun p : (Fin (s + r) → ℂ) × (Fin d → ℂ) => G_prod l (joinCoords p.1 p.2))
            (((volume : Measure (Fin (s + r) → ℂ)).restrict (Al l)).prod
              ((volume : Measure (Fin d → ℂ)).restrict V)) := by
          rw [← hprod_res]
          exact hGprod_int_prod l
        exact hint.integral_prod_left
      exact h1.congr_fun (hinner_Fubini l) (hAl_meas l)
    have hind : Integrable ((Al l).indicator
        (fun u => topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u))) volume :=
      hint_Al.integrable_indicator (hAl_meas l)
    refine hind.integrableOn.congr_fun (fun u hu => ?_)
      (measurableSet_regChartMap_disjointPiece Y l)
    by_cases huAl : u ∈ Al l
    · rw [Set.indicator_of_mem huAl]
    · rw [Set.indicator_of_notMem huAl]
      rcases hu with ⟨y, hyl, rfl⟩
      have hyNotU : y ∉ U := fun hyU => huAl ⟨y, ⟨hyl, hyU⟩, rfl⟩
      have hinv : Y.regChartInv l (Y.regChartMap l y) = y := Y.regChart_left_inv l y hyl.1
      rw [hβ_chart, if_neg (by simp [hinv, hyNotU]), topWedgeCoeff_zero_right]
  -- Summability of outer sums and equality via `Summable.tsum_comm`!
  have hsum_Nk : ∀ k, Summable (fun l => N_kl k l) :=
    ((summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mp
      hsum_double_N).1
  have hsum_outer_Nk : Summable (fun k => ∑' l, N_kl k l) :=
    ((summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mp
      hsum_double_N).2
  have hsum_X : Summable (fun k => ∫ w in X.regChartMap k '' DX k,
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)) := by
    simp_rw [hX_eq_sum]
    refine Summable.of_norm_bounded hsum_outer_Nk fun k => ?_
    have hnorm_sum : Summable (fun l => ‖T k l‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun l => norm_integral_le_integral_norm _) (hsum_Nk k)
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun l => norm_integral_le_integral_norm _) (hsum_Nk k))
  have hsum_Y : Summable (fun l => ∫ u in Y.regChartMap l '' DY l,
      topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u)) := by
    simp_rw [hY_eq_sum]
    refine Summable.of_norm_bounded hsum_outer_N fun l => ?_
    have hnorm_sum : Summable (fun k => ‖T k l‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => norm_integral_le_integral_norm _) (hsum_N_l l).1
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun k => norm_integral_le_integral_norm _) (hsum_N_l l).1)
  refine ⟨hX_int', hsum_X, hY_int, hsum_Y, ?_⟩
  change (∑' k : ℕ, ∫ w in X.regChartMap k '' DX k,
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w) (γ.chartForm k w)) =
    ∑' l : ℕ, ∫ u in Y.regChartMap l '' DY l, topWedgeCoeff rfl (φ.chartForm l u) (β.chartForm l u)
  simp_rw [hX_eq_sum, hY_eq_sum]
  exact hsum_double_T.tsum_comm.symm

open scoped Classical in
/-- Extend a smooth-chart bump function `η_q` from chart `W_q` continuously to an ambient open
neighborhood of `ex_p x₀` inside the ambient product open set `Op` of chart `W_p`. -/
private lemma local_extend_bump {s r d : ℕ}
    {X : ReducedComplexSpace (s + r + d)} {Y : ReducedComplexSpace (s + r)}
    (f : HolomorphicMap X Y)
    (Wp : Set X.carrier) (jp : Y.ModelIdx) (Up : Set Y.carrier)
    (Vp : Set (Fin d → ℂ)) (ΩUp : Set (Fin (Y.modelDim jp) → ℂ))
    (ψVp : X.carrier → Fin d → ℂ) (ψInvp : Y.carrier → (Fin d → ℂ) → X.carrier)
    (hWp : IsOpen Wp) (hUp : IsOpen Up) (hUpj : Up ⊆ Y.modelOpen jp) (hVp : IsOpen Vp)
    (hΩUp : IsOpen ΩUp)
    (hmapWp : ∀ x' ∈ Wp, f.toFun x' ∈ Up ∧ ψVp x' ∈ Vp)
    (hleftp : ∀ x' ∈ Wp, ψInvp (f.toFun x') (ψVp x') = x')
    (hψInvpc : ContinuousOn (fun p : Y.carrier × (Fin d → ℂ) => ψInvp p.1 p.2) (Up ×ˢ Vp))
    (i₀ : X.ModelIdx) (x₀ : X.carrier) (hx₀Wp : x₀ ∈ Wp) (hx₀i₀ : x₀ ∈ X.modelOpen i₀)
    (hx₀Op : joinCoords (Y.modelEmb jp (f.toFun x₀)) (ψVp x₀) ∈
      {z | (splitCoords z).1 ∈ ΩUp ∧ (splitCoords z).2 ∈ Vp})
    (O₂ : Set (Fin (Y.modelDim jp + d) → ℂ))
    (hO₂ : IsOpen O₂) (hx₀O₂ : joinCoords (Y.modelEmb jp (f.toFun x₀)) (ψVp x₀) ∈ O₂)
    (Φ₂ : (Fin (Y.modelDim jp + d) → ℂ) → (Fin (X.modelDim i₀) → ℂ))
    (hΦ₂diff : DifferentiableOn ℂ Φ₂ O₂)
    (hΦ₂eq : ∀ z ∈ Wp ∩ X.modelOpen i₀,
      joinCoords (Y.modelEmb jp (f.toFun z)) (ψVp z) ∈ O₂ →
      Φ₂ (joinCoords (Y.modelEmb jp (f.toFun z)) (ψVp z)) = X.modelEmb i₀ z)
    (Wq : Set X.carrier) (jq : Y.ModelIdx) (Vq : Set (Fin d → ℂ))
    (ψVq : X.carrier → Fin d → ℂ) (center_q : Fin (Y.modelDim jq + d) → ℂ)
    (bq : ContDiffBump center_q)
    (hWq : IsOpen Wq)
    (hcompatq : ∀ x' ∈ Wq, x' ∈ X.modelOpen i₀ →
      ∃ O₁, IsOpen O₁ ∧ X.modelEmb i₀ x' ∈ O₁ ∧ O₁ ⊆ X.modelAmb i₀ ∧
        ∃ Φ₁ : (Fin (X.modelDim i₀) → ℂ) → (Fin (Y.modelDim jq + d) → ℂ),
          DifferentiableOn ℂ Φ₁ O₁ ∧
          Set.MapsTo Φ₁ O₁ {z | (splitCoords z).1 ∈ Y.modelAmb jq ∧ (splitCoords z).2 ∈ Vq} ∧
          ∀ z ∈ Wq ∩ X.modelOpen i₀, X.modelEmb i₀ z ∈ O₁ →
            Φ₁ (X.modelEmb i₀ z) = joinCoords (Y.modelEmb jq (f.toFun z)) (ψVq z))
    (hTq_compact : IsCompact
      {z ∈ Wq | joinCoords (Y.modelEmb jq (f.toFun z)) (ψVq z) ∈
        Metric.closedBall center_q bq.rOut}) :
    let ex_p : X.carrier → Fin (Y.modelDim jp + d) → ℂ :=
      fun z => joinCoords (Y.modelEmb jp (f.toFun z)) (ψVp z)
    let ex_q : X.carrier → Fin (Y.modelDim jq + d) → ℂ :=
      fun z => joinCoords (Y.modelEmb jq (f.toFun z)) (ψVq z)
    let ηq_fun : X.carrier → ℝ := fun z => if z ∈ Wq then bq (ex_q z) else 0
    let Op : Set (Fin (Y.modelDim jp + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ ΩUp ∧ (splitCoords z).2 ∈ Vp}
    ∃ Oq, IsOpen Oq ∧ ex_p x₀ ∈ Oq ∧ Oq ⊆ Op ∧
      ∃ ηq : (Fin (Y.modelDim jp + d) → ℂ) → ℝ,
        ContinuousOn ηq Oq ∧ ∀ z ∈ Wp, ex_p z ∈ Oq → ηq (ex_p z) = ηq_fun z := by
  classical
  dsimp only
  let ex_p : X.carrier → Fin (Y.modelDim jp + d) → ℂ :=
    fun z => joinCoords (Y.modelEmb jp (f.toFun z)) (ψVp z)
  let ex_q : X.carrier → Fin (Y.modelDim jq + d) → ℂ :=
    fun z => joinCoords (Y.modelEmb jq (f.toFun z)) (ψVq z)
  let ηq_fun : X.carrier → ℝ := fun z => if z ∈ Wq then bq (ex_q z) else 0
  let Tq : Set X.carrier := {z ∈ Wq | ex_q z ∈ Metric.closedBall center_q bq.rOut}
  let Op : Set (Fin (Y.modelDim jp + d) → ℂ) :=
    {z | (splitCoords z).1 ∈ ΩUp ∧ (splitCoords z).2 ∈ Vp}
  have hOp : IsOpen Op := (hΩUp.prod hVp).preimage (continuous_splitCoords _ _)
  by_cases hx₀q : x₀ ∈ Tq
  · rcases hcompatq x₀ hx₀q.1 hx₀i₀ with ⟨O₁, hO₁, hx₀O₁, _, Φ₁, hΦ₁diff, _, hΦ₁eq⟩
    let S_pre : Set X.carrier := Wp ∩ Wq ∩ X.modelOpen i₀
    have hOpen_pre : IsOpen S_pre := (hWp.inter hWq).inter (X.isOpen_modelOpen i₀)
    have hmem_UV : (f.toFun x₀, ψVp x₀) ∈
        (fun a : Y.carrier × (Fin d → ℂ) => ψInvp a.1 a.2) ⁻¹' S_pre ∩ (Up ×ˢ Vp) := by
      refine ⟨?_, hmapWp x₀ hx₀Wp⟩
      simp only [Set.mem_preimage, hleftp x₀ hx₀Wp]
      exact ⟨⟨hx₀Wp, hx₀q.1⟩, hx₀i₀⟩
    have hOpen_UV' : IsOpen ((fun a : Y.carrier × (Fin d → ℂ) => ψInvp a.1 a.2) ⁻¹' S_pre ∩
        (Up ×ˢ Vp)) :=
      isOpen_preimage_inter hψInvpc (hUp.prod hVp) hOpen_pre
    rcases isOpen_prod_iff.mp hOpen_UV' (f.toFun x₀) (ψVp x₀) hmem_UV with
      ⟨U', V', hU', hV', hfx₀U', hψx₀V', hU'V'sub⟩
    rcases Y.modelEmb_isOpen_image jp (U' ∩ Up) (Set.inter_subset_right.trans hUpj)
        (hU'.inter hUp) with ⟨ΩU', hΩU', hΩU'eq⟩
    let Oq0 : Set (Fin (Y.modelDim jp + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ ΩU' ∧ (splitCoords z).2 ∈ V'} ∩ Op ∩ (Φ₂ ⁻¹' O₁ ∩ O₂)
    have hOq0_open : IsOpen Oq0 :=
      (((hΩU'.prod hV').preimage (continuous_splitCoords _ _)).inter hOp).inter
        (isOpen_preimage_inter hΦ₂diff.continuousOn hO₂ hO₁)
    have hOq0_mem : ex_p x₀ ∈ Oq0 := by
      have h1 : Y.modelEmb jp (f.toFun x₀) ∈ ΩU' := by
        have : Y.modelEmb jp (f.toFun x₀) ∈ Y.modelEmb jp '' (U' ∩ Up) :=
          ⟨f.toFun x₀, ⟨hfx₀U', (hmapWp x₀ hx₀Wp).1⟩, rfl⟩
        rw [hΩU'eq] at this; exact this.1
      have h2 : Φ₂ (ex_p x₀) = X.modelEmb i₀ x₀ := hΦ₂eq x₀ ⟨hx₀Wp, hx₀i₀⟩ hx₀O₂
      exact ⟨⟨⟨by simpa [ex_p, splitCoords_joinCoords] using h1,
        by simpa [ex_p, splitCoords_joinCoords] using hψx₀V'⟩, hx₀Op⟩,
        ⟨by simpa [Set.mem_preimage, h2] using hx₀O₁, hx₀O₂⟩⟩
    refine ⟨Oq0, hOq0_open, hOq0_mem, Set.inter_subset_left.trans Set.inter_subset_right,
      fun v => bq (Φ₁ (Φ₂ v)), ?_, ?_⟩
    · exact bq.continuous.comp_continuousOn
        (hΦ₁diff.continuousOn.comp (hΦ₂diff.continuousOn.mono
          (Set.inter_subset_right.trans Set.inter_subset_right))
          (fun v hv => hv.2.1))
    · intro z hzW hzOq
      have hfzU' : f.toFun z ∈ U' := by
        have hmem : Y.modelEmb jp (f.toFun z) ∈ Y.modelEmb jp '' (U' ∩ Up) := by
          rw [hΩU'eq]
          exact ⟨by simpa [ex_p, splitCoords_joinCoords] using hzOq.1.1.1,
            ⟨f.toFun z, hUpj (hmapWp z hzW).1, rfl⟩⟩
        rcases hmem with ⟨y', ⟨hy'U', hy'U⟩, hy'eq⟩
        exact (Y.modelEmb_injOn jp (hUpj hy'U) (hUpj (hmapWp z hzW).1) hy'eq) ▸ hy'U'
      have hψzV' : ψVp z ∈ V' := by simpa [ex_p, splitCoords_joinCoords] using hzOq.1.1.2
      have hzpre : z ∈ S_pre := by
        have := (hU'V'sub (Set.mk_mem_prod hfzU' hψzV')).1
        simpa [Set.mem_preimage, hleftp z hzW] using this
      have hΦ₂z : Φ₂ (ex_p z) = X.modelEmb i₀ z := hΦ₂eq z ⟨hzW, hzpre.2⟩ hzOq.2.2
      have hΦ₁z : Φ₁ (X.modelEmb i₀ z) = ex_q z := by
        refine hΦ₁eq z ⟨hzpre.1.2, hzpre.2⟩ ?_
        have hm : Φ₂ (ex_p z) ∈ O₁ := hzOq.2.1
        rwa [hΦ₂z] at hm
      dsimp only
      rw [hΦ₂z, hΦ₁z]
      simp only [hzpre.1.2, ite_true]
      rfl
  · have hOpen_pre : IsOpen (Tqᶜ) := hTq_compact.isClosed.isOpen_compl
    have hOpen_UV' : IsOpen ((fun a : Y.carrier × (Fin d → ℂ) => ψInvp a.1 a.2) ⁻¹' Tqᶜ ∩
        (Up ×ˢ Vp)) :=
      isOpen_preimage_inter hψInvpc (hUp.prod hVp) hOpen_pre
    have hmem_UV : (f.toFun x₀, ψVp x₀) ∈
        (fun a : Y.carrier × (Fin d → ℂ) => ψInvp a.1 a.2) ⁻¹' Tqᶜ ∩ (Up ×ˢ Vp) :=
      ⟨by simpa [Set.mem_preimage, hleftp x₀ hx₀Wp] using hx₀q, hmapWp x₀ hx₀Wp⟩
    rcases isOpen_prod_iff.mp hOpen_UV' (f.toFun x₀) (ψVp x₀) hmem_UV with
      ⟨U', V', hU', hV', hfx₀U', hψx₀V', hU'V'sub⟩
    rcases Y.modelEmb_isOpen_image jp (U' ∩ Up) (Set.inter_subset_right.trans hUpj)
        (hU'.inter hUp) with ⟨ΩU', hΩU', hΩU'eq⟩
    let Oq0 : Set (Fin (Y.modelDim jp + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ ΩU' ∧ (splitCoords z).2 ∈ V'} ∩ Op
    refine ⟨Oq0, ((hΩU'.prod hV').preimage (continuous_splitCoords _ _)).inter hOp, ?_,
      Set.inter_subset_right, fun _ => 0, continuousOn_const, ?_⟩
    · have h1 : Y.modelEmb jp (f.toFun x₀) ∈ ΩU' := by
        have : Y.modelEmb jp (f.toFun x₀) ∈ Y.modelEmb jp '' (U' ∩ Up) :=
          ⟨f.toFun x₀, ⟨hfx₀U', (hmapWp x₀ hx₀Wp).1⟩, rfl⟩
        rw [hΩU'eq] at this; exact this.1
      exact ⟨⟨by simpa [ex_p, splitCoords_joinCoords] using h1,
        by simpa [ex_p, splitCoords_joinCoords] using hψx₀V'⟩, hx₀Op⟩
    · intro z hzW hzOq
      have hfzU' : f.toFun z ∈ U' := by
        have hmem : Y.modelEmb jp (f.toFun z) ∈ Y.modelEmb jp '' (U' ∩ Up) := by
          rw [hΩU'eq]
          exact ⟨by simpa [ex_p, splitCoords_joinCoords] using hzOq.1.1,
            ⟨f.toFun z, hUpj (hmapWp z hzW).1, rfl⟩⟩
        rcases hmem with ⟨y', ⟨hy'U', hy'U⟩, hy'eq⟩
        exact (Y.modelEmb_injOn jp (hUpj hy'U) (hUpj (hmapWp z hzW).1) hy'eq) ▸ hy'U'
      have hψzV' : ψVp z ∈ V' := by simpa [ex_p, splitCoords_joinCoords] using hzOq.1.2
      have hznotT : z ∉ Tq := by
        have := (hU'V'sub (Set.mk_mem_prod hfzU' hψzV')).1
        simpa [Set.mem_preimage, hleftp z hzW] using this
      symm
      by_cases hzWq : z ∈ Wq
      · simp only [hzWq, ite_true]
        have hnot : ex_q z ∉ Metric.ball center_q bq.rOut := fun hb =>
          hznotT ⟨hzWq, Metric.ball_subset_closedBall hb⟩
        exact Function.notMem_support.mp (by rw [bq.support_eq]; exact hnot)
      · simp only [hzWq, ite_false]

/-- Local continuous ambient representation of `spaceFormSmulFun ρ α` on a smooth product chart
`W ≅ U × V`, given a local continuous ambient extension `(Oρ, ρAmb)` of `ρ` near `ex x₀`. -/
private lemma local_repr_smul_form {s r d : ℕ}
    {X : ReducedComplexSpace (s + r + d)} {Y : ReducedComplexSpace (s + r)}
    (f : HolomorphicMap X Y) (α : SpaceForm X (r + d) (r + d)) (hα_smooth : IsSmoothForm X α)
    (W : Set X.carrier) (j : Y.ModelIdx) (U : Set Y.carrier)
    (V : Set (Fin d → ℂ)) (ΩU : Set (Fin (Y.modelDim j) → ℂ))
    (ψV : X.carrier → Fin d → ℂ) (ψInv : Y.carrier → (Fin d → ℂ) → X.carrier)
    (hU : IsOpen U) (hUj : U ⊆ Y.modelOpen j) (hV : IsOpen V) (hΩU : IsOpen ΩU)
    (hmapW : ∀ x' ∈ W, f.toFun x' ∈ U ∧ ψV x' ∈ V)
    (hinvUV : ∀ y ∈ U, ∀ v ∈ V, ψInv y v ∈ W ∧ f.toFun (ψInv y v) = y ∧ ψV (ψInv y v) = v)
    (hleft : ∀ x' ∈ W, ψInv (f.toFun x') (ψV x') = x')
    (hψInvc : ContinuousOn (fun p : Y.carrier × (Fin d → ℂ) => ψInv p.1 p.2) (U ×ˢ V))
    (htrans : ∀ k l : ℕ,
      DifferentiableOn ℂ
        (fun z => X.regChartMap k
          (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
        {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U ∧
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ X.regChartOpen k})
    (i₀ : X.ModelIdx) (x₀ : X.carrier) (hx₀W : x₀ ∈ W) (hx₀i₀ : x₀ ∈ X.modelOpen i₀)
    (hx₀Op : joinCoords (Y.modelEmb j (f.toFun x₀)) (ψV x₀) ∈
      {z | (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V})
    (O₂ : Set (Fin (Y.modelDim j + d) → ℂ))
    (hO₂ : IsOpen O₂) (hx₀O₂ : joinCoords (Y.modelEmb j (f.toFun x₀)) (ψV x₀) ∈ O₂)
    (Φ₂ : (Fin (Y.modelDim j + d) → ℂ) → (Fin (X.modelDim i₀) → ℂ))
    (hΦ₂diff : DifferentiableOn ℂ Φ₂ O₂)
    (hΦ₂eq : ∀ z ∈ W ∩ X.modelOpen i₀,
      joinCoords (Y.modelEmb j (f.toFun z)) (ψV z) ∈ O₂ →
      Φ₂ (joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) = X.modelEmb i₀ z)
    (ρ : X.carrier → ℝ) (Oρ : Set (Fin (Y.modelDim j + d) → ℂ))
    (ρAmb : (Fin (Y.modelDim j + d) → ℂ) → ℝ)
    (hOρ_o : IsOpen Oρ)
    (hOρ_mem : joinCoords (Y.modelEmb j (f.toFun x₀)) (ψV x₀) ∈ Oρ)
    (hρAmb_c : ContinuousOn ρAmb Oρ)
    (hρAmb_eq : ∀ z ∈ W, joinCoords (Y.modelEmb j (f.toFun z)) (ψV z) ∈ Oρ →
      ρAmb (joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) = ρ z) :
    let Op : Set (Fin (Y.modelDim j + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V}
    ∃ Vw, IsOpen Vw ∧ joinCoords (Y.modelEmb j (f.toFun x₀)) (ψV x₀) ∈ Vw ∧ Vw ⊆ Op ∧
      ∃ ωw : (Fin (Y.modelDim j + d) → ℂ) → FormCoeff (Y.modelDim j + d) (r + d) (r + d),
        ContinuousOn ωw Vw ∧ (∀ v ∈ Vw, IsAltForm (ωw v)) ∧
        (∀ (k l : ℕ) (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
          u ∈ Y.regChartTarget l → Y.regChartInv l u ∈ U → v ∈ V →
          ψInv (Y.regChartInv l u) v ∈ X.regChartOpen k →
          joinCoords (Y.modelEmb j (Y.regChartInv l u)) v ∈ Vw →
          pullbackForm
            (fun z => X.regChartMap k
              (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
            ((spaceFormSmulFun ρ α).chartForm k) (joinCoords u v) =
          pullbackForm (prodMap (d := d) (Y.modelEmb j ∘ Y.regChartInv l))
            ωw (joinCoords u v)) := by
  dsimp only
  let ex_map : X.carrier → Fin (Y.modelDim j + d) → ℂ :=
    fun z => joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)
  let Op : Set (Fin (Y.modelDim j + d) → ℂ) :=
    {z | (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V}
  have hOp : IsOpen Op := (hΩU.prod hV).preimage (continuous_splitCoords _ _)
  rcases hα_smooth x₀ i₀ hx₀i₀ with ⟨Vα, hVα, hx₀α, _, αAmb, hαAmb_cd, hαAmb_alt, hαAmb_eq⟩
  have hOpen_UV_i₀ : IsOpen ((fun a : Y.carrier × (Fin d → ℂ) => ψInv a.1 a.2) ⁻¹'
      X.modelOpen i₀ ∩ (U ×ˢ V)) :=
    isOpen_preimage_inter hψInvc (hU.prod hV) (X.isOpen_modelOpen i₀)
  rcases isOpen_prod_iff.mp hOpen_UV_i₀ (f.toFun x₀) (ψV x₀)
      ⟨by simpa [Set.mem_preimage, hleft x₀ hx₀W] using hx₀i₀, hmapW x₀ hx₀W⟩ with
    ⟨U₀, V₀, hU₀, hV₀, hfx₀U₀, hψx₀V₀, hU₀V₀sub⟩
  rcases Y.modelEmb_isOpen_image j (U₀ ∩ U) (Set.inter_subset_right.trans hUj)
      (hU₀.inter hU) with ⟨ΩU₀, hΩU₀, hΩU₀eq⟩
  let Vw : Set (Fin (Y.modelDim j + d) → ℂ) :=
    ({z | (splitCoords z).1 ∈ ΩU₀ ∧ (splitCoords z).2 ∈ V₀} ∩ Op ∩ (Φ₂ ⁻¹' Vα ∩ O₂)) ∩ Oρ
  have hVw_open : IsOpen Vw :=
    ((((hΩU₀.prod hV₀).preimage (continuous_splitCoords _ _)).inter hOp).inter
      (isOpen_preimage_inter hΦ₂diff.continuousOn hO₂ hVα)).inter hOρ_o
  have hVw_mem : ex_map x₀ ∈ Vw := by
    have h1 : Y.modelEmb j (f.toFun x₀) ∈ ΩU₀ := by
      have : Y.modelEmb j (f.toFun x₀) ∈ Y.modelEmb j '' (U₀ ∩ U) :=
        ⟨f.toFun x₀, ⟨hfx₀U₀, (hmapW x₀ hx₀W).1⟩, rfl⟩
      rw [hΩU₀eq] at this; exact this.1
    have h2 : Φ₂ (ex_map x₀) = X.modelEmb i₀ x₀ := hΦ₂eq x₀ ⟨hx₀W, hx₀i₀⟩ hx₀O₂
    exact ⟨⟨⟨⟨by simpa [ex_map, splitCoords_joinCoords] using h1,
      by simpa [ex_map, splitCoords_joinCoords] using hψx₀V₀⟩, hx₀Op⟩,
      ⟨by simpa [Set.mem_preimage, h2] using hx₀α, hx₀O₂⟩⟩, hOρ_mem⟩
  let ωw : (Fin (Y.modelDim j + d) → ℂ) → FormCoeff (Y.modelDim j + d) (r + d) (r + d) :=
    fun z => (ρAmb z : ℂ) • pullbackForm Φ₂ αAmb z
  refine ⟨Vw, hVw_open, hVw_mem,
    Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right),
    ωw, ?_, ?_, ?_⟩
  · have hρc : ContinuousOn ρAmb Vw := hρAmb_c.mono Set.inter_subset_right
    have hpbc : ContinuousOn (pullbackForm Φ₂ αAmb) Vw :=
      continuousOn_pullbackForm hVw_open
        (hΦ₂diff.mono
          (Set.inter_subset_left.trans (Set.inter_subset_right.trans Set.inter_subset_right)))
        (fun z hz => hz.1.2.1) hαAmb_cd.continuousOn
    exact (Complex.continuous_ofReal.comp_continuousOn hρc).smul hpbc
  · intro v hv
    have ha := pullbackForm_isAltForm Φ₂ αAmb v (hαAmb_alt _ hv.1.2.1)
    constructor <;> intro σ I J <;> simp [ωw, Pi.smul_apply, ha.1, ha.2] <;> ring
  · intro k l u v hul huU hvV hx'k hmemVw
    set y := Y.regChartInv l u
    set x' := ψInv y v
    have hx'W : x' ∈ W := (hinvUV y huU v hvV).1
    have hfx' : f.toFun x' = y := (hinvUV y huU v hvV).2.1
    have hψx' : ψV x' = v := (hinvUV y huU v hvV).2.2
    have hex' : ex_map x' = joinCoords (Y.modelEmb j y) v := by simp [ex_map, hfx', hψx']
    have hx'i₀ : x' ∈ X.modelOpen i₀ := by
      have hyU₀ : y ∈ U₀ := by
        have hmem : Y.modelEmb j y ∈ Y.modelEmb j '' (U₀ ∩ U) := by
          rw [hΩU₀eq]
          exact ⟨by simpa [splitCoords_joinCoords] using hmemVw.1.1.1.1, ⟨y, hUj huU, rfl⟩⟩
        rcases hmem with ⟨y', ⟨hy'U₀, hy'U⟩, hy'eq⟩
        exact (Y.modelEmb_injOn j (hUj hy'U) (hUj huU) hy'eq) ▸ hy'U₀
      have hvV₀ : v ∈ V₀ := by simpa [splitCoords_joinCoords] using hmemVw.1.1.1.2
      exact (hU₀V₀sub (Set.mk_mem_prod hyU₀ hvV₀)).1
    have hρ_val : ρAmb (joinCoords (Y.modelEmb j y) v) = ρ x' := by
      have hmem : joinCoords (Y.modelEmb j (f.toFun x')) (ψV x') ∈ Oρ := by
        rw [hfx', hψx']; exact hmemVw.2
      have := hρAmb_eq x' hx'W hmem
      rwa [hfx', hψx'] at this
    let H : (Fin (s + r + d) → ℂ) → (Fin (s + r + d) → ℂ) := fun z =>
      X.regChartMap k (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2)
    let G : (Fin (s + r + d) → ℂ) → (Fin (Y.modelDim j + d) → ℂ) :=
      prodMap (d := d) (Y.modelEmb j ∘ Y.regChartInv l)
    let S_open : Set (Fin (s + r + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
        Y.regChartInv l (splitCoords z).1 ∈ U ∧
        ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
          X.regChartOpen k ∩ X.modelOpen i₀ ∧ G z ∈ O₂}
    have hOpen_z : IsOpen S_open := by
      have hsp := continuous_splitCoords (s + r) d
      have h1 : IsOpen {z : Fin (s + r + d) → ℂ |
          (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} :=
        ((Y.isOpen_regChartTarget l).prod hV).preimage hsp
      have h2 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
          (Y.regChartInv l (splitCoords z).1, (splitCoords z).2))
          {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} :=
        ((Y.regChartInv_continuousOn l).comp (continuous_fst.comp hsp).continuousOn
          (fun _ hz => hz.1)).prodMk (continuous_snd.comp hsp).continuousOn
      have h3 : IsOpen {z : Fin (s + r + d) → ℂ |
          (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U} := by
        have := isOpen_preimage_inter h2 h1 (hU.prod hV)
        have heq : {z : Fin (s + r + d) → ℂ | (splitCoords z).1 ∈ Y.regChartTarget l ∧
              (splitCoords z).2 ∈ V ∧ Y.regChartInv l (splitCoords z).1 ∈ U} =
            (fun z => (Y.regChartInv l (splitCoords z).1, (splitCoords z).2)) ⁻¹' (U ×ˢ V) ∩
              {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V} := by
          ext z; simp [and_assoc, and_left_comm, and_comm]
        rwa [heq]
      have h4 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2)
          {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
            Y.regChartInv l (splitCoords z).1 ∈ U} :=
        hψInvc.comp (h2.mono fun _ hz => ⟨hz.1, hz.2.1⟩) (fun _ hz => ⟨hz.2.2, hz.2.1⟩)
      have h5 : IsOpen {z : Fin (s + r + d) → ℂ |
          (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
          Y.regChartInv l (splitCoords z).1 ∈ U ∧
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
            X.regChartOpen k ∩ X.modelOpen i₀} := by
        have := isOpen_preimage_inter h4 h3
          ((X.isOpen_regChartOpen k).inter (X.isOpen_modelOpen i₀))
        have heq : {z : Fin (s + r + d) → ℂ | (splitCoords z).1 ∈ Y.regChartTarget l ∧
              (splitCoords z).2 ∈ V ∧ Y.regChartInv l (splitCoords z).1 ∈ U ∧
              ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
                X.regChartOpen k ∩ X.modelOpen i₀} =
            (fun z => ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2) ⁻¹'
              (X.regChartOpen k ∩ X.modelOpen i₀) ∩
              {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
                Y.regChartInv l (splitCoords z).1 ∈ U} := by
          ext z; simp [and_assoc, and_comm]
        rwa [heq]
      have hGc : ContinuousOn G {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧
          (splitCoords z).2 ∈ V ∧ Y.regChartInv l (splitCoords z).1 ∈ U ∧
          ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
            X.regChartOpen k ∩ X.modelOpen i₀} := by
        have hg1 : ContinuousOn (fun z : Fin (s + r + d) → ℂ =>
            Y.modelEmb j (Y.regChartInv l (splitCoords z).1))
            {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
              Y.regChartInv l (splitCoords z).1 ∈ U ∧
              ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
                X.regChartOpen k ∩ X.modelOpen i₀} :=
          ((Y.modelEmb_continuousOn j).comp
            ((Y.regChartInv_continuousOn l).mono
              (t := {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ U}) fun _ hu => hu.1)
            (fun _ hu => hUj hu.2)).comp
            (continuous_fst.comp hsp).continuousOn (fun _ hz => ⟨hz.1, hz.2.2.1⟩)
        exact (continuous_joinCoords _ _).comp_continuousOn
          (hg1.prodMk (continuous_snd.comp hsp).continuousOn)
      have h6 := isOpen_preimage_inter hGc h5 hO₂
      have heq : S_open = G ⁻¹' O₂ ∩ {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧
            (splitCoords z).2 ∈ V ∧ Y.regChartInv l (splitCoords z).1 ∈ U ∧
            ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈
              X.regChartOpen k ∩ X.modelOpen i₀} := by
        ext z
        simp only [S_open, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        tauto
      rwa [heq]
    have hmem_z : joinCoords u v ∈ S_open := by
      simp only [S_open, Set.mem_ofPred_eq, splitCoords_joinCoords, G, prodMap]
      exact ⟨hul, hvV, huU, ⟨hx'k, hx'i₀⟩, hmemVw.1.2.2⟩
    have hcomp_eq : ((X.modelEmb i₀ ∘ X.regChartInv k) ∘ H) =ᶠ[nhds (joinCoords u v)] Φ₂ ∘ G := by
      filter_upwards [hOpen_z.mem_nhds hmem_z] with z' hz'
      set y' := Y.regChartInv l (splitCoords z').1
      set v' := (splitCoords z').2
      set x'' := ψInv y' v'
      have h1 : X.regChartInv k (H z') = x'' := X.regChart_left_inv k x'' hz'.2.2.2.1.1
      have h2 : joinCoords (Y.modelEmb j (f.toFun x'')) (ψV x'') = G z' := by
        simp [G, prodMap, x'', y', v', (hinvUV y' hz'.2.2.1 v' hz'.2.1).2.1,
          (hinvUV y' hz'.2.2.1 v' hz'.2.1).2.2]
      simp only [Function.comp_apply, h1]
      rw [← h2]
      exact (hΦ₂eq x'' ⟨(hinvUV y' hz'.2.2.1 v' hz'.2.1).1, hz'.2.2.2.1.2⟩
        (h2.symm ▸ hz'.2.2.2.2)).symm
    have hd_H : DifferentiableAt ℂ H (joinCoords u v) :=
      ((htrans k l).mono fun z' hz' => ⟨hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2.1.1⟩).differentiableAt
        (hOpen_z.mem_nhds hmem_z)
    have hd_em : DifferentiableAt ℂ (X.modelEmb i₀ ∘ X.regChartInv k) (H (joinCoords u v)) := by
      have hOpenM : IsOpen {w' ∈ X.regChartTarget k | X.regChartInv k w' ∈ X.modelOpen i₀} := by
        have h1 := isOpen_preimage_inter (X.regChartInv_continuousOn k)
          (X.isOpen_regChartTarget k) (X.isOpen_modelOpen i₀)
        have heq : {w' ∈ X.regChartTarget k | X.regChartInv k w' ∈ X.modelOpen i₀} =
            X.regChartInv k ⁻¹' X.modelOpen i₀ ∩ X.regChartTarget k := by ext w'; simp [and_comm]
        rwa [heq]
      have hmemM : H (joinCoords u v) ∈ {w' ∈ X.regChartTarget k |
          X.regChartInv k w' ∈ X.modelOpen i₀} := by
        simp only [H, splitCoords_joinCoords, Set.mem_ofPred_eq]
        exact ⟨X.regChartMap_mapsTo k hx'k, by rwa [X.regChart_left_inv k x' hx'k]⟩
      exact (X.regChart_model_holomorphic k i₀).differentiableAt (hOpenM.mem_nhds hmemM)
    have hd_G : DifferentiableAt ℂ G (joinCoords u v) := by
      have hd_gl : DifferentiableAt ℂ (Y.modelEmb j ∘ Y.regChartInv l) u := by
        have hOpenM : IsOpen {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} := by
          have h1 := isOpen_preimage_inter (Y.regChartInv_continuousOn l)
            (Y.isOpen_regChartTarget l) (Y.isOpen_modelOpen j)
          have heq : {u' ∈ Y.regChartTarget l | Y.regChartInv l u' ∈ Y.modelOpen j} =
              Y.regChartInv l ⁻¹' Y.modelOpen j ∩ Y.regChartTarget l := by ext u'; simp [and_comm]
          rwa [heq]
        exact (Y.regChart_model_holomorphic l j).differentiableAt (hOpenM.mem_nhds ⟨hul, hUj huU⟩)
      exact differentiableAt_prodMap (d := d) (v := v) hd_gl
    have hd_Φ₂ : DifferentiableAt ℂ Φ₂ (G (joinCoords u v)) :=
      hΦ₂diff.differentiableAt (hO₂.mem_nhds (by simpa [G, prodMap, splitCoords_joinCoords] using
        hmemVw.1.2.2))
    have hLHS_sm : pullbackForm H ((spaceFormSmulFun ρ α).chartForm k) (joinCoords u v) =
        (ρ x' : ℂ) • pullbackForm H (α.chartForm k) (joinCoords u v) := by
      have h1 := pullbackForm_smul H (fun w' => (ρ (X.regChartInv k w') : ℂ))
        (α.chartForm k) (joinCoords u v)
      have hHval : H (joinCoords u v) = X.regChartMap k x' := by
        simp only [H, splitCoords_joinCoords, x', y]
      change pullbackForm H (fun w' => (ρ (X.regChartInv k w') : ℂ) • α.chartForm k w')
        (joinCoords u v) = _
      rw [h1, hHval, X.regChart_left_inv k x' hx'k]
    have hRHS_sm : pullbackForm G ωw (joinCoords u v) =
        (ρ x' : ℂ) • pullbackForm G (pullbackForm Φ₂ αAmb) (joinCoords u v) := by
      have h1 := pullbackForm_smul G (fun z' => (ρAmb z' : ℂ)) (pullbackForm Φ₂ αAmb)
        (joinCoords u v)
      have hGval : G (joinCoords u v) = joinCoords (Y.modelEmb j y) v := by
        simp only [G, prodMap, splitCoords_joinCoords, Function.comp_apply, y]
      change pullbackForm G (fun z' => (ρAmb z' : ℂ) • pullbackForm Φ₂ αAmb z') (joinCoords u v) = _
      rw [h1, hGval, hρ_val]
    rw [hLHS_sm, hRHS_sm]
    congr 1
    have hHval : H (joinCoords u v) = X.regChartMap k x' := by
      simp only [H, splitCoords_joinCoords, x', y]
    have hα_val : α.chartForm k (H (joinCoords u v)) =
        pullbackForm (X.modelEmb i₀ ∘ X.regChartInv k) αAmb (H (joinCoords u v)) := by
      rw [hHval]
      have hmemVα : X.modelEmb i₀ (X.regChartInv k (X.regChartMap k x')) ∈ Vα := by
        rw [X.regChart_left_inv k x' hx'k]
        have hmO₂ : joinCoords (Y.modelEmb j (f.toFun x')) (ψV x') ∈ O₂ := by
          rw [hfx', hψx']; exact hmemVw.1.2.2
        rw [← hΦ₂eq x' ⟨hx'W, hx'i₀⟩ hmO₂, hfx', hψx']
        exact hmemVw.1.2.1
      exact hαAmb_eq k (X.regChartMap k x') (X.regChartMap_mapsTo k hx'k)
        (by rwa [X.regChart_left_inv k x' hx'k]) hmemVα
    rw [pullbackForm_congr Filter.EventuallyEq.rfl hα_val,
      ← pullbackForm_comp αAmb hd_em hd_H,
      pullbackForm_congr hcomp_eq (by rw [hcomp_eq.eq_of_nhds]),
      pullbackForm_comp αAmb hd_Φ₂ hd_G]

/-- Proof of the follow-up question of MO 407628: for every smooth surjective morphism
`f : X → Y` between reduced pure-dimensional complex analytic spaces, the push-forward
current `f_*[α]` of any smooth compactly supported `(m - n + r, m - n + r)`-form `α` is
represented by a form `β` with continuous coefficients. -/
private lemma smoothFiberIntegrationContinuous : SmoothFiberIntegrationContinuous := by
  intro s r d X Y f _hYirr _hfsurj hfsmooth α hα_smooth hα_compact
  classical
  rcases hα_compact with ⟨K, hK_compact, hK_supp⟩
  -- For each `x ∈ K`, choose a smooth product chart and an ambient bump `b_x` centered at `e_x x`.
  have hchart_ex : ∀ x ∈ K,
      ∃ (W : Set X.carrier) (j : Y.ModelIdx) (U : Set Y.carrier)
        (V : Set (Fin d → ℂ)) (ΩU : Set (Fin (Y.modelDim j) → ℂ))
        (ψV : X.carrier → (Fin d → ℂ)) (ψInv : Y.carrier → (Fin d → ℂ) → X.carrier)
        (bx : ContDiffBump (joinCoords (Y.modelEmb j (f.toFun x)) (ψV x))),
        IsOpen W ∧ x ∈ W ∧ IsOpen U ∧ U ⊆ Y.modelOpen j ∧ IsOpen V ∧
        IsOpen ΩU ∧ ΩU ⊆ Y.modelAmb j ∧
        Y.modelEmb j '' U = ΩU ∩ (Y.modelEmb j '' Y.modelOpen j) ∧
        (∀ x' ∈ W, f.toFun x' ∈ U ∧ ψV x' ∈ V) ∧
        (∀ y ∈ U, ∀ v ∈ V, ψInv y v ∈ W ∧ f.toFun (ψInv y v) = y ∧ ψV (ψInv y v) = v) ∧
        (∀ x' ∈ W, ψInv (f.toFun x') (ψV x') = x') ∧
        ContinuousOn ψV W ∧
        ContinuousOn (fun p : Y.carrier × (Fin d → ℂ) => ψInv p.1 p.2) (U ×ˢ V) ∧
        (∀ (i : X.ModelIdx) (x' : X.carrier), x' ∈ W → x' ∈ X.modelOpen i →
          (∃ O₁, IsOpen O₁ ∧ X.modelEmb i x' ∈ O₁ ∧ O₁ ⊆ X.modelAmb i ∧
            ∃ Φ₁ : (Fin (X.modelDim i) → ℂ) → (Fin (Y.modelDim j + d) → ℂ),
              DifferentiableOn ℂ Φ₁ O₁ ∧
              Set.MapsTo Φ₁ O₁ {z | (splitCoords z).1 ∈ Y.modelAmb j ∧ (splitCoords z).2 ∈ V} ∧
              ∀ z ∈ W ∩ X.modelOpen i, X.modelEmb i z ∈ O₁ →
                Φ₁ (X.modelEmb i z) = joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) ∧
          (∃ O₂, IsOpen O₂ ∧ joinCoords (Y.modelEmb j (f.toFun x')) (ψV x') ∈ O₂ ∧
            O₂ ⊆ {z | (splitCoords z).1 ∈ Y.modelAmb j ∧ (splitCoords z).2 ∈ V} ∧
            ∃ Φ₂ : (Fin (Y.modelDim j + d) → ℂ) → (Fin (X.modelDim i) → ℂ),
              DifferentiableOn ℂ Φ₂ O₂ ∧ Set.MapsTo Φ₂ O₂ (X.modelAmb i) ∧
              ∀ z ∈ W ∩ X.modelOpen i,
                joinCoords (Y.modelEmb j (f.toFun z)) (ψV z) ∈ O₂ →
                Φ₂ (joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) = X.modelEmb i z)) ∧
        (∀ x' ∈ W, x' ∈ X.regLocus ↔ f.toFun x' ∈ Y.regLocus) ∧
        (∀ k l : ℕ,
          DifferentiableOn ℂ
            (fun w => joinCoords (Y.regChartMap l (f.toFun (X.regChartInv k w)))
              (ψV (X.regChartInv k w)))
            {w ∈ X.regChartTarget k |
              X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} ∧
          DifferentiableOn ℂ
            (fun z => X.regChartMap k
              (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
            {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
              Y.regChartInv l (splitCoords z).1 ∈ U ∧
              ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ X.regChartOpen k}) ∧
        Metric.closedBall (joinCoords (Y.modelEmb j (f.toFun x)) (ψV x)) bx.rOut ⊆
          {z | (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V} := by
    intro x _
    rcases hfsmooth x with ⟨W, j, U, V, ψV, ψInv, hW, hxW, hU, hUj, hV, hmapW, hinvUV, hleft,
      hψVc, hψInvc, ⟨ΩU, hΩU, hΩUj, hU_eq⟩, hcompat, hreg, htrans⟩
    have hsplit_cont : Continuous (splitCoords (N := Y.modelDim j) (d := d)) :=
      (continuous_pi fun a => continuous_apply (Fin.castAdd d a)).prodMk
        (continuous_pi fun b => continuous_apply (Fin.natAdd (Y.modelDim j) b))
    have hOpenProd : IsOpen {z : Fin (Y.modelDim j + d) → ℂ |
        (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V} :=
      (hΩU.prod hV).preimage hsplit_cont
    have hmemProd : joinCoords (Y.modelEmb j (f.toFun x)) (ψV x) ∈
        {z | (splitCoords z).1 ∈ ΩU ∧ (splitCoords z).2 ∈ V} := by
      simp only [Set.mem_ofPred_eq, splitCoords_joinCoords]
      have h1 : Y.modelEmb j (f.toFun x) ∈ ΩU ∩ (Y.modelEmb j '' Y.modelOpen j) := by
        rw [← hU_eq]; exact ⟨f.toFun x, (hmapW x hxW).1, rfl⟩
      exact ⟨h1.1, (hmapW x hxW).2⟩
    rcases Metric.isOpen_iff.mp hOpenProd _ hmemProd with ⟨R, hR, hRb⟩
    let bx : ContDiffBump (joinCoords (Y.modelEmb j (f.toFun x)) (ψV x)) :=
      ⟨R / 4, R / 2, by positivity, by linarith⟩
    refine ⟨W, j, U, V, ΩU, ψV, ψInv, bx, hW, hxW, hU, hUj, hV, hΩU, hΩUj, hU_eq,
      hmapW, hinvUV, hleft, hψVc, hψInvc, hcompat, hreg, htrans, fun z hz => hRb ?_⟩
    rw [Metric.mem_ball]
    have hdist : dist z (joinCoords (Y.modelEmb j (f.toFun x)) (ψV x)) ≤ R / 2 :=
      Metric.mem_closedBall.mp hz
    linarith
  -- Extract finite subcover of `K` by the inner balls `{x' ∈ W_x | e_x x' ∈ ball (e_x x) bx.rIn}`.
  choose Wx jx Ux Vx ΩUx ψVx ψInvx bx hWx hxWx hUx hUxj hVx hΩUx hΩUxj hUxeq
    hmapWx hinvUVx hleftx hψVxc hψInvxc hcompatx hregx htransx hbxsub using hchart_ex
  let ex_map : (p : K) → X.carrier → Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ :=
    fun p z => joinCoords (Y.modelEmb (jx p.1 p.2) (f.toFun z)) (ψVx p.1 p.2 z)
  let innerOpen : K → Set X.carrier := fun p =>
    {z ∈ Wx p.1 p.2 | ex_map p z ∈ Metric.ball (ex_map p p.1) (bx p.1 p.2).rIn}
  have hinner_open : ∀ p : K, IsOpen (innerOpen p) := by
    intro p
    have hcont : ContinuousOn (ex_map p) (Wx p.1 p.2) := by
      have h1 : ContinuousOn (fun z => Y.modelEmb (jx p.1 p.2) (f.toFun z)) (Wx p.1 p.2) :=
        (Y.modelEmb_continuousOn (jx p.1 p.2)).comp f.continuous_toFun.continuousOn
          (fun z hz => hUxj p.1 p.2 (hmapWx p.1 p.2 z hz).1)
      exact (continuous_joinCoords _ _).comp_continuousOn (h1.prodMk (hψVxc p.1 p.2))
    have h1 := isOpen_preimage_inter hcont (hWx p.1 p.2)
      (Metric.isOpen_ball (x := ex_map p p.1) (ε := (bx p.1 p.2).rIn))
    have heq : innerOpen p = ex_map p ⁻¹' Metric.ball (ex_map p p.1) (bx p.1 p.2).rIn ∩
        Wx p.1 p.2 := by ext z; simp [innerOpen, and_comm]
    rwa [heq]
  have hcovK : K ⊆ ⋃ p : K, innerOpen p := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨hxWx x hx, Metric.mem_ball_self (bx x hx).rIn_pos⟩⟩
  rcases hK_compact.elim_finite_subcover innerOpen hinner_open hcovK with ⟨S, hScov⟩
  -- Define global bump functions `η p : X.carrier → ℝ`, compact supports `T p ⊆ Wx p`, and `ρ p`.
  let η : K → X.carrier → ℝ := fun p z =>
    if z ∈ Wx p.1 p.2 then (bx p.1 p.2) (ex_map p z) else 0
  let T : K → Set X.carrier := fun p =>
    {z ∈ Wx p.1 p.2 | ex_map p z ∈ Metric.closedBall (ex_map p p.1) (bx p.1 p.2).rOut}
  have hT_compact : ∀ p : K, IsCompact (T p) := by
    intro p
    let B := Metric.closedBall (ex_map p p.1) (bx p.1 p.2).rOut
    have hsplit_cont : Continuous (splitCoords (N := Y.modelDim (jx p.1 p.2)) (d := d)) :=
      (continuous_pi fun a => continuous_apply (Fin.castAdd d a)).prodMk
        (continuous_pi fun b => continuous_apply (Fin.natAdd (Y.modelDim (jx p.1 p.2)) b))
    let B1 : Set (Fin (Y.modelDim (jx p.1 p.2)) → ℂ) := (Prod.fst ∘ splitCoords) '' B
    let B2 : Set (Fin d → ℂ) := (Prod.snd ∘ splitCoords) '' B
    have hB1 : IsCompact B1 := (isCompact_closedBall _ _).image (continuous_fst.comp hsplit_cont)
    have hB2 : IsCompact B2 := (isCompact_closedBall _ _).image (continuous_snd.comp hsplit_cont)
    have hB1sub : B1 ⊆ ΩUx p.1 p.2 := by
      rintro _ ⟨z, hz, rfl⟩; exact (hbxsub p.1 p.2 hz).1
    have hB2sub : B2 ⊆ Vx p.1 p.2 := by
      rintro _ ⟨z, hz, rfl⟩; exact (hbxsub p.1 p.2 hz).2
    have hKY_p : IsCompact {y ∈ Ux p.1 p.2 | Y.modelEmb (jx p.1 p.2) y ∈ B1} :=
      isCompact_preimage_modelEmb Y (jx p.1 p.2) (hUx p.1 p.2) (hUxj p.1 p.2)
        (hΩUx p.1 p.2) (hΩUxj p.1 p.2) (hUxeq p.1 p.2) hB1 hB1sub
    have hprod_c : IsCompact ({y ∈ Ux p.1 p.2 | Y.modelEmb (jx p.1 p.2) y ∈ B1} ×ˢ B2) :=
      hKY_p.prod hB2
    have himg_c : IsCompact ((fun q : Y.carrier × (Fin d → ℂ) => ψInvx p.1 p.2 q.1 q.2) ''
        ({y ∈ Ux p.1 p.2 | Y.modelEmb (jx p.1 p.2) y ∈ B1} ×ˢ B2)) :=
      hprod_c.image_of_continuousOn
        ((hψInvxc p.1 p.2).mono (Set.prod_mono (fun _ h => h.1) hB2sub))
    -- `T p` is a closed subset of that compact image!
    have hT_sub : T p ⊆ (fun q : Y.carrier × (Fin d → ℂ) => ψInvx p.1 p.2 q.1 q.2) ''
        ({y ∈ Ux p.1 p.2 | Y.modelEmb (jx p.1 p.2) y ∈ B1} ×ˢ B2) := by
      intro z ⟨hzW, hzB⟩
      refine ⟨(f.toFun z, ψVx p.1 p.2 z), ?_, hleftx p.1 p.2 z hzW⟩
      refine ⟨⟨(hmapWx p.1 p.2 z hzW).1,
        ⟨ex_map p z, hzB, by simp [ex_map, splitCoords_joinCoords]⟩⟩,
        ⟨ex_map p z, hzB, by simp [ex_map, splitCoords_joinCoords]⟩⟩
    have hT_closed : IsClosed (T p) := by
      -- Since `himg_c` is compact in `T2Space X`, it suffices to show `T p` is closed inside `Wx p`
      -- and contained in `himg_c`: in fact `T p = himg_c ∩ {z ∈ Wx p | ex_map p z ∈ B}`!
      have hcont : ContinuousOn (ex_map p) (Wx p.1 p.2) := by
        have h1 : ContinuousOn (fun z => Y.modelEmb (jx p.1 p.2) (f.toFun z)) (Wx p.1 p.2) :=
          (Y.modelEmb_continuousOn (jx p.1 p.2)).comp f.continuous_toFun.continuousOn
            (fun z hz => hUxj p.1 p.2 (hmapWx p.1 p.2 z hz).1)
        exact (continuous_joinCoords _ _).comp_continuousOn (h1.prodMk (hψVxc p.1 p.2))
      have hopen_c := isOpen_preimage_inter hcont (hWx p.1 p.2)
        (Metric.isClosed_closedBall (x := ex_map p p.1) (ε := (bx p.1 p.2).rOut)).isOpen_compl
      have hT_eq : T p = ((fun q : Y.carrier × (Fin d → ℂ) => ψInvx p.1 p.2 q.1 q.2) ''
          ({y ∈ Ux p.1 p.2 | Y.modelEmb (jx p.1 p.2) y ∈ B1} ×ˢ B2)) \
          (ex_map p ⁻¹' Bᶜ ∩ Wx p.1 p.2) := by
        ext z
        constructor
        · intro hz; exact ⟨hT_sub hz, fun h => h.1 hz.2⟩
        · rintro ⟨hzimg, hnot⟩
          rcases hzimg with ⟨⟨y, v⟩, ⟨⟨hyU, _⟩, hvB2⟩, rfl⟩
          have hzW : ψInvx p.1 p.2 y v ∈ Wx p.1 p.2 := (hinvUVx p.1 p.2 y hyU v (hB2sub hvB2)).1
          refine ⟨hzW, ?_⟩
          by_contra hnotB
          exact hnot ⟨hnotB, hzW⟩
      rw [hT_eq]
      exact himg_c.isClosed.sdiff hopen_c
    exact himg_c.of_isClosed_subset hT_closed hT_sub
  let SsumX : X.carrier → ℝ := fun z => ∑ p ∈ S, η p z
  let ρ : K → X.carrier → ℝ := fun p z => η p z * smoothInvCutoff (SsumX z)
  have hρ_supp_T : ∀ p z, z ∉ T p → ρ p z = 0 := by
    intro p z hz
    have hη0 : η p z = 0 := by
      by_cases hzW : z ∈ Wx p.1 p.2
      · simp only [η, hzW, ite_true]
        have hnot : ex_map p z ∉ Metric.ball (ex_map p p.1) (bx p.1 p.2).rOut := fun hb =>
          hz ⟨hzW, Metric.ball_subset_closedBall hb⟩
        exact Function.notMem_support.mp (by rw [(bx p.1 p.2).support_eq]; exact hnot)
      · simp [η, hzW]
    simp [ρ, hη0]
  have hρ_sum_K : ∀ z ∈ K, ∑ p ∈ S, ρ p z = 1 := by
    intro z hz
    have hmem := hScov hz
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨p₀, hp₀S, hzW₀, hzb₀⟩
    have hη1 : η p₀ z = 1 := by
      simp only [η, hzW₀, ite_true]
      exact (bx p₀.1 p₀.2).one_of_mem_closedBall (Metric.ball_subset_closedBall hzb₀)
    have hSge : 1 ≤ SsumX z := by
      calc (1 : ℝ) = η p₀ z := hη1.symm
        _ ≤ ∑ p ∈ S, η p z := Finset.single_le_sum (f := fun p => η p z) (fun p _ => by
            dsimp only [η]; split_ifs; exact (bx p.1 p.2).nonneg; exact le_rfl) hp₀S
    have hSne : SsumX z ≠ 0 := by linarith
    simp only [ρ, smoothInvCutoff_eq_inv hSge, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hSne
  -- For each `p ∈ S`, glue a continuous compactly supported ambient form `γAmb` on `ΩUx p × Vx p`
  -- representing `ρ p • α`, and apply `singleSmoothChart_fiber_integrate`!
  have hpart : ∀ p ∈ S,
      ∃ βp : SpaceForm Y r r,
        IsContinuousForm Y βp ∧
        (∀ (φ : SpaceForm Y s s) (ψ : SpaceForm X s s),
          IsSmoothForm Y φ → HasCompactSupportForm Y φ → IsPullbackForm f φ ψ →
          (∀ k, IntegrableOn (fun w => topWedgeCoeff (Nat.add_assoc s r d).symm
              (ψ.chartForm k w) ((spaceFormSmulFun (ρ p) α).chartForm k w))
            (X.regChartMap k '' disjointPiece X.regChartOpen k) volume) ∧
          Summable (fun k => ∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
            topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w)
              ((spaceFormSmulFun (ρ p) α).chartForm k w)) ∧
          (∀ l, IntegrableOn (fun u => topWedgeCoeff rfl (φ.chartForm l u) (βp.chartForm l u))
            (Y.regChartMap l '' disjointPiece Y.regChartOpen l) volume) ∧
          Summable (fun l => ∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
            topWedgeCoeff rfl (φ.chartForm l u) (βp.chartForm l u)) ∧
          integrateTopWedge X (Nat.add_assoc s r d).symm ψ (spaceFormSmulFun (ρ p) α) =
            integrateTopWedge Y rfl φ βp) := by
    intro p hpS
    -- Compact image `Ke = ex_map p '' T p` inside the open product `Op = ΩUx p × Vx p`.
    have hsplit_cont := continuous_splitCoords (Y.modelDim (jx p.1 p.2)) d
    let Op : Set (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) :=
      {z | (splitCoords z).1 ∈ ΩUx p.1 p.2 ∧ (splitCoords z).2 ∈ Vx p.1 p.2}
    have hOp : IsOpen Op := ((hΩUx p.1 p.2).prod (hVx p.1 p.2)).preimage hsplit_cont
    have hex_cont : ContinuousOn (ex_map p) (Wx p.1 p.2) := by
      have h1 : ContinuousOn (fun z => Y.modelEmb (jx p.1 p.2) (f.toFun z)) (Wx p.1 p.2) :=
        (Y.modelEmb_continuousOn (jx p.1 p.2)).comp f.continuous_toFun.continuousOn
          (fun z hz => hUxj p.1 p.2 (hmapWx p.1 p.2 z hz).1)
      exact (continuous_joinCoords _ _).comp_continuousOn (h1.prodMk (hψVxc p.1 p.2))
    let Ke : Set (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) := ex_map p '' T p
    have hKe_compact : IsCompact Ke :=
      (hT_compact p).image_of_continuousOn (hex_cont.mono fun _ hz => hz.1)
    have hKe_sub : Ke ⊆ Op := by
      rintro _ ⟨z, hzT, rfl⟩
      exact hbxsub p.1 p.2 hzT.2
    -- Local continuous ambient representation of `ρ p • α` around every `w ∈ Ke`!
    have hloc_γ : ∀ w ∈ Ke,
        ∃ Vw, IsOpen Vw ∧ w ∈ Vw ∧ Vw ⊆ Op ∧
          ∃ ωw : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) →
              FormCoeff (Y.modelDim (jx p.1 p.2) + d) (r + d) (r + d),
            ContinuousOn ωw Vw ∧ (∀ v ∈ Vw, IsAltForm (ωw v)) ∧
            (∀ (k l : ℕ) (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
              u ∈ Y.regChartTarget l → Y.regChartInv l u ∈ Ux p.1 p.2 → v ∈ Vx p.1 p.2 →
              ψInvx p.1 p.2 (Y.regChartInv l u) v ∈ X.regChartOpen k →
              joinCoords (Y.modelEmb (jx p.1 p.2) (Y.regChartInv l u)) v ∈ Vw →
              pullbackForm
                (fun z => X.regChartMap k
                  (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
                ((spaceFormSmulFun (ρ p) α).chartForm k) (joinCoords u v) =
              pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
                ωw (joinCoords u v)) := by
      intro w hwKe
      rcases hwKe with ⟨x₀, hx₀T, rfl⟩
      have hx₀W : x₀ ∈ Wx p.1 p.2 := hx₀T.1
      rcases X.model_cover x₀ with ⟨i₀, hx₀i₀⟩
      rcases (hcompatx p.1 p.2 i₀ x₀ hx₀W hx₀i₀).2 with
        ⟨O₂, hO₂, hx₀O₂, _, Φ₂, hΦ₂diff, _, hΦ₂eq⟩
      have hη_loc : ∀ q : K,
          ∃ Oq, IsOpen Oq ∧ ex_map p x₀ ∈ Oq ∧ Oq ⊆ Op ∧
            ∃ ηq : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) → ℝ,
              ContinuousOn ηq Oq ∧
              ∀ z ∈ Wx p.1 p.2, ex_map p z ∈ Oq → ηq (ex_map p z) = η q z := fun q =>
        local_extend_bump f (Wx p.1 p.2) (jx p.1 p.2) (Ux p.1 p.2) (Vx p.1 p.2) (ΩUx p.1 p.2)
          (ψVx p.1 p.2) (ψInvx p.1 p.2) (hWx p.1 p.2) (hUx p.1 p.2) (hUxj p.1 p.2) (hVx p.1 p.2)
          (hΩUx p.1 p.2) (hmapWx p.1 p.2) (hleftx p.1 p.2) (hψInvxc p.1 p.2)
          i₀ x₀ hx₀W hx₀i₀ (hbxsub p.1 p.2 hx₀T.2) O₂ hO₂ hx₀O₂ Φ₂ hΦ₂diff hΦ₂eq
          (Wx q.1 q.2) (jx q.1 q.2) (Vx q.1 q.2) (ψVx q.1 q.2) (ex_map q q.1) (bx q.1 q.2)
          (hWx q.1 q.2) (fun x' hx'W hx'i => (hcompatx q.1 q.2 i₀ x' hx'W hx'i).1)
          (hT_compact q)
      choose Oq hOq_o hOq_mem _ ηq hηq_c hηq_eq using hη_loc
      let Oρ : Set (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) := ⋂ q ∈ S, Oq q
      let ρAmb : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) → ℝ :=
        fun z => ηq p z * smoothInvCutoff (∑ q ∈ S, ηq q z)
      have hOρ_o : IsOpen Oρ := isOpen_biInter_finset fun q _ => hOq_o q
      have hOρ_mem : ex_map p x₀ ∈ Oρ := Set.mem_iInter₂.mpr fun q _ => hOq_mem q
      have hρAmb_c : ContinuousOn ρAmb Oρ :=
        ((hηq_c p).mono (Set.biInter_subset_of_mem hpS)).mul
          (smoothInvCutoff_continuous.comp_continuousOn
            (continuousOn_finsetSum S fun q hq => (hηq_c q).mono (Set.biInter_subset_of_mem hq)))
      have hρAmb_eq : ∀ z ∈ Wx p.1 p.2, ex_map p z ∈ Oρ → ρAmb (ex_map p z) = ρ p z := by
        intro z hzW hzOρ
        simp only [ρAmb, ρ, SsumX]
        rw [hηq_eq p z hzW (Set.mem_iInter₂.mp hzOρ p hpS),
          Finset.sum_congr rfl fun q hq => hηq_eq q z hzW (Set.mem_iInter₂.mp hzOρ q hq)]
      exact local_repr_smul_form f α hα_smooth (Wx p.1 p.2) (jx p.1 p.2) (Ux p.1 p.2)
        (Vx p.1 p.2) (ΩUx p.1 p.2) (ψVx p.1 p.2) (ψInvx p.1 p.2)
        (hUx p.1 p.2) (hUxj p.1 p.2) (hVx p.1 p.2) (hΩUx p.1 p.2)
        (hmapWx p.1 p.2) (hinvUVx p.1 p.2) (hleftx p.1 p.2) (hψInvxc p.1 p.2)
        (fun k l => (htransx p.1 p.2 k l).2) i₀ x₀ hx₀W hx₀i₀ (hbxsub p.1 p.2 hx₀T.2)
        O₂ hO₂ hx₀O₂ Φ₂ hΦ₂diff hΦ₂eq (ρ p) Oρ ρAmb hOρ_o hOρ_mem hρAmb_c hρAmb_eq
    -- Glue `ωw` over compact `Ke ⊆ Op` using a finite `ContDiffBump` cover!
    have hball_γ : ∀ w ∈ Ke,
        ∃ (Vw : Set (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ))
          (ωw : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) →
            FormCoeff (Y.modelDim (jx p.1 p.2) + d) (r + d) (r + d))
          (bw : ContDiffBump w),
          IsOpen Vw ∧ Vw ⊆ Op ∧ ContinuousOn ωw Vw ∧ (∀ v ∈ Vw, IsAltForm (ωw v)) ∧
          Metric.closedBall w bw.rOut ⊆ Vw ∧
          (∀ (k l : ℕ) (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
            u ∈ Y.regChartTarget l → Y.regChartInv l u ∈ Ux p.1 p.2 → v ∈ Vx p.1 p.2 →
            ψInvx p.1 p.2 (Y.regChartInv l u) v ∈ X.regChartOpen k →
            joinCoords (Y.modelEmb (jx p.1 p.2) (Y.regChartInv l u)) v ∈ Vw →
            pullbackForm
              (fun z => X.regChartMap k
                (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
              ((spaceFormSmulFun (ρ p) α).chartForm k) (joinCoords u v) =
            pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
              ωw (joinCoords u v)) := by
      intro w hw
      rcases hloc_γ w hw with ⟨Vw, hVw, hww, hVO, ωw, hωc, hωa, hωeq⟩
      rcases Metric.isOpen_iff.mp hVw w hww with ⟨R, hR, hRb⟩
      let bw : ContDiffBump w := ⟨R / 4, R / 2, by positivity, by linarith⟩
      refine ⟨Vw, ωw, bw, hVw, hVO, hωc, hωa, fun v hv => hRb ?_, hωeq⟩
      rw [Metric.mem_ball]
      have hdist : dist v w ≤ R / 2 := Metric.mem_closedBall.mp hv
      linarith
    choose Vw ωw bw hVw_o hVw_s hωw_c hωw_a hbw_s hωw_eq using hball_γ
    have hcov_e : Ke ⊆ ⋃ q : Ke, Metric.ball q.1 (bw q.1 q.2).rIn := fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (bw w hw).rIn_pos⟩
    rcases hKe_compact.elim_finite_subcover (fun q : Ke => Metric.ball q.1 (bw q.1 q.2).rIn)
        (fun _ => Metric.isOpen_ball) hcov_e with ⟨Se, hSecov⟩
    let Ssum_e : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) → ℝ :=
      fun z => ∑ q ∈ Se, (bw q.1 q.2) z
    let ζe : Ke → (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) → ℝ :=
      fun q z => (bw q.1 q.2) z * smoothInvCutoff (Ssum_e z)
    let γAmb : (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) →
        FormCoeff (Y.modelDim (jx p.1 p.2) + d) (r + d) (r + d) :=
      fun z => ∑ q ∈ Se, (ζe q z : ℂ) • ωw q.1 q.2 z
    let Ksupp_e : Set (Fin (Y.modelDim (jx p.1 p.2) + d) → ℂ) :=
      ⋃ q ∈ Se, Metric.closedBall q.1 (bw q.1 q.2).rOut
    have hKsupp_compact : IsCompact Ksupp_e :=
      Se.isCompact_biUnion fun q _ => isCompact_closedBall _ _
    have hKsupp_sub : Ksupp_e ⊆ Op :=
      Set.iUnion₂_subset fun q _ => (hbw_s q.1 q.2).trans (hVw_s q.1 q.2)
    let KY_p : Set (Fin (Y.modelDim (jx p.1 p.2)) → ℂ) := (Prod.fst ∘ splitCoords) '' Ksupp_e
    let KV_p : Set (Fin d → ℂ) := (Prod.snd ∘ splitCoords) '' Ksupp_e
    have hKY_p : IsCompact KY_p := hKsupp_compact.image (continuous_fst.comp hsplit_cont)
    have hKV_p : IsCompact KV_p := hKsupp_compact.image (continuous_snd.comp hsplit_cont)
    have hKY_sub : KY_p ⊆ ΩUx p.1 p.2 := by
      rintro _ ⟨z, hz, rfl⟩; exact (hKsupp_sub hz).1
    have hKV_sub : KV_p ⊆ Vx p.1 p.2 := by
      rintro _ ⟨z, hz, rfl⟩; exact (hKsupp_sub hz).2
    have hγAmb_cont : Continuous γAmb := by
      refine continuous_finsetSum Se fun q _ => ?_
      refine continuous_mul_ambientForm (hVw_o q.1 q.2) (hωw_c q.1 q.2) ?_ ?_ ?_
      · exact (bw q.1 q.2).continuous.mul (smoothInvCutoff_continuous.comp
          (continuous_finsetSum Se fun q' _ => (bw q'.1 q'.2).continuous))
      · intro z hz
        have hnot : z ∉ Metric.ball q.1 (bw q.1 q.2).rOut := fun hb =>
          hz (hbw_s q.1 q.2 (Metric.ball_subset_closedBall hb))
        have hb0 : (bw q.1 q.2) z = 0 :=
          Function.notMem_support.mp (by rw [(bw q.1 q.2).support_eq]; exact hnot)
        simp [ζe, hb0]
      · refine ⟨Metric.closedBall q.1 (bw q.1 q.2).rOut, isCompact_closedBall _ _,
          hbw_s q.1 q.2, fun z hz => ?_⟩
        have hnot : z ∉ Metric.ball q.1 (bw q.1 q.2).rOut := fun hb =>
          hz (Metric.ball_subset_closedBall hb)
        have hb0 : (bw q.1 q.2) z = 0 :=
          Function.notMem_support.mp (by rw [(bw q.1 q.2).support_eq]; exact hnot)
        simp [ζe, hb0]
    have hγAmb_alt : ∀ z, IsAltForm (γAmb z) := by
      intro z
      have hterm_alt : ∀ q ∈ Se, IsAltForm ((ζe q z : ℂ) • ωw q.1 q.2 z) := by
        intro q _
        by_cases hz : z ∈ Vw q.1 q.2
        · constructor <;> intro σ I J <;>
            simp [Pi.smul_apply, smul_eq_mul, (hωw_a q.1 q.2 z hz).1, (hωw_a q.1 q.2 z hz).2] <;>
            ring
        · have hnot : z ∉ Metric.ball q.1 (bw q.1 q.2).rOut := fun hb =>
            hz (hbw_s q.1 q.2 (Metric.ball_subset_closedBall hb))
          have hb0 : (bw q.1 q.2) z = 0 :=
            Function.notMem_support.mp (by rw [(bw q.1 q.2).support_eq]; exact hnot)
          have hζ0 : ζe q z = 0 := by simp [ζe, hb0]
          rw [hζ0]; simp; exact ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
      constructor
      · intro σ I J
        simp only [γAmb, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => (hterm_alt q hq).1 σ I J
      · intro τ I J
        simp only [γAmb, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => (hterm_alt q hq).2 τ I J
    have hγAmb_supp : ∀ z, (splitCoords z).1 ∉ KY_p ∨ (splitCoords z).2 ∉ KV_p → γAmb z = 0 := by
      intro z hor
      have hzNotK : z ∉ Ksupp_e := fun hz =>
        hor.elim (fun h => h ⟨z, hz, rfl⟩) (fun h => h ⟨z, hz, rfl⟩)
      refine Finset.sum_eq_zero fun q hq => ?_
      have hnot : z ∉ Metric.ball q.1 (bw q.1 q.2).rOut := fun hb =>
        hzNotK (Set.mem_biUnion hq (Metric.ball_subset_closedBall hb))
      have hb0 : (bw q.1 q.2) z = 0 :=
        Function.notMem_support.mp (by rw [(bw q.1 q.2).support_eq]; exact hnot)
      simp [ζe, hb0]
    have hγ_supp : ∀ k w, w ∈ X.regChartTarget k → X.regChartInv k w ∉ Wx p.1 p.2 →
        (spaceFormSmulFun (ρ p) α).chartForm k w = 0 := by
      intro k w _ hnotW
      have hρ0 : ρ p (X.regChartInv k w) = 0 := hρ_supp_T p _ fun ht => hnotW ht.1
      simp [spaceFormSmulFun, hρ0]
    have hγ_repr : ∀ (k l : ℕ) (u : Fin (s + r) → ℂ) (v : Fin d → ℂ),
        u ∈ Y.regChartTarget l → Y.regChartInv l u ∈ Ux p.1 p.2 → v ∈ Vx p.1 p.2 →
        ψInvx p.1 p.2 (Y.regChartInv l u) v ∈ X.regChartOpen k →
        pullbackForm
          (fun z => X.regChartMap k
            (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
          ((spaceFormSmulFun (ρ p) α).chartForm k) (joinCoords u v) =
        pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
          γAmb (joinCoords u v) := by
      intro k l u v hul huU hvV hx'k
      set y := Y.regChartInv l u
      set x' := ψInvx p.1 p.2 y v
      set z₀ := joinCoords (Y.modelEmb (jx p.1 p.2) y) v
      have hG0 : prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l) (joinCoords u v) =
          z₀ := by simp [prodMap, splitCoords_joinCoords, z₀, y]
      have hpb_sum : pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
          γAmb (joinCoords u v) =
          ∑ q ∈ Se, (ζe q z₀ : ℂ) •
            pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
              (ωw q.1 q.2) (joinCoords u v) := by
        funext K' L'
        simp only [γAmb, pullbackForm, hG0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun I _ =>
          Finset.sum_congr rfl fun J _ => by ring
      rw [hpb_sum]
      have hterm : ∀ q ∈ Se, (ζe q z₀ : ℂ) •
          pullbackForm (prodMap (d := d) (Y.modelEmb (jx p.1 p.2) ∘ Y.regChartInv l))
            (ωw q.1 q.2) (joinCoords u v) =
          (ζe q z₀ : ℂ) • pullbackForm
            (fun z => X.regChartMap k
              (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
            ((spaceFormSmulFun (ρ p) α).chartForm k) (joinCoords u v) := by
        intro q _
        by_cases hmem : z₀ ∈ Vw q.1 q.2
        · rw [← hωw_eq q.1 q.2 k l u v hul huU hvV hx'k hmem]
        · have hnot : z₀ ∉ Metric.ball q.1 (bw q.1 q.2).rOut := fun hb =>
            hmem (hbw_s q.1 q.2 (Metric.ball_subset_closedBall hb))
          have hb0 : (bw q.1 q.2) z₀ = 0 :=
            Function.notMem_support.mp (by rw [(bw q.1 q.2).support_eq]; exact hnot)
          have hζ0 : ζe q z₀ = 0 := by simp [ζe, hb0]
          simp [hζ0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      by_cases hx'T : x' ∈ T p
      · have hz₀Ke : z₀ ∈ Ke := by
          refine ⟨x', hx'T, ?_⟩
          simp [ex_map, z₀, x', y, (hinvUVx p.1 p.2 y huU v hvV).2.1,
            (hinvUVx p.1 p.2 y huU v hvV).2.2]
        have hsum1 : ∑ q ∈ Se, ζe q z₀ = 1 := by
          have hmem := hSecov hz₀Ke
          simp only [Set.mem_iUnion] at hmem
          rcases hmem with ⟨q₀, hq₀S, hq₀b⟩
          have hb1 : (bw q₀.1 q₀.2) z₀ = 1 :=
            (bw q₀.1 q₀.2).one_of_mem_closedBall (Metric.ball_subset_closedBall hq₀b)
          have hSge : 1 ≤ Ssum_e z₀ := by
            calc (1 : ℝ) = (bw q₀.1 q₀.2) z₀ := hb1.symm
              _ ≤ ∑ q ∈ Se, (bw q.1 q.2) z₀ :=
                  Finset.single_le_sum (fun q _ => (bw q.1 q.2).nonneg) hq₀S
          have hSne : Ssum_e z₀ ≠ 0 := by linarith
          simp only [ζe, smoothInvCutoff_eq_inv hSge, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hSne
        have hsum1c : (∑ q ∈ Se, (ζe q z₀ : ℂ)) = 1 := by exact_mod_cast hsum1
        rw [hsum1c, one_smul]
      · -- When `x' ∉ T p`, `ρ p x' = 0`, so the LHS pullback is `0`, and `c • 0 = 0`!
        have hρ0 : ρ p x' = 0 := hρ_supp_T p x' hx'T
        have hLHS0 : pullbackForm
            (fun z => X.regChartMap k
              (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
            ((spaceFormSmulFun (ρ p) α).chartForm k) (joinCoords u v) = 0 := by
          have := pullbackForm_smul
            (fun z => X.regChartMap k
              (ψInvx p.1 p.2 (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
            (fun w' => (ρ p (X.regChartInv k w') : ℂ)) (α.chartForm k) (joinCoords u v)
          have h1 : (spaceFormSmulFun (ρ p) α).chartForm k =
              fun w' => (ρ p (X.regChartInv k w') : ℂ) • α.chartForm k w' := rfl
          rw [h1, this]
          rw [splitCoords_joinCoords, X.regChart_left_inv k x' hx'k, hρ0, Complex.ofReal_zero,
            zero_smul]
        rw [hLHS0, smul_zero]
    exact singleSmoothChart_fiber_integrate f (Wx p.1 p.2) (jx p.1 p.2) (Ux p.1 p.2) (Vx p.1 p.2)
      (ΩUx p.1 p.2) (ψVx p.1 p.2) (ψInvx p.1 p.2)
      (hWx p.1 p.2) (hUx p.1 p.2) (hUxj p.1 p.2) (hVx p.1 p.2) (hΩUx p.1 p.2) (hΩUxj p.1 p.2)
      (hUxeq p.1 p.2) (hmapWx p.1 p.2) (hinvUVx p.1 p.2) (hleftx p.1 p.2) (hψVxc p.1 p.2)
      (hψInvxc p.1 p.2) (hregx p.1 p.2) (htransx p.1 p.2)
      (spaceFormSmulFun (ρ p) α) γAmb KY_p KV_p hKY_p hKY_sub hKV_p hKV_sub
      hγAmb_cont hγAmb_alt hγAmb_supp hγ_supp hγ_repr
  -- Combine the finitely many `βp` (`p ∈ S`) into a single continuous `β` representing `f_*[α]`!
  choose βp hβp_cont hβp_rep using hpart
  have hcombine : ∀ A : Finset K, A ⊆ S →
      ∃ βA : SpaceForm Y r r,
        IsContinuousForm Y βA ∧
        (∀ (φ : SpaceForm Y s s) (ψ : SpaceForm X s s),
          IsSmoothForm Y φ → HasCompactSupportForm Y φ → IsPullbackForm f φ ψ →
          (∀ k, IntegrableOn (fun w => ∑ p ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
              (ψ.chartForm k w) ((spaceFormSmulFun (ρ p) α).chartForm k w))
            (X.regChartMap k '' disjointPiece X.regChartOpen k) volume) ∧
          Summable (fun k => ∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
            ∑ p ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
              (ψ.chartForm k w) ((spaceFormSmulFun (ρ p) α).chartForm k w)) ∧
          (∀ l, IntegrableOn (fun u => topWedgeCoeff rfl (φ.chartForm l u) (βA.chartForm l u))
            (Y.regChartMap l '' disjointPiece Y.regChartOpen l) volume) ∧
          Summable (fun l => ∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
            topWedgeCoeff rfl (φ.chartForm l u) (βA.chartForm l u)) ∧
          (∑' k : ℕ, ∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
            ∑ p ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
              (ψ.chartForm k w) ((spaceFormSmulFun (ρ p) α).chartForm k w)) =
          integrateTopWedge Y rfl φ βA) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨spaceFormZero Y r r, isContinuousForm_zero Y, fun φ ψ _ _ _ => ?_⟩
      simp only [Finset.sum_empty, spaceFormZero, topWedgeCoeff_zero_right, integrateTopWedge,
        integral_zero, tsum_zero]
      exact ⟨fun _ => integrableOn_zero, summable_zero, fun _ => integrableOn_zero, summable_zero,
        trivial⟩
    | @insert p A hpA ih =>
      intro hAS
      have hpS : p ∈ S := hAS (Finset.mem_insert_self p A)
      have hAsub : A ⊆ S := (Finset.subset_insert p A).trans hAS
      rcases ih hAsub with ⟨βA, hβA_c, hβA_rep⟩
      refine ⟨spaceFormAdd (βp p hpS) βA, isContinuousForm_add (hβp_cont p hpS) hβA_c,
        fun φ ψ hφs hφc hψp => ?_⟩
      rcases hβp_rep p hpS φ ψ hφs hφc hψp with ⟨hXi1, hXs1, hYi1, hYs1, heq1⟩
      rcases hβA_rep φ ψ hφs hφc hψp with ⟨hXi2, hXs2, hYi2, hYs2, heq2⟩
      have hsum_ins : ∀ k w,
          (∑ q ∈ insert p A, topWedgeCoeff (Nat.add_assoc s r d).symm
            (ψ.chartForm k w) ((spaceFormSmulFun (ρ q) α).chartForm k w)) =
          topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w)
            ((spaceFormSmulFun (ρ p) α).chartForm k w) +
          ∑ q ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
            (ψ.chartForm k w) ((spaceFormSmulFun (ρ q) α).chartForm k w) := fun k w =>
        Finset.sum_insert hpA
      have hY_ins : ∀ l u,
          topWedgeCoeff rfl (φ.chartForm l u) ((spaceFormAdd (βp p hpS) βA).chartForm l u) =
          topWedgeCoeff rfl (φ.chartForm l u) ((βp p hpS).chartForm l u) +
          topWedgeCoeff rfl (φ.chartForm l u) (βA.chartForm l u) := fun l u =>
        topWedgeCoeff_add_right rfl _ _ _
      simp_rw [hsum_ins, hY_ins]
      have hX_add : ∀ k, (∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
          topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w)
            ((spaceFormSmulFun (ρ p) α).chartForm k w) +
          ∑ q ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
            (ψ.chartForm k w) ((spaceFormSmulFun (ρ q) α).chartForm k w)) =
          (∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
            topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k w)
              ((spaceFormSmulFun (ρ p) α).chartForm k w)) +
          (∫ w in X.regChartMap k '' disjointPiece X.regChartOpen k,
            ∑ q ∈ A, topWedgeCoeff (Nat.add_assoc s r d).symm
              (ψ.chartForm k w) ((spaceFormSmulFun (ρ q) α).chartForm k w)) := fun k =>
        integral_add (hXi1 k) (hXi2 k)
      have hY_add : ∀ l, (∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
          topWedgeCoeff rfl (φ.chartForm l u) ((βp p hpS).chartForm l u) +
          topWedgeCoeff rfl (φ.chartForm l u) (βA.chartForm l u)) =
          (∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
            topWedgeCoeff rfl (φ.chartForm l u) ((βp p hpS).chartForm l u)) +
          (∫ u in Y.regChartMap l '' disjointPiece Y.regChartOpen l,
            topWedgeCoeff rfl (φ.chartForm l u) (βA.chartForm l u)) := fun l =>
        integral_add (hYi1 l) (hYi2 l)
      refine ⟨fun k => (hXi1 k).add (hXi2 k),
        by simp_rw [hX_add]; exact hXs1.add hXs2,
        fun l => (hYi1 l).add (hYi2 l),
        by simp_rw [hY_add]; exact hYs1.add hYs2, ?_⟩
      unfold integrateTopWedge at heq1 heq2 ⊢
      simp_rw [hY_ins, hX_add, hY_add]
      rw [hXs1.tsum_add hXs2, hYs1.tsum_add hYs2, heq1, heq2]
  -- Apply `hcombine S Subset.rfl` and rewrite the finite sum of `ρ p • α` back to `α`.
  rcases hcombine S Set.Subset.rfl with ⟨β, hβ_cont, hβ_rep⟩
  refine ⟨β, hβ_cont, fun φ ψ hφs hφc hψp => ?_⟩
  rcases hβ_rep φ ψ hφs hφc hψp with ⟨_, _, _, _, hEq⟩
  rw [← hEq]
  unfold integrateTopWedge
  refine tsum_congr fun k => setIntegral_congr_fun
    (measurableSet_regChartMap_disjointPiece X k) fun w hw => ?_
  rcases hw with ⟨x', hxk, rfl⟩
  have hwk : X.regChartMap k x' ∈ X.regChartTarget k := X.regChartMap_mapsTo k hxk.1
  have hinv : X.regChartInv k (X.regChartMap k x') = x' := X.regChart_left_inv k x' hxk.1
  have hsmul_wedge : ∀ p : K,
      topWedgeCoeff (Nat.add_assoc s r d).symm (ψ.chartForm k (X.regChartMap k x'))
        ((spaceFormSmulFun (ρ p) α).chartForm k (X.regChartMap k x')) =
      (ρ p x' : ℂ) * topWedgeCoeff (Nat.add_assoc s r d).symm
        (ψ.chartForm k (X.regChartMap k x')) (α.chartForm k (X.regChartMap k x')) := by
    intro p
    simp only [spaceFormSmulFun, hinv, topWedgeCoeff, wedgeForm, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
  simp_rw [hsmul_wedge, ← Finset.sum_mul]
  by_cases hx'K : x' ∈ K
  · have hsum1c : (∑ p ∈ S, (ρ p x' : ℂ)) = 1 := by exact_mod_cast hρ_sum_K x' hx'K
    rw [hsum1c, one_mul]
  · have hα0 : α.chartForm k (X.regChartMap k x') = 0 :=
      hK_supp k (X.regChartMap k x') hwk (hinv.symm ▸ hx'K)
    rw [hα0, topWedgeCoeff_zero_right, mul_zero]

end OMA_P_mo_407628

theorem OMA.solution : type_of% @OMA.S_mo_407628.main :=
  ⟨OMA_P_mo_407628.not_flatFiberIntegrationContinuous,
    OMA_P_mo_407628.smoothFiberIntegrationContinuous⟩
