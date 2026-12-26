import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1

-- Step mo-485458.R1.H3.R1.H3.R1.H1.R1.H4
-- Credit: @qwe75983

/-!
Write X for the count of events occurring. Expanding X² gives the pair sum,
including the diagonal and repeated events. Integrate the elementary inequality
2t (W-X) 1_S ≤ (W-X)² + t² at t = εW. No independence is needed.
-/

open MeasureTheory

private theorem secondMoment {Ω ι : Type} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ι → Set Ω) (ε : ℝ) (he : 0 < ε) :
    let W := ∑ i, μ.real (C i ∩ Set.univ)
    (∑ i, ∑ j, μ.real (C i ∩ C j)) - W ^ 2 ≤ (ε * W) ^ 2 →
    ∀ S : Set Ω, (μ.real S - ε) * W ≤ ∑ i, μ.real (C i ∩ S) := by
  classical
  intro W hv S
  have hw : 0 ≤ W := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  rcases hw.eq_or_lt with hw | hw
  · rw [← hw, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  let Y := fun T : Set Ω => T.indicator (1 : Ω → ℝ)
  let X := fun x => ∑ i, Y (C i) x
  have hY (T : Set Ω) : (∫ x, Y T x ∂μ) = μ.real T :=
    integral_indicator_one (Set.toFinite T).measurableSet
  have hXS (T : Set Ω) : (∫ x, X x * Y T x ∂μ) = ∑ i, μ.real (C i ∩ T) := by
    simp only [X, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => Integrable.of_finite)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hY]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hi : x ∈ C i <;> by_cases ht : x ∈ T <;> simp [Y, hi, ht]
  have hX : (∫ x, X x ∂μ) = W := by
    simpa only [Y, Set.indicator_univ, Pi.one_apply, mul_one] using hXS Set.univ
  have hXX : (∫ x, X x * X x ∂μ) = ∑ i, ∑ j, μ.real (C i ∩ C j) := by
    calc
      _ = ∫ x, ∑ j, X x * Y (C j) x ∂μ := by simp only [← Finset.mul_sum, X]
      _ = ∑ j, ∑ i, μ.real (C i ∩ C j) := by
        rw [integral_finsetSum _ (fun j _ => Integrable.of_finite)]
        exact Finset.sum_congr rfl fun j _ => hXS (C j)
      _ = _ := Finset.sum_comm
  let t := ε * W
  have ht : 0 < t := mul_pos he hw
  have hi : (∫ x, 2 * t * (W * Y S x - X x * Y S x) ∂μ) ≤
      ∫ x, X x * X x - 2 * W * X x + (W ^ 2 + t ^ 2) ∂μ := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
    by_cases hs : x ∈ S
    · simp only [Y, Set.indicator_of_mem hs, Pi.one_apply, mul_one]
      nlinarith only [sq_nonneg (W - X x - t)]
    · simp only [Y, Set.indicator_of_notMem hs, mul_zero, sub_zero]
      nlinarith only [sq_nonneg (X x - W), sq_nonneg t]
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, hY, hXS, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, hXX, integral_const_mul,
    hX, integral_const, probReal_univ, one_smul] at hi
  apply le_of_mul_le_mul_left _ ht
  dsimp [t] at hi ⊢
  linarith only [hv, hi]

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1.H4 := by
  classical
  intro n K p F ε he
  let : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    rw [← Set.preimage_image_eq {G} SimpleGraph.edgeSet_injective, Set.image_singleton]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton G.edgeSet)
  exact secondMoment (SimpleGraph.binomialRandom (Fin n) p)
    (fun f : Fin F.1.val ↪ Fin n => Set.Ici (F.2.map f)) ε he
