import OMAStatements.S_mo_482640

open OMA.S_mo_482640
open Function Filter Set
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_482640.main := by
  intro F hF hshift hE
  obtain ⟨l, hl, hexp⟩ := hE
  let D : ℝ → ℝ := fun x => F x - 2 * x
  have hD : Continuous D := hF.sub (continuous_const.mul continuous_id)
  have hDp : Periodic D 1 := by
    intro x
    dsimp [D]
    rw [hshift]
    ring
  let b : BoundedContinuousFunction ℝ ℝ := ⟨⟨D, hD⟩, Metric.isBounded_range_iff.mp
    (hDp.isBounded_of_continuous one_ne_zero hD)⟩
  let Fc : C(ℝ, ℝ) := ⟨F, hF⟩
  let T : (BoundedContinuousFunction ℝ ℝ) → (BoundedContinuousFunction ℝ ℝ) :=
    fun g => (1 / 2 : ℝ) • (g.compContinuous Fc + b)
  have hT : ∀ (g : BoundedContinuousFunction ℝ ℝ) (x : ℝ), T g x = (g (F x) + D x) / 2 := by
    intro g x
    change (1 / 2 : ℝ) * (g (F x) + D x) = _
    ring
  have hc : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro g k
    apply (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
    intro x
    rw [hT, hT, Real.dist_eq]
    have he : (g (F x) + D x) / 2 - (k (F x) + D x) / 2 =
        (1 / 2 : ℝ) * (g (F x) - k (F x)) := by ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := k) (F x)
    rw [Real.dist_eq] at hb
    have he2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa using he2
  let d := hc.fixedPoint T
  have hd : ∀ x, d x = (d (F x) + D x) / 2 := by
    intro x
    have he := congrArg (fun g : BoundedContinuousFunction ℝ ℝ => g x) hc.fixedPoint_isFixedPt.eq
    change T d x = d x at he
    rw [hT] at he
    exact he.symm
  have hpres : ∀ g : BoundedContinuousFunction ℝ ℝ, Periodic g 1 → Periodic (T g) 1 := by
    intro g hp x
    rw [hT, hT, hDp x, hshift]
    have he : F x + 2 = F x + 1 + 1 := by ring
    rw [he, hp (F x + 1), hp (F x)]
  have hiterp : ∀ n : ℕ, Periodic (T^[n] (0 : BoundedContinuousFunction ℝ ℝ)) 1 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hpres _ ih
  have hdp : Periodic d 1 := by
    intro x
    have ha := ((BoundedContinuousFunction.lipschitz_eval_const (x + 1)).continuous.tendsto d).comp
      (hc.tendsto_iterate_fixedPoint (0 : BoundedContinuousFunction ℝ ℝ))
    have hb := ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto d).comp
      (hc.tendsto_iterate_fixedPoint (0 : BoundedContinuousFunction ℝ ℝ))
    apply tendsto_nhds_unique ha
    exact hb.congr (fun n => (hiterp n x).symm)
  let h : ℝ → ℝ := fun x => x + d x
  have hh : Continuous h := continuous_id.add d.continuous
  have hhshift : ∀ x, h (x + 1) = h x + 1 := by
    intro x
    dsimp [h]
    rw [hdp x]
    ring
  have hhF : ∀ x, h (F x) = 2 * h x := by
    intro x
    have he := hd x
    dsimp [D] at he
    dsimp [h]
    linarith
  have hb : ∀ x, |h x - x| ≤ ‖d‖ := by
    intro x
    have he : h x - x = d x := by dsimp [h]; ring
    rw [he, ← Real.norm_eq_abs]
    exact d.norm_coe_le_norm x
  have hinj : Injective h := by
    intro x y hxy
    by_contra hne
    have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hg : ∀ n : ℕ, l ^ n * |x - y| ≤ |F^[n] x - F^[n] y| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        calc
          l ^ (n + 1) * |x - y| = l * (l ^ n * |x - y|) := by rw [pow_succ]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ l)).trans
            (hexp (F^[n] x) (F^[n] y))
    have he : ∀ n : ℕ, h (F^[n] x) = h (F^[n] y) := by
      intro n
      induction n with
      | zero => exact hxy
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', hhF, hhF, ih]
    have hbd : ∀ n : ℕ, |F^[n] x - F^[n] y| ≤ 2 * ‖d‖ := by
      intro n
      have h1 := abs_le.mp (hb (F^[n] x))
      have h2 := abs_le.mp (hb (F^[n] y))
      have h3 := he n
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖d‖ / |x - y|) hl
    exact (not_lt_of_ge ((hg n).trans (hbd n))) ((div_lt_iff₀ hp).mp hn)
  have hsurj : Surjective h := by
    intro y
    have hn := norm_nonneg d
    have ha := (abs_le.mp (hb (y - ‖d‖))).2
    have hc' := (abs_le.mp (hb (y + ‖d‖))).1
    have hm : y ∈ Icc (h (y - ‖d‖)) (h (y + ‖d‖)) := ⟨by linarith, by linarith⟩
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc (by linarith : y - ‖d‖ ≤ y + ‖d‖)
      hh.continuousOn hm
    exact ⟨z, hz⟩
  have hmono : StrictMono h := by
    rcases hh.strictMono_of_inj hinj with hm | hm
    · exact hm
    · have he := hm (by norm_num : (0 : ℝ) < 0 + 1)
      rw [hhshift] at he
      linarith
  let H := (hmono.orderIsoOfSurjective h hsurj).toHomeomorph
  exact ⟨H, hhshift, hhF, ‖d‖, hb⟩
