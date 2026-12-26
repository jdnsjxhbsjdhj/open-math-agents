import OMAStatements.S_mo_226213

open OMA.S_mo_226213 MeasureTheory Set

namespace W226213

lemma coeff_bounds (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) (n : ℕ) :
    0 ≤ (∏ i ∈ Finset.range n, (a + i)) / (∏ i ∈ Finset.range n, (c + i)) ∧
    (∏ i ∈ Finset.range n, (a + i)) / (∏ i ∈ Finset.range n, (c + i)) ≤ 1 := by
  have h1 : 0 < ∏ i ∈ Finset.range n, (a + (i : ℝ)) :=
    Finset.prod_pos (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have h2 : 0 < ∏ i ∈ Finset.range n, (c + (i : ℝ)) :=
    Finset.prod_pos (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  refine ⟨div_nonneg h1.le h2.le, (div_le_one h2).2 ?_⟩
  exact Finset.prod_le_prod (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
    (fun i _ => by linarith)

lemma term_bound (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) (n : ℕ) (z X : ℝ) (hz : |z| ≤ X) :
    ‖(∏ i ∈ Finset.range n, (a + i)) / (∏ i ∈ Finset.range n, (c + i)) * z ^ n /
      (Nat.factorial n : ℝ)‖ ≤ X ^ n / (Nat.factorial n : ℝ) := by
  obtain ⟨h0, h1⟩ := coeff_bounds a c ha hac n
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg h0, Nat.abs_cast]
  have : (∏ i ∈ Finset.range n, (a + i)) / (∏ i ∈ Finset.range n, (c + i)) * |z| ^ n ≤ X ^ n := by
    calc _ ≤ 1 * |z| ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ X ^ n := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg z) hz n
  exact div_le_div_of_nonneg_right this (by positivity)

lemma contOn (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) (X : ℝ) :
    ContinuousOn (fun z : ℝ => kummerM a c (-z)) (Icc 0 X) := by
  simp only [kummerM]
  refine continuousOn_tsum (u := fun n => X ^ n / (Nat.factorial n : ℝ)) (fun n => ?_)
    (Real.summable_pow_div_factorial X) (fun n z hz => ?_)
  · exact ((continuous_const.mul (continuous_neg.pow n)).div_const _).continuousOn
  · apply term_bound a c ha hac n
    rw [abs_neg, abs_of_nonneg hz.1]
    exact hz.2

lemma val0 (a c : ℝ) : kummerM a c (-0) = 1 := by
  simp only [kummerM, neg_zero]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

end W226213

theorem OMA.solution : type_of% @OMA.S_mo_226213.main := by
  intro μ σ α X hμ hσ hα hX
  have hs : 0 < σ ^ 2 := lt_of_le_of_ne (sq_nonneg σ) (Ne.symm (pow_ne_zero 2 hσ))
  have hu : 0 < 2 * μ / σ ^ 2 := div_pos (by linarith) hs
  have hw : 0 < 8 * α / σ ^ 2 := div_pos (by linarith) hs
  have h8 : 0 < 8 / σ ^ 2 := div_pos (by norm_num) hs
  have e1 : 8 * α / σ ^ 2 - 4 * (2 * μ / σ ^ 2) = 8 / σ ^ 2 * (α - μ) := by ring
  obtain ⟨u, hud⟩ : ∃ u, u = 2 * μ / σ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = 8 * α / σ ^ 2 := ⟨_, rfl⟩
  have hηd : eta μ σ α = -(u - 1) / 2 + Real.sqrt ((u - 1) ^ 2 + w) / 2 := by
    simp only [eta, hud, hwd]
  rw [← hud] at hu e1
  rw [← hwd] at hw e1
  obtain ⟨η, hη⟩ : ∃ η, η = eta μ σ α := ⟨_, rfl⟩
  rw [← hη] at hηd ⊢
  rw [← hud]
  have hsq : 0 ≤ Real.sqrt ((u - 1) ^ 2 + w) := Real.sqrt_nonneg _
  -- eta > 1 iff alpha > mu
  have key : 1 < η ↔ μ < α := by
    have step : 1 < η ↔ u + 1 < Real.sqrt ((u - 1) ^ 2 + w) := by
      constructor <;> intro h <;> linarith
    rw [step, Real.lt_sqrt (by linarith)]
    constructor
    · intro h
      have : 0 < 8 / σ ^ 2 * (α - μ) := by nlinarith
      by_contra hc
      have : 8 / σ ^ 2 * (α - μ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h8.le (by linarith [not_lt.mp hc])
      linarith
    · intro h
      have : 0 < 8 / σ ^ 2 * (α - μ) := mul_pos h8 (by linarith)
      nlinarith
  have hηpos : 0 < η := by
    have : u - 1 < Real.sqrt ((u - 1) ^ 2 + w) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have hac : η ≤ 2 * η + u := by linarith
  have hg := W226213.contOn η (2 * η + u) hηpos hac X
  rw [← key]
  constructor
  · intro hI
    by_contra hle
    have hle' : η ≤ 1 := not_lt.mp hle
    have h0 : (1 : ℝ) / 2 < kummerM η (2 * η + u) (-0) := by
      rw [W226213.val0]; norm_num
    have hev := (hg 0 ⟨le_rfl, hX.le⟩).eventually (Ioi_mem_nhds h0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨δ, hδd⟩ : ∃ δ, δ = min (ε / 2) X := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδd]; exact lt_min (by linarith) hX
    have hδε : δ < ε := by rw [hδd]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδX : δ ≤ X := by rw [hδd]; exact min_le_right _ _
    have hI' : IntegrableOn (fun z : ℝ => z ^ (η - 2) * kummerM η (2 * η + u) (-z))
        (Ioo 0 δ) :=
      hI.mono_set (fun z hz => ⟨hz.1, le_trans hz.2.le hδX⟩)
    have hpow : IntegrableOn (fun z : ℝ => z ^ (η - 2)) (Ioo 0 δ) := by
      refine Integrable.mono' (hI'.const_mul 2) ?_ ?_
      · exact (measurable_id.pow_const _).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
        intro z hz
        have hp : 0 < z ^ (η - 2) := Real.rpow_pos_of_pos hz.1 _
        have hgz : (1 : ℝ) / 2 < kummerM η (2 * η + u) (-z) := by
          have := hball (y := z) (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; linarith [hz.2])
            ⟨hz.1.le, le_trans hz.2.le hδX⟩
          exact this
        rw [Real.norm_eq_abs, abs_of_pos hp]
        nlinarith
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hpow
    linarith
  · intro h1
    have hA : IntegrableOn (fun z : ℝ => z ^ (η - 2)) (Ioo 0 X) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hX).2 (by linarith)
    have hB : IntegrableOn (fun z : ℝ => z ^ (η - 2)) (Icc 0 X) :=
      (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2 hA
    exact (hB.mul_continuousOn hg isCompact_Icc).mono_set Ioc_subset_Icc_self
