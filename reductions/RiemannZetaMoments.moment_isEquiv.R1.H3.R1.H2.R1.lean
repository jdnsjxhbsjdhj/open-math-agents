import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1

/-! A rational ray criterion for the uniform iterated-squaring bound.

On writing T = exp (2^n * x), the j-th iterate keeps the phase x and changes n to n+j.
Only a finite set of phases is needed for any fixed tolerance. No rate of convergence
or common limiting value on the rational phases is assumed.
-/

-- Credit: @ZedingZhang

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1

open Set Filter Topology

lemma ray_tail (u : ℕ → ℝ) (c a : ℝ) (hc : 0 < c) (ha : 1 < a)
    (hu : Tendsto u atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < u n ∧ ∀ j, u (n + j) ≤ a * u n := by
  obtain ⟨b, hcb, hba⟩ := exists_between (show c < a * c by nlinarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hcb))
  filter_upwards [eventually_ge_atTop N, hu.eventually (lt_mem_nhds hc),
    (hu.const_mul a).eventually (lt_mem_nhds hba)] with n hn hp hb
  exact ⟨hp, fun j => le_of_lt ((hN (n + j) (by omega)).trans hb)⟩

lemma dyadic_band (N : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ n ≥ N, ∃ x ∈ Icc (1 : ℝ) 2, T = Real.exp (2^n * x) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2 : ℝ)^N))] with T hT hN
  have hlog : 1 ≤ Real.log T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hN
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hlog (by norm_num : (1 : ℝ) < 2)
  have hn : N ≤ n := by
    by_contra! hn
    exact hhi.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show n + 1 ≤ N by omega)).trans hN)
  have hp : 0 < (2 : ℝ)^n := by positivity
  refine ⟨n, hn, Real.log T / 2^n, ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩, ?_⟩
  · simpa using hlo
  · simpa [pow_succ, mul_comm] using hhi.le
  · rw [mul_div_cancel₀ _ hp.ne', Real.exp_log hT]

lemma finite_anchors (δ : ℝ) (hd : 0 < δ) :
    ∃ s : Finset ℚ, ∀ x ∈ Icc (1 : ℝ) 2,
      ∃ q ∈ s, (q : ℝ) ∈ Icc (1 : ℝ) 2 ∧ |x - q| < δ := by
  let U : ℚ → Set ℝ := fun q =>
    { _x : ℝ | (q : ℝ) ∈ Icc (1 : ℝ) 2 } ∩ Metric.ball (q : ℝ) δ
  have hU : ∀ q, IsOpen (U q) := fun _ => isOpen_const.inter Metric.isOpen_ball
  have hc : Icc (1 : ℝ) 2 ⊆ ⋃ q, U q := by
    intro x hx
    apply mem_iUnion.2
    rcases hx.2.lt_or_eq with hx2 | hx2
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
        (lt_min hx2 (show x < x + δ by linarith))
      rcases lt_min_iff.mp hq' with ⟨hu, hv⟩
      refine ⟨q, ⟨hx.1.trans hq.le, hu.le⟩, Metric.mem_ball.2 ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq)]
      linarith
    · subst x
      exact ⟨2, by norm_num [U, hd]⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U hU hc
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 (hs hx)
  exact ⟨q, hq, h.1, by simpa [Real.dist_eq] using Metric.mem_ball.1 h.2⟩

lemma uniform_tail (f : ℕ → ℝ → ℝ)
    (hray : ∀ q : ℚ, (q : ℝ) ∈ Icc (1 : ℝ) 2 →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => f n q) atTop (𝓝 c))
    (hloc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2,
        |x - y| < δ → f n x ≤ (1 + η) * f n y)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ j : ℕ,
      f (n + j) x ≤ (1 + ε) * f n x := by
  obtain ⟨a, ha, hpow, heps⟩ :=
    exists_pow_btwn (by decide : (3 : ℕ) ≠ 0) (show (1 : ℝ) < 1 + ε by linarith) (by linarith)
  have ha1 : 1 < a := by
    by_contra! h
    exact hpow.not_ge (pow_le_one₀ ha.le h)
  obtain ⟨δ, hd, hδ⟩ := hloc (a - 1) (by linarith)
  rw [show 1 + (a - 1) = a by ring] at hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hδ
  obtain ⟨s, hs⟩ := finite_anchors δ hd
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ q ∈ s, (q : ℝ) ∈ Icc (1 : ℝ) 2 →
      0 < f n q ∧ ∀ j, f (n + j) q ≤ a * f n q := by
    apply (eventually_all_finset s).2
    intro q _
    by_cases hq : (q : ℝ) ∈ Icc (1 : ℝ) 2
    · obtain ⟨c, hc, hlim⟩ := hray q hq
      exact (ray_tail _ c a hc ha1 hlim).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [eventually_ge_atTop N, hfin] with n hn h
  intro x hx j
  obtain ⟨q, hqs, hq, hdist⟩ := hs x hx
  obtain ⟨hp, hu⟩ := h q hqs hq
  have hlo := hN n hn q hq x hx (by rwa [abs_sub_comm])
  have hpos : 0 < f n x := pos_of_mul_pos_right (hp.trans_le hlo) ha.le
  calc
    f (n + j) x ≤ a * f (n + j) q := hN (n + j) (by omega) x hx q hq hdist
    _ ≤ a * (a * f n q) := mul_le_mul_of_nonneg_left (hu j) ha.le
    _ ≤ a * (a * (a * f n x)) := by gcongr
    _ = a^3 * f n x := by ring
    _ ≤ (1 + ε) * f n x := mul_le_mul_of_nonneg_right heps.le hpos.le

lemma pass_to_height (g : ℝ → ℝ) (p : ℕ) (ε : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ j : ℕ,
      g (Real.exp (2^(n+j) * x)) / ((2 : ℝ)^(n+j))^p ≤
        (1 + ε) * (g (Real.exp (2^n * x)) / ((2 : ℝ)^n)^p)) :
    ∀ᶠ T : ℝ in atTop, ∀ j : ℕ, g (T ^ (2 ^ j : ℕ)) ≤
      (1 + ε) * ((2 : ℝ) ^ j) ^ p * g T := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [dyadic_band N] with T hT
  obtain ⟨n, hn, x, hx, rfl⟩ := hT
  intro j
  have hiter : Real.exp (2^(n+j) * x) = Real.exp (2^n * x) ^ (2 ^ j : ℕ) := by
    rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm ((2 : ℝ)^n),
      mul_assoc]
  have hh := hN n hn x hx j
  rw [hiter, pow_add, mul_pow] at hh
  rw [div_le_iff₀ (by positivity)] at hh
  refine hh.trans_eq ?_
  field_simp

/-- Each rational phase has its own positive normalized limit. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ q : ℚ, (q : ℝ) ∈ Icc (1 : ℝ) 2 →
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n : ℕ => RiemannZetaMoments.moment k (Real.exp ((2 : ℝ)^n * q)) /
        ((2 : ℝ)^n)^(k^2)) atTop (𝓝 c)

/-- Compare only nearby phases at the same scale, with no iteration. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2,
      |x - y| < δ →
        RiemannZetaMoments.moment k (Real.exp (2^n * x)) ≤
          (1 + η) * RiemannZetaMoments.moment k (Real.exp (2^n * y))

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1.H2 := by
  intro h1 h2 k hk ε he
  apply pass_to_height (RiemannZetaMoments.moment k) (k^2) ε
  refine uniform_tail (fun n x => RiemannZetaMoments.moment k (Real.exp (2^n * x)) /
    ((2 : ℝ)^n)^(k^2)) (h1 k hk) ?_ ε he
  intro η hη
  obtain ⟨δ, hd, hloc⟩ := h2 k hk η hη
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hloc] with n hn
  intro x hx y hy hxy
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hn x hx y hy hxy) (by positivity)

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1

