-- Credit: @longvvy
import OMAReductions.R_mo_212093_R1

namespace MO212093R1H2Proof

open Filter Topology Set Complex

/-- Mean-value bound on `|(n + 1)^{-s} - (n + 2)^{-s}|` for `Re s > 0`. -/
lemma norm_nat_cpow_sub_succ_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖(((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  let b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hab : a ≤ b := Nat.cast_le.mpr (by omega)
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hs_ne : -s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re (neg_eq_zero.mp h)
    simp at hre
    linarith
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  let f' : ℝ → ℂ := fun x => (-s) * (x : ℂ) ^ (-s - 1)
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans_le hx.1
    exact (hasDerivAt_ofReal_cpow_const hx_pos.ne' hs_ne).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ‖f' x‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans_le hx.1
    have hnorm : ‖f' x‖ = ‖s‖ * x ^ (-s.re - 1) := by
      dsimp [f']
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha_pos hx.1 (by linarith)) (norm_nonneg s)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_rfl⟩
  rw [hba, mul_one, norm_sub_rev] at hmvt
  simpa [f, a, b] using hmvt

/-- Finite partial-sum summation by parts for `LSeries.term f s`. -/
lemma sum_range_LSeries_term_eq_abel {f : ℕ → ℂ} (hf0 : f 0 = 0) (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), LSeries.term f s n =
      (∑ n ∈ Finset.range M,
        (∑ k ∈ Finset.Icc 1 (n + 1), f k) *
          ((((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s)))) +
      (∑ k ∈ Finset.Icc 1 M, f k) * (((M + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hIcc : ∀ m : ℕ, Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    intro m
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  induction M with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hstep : ∑ k ∈ Finset.Icc 1 (m + 1), f k = f (m + 1) + ∑ k ∈ Finset.Icc 1 m, f k := by
        rw [hIcc m, Finset.sum_insert]
        simp
      rw [LSeries.term_def₀ hf0 s (m + 1), hstep]
      ring

/-- Discrete Abel summation identity expressing `LSeries f s` as the convergent differences series
when `|∑_{k=1}^N f k| ≤ C N^σ` and `σ < Re s`. -/
lemma LSeries_eq_tsum_abel {f : ℕ → ℂ} (hf0 : f 0 = 0) {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ)
    (hE : ∀ N : ℕ, 1 ≤ N → ‖∑ k ∈ Finset.Icc 1 N, f k‖ ≤ C * (N : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) (hsum_f : LSeriesSummable f s) :
    LSeries f s = ∑' n : ℕ,
      (∑ k ∈ Finset.Icc 1 (n + 1), f k) *
        ((((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  let E : ℕ → ℂ := fun N => ∑ k ∈ Finset.Icc 1 N, f k
  let termF : ℕ → ℂ := fun n =>
    E (n + 1) * ((((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s)))
  have hs_pos : 0 < s.re := hσ.trans hs
  have hmaj_sum : Summable (fun n : ℕ => (C * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (σ - s.re - 1)) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (σ - s.re - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hp1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (σ - s.re - 1)) :=
      (summable_nat_add_iff 1).mpr hp
    exact hp1.mul_left (C * ‖s‖)
  have hsum_F : Summable termF := by
    refine Summable.of_norm_bounded hmaj_sum (fun n => ?_)
    dsimp [termF]
    rw [norm_mul]
    have h1 := hE (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have h2 := norm_nat_cpow_sub_succ_le n hs_pos
    have hmul : ‖E (n + 1)‖ * ‖(((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
        (C * ((n + 1 : ℕ) : ℝ) ^ σ) * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine hmul.trans_eq ?_
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (σ - s.re - 1) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc
      (C * ((n + 1 : ℕ) : ℝ) ^ σ) * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1))
          = (C * ‖s‖) * (((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring
      _ = (C * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (σ - s.re - 1) := by rw [hrpow]
  have htail : Tendsto (fun M : ℕ => E M * (((M + 1 : ℕ) : ℂ) ^ (-s))) atTop (𝓝 0) := by
    have hzero_maj : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(s.re - σ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(s.re - σ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - σ)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul C
    refine squeeze_zero_norm' ?_ hzero_maj
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), Complex.neg_re]
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hle1 : ‖E M‖ ≤ C * (M : ℝ) ^ σ := hE M hM
    have hle2 : ((M + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr (Nat.le_succ M)) (by linarith)
    have hmul : ‖E M‖ * ((M + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (C * (M : ℝ) ^ σ) * (M : ℝ) ^ (-s.re) :=
      mul_le_mul hle1 hle2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg hC (Real.rpow_nonneg hM_pos.le _))
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hM_pos]
    congr 2
    ring
  have hL_lim : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), LSeries.term f s n)
      atTop (𝓝 (LSeries f s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum_f.hasSum.tendsto_sum_nat
  have hR_lim : Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, termF n) +
      E M * (((M + 1 : ℕ) : ℂ) ^ (-s))) atTop (𝓝 (∑' n : ℕ, termF n)) := by
    simpa using hsum_F.hasSum.tendsto_sum_nat.add htail
  have hR_lim' : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), LSeries.term f s n)
      atTop (𝓝 (∑' n : ℕ, termF n)) :=
    hR_lim.congr (fun M => (sum_range_LSeries_term_eq_abel hf0 s M).symm)
  exact tendsto_nhds_unique hL_lim hR_lim'

/-- Main proof of `H2`. -/
theorem prove_H2 : OMA.R_mo_212093_R1.H2 := by
  intro hHyp q _ χ hχ s₀ hs₀_gt hs₀_lt
  -- Parameters `1/2 < σ < σ₁ < s₀.re < 1` and bounded convex open domain `U` avoiding `1`
  let σ₁ : ℝ := (1 / 2 + s₀.re) / 2
  let σ : ℝ := (1 / 2 + σ₁) / 2
  have hσ₁_gt : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt : σ₁ < s₀.re := by dsimp [σ₁]; linarith
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < σ₁ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  obtain ⟨C₀, hC₀⟩ := hHyp q χ hχ σ hσ_gt
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  let δ : ℂ := if q = 1 then 1 else 0
  let f : ℕ → ℂ := fun n =>
    if n = 0 then 0 else χ n * (ArithmeticFunction.vonMangoldt n : ℂ) - δ
  have hf0 : f 0 = 0 := by simp [f]
  let E : ℕ → ℂ := fun N => ∑ k ∈ Finset.Icc 1 N, f k
  have hE_bound : ∀ N : ℕ, 1 ≤ N → ‖E N‖ ≤ C * (N : ℝ) ^ σ := by
    intro N hN
    have hEq : E N =
        (∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if q = 1 then (N : ℂ) else 0) := by
      dsimp [E, f]
      have hcongr : ∑ k ∈ Finset.Icc 1 N,
          (if k = 0 then (0 : ℂ) else χ k * (ArithmeticFunction.vonMangoldt k : ℂ) - δ) =
          ∑ k ∈ Finset.Icc 1 N, (χ k * (ArithmeticFunction.vonMangoldt k : ℂ) - δ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        rw [if_neg hk0]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      have hcard : N + 1 - 1 = N := by omega
      rw [hcard, nsmul_eq_mul]
      dsimp [δ]
      split_ifs <;> simp
    rw [hEq]
    refine (hC₀ N hN).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
  -- Construct bounded convex open domain `U` containing `s₀` and `p` (`p.re = 2 > 1`) with `1 ∉ U`
  let ε : ℝ := if 0 ≤ s₀.im then 1 else -1
  let R : ℝ := max (‖s₀‖ + 1) 4
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ 4)
  let U : Set ℂ :=
    {s : ℂ | σ₁ < s.re ∧ ‖s‖ < R ∧ 0 < 2 * ε * s.im + 1 - s.re}
  have hU_open : IsOpen U := by
    refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    exact isOpen_lt continuous_const
      (((continuous_const.mul Complex.continuous_im).add continuous_const).sub Complex.continuous_re)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hconv_σ : σ₁ = a * σ₁ + b * σ₁ := by
        calc
          σ₁ = (a + b) * σ₁ := by rw [hab, one_mul]
          _ = a * σ₁ + b * σ₁ := by ring
      rw [hconv_σ]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab
        subst hab
        simpa using hy1
      · have h1 : a * σ₁ < a * x.re := mul_lt_mul_of_pos_left hx1 ha'
        have h2 : b * σ₁ ≤ b * y.re := mul_le_mul_of_nonneg_left hy1.le hb
        linarith
    · calc
        ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * R + b * R := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp at hab
              subst hab
              simpa using hy2
            · have h1 : a * ‖x‖ < a * R := mul_lt_mul_of_pos_left hx2 ha'
              have h2 : b * ‖y‖ ≤ b * R := mul_le_mul_of_nonneg_left hy2.le hb
              linarith
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
      have hlin :
          2 * ε * (a * x.im + b * y.im) + 1 - (a * x.re + b * y.re) =
            a * (2 * ε * x.im + 1 - x.re) + b * (2 * ε * y.im + 1 - y.re) := by
        calc
          2 * ε * (a * x.im + b * y.im) + 1 - (a * x.re + b * y.re)
              = 2 * ε * (a * x.im + b * y.im) + (a + b) - (a * x.re + b * y.re) := by rw [hab]
          _ = a * (2 * ε * x.im + 1 - x.re) + b * (2 * ε * y.im + 1 - y.re) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab
        subst hab
        simpa using hy3
      · have h1 : 0 < a * (2 * ε * x.im + 1 - x.re) := mul_pos ha' hx3
        have h2 : 0 ≤ b * (2 * ε * y.im + 1 - y.re) := mul_nonneg hb hy3.le
        linarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hU_ne1 : ∀ s ∈ U, s ≠ 1 := by
    intro s hs h1
    rcases hs with ⟨_, _, hs3⟩
    rw [h1] at hs3
    simp at hs3
  have hs₀_U : s₀ ∈ U := by
    refine ⟨hσ₁_lt, ?_, ?_⟩
    · exact lt_of_lt_of_le (lt_add_one ‖s₀‖) (le_max_left _ 4)
    · have hε_im : 0 ≤ ε * s₀.im := by
        dsimp [ε]
        split_ifs with him
        · linarith
        · linarith
      linarith
  let p : ℂ := (2 : ℂ) + (ε : ℂ) * Complex.I
  have hp_re : p.re = 2 := by simp [p]
  have hp_im : p.im = ε := by simp [p]
  have hε_sq : ε * ε = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε_abs : |ε| = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hp_U : p ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_re]; linarith
    · have hnorm_p : ‖p‖ ≤ 3 := by
        calc
          ‖p‖ ≤ ‖(2 : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 2 + 1 := by simp [hε_abs]
          _ = 3 := by norm_num
      exact lt_of_le_of_lt hnorm_p (lt_of_lt_of_le (by norm_num : (3 : ℝ) < 4) (le_max_right _ 4))
    · rw [hp_re, hp_im]
      nlinarith
  -- Define the holomorphic Abel-summation continuation `F` and `G = F + δ * riemannZeta` on `U`
  let termF : ℕ → ℂ → ℂ := fun n s =>
    E (n + 1) * ((((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s)))
  let F : ℂ → ℂ := fun s => ∑' n : ℕ, termF n s
  let u : ℕ → ℝ := fun n => (C * R) * ((n + 1 : ℕ) : ℝ) ^ (σ - σ₁ - 1)
  have hu_sum : Summable u := by
    have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (σ - σ₁ - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr hp_sum).mul_left (C * R)
  have htermF_diff : ∀ n : ℕ, DifferentiableOn ℂ (termF n) U := by
    intro n
    have hd1 : Differentiable ℂ (fun s : ℂ => (((n + 1 : ℕ) : ℂ) ^ (-s))) :=
      differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    have hd2 : Differentiable ℂ (fun s : ℂ => (((n + 2 : ℕ) : ℂ) ^ (-s))) :=
      differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))))
    exact ((hd1.sub hd2).const_mul (E (n + 1))).differentiableOn
  have htermF_le : ∀ (n : ℕ) (s : ℂ), s ∈ U → ‖termF n s‖ ≤ u n := by
    intro n s hs
    rcases hs with ⟨hs_re, hs_norm, _⟩
    dsimp [termF, u]
    rw [norm_mul]
    have hs_pos : 0 < s.re := by linarith
    have h1 : ‖E (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ σ :=
      hE_bound (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have h2 : ‖(((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
        R * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1) := by
      refine (norm_nat_cpow_sub_succ_le n hs_pos).trans ?_
      have hbase1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      have hexp : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
      exact mul_le_mul hs_norm.le hexp (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR_pos.le
    have hmul : ‖E (n + 1)‖ * ‖(((n + 1 : ℕ) : ℂ) ^ (-s)) - (((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
        (C * ((n + 1 : ℕ) : ℝ) ^ σ) * (R * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1)) :=
      mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg hC_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine hmul.trans_eq ?_
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (σ - σ₁ - 1) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc
      (C * ((n + 1 : ℕ) : ℝ) ^ σ) * (R * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1))
          = (C * R) * (((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1)) := by ring
      _ = (C * R) * ((n + 1 : ℕ) : ℝ) ^ (σ - σ₁ - 1) := by rw [hrpow]
  have hF_diff : DifferentiableOn ℂ F U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum htermF_diff hU_open htermF_le
  let G : ℂ → ℂ := fun s => F s + δ * riemannZeta s
  have hzeta_diff : DifferentiableOn ℂ riemannZeta U :=
    fun s hs => (differentiableAt_riemannZeta (hU_ne1 s hs)).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U :=
    hF_diff.add (hzeta_diff.const_mul δ)
  have hL_diff : DifferentiableOn ℂ χ.LFunction U :=
    fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl (hU_ne1 s hs))).differentiableWithinAt
  have hG_anal : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hL_anal : AnalyticOnNhd ℂ χ.LFunction U := hL_diff.analyticOnNhd hU_open
  -- Prove `-deriv χ.LFunction s = G s * χ.LFunction s` for `1 < s.re`
  have hident_gt1 : ∀ s : ℂ, 1 < s.re → -deriv χ.LFunction s = G s * χ.LFunction s := by
    intro s hs
    let g₁ : ℕ → ℂ := fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
    let g₂ : ℕ → ℂ := δ • (1 : ℕ → ℂ)
    have hfg : ∀ {n : ℕ}, n ≠ 0 → f n = (g₁ - g₂) n := by
      intro n hn
      simp [f, hn, g₁, g₂]
    have hg₁_sum : LSeriesSummable g₁ s :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
    have hg₂_sum : LSeriesSummable g₂ s :=
      (LSeriesSummable_one_iff.mpr hs).smul δ
    have hf_sum : LSeriesSummable f s :=
      (LSeriesSummable_congr s hfg).mpr (hg₁_sum.sub hg₂_sum)
    have hLf_eq_F : LSeries f s = F s :=
      LSeries_eq_tsum_abel hf0 hC_nonneg hσ_pos hE_bound (by linarith : σ < s.re) hf_sum
    have hLf_lin : LSeries f s = LSeries g₁ s - δ * riemannZeta s := by
      rw [LSeries_congr hfg s, LSeries_sub hg₁_sum hg₂_sum, LSeries_smul,
        LSeries_one_eq_riemannZeta hs]
    have hG_eq : G s = LSeries g₁ s := by
      dsimp [G]
      rw [← hLf_eq_F, hLf_lin]
      ring
    have hL_eq : χ.LFunction s = LSeries (χ ·) s :=
      DirichletCharacter.LFunction_eq_LSeries χ hs
    have hL_deriv : deriv χ.LFunction s = deriv (LSeries (χ ·)) s :=
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
    have hL_ne : χ.LFunction s ≠ 0 := by
      rw [hL_eq]
      exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
    have htwist : LSeries g₁ s = -deriv χ.LFunction s / χ.LFunction s := by
      have ht := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
      rw [← hL_eq, ← hL_deriv] at ht
      exact ht
    rw [hG_eq, htwist, div_mul_cancel₀ _ hL_ne]
  -- Extend `-deriv χ.LFunction = G * χ.LFunction` across all of `U` by analytic continuation
  have hLHS_anal : AnalyticOnNhd ℂ (fun s => -deriv χ.LFunction s) U :=
    fun s hs => (hL_anal s hs).deriv.neg
  have hRHS_anal : AnalyticOnNhd ℂ (fun s => G s * χ.LFunction s) U :=
    fun s hs => (hG_anal s hs).mul (hL_anal s hs)
  have hev_p : (fun s => -deriv χ.LFunction s) =ᶠ[𝓝 p] (fun s => G s * χ.LFunction s) := by
    have hp_gt1 : 1 < p.re := by rw [hp_re]; norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp_gt1] with s hs
    exact hident_gt1 s hs
  have heq_U : EqOn (fun s => -deriv χ.LFunction s) (fun s => G s * χ.LFunction s) U :=
    hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal hU_pre hp_U hev_p
  have hev_s₀ : (-deriv χ.LFunction) =ᶠ[𝓝 s₀] (G * χ.LFunction) := by
    filter_upwards [hU_open.mem_nhds hs₀_U] with s hs
    exact heq_U hs
  -- Compare analytic vanishing orders at `s₀` to rule out `χ.LFunction s₀ = 0`
  intro hzero
  have hLp_ne : χ.LFunction p ≠ 0 := by
    have hp_gt1 : 1 < p.re := by rw [hp_re]; norm_num
    rw [DirichletCharacter.LFunction_eq_LSeries χ hp_gt1]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hp_gt1
  have hord_p : analyticOrderAt χ.LFunction p ≠ ⊤ := by
    rw [(hL_anal p hp_U).analyticOrderAt_eq_zero.mpr hLp_ne]
    exact ENat.zero_ne_top
  have hord_s₀_ne_top : analyticOrderAt χ.LFunction s₀ ≠ ⊤ :=
    hL_anal.analyticOrderAt_ne_top_of_isPreconnected hU_pre hp_U hs₀_U hord_p
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_s₀_ne_top
  have hderiv_ord : analyticOrderAt (deriv χ.LFunction) s₀ + 1 = (k : ℕ∞) := by
    have hd := (hL_anal s₀ hs₀_U).analyticOrderAt_deriv_add_one
    simpa [hzero, ← hk] using hd
  have hprod_ord : analyticOrderAt (deriv χ.LFunction) s₀ =
      analyticOrderAt G s₀ + (k : ℕ∞) := by
    rw [← analyticOrderAt_neg, analyticOrderAt_congr hev_s₀,
      analyticOrderAt_mul (hG_anal s₀ hs₀_U) (hL_anal s₀ hs₀_U), ← hk]
  have hle : (k : ℕ∞) ≤ analyticOrderAt (deriv χ.LFunction) s₀ := by
    rw [hprod_ord]
    exact le_add_self
  cases hdo : analyticOrderAt (deriv χ.LFunction) s₀ with
  | top =>
      rw [hdo] at hderiv_ord
      simp at hderiv_ord
  | coe m =>
      rw [hdo] at hderiv_ord hle
      have hm1 : m + 1 = k := by exact_mod_cast hderiv_ord
      have hkm : k ≤ m := by exact_mod_cast hle
      omega

end MO212093R1H2Proof

theorem OMA.solution : OMA.R_mo_212093_R1.H2 :=
  MO212093R1H2Proof.prove_H2
