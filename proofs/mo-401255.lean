import OMAStatements.S_mo_401255

open Filter Topology

namespace O263R

theorem contr (G δ : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hG : ∀ k, 0 ≤ G k)
    (h : ∀ k, G (k + 1) ≤ ρ * G k + δ k) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto G atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1 : 0 < η * (1 - ρ) / 2 := by
    have : 0 < 1 - ρ := by linarith
    positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hδ) _ h1
  have hstep : ∀ j, G (K + j) ≤ ρ ^ j * G K + η / 2 := by
    intro j
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      have hd : δ (K + j) ≤ η * (1 - ρ) / 2 := by
        have := hK (K + j) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have e1 : G (K + (j + 1)) ≤ ρ * G (K + j) + δ (K + j) := h (K + j)
      have e2 := mul_le_mul_of_nonneg_left ih hρ0
      have e3 : ρ * (ρ ^ j * G K + η / 2) + η * (1 - ρ) / 2 = ρ ^ (j + 1) * G K + η / 2 := by
        ring
      linarith
  have hpow : Tendsto (fun j => ρ ^ j * G K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (G K)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hpow) (η / 2) (by linarith)
  refine ⟨K + J, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = K + j := ⟨n - K, by omega⟩
  have a1 := hstep j
  have a2 := hJ j (by omega)
  rw [Real.dist_eq, sub_zero] at a2 ⊢
  rw [abs_of_nonneg (hG _)]
  have := (le_abs_self (ρ ^ j * G K)).trans_lt a2
  linarith

theorem iden (x a b a' b' α L : ℝ) (hx : x ≠ 0) (hL : L ≠ 0) (hy : a + b / x ≠ 0) :
    (a' + b' / (a + b / x)) - L =
      ((a' - α) + (b' - (L ^ 2 - α * L)) / (a + b / x))
        - (L ^ 2 - α * L) / ((a + b / x) * L) * ((a - α) + (b - (L ^ 2 - α * L)) / x)
        + (L ^ 2 - α * L) ^ 2 / ((a + b / x) * x * L ^ 2) * (x - L) := by
  have e : a + b / x = (x * a + b) / x := by field_simp
  have hy' : x * a + b ≠ 0 := by
    intro h
    apply hy
    rw [e, h, zero_div]
  rw [e]
  field_simp
  ring

theorem bound (x y L a b a' b' α β c θ : ℝ) (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (hL : 0 < L) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hyx : y * x = a * x + b) (ha : 0 < a)
    (hθ : β ^ 2 ≤ θ * L ^ 2 * b)
    (hid : (a' + b' / y) - L = ((a' - α) + (b' - β) / y) - β / (y * L) * ((a - α) + (b - β) / x)
        + β ^ 2 / (y * x * L ^ 2) * (x - L)) :
    |(a' + b' / y) - L| ≤ θ * |x - L| +
      (|a' - α| + |b' - β| / c + β / (c * L) * (|a - α| + |b - β| / c)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  rw [hid]
  have t1 : |(a' - α) + (b' - β) / y| ≤ |a' - α| + |b' - β| / c := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hy0]
    have := div_le_div_of_nonneg_left (abs_nonneg (b' - β)) hc hy
    linarith
  have t2 : |(a - α) + (b - β) / x| ≤ |a - α| + |b - β| / c := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hx0]
    have := div_le_div_of_nonneg_left (abs_nonneg (b - β)) hc hx
    linarith
  have t3 : |β / (y * L)| ≤ β / (c * L) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hβ (by positivity) (by nlinarith)
  have t4 : |β ^ 2 / (y * x * L ^ 2)| ≤ θ := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hb : b ≤ y * x := by rw [hyx]; nlinarith [mul_pos ha hx0]
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ θ * L ^ 2)
    nlinarith
  set A := (a' - α) + (b' - β) / y
  set B := β / (y * L)
  set C := (a - α) + (b - β) / x
  set E := β ^ 2 / (y * x * L ^ 2)
  have s1 : |A - B * C + E * (x - L)| ≤ |A| + |B| * |C| + |E| * |x - L| := by
    have e : A - B * C + E * (x - L) = A + -(B * C) + E * (x - L) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul E]
    have := abs_add_le A (-(B * C))
    rw [abs_neg, abs_mul] at this
    linarith
  have s2 : |B| * |C| ≤ β / (c * L) * (|a - α| + |b - β| / c) :=
    mul_le_mul t3 t2 (abs_nonneg _) (by positivity)
  have s3 : |E| * |x - L| ≤ θ * |x - L| := mul_le_mul_of_nonneg_right t4 (abs_nonneg _)
  linarith

end O263R

theorem OMA.solution : type_of% @OMA.S_mo_401255.main := by
  intro a b u α β hα hβ ha hb hab hu0 hu1 hrec
  have hpos : ∀ n, 0 < u n ∧ 0 < u (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hu0, hu1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n]
      have := mul_pos (hab n).1 ih.2
      have := mul_nonneg (hab n).2 ih.1.le
      linarith
  have up : ∀ n, 0 < u n := fun n => (hpos n).1
  set r : ℕ → ℝ := fun n => u (n + 1) / u n with hr
  have rpos : ∀ n, 0 < r n := fun n => div_pos (up _) (up _)
  have rrec : ∀ n, r (n + 1) = a n + b n / r n := by
    intro n
    simp only [hr]
    rw [hrec n]
    have := (up n).ne'
    have := (up (n + 1)).ne'
    field_simp
  set D := Real.sqrt (α ^ 2 + 4 * β) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = α ^ 2 + 4 * β := Real.sq_sqrt (by positivity)
  set L := (α + D) / 2 with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  have hLeq : L ^ 2 - α * L = β := by rw [hL]; nlinarith [hDsq]
  have hβL : β < L ^ 2 := by nlinarith
  -- contraction factor
  set θ : ℝ := (1 + β / L ^ 2) / 2 with hθ
  have hβL2 : β / L ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hβL
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθgt : β / L ^ 2 < θ := by rw [hθ]; linarith
  set ρ := Real.sqrt θ with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = θ := Real.sq_sqrt hθ0
  have hρ1 : ρ < 1 := by nlinarith
  -- eventual bounds
  have evb : ∀ᶠ n in atTop, β ^ 2 ≤ θ * L ^ 2 * b n := by
    rcases hβ.eq_or_lt with h0 | h0
    · refine Eventually.of_forall (fun n => ?_)
      rw [← h0]
      have := mul_nonneg (mul_nonneg hθ0 (sq_nonneg L)) (hab n).2
      simpa using this
    · have hlt : β ^ 2 / (θ * L ^ 2) < β := by
        rw [div_lt_iff₀ (by positivity)]
        have : β < θ * L ^ 2 := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < L ^ 2)).1 hθgt
          linarith
        nlinarith
      filter_upwards [hb.eventually (Ioi_mem_nhds hlt)] with n hn
      have hn' : β ^ 2 / (θ * L ^ 2) < b n := hn
      rw [div_lt_iff₀ (by positivity)] at hn'
      linarith
  have eva : ∀ᶠ n in atTop, α / 2 < a n := ha.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evb.and eva)
  set c := α / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have rlow : ∀ n, N ≤ n → c ≤ r (n + 1) := by
    intro n hn
    rw [rrec n]
    have := div_nonneg (hab n).2 (rpos n).le
    have := (hN n hn).2
    linarith
  set e : ℕ → ℝ := fun n => |r n - L| with he
  set ε : ℕ → ℝ := fun n => |a (n + 1) - α| + |b (n + 1) - β| / c +
      β / (c * L) * (|a n - α| + |b n - β| / c) with hε
  have ε0 : ∀ n, 0 ≤ ε n := fun n => by simp only [hε]; positivity
  have key : ∀ n, N + 1 ≤ n → e (n + 2) ≤ θ * e n + ε n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hx : c ≤ r (m + 1) := rlow m (by omega)
    have hy : c ≤ r (m + 1 + 1) := rlow (m + 1) (by omega)
    have hid := O263R.iden (r (m + 1)) (a (m + 1)) (b (m + 1)) (a (m + 1 + 1)) (b (m + 1 + 1)) α L
      (rpos _).ne' hLpos.ne' (by rw [← rrec (m + 1)]; exact (rpos _).ne')
    rw [hLeq, ← rrec (m + 1)] at hid
    have hyx : r (m + 1 + 1) * r (m + 1) = a (m + 1) * r (m + 1) + b (m + 1) := by
      rw [rrec (m + 1)]
      have := (rpos (m + 1)).ne'
      field_simp
    have hb2 := O263R.bound (r (m + 1)) (r (m + 1 + 1)) L (a (m + 1)) (b (m + 1))
      (a (m + 1 + 1)) (b (m + 1 + 1)) α β c θ hc0 hx hy hLpos hβ hθ0 hyx (hab _).1
      (hN (m + 1) (by omega)).1 hid
    rw [← rrec (m + 1 + 1)] at hb2
    exact hb2
  -- weighted one-step contraction
  set N1 := N + 1 with hN1
  set G : ℕ → ℝ := fun k => e (k + N1 + 1) + ρ * e (k + N1) with hG
  have G0 : ∀ k, 0 ≤ G k := fun k => by simp only [hG, he]; positivity
  have Gstep : ∀ k, G (k + 1) ≤ ρ * G k + ε (k + N1) := by
    intro k
    have := key (k + N1) (by omega)
    simp only [hG]
    have e1 : k + 1 + N1 + 1 = k + N1 + 2 := by omega
    have e2 : k + 1 + N1 = k + N1 + 1 := by omega
    rw [e1, e2]
    rw [← hρsq] at this
    nlinarith
  have ha0 : Tendsto (fun n => |a n - α|) atTop (𝓝 0) := by
    simpa using (ha.sub_const α).abs
  have hb0 : Tendsto (fun n => |b n - β|) atTop (𝓝 0) := by
    simpa using (hb.sub_const β).abs
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have ha1 := ha0.comp (tendsto_add_atTop_nat 1)
    have hb1 := hb0.comp (tendsto_add_atTop_nat 1)
    have := (ha1.add (hb1.div_const c)).add ((ha0.add (hb0.div_const c)).const_mul (β / (c * L)))
    simpa [hε, Function.comp_def] using this
  have hεs : Tendsto (fun k => ε (k + N1)) atTop (𝓝 0) := hεt.comp (tendsto_add_atTop_nat N1)
  have Gt := O263R.contr G (fun k => ε (k + N1)) ρ hρ0 hρ1 G0 Gstep hεs
  have et1 : Tendsto (fun k => e (k + (N1 + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) Gt
    simp only [hG, he]
    have := mul_nonneg hρ0 (abs_nonneg (r (k + N1) - L))
    show |r (k + N1 + 1) - L| ≤ |r (k + N1 + 1) - L| + ρ * |r (k + N1) - L|
    linarith
  have et : Tendsto e atTop (𝓝 0) := (tendsto_add_atTop_iff_nat (N1 + 1)).1 et1
  have hratio : Tendsto r atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs, he] using et
  refine ⟨hratio, ?_⟩
  have hlog : Tendsto (fun n => Real.log (r n)) atTop (𝓝 (Real.log L)) := hratio.log hLpos.ne'
  have hces := hlog.cesaro
  have hsum : ∀ n, ∑ i ∈ Finset.range n, Real.log (r i) = Real.log (u n) - Real.log (u 0) := by
    intro n
    have : ∀ i, Real.log (r i) = Real.log (u (i + 1)) - Real.log (u i) :=
      fun i => Real.log_div (up _).ne' (up _).ne'
    simp_rw [this]
    exact Finset.sum_range_sub (fun i => Real.log (u i)) n
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (u 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (u 0))
  have h2 : Tendsto (fun n : ℕ => Real.log (u n) * ((1 : ℝ) / n)) atTop (𝓝 (Real.log L)) := by
    have := hces.add h0
    simp only [add_zero] at this
    refine this.congr (fun n => ?_)
    rw [hsum n]
    ring
  have h3 := (Real.continuous_exp.tendsto _).comp h2
  rw [Real.exp_log hLpos] at h3
  refine h3.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (up n)]
