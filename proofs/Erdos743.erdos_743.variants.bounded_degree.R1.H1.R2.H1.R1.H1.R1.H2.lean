import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H1_R1

/-!
# Sampling and arc-reversal budgets for the bounded-degree step

Credit: @MonMothma1ABY. This proves the parameter step of @bigdegenenergy's
reduction #366039. Choose M near δn and b near δ²n, so that the quotient
nb/M also costs only O(δn). The sampling slack δ²n/2 gives exponential decay.
-/

open Filter Real

private lemma sampling_bound {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) * 2 *
        exp (-(ε*n)^2 / ((n : ℝ) / 2)) < 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) (2*ε^2)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1]
    with n h hn
  change (n:ℝ)^((3:ℕ):ℝ) * exp (-(2*ε^2)*n) < 1/8 at h
  rw [Real.rpow_natCast] at h
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hp.le
  have h3 := mul_le_mul_of_nonneg_right h2 hp.le
  have bound : ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) * 2 ≤ 8*(n:ℝ)^3 := by
    push_cast
    linarith only [h2,h3]
  rw [show -(ε*n)^2 / ((n:ℝ)/2) = -(2*ε^2)*n by field_simp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (exp_pos _).le) (by linarith only [h])

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro μ hμ _ p hp hp'
  let δ := min 1 (min ((1-p)*p^2/100) (p^2*μ^2/100))
  have hδ : 0<δ := by
    have : 0<1-p := by linarith
    unfold δ
    positivity
  have hd : δ ≤ 1 := min_le_left _ _
  have ha : δ ≤ (1-p)*p^2/100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hb : δ ≤ p^2*μ^2/100 := le_trans (min_le_right _ _) (min_le_right _ _)
  have he : 0<δ^2/2 := by positivity
  refine ⟨δ^2/2,he,?_⟩
  filter_upwards [sampling_bound he,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ^2))]
    with n sample hn
  have hn1 : 1≤δ^2*(n:ℝ) := (div_le_iff₀' (by positivity : 0<δ^2)).mp hn
  have pos : 0<(n:ℝ) := lt_of_lt_of_le (by positivity : 0<1/δ^2) hn
  have scale : δ^2*(n:ℝ) ≤ δ*n :=
    mul_le_mul_of_nonneg_right (by nlinarith) pos.le
  let M := ⌈δ*(n:ℝ)⌉₊
  let b := ⌈δ^2*(n:ℝ)⌉₊
  have mp : 0<M := Nat.ceil_pos.mpr (by positivity)
  have ml : δ*n ≤ (M:ℝ) := Nat.le_ceil _
  have mu : (M:ℝ) ≤ 2*δ*n := by
    have hm : (M:ℝ)<δ*n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have bl : δ^2*n ≤ (b:ℝ) := Nat.le_ceil _
  have bu : (b:ℝ) ≤ 2*δ^2*n := by
    have hm : (b:ℝ)<δ^2*n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ub : ((n*b/M : ℕ):ℝ) ≤ 2*δ*n := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_mul]
    apply (div_le_iff₀ (by positivity : 0<(M:ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_left bu pos.le,
      mul_le_mul_of_nonneg_left ml (by positivity : 0≤2*δ*n)]
  refine ⟨b,M,δ^2/2*n,mp,by positivity,sample,by linarith only [bl],?_,?_⟩
  · push_cast
    linarith only [mu,bu,scale,ub,mul_le_mul_of_nonneg_right ha pos.le,mul_pos hδ pos]
  · push_cast
    linarith only [mu,bu,scale,mul_le_mul_of_nonneg_right hb pos.le,mul_pos hδ pos]
