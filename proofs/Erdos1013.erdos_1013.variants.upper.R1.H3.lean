import OMAReductions.R_Erdos1013_erdos_1013_variants_upper_R1

/-! Put L = log k, x = (2 + ε) k^2 L and n the integer part of x. For large k one has
log n ≤ log x ≤ (2 + ε/2) L and n ≥ x - 1 ≥ (2 + 3ε/4) k^2 L, so with
ρ = (2 + 3ε/4) / (2 + ε/2) > 1 one gets k^2 ρ log n ≤ n, that is
k ≤ ρ^(-1/2) (n / log n)^(1/2). The statement holds with δ = 1 - ρ^(-1/2). -/

open Real Filter

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_variants_upper_R1.H3 := by
  intro ε hε
  set ρ := (2 + 3 * ε / 4) / (2 + ε / 2) with hρ
  have hden : (0:ℝ) < 2 + ε / 2 := by positivity
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hden]
    linarith
  have hρpos : 0 < ρ := by linarith
  have hsρ1 : 1 < sqrt ρ := by
    rw [lt_sqrt (by norm_num)]
    simpa using hρ1
  have hsρpos : 0 < sqrt ρ := by positivity
  refine ⟨1 - 1 / sqrt ρ, sub_pos.2 ((div_lt_one hsρpos).2 hsρ1), ?_⟩
  intro N
  have tlog : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tlog.eventually_ge_atTop (max 1 (4 * log (2 + ε) / ε)),
    tlog.eventually (isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < ε / 4)),
    eventually_ge_atTop (N + 1), eventually_ge_atTop ⌈4 / ε⌉₊] with k h1 h2 h3 h4
  obtain ⟨L, hL⟩ : ∃ L, L = log (k:ℝ) := ⟨_, rfl⟩
  rw [← hL] at h1 h2 ⊢
  obtain ⟨hL1, hLA⟩ := max_le_iff.1 h1
  have hLpos : 0 < L := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkN : (N:ℝ) + 1 ≤ k := by exact_mod_cast h3
  have hk4 : 4 / ε ≤ (k:ℝ) := Nat.ceil_le.1 h4
  have hkpos : (0:ℝ) < k := by linarith
  have hlogL : log L ≤ ε / 4 * L := by
    simp only [id, norm_eq_abs, abs_of_pos hLpos] at h2
    exact (le_abs_self _).trans h2
  rw [div_le_iff₀ hε] at hLA
  set x := (2 + ε) * (k:ℝ) ^ 2 * L with hx
  have hk2 : (1:ℝ) ≤ (k:ℝ) ^ 2 := by nlinarith
  have hk2L : (1:ℝ) ≤ (k:ℝ) ^ 2 * L := by nlinarith
  have hxpos : 0 < x := by rw [hx]; positivity
  have hgain : 1 ≤ ε / 4 * ((k:ℝ) ^ 2 * L) := by
    have e1 : 4 / ε ≤ (k:ℝ) ^ 2 * L := by nlinarith
    rw [div_le_iff₀ hε] at e1
    linarith
  set n := ⌊x⌋₊
  have hnle : (n:ℝ) ≤ x := Nat.floor_le hxpos.le
  have hngt : x - 1 < (n:ℝ) := Nat.sub_one_lt_floor x
  have hnlow : (2 + 3 * ε / 4) * ((k:ℝ) ^ 2 * L) ≤ n := by
    rw [hx] at hngt
    nlinarith
  have hn2 : (2:ℝ) ≤ n := by nlinarith
  constructor
  · have hNn : (N:ℝ) ≤ n := by nlinarith
    exact_mod_cast hNn
  have hlogn : log n ≤ (2 + ε / 2) * L := by
    have e1 := log_le_log (by linarith : (0:ℝ) < n) hnle
    rw [hx, log_mul (by positivity) hLpos.ne', log_mul (by positivity) (by positivity),
      log_pow, ← hL] at e1
    push_cast at e1
    linarith
  have hlognpos : 0 < log n := log_pos (by linarith)
  have key : (k:ℝ) ^ 2 * ρ * log n ≤ n :=
    ((mul_le_mul_of_nonneg_left hlogn (by positivity : 0 ≤ (k:ℝ) ^ 2 * ρ)).trans_eq
      (by rw [hρ]; field_simp)).trans hnlow
  have hs := sqrt_le_sqrt key
  rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq hkpos.le] at hs
  rw [sub_sub_cancel, le_div_iff₀ (sqrt_pos.2 hlognpos), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ hsρpos]
  linarith
