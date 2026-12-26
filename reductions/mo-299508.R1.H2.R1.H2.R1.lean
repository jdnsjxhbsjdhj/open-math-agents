import OMAReductions.R_mo_299508_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2 via:
--   (1) Chebyshev prime-counting elimination of small primes p <= 2 * m^(1/k) * sqrt(log m);
--   (2) Square-spacing injectivity elimination of small cofactors n / p^2 <= m^(1/k) / log m;
--   (3) Exact emptiness of the remaining intermediate window for k = 2 and k = 3;
--   (4) Regime split of the remaining intermediate window into:
--       H1: k = 4 (Roth 1951 second-difference regime),
--       H2: k = 5 (Pandey 2024 nilmanifold equidistribution regime),
--       H3: k >= 6 (open Erdos-Granville / ABC frontier).

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1

open Filter Real Finset
open scoped Topology

/-- Intermediate prime-square multiples for `k = 4` (Roth second-difference regime). -/
def H1 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (4 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          2 * (m : ℝ) ^ ((1 : ℝ) / (4 : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
          (m : ℝ) ^ ((1 : ℝ) / (4 : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (4 : ℝ)))
    atTop (𝓝 0)

/-- Intermediate prime-square multiples for `k = 5` (Pandey 2024 regime). -/
def H2 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
          2 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
          (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)))
    atTop (𝓝 0)

/-- Intermediate prime-square multiples for `k ≥ 6` (open Erdos-Granville / ABC frontier). -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
            (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0)

lemma one_lt_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have h1 : Real.exp 1 < (m : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma floor_rpow_sq_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ^ 2 ≤ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp : (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [one_div_le_one_div hk_pos (by norm_num)]
    exact_mod_cast hk
  have hpow_le : (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hm1 hexp
  have hfloor : (⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)).trans hpow_le
  have hsq : ((⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ)) ^ 2 ≤ ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2
  have hrhs : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  rw [hrhs] at hsq
  exact_mod_cast hsq

lemma small_prime_ncard_le (m h : ℕ) (X : ℝ) :
    Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ (p : ℝ) ≤ X} ≤
      Nat.primeCounting ⌊X⌋₊ := by
  classical
  set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
    ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ (p : ℝ) ≤ X}
  set T : Set ℕ := (Nat.primesLE ⌊X⌋₊ : Set ℕ)
  let f : ℕ → ℕ := fun n =>
    if hn : n ∈ S then Classical.choose hn.2.2 else 0
  have hmaps : Set.MapsTo f S T := by
    intro n hn
    have hf : f n = Classical.choose hn.2.2 := dif_pos hn
    have hspec := Classical.choose_spec hn.2.2
    rw [hf]
    show Classical.choose hn.2.2 ∈ Nat.primesLE ⌊X⌋₊
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor hspec.2.2.2, hspec.1⟩
  have hinj : Set.InjOn f S := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hf₁ : f n₁ = Classical.choose hn₁.2.2 := dif_pos hn₁
    have hf₂ : f n₂ = Classical.choose hn₂.2.2 := dif_pos hn₂
    set p := Classical.choose hn₁.2.2
    have hp₁ := Classical.choose_spec hn₁.2.2
    have hp₂ := Classical.choose_spec hn₂.2.2
    have hp_eq : Classical.choose hn₂.2.2 = p := by rw [← hf₂, ← heq, hf₁]
    have hdvd₁ : p ^ 2 ∣ n₁ := hp₁.2.2.1
    have hdvd₂ : p ^ 2 ∣ n₂ := hp_eq ▸ hp₂.2.2.1
    have hgt : h < p ^ 2 := hp₁.2.1
    rcases le_total n₁ n₂ with hle | hle
    · have hsub_dvd : p ^ 2 ∣ n₂ - n₁ := Nat.dvd_sub hdvd₂ hdvd₁
      have hsub_lt : n₂ - n₁ < p ^ 2 := by
        have h1 : m ≤ n₁ := hn₁.1
        have h2 : n₂ ≤ m + h := hn₂.2.1
        omega
      have hzero : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
      omega
    · have hsub_dvd : p ^ 2 ∣ n₁ - n₂ := Nat.dvd_sub hdvd₁ hdvd₂
      have hsub_lt : n₁ - n₂ < p ^ 2 := by
        have h1 : m ≤ n₂ := hn₂.1
        have h2 : n₁ ≤ m + h := hn₁.2.1
        omega
      have hzero : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
      omega
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting] at hle
  exact hle

lemma small_cofactor_ncard_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (Y : ℝ) :
    Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ ((n / p ^ 2 : ℕ) : ℝ) ≤ Y} ≤
      ⌊Y⌋₊ + 1 := by
  classical
  set h := ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
  set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ ((n / p ^ 2 : ℕ) : ℝ) ≤ Y}
  set T : Set ℕ := (Finset.Icc 0 ⌊Y⌋₊ : Set ℕ)
  let f : ℕ → ℕ := fun n =>
    if hn : n ∈ S then n / (Classical.choose hn.2.2) ^ 2 else 0
  have hmaps : Set.MapsTo f S T := by
    intro n hn
    have hf : f n = n / (Classical.choose hn.2.2) ^ 2 := dif_pos hn
    have hspec := Classical.choose_spec hn.2.2
    rw [hf]
    show n / (Classical.choose hn.2.2) ^ 2 ∈ Finset.Icc 0 ⌊Y⌋₊
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Nat.le_floor hspec.2.2⟩
  have hsq_le : h ^ 2 ≤ m := floor_rpow_sq_le hk hm
  have hinj : Set.InjOn f S := by
    intro n₁ hn₁ n₂ hn₂ heq
    set p₁ := Classical.choose hn₁.2.2
    set p₂ := Classical.choose hn₂.2.2
    have hp₁ := Classical.choose_spec hn₁.2.2
    have hp₂ := Classical.choose_spec hn₂.2.2
    have hq_eq : n₁ / p₁ ^ 2 = n₂ / p₂ ^ 2 := by
      have hf₁ : f n₁ = n₁ / p₁ ^ 2 := dif_pos hn₁
      have hf₂ : f n₂ = n₂ / p₂ ^ 2 := dif_pos hn₂
      linarith
    set q := n₁ / p₁ ^ 2
    have hn₁_eq : q * p₁ ^ 2 = n₁ := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' hp₁.2.1
    have hn₂_eq : q * p₂ ^ 2 = n₂ := by
      rw [hq_eq, mul_comm]
      exact Nat.mul_div_cancel' hp₂.2.1
    have hq_pos : 1 ≤ q := by
      have hm_le : m ≤ q * p₁ ^ 2 := by rw [hn₁_eq]; exact hn₁.1
      exact Nat.pos_of_ne_zero fun hq_zero => by
        rw [hq_zero, zero_mul] at hm_le
        omega
    rcases lt_trichotomy p₁ p₂ with hlt | heqp | hgt
    · exfalso
      have hdiff_ge : q * (2 * p₁ + 1) ≤ n₂ - n₁ := by
        have hstep : p₁ ^ 2 + (2 * p₁ + 1) ≤ p₂ ^ 2 := by nlinarith
        have hmul : n₁ + q * (2 * p₁ + 1) ≤ n₂ := by
          rw [← hn₁_eq, ← hn₂_eq, ← mul_add]
          exact Nat.mul_le_mul_left q hstep
        omega
      have hdiff_le : n₂ - n₁ ≤ h := by
        have := hn₁.1
        have := hn₂.2.1
        omega
      have h2qp : 2 * q * p₁ < h := by nlinarith
      have h4m : 4 * m ≤ (2 * q * p₁) ^ 2 := by
        have hm_le : m ≤ q * p₁ ^ 2 := by rw [hn₁_eq]; exact hn₁.1
        have hq_mul : q * p₁ ^ 2 ≤ q * (q * p₁ ^ 2) := Nat.le_mul_of_pos_left _ hq_pos
        nlinarith
      have hlt_sq : (2 * q * p₁) ^ 2 < h ^ 2 := Nat.pow_lt_pow_left h2qp (by norm_num)
      omega
    · rw [← hn₁_eq, ← hn₂_eq, heqp]
    · exfalso
      have hdiff_ge : q * (2 * p₂ + 1) ≤ n₁ - n₂ := by
        have hstep : p₂ ^ 2 + (2 * p₂ + 1) ≤ p₁ ^ 2 := by nlinarith
        have hmul : n₂ + q * (2 * p₂ + 1) ≤ n₁ := by
          rw [← hn₁_eq, ← hn₂_eq, ← mul_add]
          exact Nat.mul_le_mul_left q hstep
        omega
      have hdiff_le : n₁ - n₂ ≤ h := by
        have := hn₂.1
        have := hn₁.2.1
        omega
      have h2qp : 2 * q * p₂ < h := by nlinarith
      have h4m : 4 * m ≤ (2 * q * p₂) ^ 2 := by
        have hm_le : m ≤ q * p₂ ^ 2 := by rw [hn₂_eq]; exact hn₂.1
        have hq_mul : q * p₂ ^ 2 ≤ q * (q * p₂ ^ 2) := Nat.le_mul_of_pos_left _ hq_pos
        nlinarith
      have hlt_sq : (2 * q * p₂) ^ 2 < h ^ 2 := Nat.pow_lt_pow_left h2qp (by norm_num)
      omega
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
  simpa using hle

lemma tendsto_small_prime_bound {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun m : ℕ =>
        (Nat.primeCounting ⌊2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ))⌋₊ : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have hlog_div : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
    have hreal := (isLittleO_log_rpow_atTop hexp_pos).tendsto_div_nhds_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto
      (fun m : ℕ => (4 * (k : ℝ) * Real.log 4) / Real.sqrt (Real.log (m : ℝ)))
      atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun m : ℕ => Real.sqrt (Real.log (m : ℝ))) atTop atTop :=
      (tendsto_atTop_atTop_of_monotone (fun _ _ h => Real.sqrt_le_sqrt h)
        (fun b => ⟨max b 0 ^ 2, by
          rw [Real.sqrt_sq (le_max_right b 0)]
          exact le_max_left b 0⟩)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hsqrt_top
  have hterm2 : Tendsto
      (fun m : ℕ => Real.sqrt (2 * (Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))))
      atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun m : ℕ => 2 * (Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
        atTop (𝓝 0) := by
      simpa using hlog_div.const_mul (2 : ℝ)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
  have hsum : Tendsto
      (fun m : ℕ =>
        (4 * (k : ℝ) * Real.log 4) / Real.sqrt (Real.log (m : ℝ)) +
        Real.sqrt (2 * (Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))))
      atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    set M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    set L := Real.log (m : ℝ)
    set X := 2 * M * Real.sqrt L
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hL1 : 1 < L := one_lt_log_of_three_le hm
    have hL_pos : 0 < L := by linarith
    have hM_ge1 : 1 ≤ M := Real.one_le_rpow hm1 hexp_pos.le
    have hM_pos : 0 < M := by linarith
    have hsqrtL_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1.le
    have hsqrtL_pos : 0 < Real.sqrt L := by linarith
    have hX_ge_M : M ≤ X := by nlinarith
    have hX1 : 1 < X := by nlinarith
    have hX_pos : 0 < X := by linarith
    have hpi := Chebyshev.pi_le_log4_mul_div hX1
    have hlogM : Real.log M = L / (k : ℝ) := by
      dsimp only [M, L]
      rw [Real.log_rpow hm_pos]
      ring
    have hlog_sqrtX : L / (2 * (k : ℝ)) ≤ Real.log (Real.sqrt X) := by
      rw [Real.log_sqrt hX_pos.le]
      have hlog_le : Real.log M ≤ Real.log X := Real.log_le_log hM_pos hX_ge_M
      rw [hlogM] at hlog_le
      have : L / (2 * (k : ℝ)) = (L / (k : ℝ)) / 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hlog_le (by norm_num)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hpart1 : Real.log 4 * X / Real.log (Real.sqrt X) ≤
        (4 * (k : ℝ) * Real.log 4) * M / Real.sqrt L := by
      have hdiv_le : Real.log 4 * X / Real.log (Real.sqrt X) ≤
          Real.log 4 * X / (L / (2 * (k : ℝ))) :=
        div_le_div_of_nonneg_left (mul_nonneg hlog4_nn hX_pos.le) (by positivity) hlog_sqrtX
      have hEq : Real.log 4 * X / (L / (2 * (k : ℝ))) =
          (4 * (k : ℝ) * Real.log 4) * M / Real.sqrt L := by
        dsimp only [X]
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        field_simp [hL_pos.ne', hsqrtL_pos.ne', hk_pos.ne']
        nlinarith [hsq]
      linarith
    have hpart2 : Real.sqrt X / M ≤ Real.sqrt (2 * (L / M)) := by
      have hsqrtL_le_L : Real.sqrt L ≤ L := by
        have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
        nlinarith
      have hX_le : X / M ^ 2 ≤ 2 * (L / M) := by
        dsimp only [X]
        have hrew : 2 * M * Real.sqrt L / M ^ 2 = 2 * (Real.sqrt L / M) := by
          field_simp [hM_pos.ne']
        rw [hrew]
        gcongr
      have hrew2 : Real.sqrt X / M = Real.sqrt (X / M ^ 2) := by
        rw [Real.sqrt_div hX_pos.le, Real.sqrt_sq hM_pos.le]
      rw [hrew2]
      exact Real.sqrt_le_sqrt hX_le
    have hdiv_all : (Nat.primeCounting ⌊X⌋₊ : ℝ) / M ≤
        (Real.log 4 * X / Real.log (Real.sqrt X)) / M + Real.sqrt X / M := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hpi hM_pos.le
    have hpart1_div : (Real.log 4 * X / Real.log (Real.sqrt X)) / M ≤
        (4 * (k : ℝ) * Real.log 4) / Real.sqrt L := by
      have h1 := div_le_div_of_nonneg_right hpart1 hM_pos.le
      have h2 : (4 * (k : ℝ) * Real.log 4) * M / Real.sqrt L / M =
          (4 * (k : ℝ) * Real.log 4) / Real.sqrt L := by
        field_simp [hM_pos.ne', hsqrtL_pos.ne']
      linarith
    linarith

lemma tendsto_small_cofactor_bound {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun m : ℕ =>
        ((⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have h1 : Tendsto (fun m : ℕ => 1 / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto
      (fun m : ℕ => 1 / Real.log (m : ℝ) + 1 / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    set M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    set L := Real.log (m : ℝ)
    have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_three_le hm)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
    have hfl : (⌊M / L⌋₊ : ℝ) ≤ M / L := Nat.floor_le (div_nonneg hM_pos.le hL_pos.le)
    have hcast : ((⌊M / L⌋₊ + 1 : ℕ) : ℝ) = (⌊M / L⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast, add_div]
    have hle1 : (⌊M / L⌋₊ : ℝ) / M ≤ 1 / L := by
      have := div_le_div_of_nonneg_right hfl hM_pos.le
      have hrew : M / L / M = 1 / L := by field_simp [hM_pos.ne', hL_pos.ne']
      linarith
    linarith

lemma mid_empty_of_le_three {k m : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hm : 3 ≤ m) :
    {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hn_le, p, _, hdvd, hp_gt, hq_gt⟩
  set M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  set L := Real.log (m : ℝ)
  have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_three_le hm)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hp2_gt : 4 * M ^ 2 * L < (p : ℝ) ^ 2 := by
    have h1 : (2 * M * Real.sqrt L) ^ 2 < (p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num)
    have h2 : (2 * M * Real.sqrt L) ^ 2 = 4 * M ^ 2 * L := by
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
      calc
        (2 * M * Real.sqrt L) ^ 2 = 4 * M ^ 2 * Real.sqrt L ^ 2 := by ring
        _ = 4 * M ^ 2 * L := by rw [hsq]
    linarith
  have hn_eq : ((n / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 = (n : ℝ) := by
    have hnat : n / p ^ 2 * p ^ 2 = n := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' hdvd
    exact_mod_cast hnat
  have hn_gt : 4 * M ^ 3 < (n : ℝ) := by
    have hmul : (M / L) * (4 * M ^ 2 * L) < ((n / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 :=
      mul_lt_mul'' hq_gt hp2_gt (by positivity) (by positivity)
    have hlhs : (M / L) * (4 * M ^ 2 * L) = 4 * M ^ 3 := by
      field_simp [hL_pos.ne']
    linarith
  have hM3_ge : (m : ℝ) ≤ M ^ 3 := by
    dsimp only [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hexp : (1 : ℝ) ≤ (1 : ℝ) / (k : ℝ) * (3 : ℕ) := by
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, one_div_mul_eq_div, le_div_iff₀ hk_pos, one_mul]
      exact_mod_cast hk3
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ) * (3 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hm1 hexp
  have hfloor_le : (⌊M⌋₊ : ℝ) ≤ (m : ℝ) := by
    have hM_le_m : M ≤ (m : ℝ) := by
      dsimp only [M]
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : 1 ≤ k)
      calc
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 hexp
        _ = (m : ℝ) := Real.rpow_one _
    exact (Nat.floor_le hM_pos.le).trans hM_le_m
  have hn_le_r : (n : ℝ) ≤ (m : ℝ) + (⌊M⌋₊ : ℝ) := by exact_mod_cast hn_le
  linarith

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  have hmid : Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
            (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
    by_cases hk3 : k ≤ 3
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
      rw [mid_empty_of_le_three hk hk3 hm]
      simp
    · by_cases hk4 : k = 4
      · subst hk4
        unfold H1 at h1
        simpa only [Nat.cast_ofNat] using h1
      · by_cases hk5 : k = 5
        · subst hk5
          unfold H2 at h2
          simpa only [Nat.cast_ofNat] using h2
        · exact h3 k (by omega)
  have hsum : Tendsto
      (fun m : ℕ =>
        (Nat.primeCounting ⌊2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ))⌋₊ : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) +
        ((⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
            2 * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
            (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)} : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_small_prime_bound hk).add (tendsto_small_cofactor_bound hk)).add hmid
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    set M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    set h := ⌊M⌋₊
    set Q := ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊
    set X := 2 * M * Real.sqrt (Real.log (m : ℝ))
    set Y := M / Real.log (m : ℝ)
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ Q < n / p ^ 2}
    set S1 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ (p : ℝ) ≤ X}
    set S2 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ ((n / p ^ 2 : ℕ) : ℝ) ≤ Y}
    set S3 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ X < (p : ℝ) ∧ Y < ((n / p ^ 2 : ℕ) : ℝ)}
    have hfin1 : S1.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin2 : S2.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hfin3 : S3.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hsub : S ⊆ (S1 ∪ S2) ∪ S3 := by
      intro n hn
      rcases hn with ⟨hn1, hn2, p, hp, hgt, hdvd, _⟩
      by_cases hpX : (p : ℝ) ≤ X
      · exact Or.inl (Or.inl ⟨hn1, hn2, p, hp, hgt, hdvd, hpX⟩)
      · by_cases hqY : ((n / p ^ 2 : ℕ) : ℝ) ≤ Y
        · exact Or.inl (Or.inr ⟨hn1, hn2, p, hp, hdvd, hqY⟩)
        · exact Or.inr ⟨hn1, hn2, p, hp, hdvd, lt_of_not_ge hpX, lt_of_not_ge hqY⟩
    have hcard : S.ncard ≤ S1.ncard + S2.ncard + S3.ncard := by
      have h12 := Set.ncard_le_ncard hsub ((hfin1.union hfin2).union hfin3)
      have h3 := Set.ncard_union_le (S1 ∪ S2) S3
      have h4 := Set.ncard_union_le S1 S2
      omega
    have hc1 : S1.ncard ≤ Nat.primeCounting ⌊X⌋₊ := small_prime_ncard_le m h X
    have hc2 : S2.ncard ≤ ⌊Y⌋₊ + 1 := small_cofactor_ncard_le hk (by omega : 1 ≤ m) Y
    have hcard_all : S.ncard ≤ Nat.primeCounting ⌊X⌋₊ + (⌊Y⌋₊ + 1) + S3.ncard := by omega
    have hcard_r : (S.ncard : ℝ) ≤
        (Nat.primeCounting ⌊X⌋₊ : ℝ) + ((⌊Y⌋₊ + 1 : ℕ) : ℝ) + (S3.ncard : ℝ) := by
      exact_mod_cast hcard_all
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg m) _
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hcard_r hM_nn

end OMA.R_mo_299508_R1_H2_R1_H2_R1
