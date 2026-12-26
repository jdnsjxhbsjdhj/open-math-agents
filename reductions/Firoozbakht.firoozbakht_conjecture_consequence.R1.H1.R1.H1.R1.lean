import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1

open Real Chebyshev

-- The finite range uses overlapping bounds from the two ends of each cell.
def H1 : Prop := ∀ n : ℕ, n < 1250000 →
  let a : ℝ := 90000000 + 128 * n
  let b := a + 128
  b - a / log b ^ 3 ≤ theta a ∧ theta b ≤ a + a / log b ^ 3

-- Büthe, An analytic method for bounding psi, Theorem 2(b,c).
def H2 : Prop := ∀ x : ℝ, 250000000 ≤ x → x ≤ 10 ^ 19 →
  |theta x - x| ≤ (195 / 100 : ℝ) * sqrt x

-- Dusart, Explicit estimates of some functions over primes, Table 1 and tail estimate.
def H3 : Prop := ∀ x : ℝ, 10 ^ 19 ≤ x →
  |psi x - x| ≤ x / (2 * log x ^ 3)

-- The explicit Mathlib prime-power error fits into the other half of the allowance.
def H4 : Prop := ∀ x : ℝ, 10 ^ 19 ≤ x →
  2 * sqrt x * log x ≤ x / (2 * log x ^ 3)

theorem log_lower {x : ℝ} (hx : 90000000 ≤ x) : 8 ≤ log x := by
  apply (le_log_iff_exp_le (by linarith)).mpr
  have he : exp 8 = exp 1 ^ 8 := by simpa using exp_nat_mul 1 8
  rw [he]
  have e : exp 1 ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)
  exact (pow_le_pow_left₀ (exp_nonneg 1) e 8).trans ((by norm_num : (3 : ℝ)^8 ≤ 90000000).trans hx)

-- Once log a is at least twice the degree, the square root grows faster.
theorem log_pow_le_sqrt {a x c : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hax : a ≤ x) (hlog : 2 * (k : ℝ) ≤ log a) (hc : 0 ≤ c)
    (hbase : c * log a ^ k ≤ sqrt a) : c * log x ^ k ≤ sqrt x := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have haLog : 0 ≤ log a := by linarith
  have hlogax := log_le_log ha hax
  let d := (log x - log a) / (2 * (k : ℝ))
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hlogax) (by positivity)
  have hscale : (2 * (k : ℝ)) * d = log x - log a := by
    dsimp only [d]
    field_simp [hkR.ne']
  have hstep : log x ≤ log a * (d + 1) := by
    linarith only [hscale, mul_le_mul_of_nonneg_right hlog hd]
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_left (add_one_le_exp d) haLog)
  have hpow := pow_le_pow_left₀ (haLog.trans hlogax) hstep' k
  have heq : exp d ^ k * sqrt a = sqrt x := by
    rw [← exp_nat_mul, sqrt_eq_rpow, sqrt_eq_rpow, rpow_def_of_pos ha,
      rpow_def_of_pos (ha.trans_le hax), ← exp_add]
    congr 1
    dsimp only [d]
    field_simp [hkR.ne']
    ring
  calc
    _ ≤ c * (log a * exp d) ^ k := mul_le_mul_of_nonneg_left hpow hc
    _ = (c * log a ^ k) * exp d ^ k := by rw [mul_pow]; ring
    _ ≤ sqrt a * exp d ^ k := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = sqrt x := (mul_comm _ _).trans heq

private theorem finite_range (h : H1) {x : ℝ}
    (hx : 90000000 ≤ x) (hy : x < 250000000) : |theta x - x| ≤ x / log x ^ 3 := by
  let y := (x - 90000000) / 128
  let n := ⌊y⌋₊
  let a : ℝ := 90000000 + 128 * n
  let b := a + 128
  have hyn : 0 ≤ y := by dsimp only [y]; linarith
  have hf : (n : ℝ) ≤ y := Nat.floor_le hyn
  have hnext : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hnR : (n : ℝ) < 1250000 := by dsimp only [y] at hf; linarith
  have hn : n < 1250000 := by exact_mod_cast hnR
  have hax : a ≤ x := by dsimp only [a, y] at *; linarith
  have hxb : x ≤ b := by dsimp only [b, a, y] at *; linarith
  have hpos : 0 < log x := by linarith [log_lower hx]
  have hlog := log_le_log (by linarith : 0 < x) hxb
  have hab : 0 ≤ a := by dsimp only [a]; positivity
  have hpow := pow_le_pow_left₀ hpos.le hlog 3
  have hbound : a / log b ^ 3 ≤ x / log x ^ 3 :=
    (div_le_div_of_nonneg_left hab (pow_pos hpos _) hpow).trans
      (div_le_div_of_nonneg_right hax (pow_nonneg hpos.le _))
  obtain ⟨hl, hu⟩ := h n hn
  change b - a / log b ^ 3 ≤ theta a at hl
  change theta b ≤ a + a / log b ^ 3 at hu
  exact abs_le.mpr ⟨by linarith [theta_mono hax], by linarith [theta_mono hxb]⟩

private theorem middle_range (h : H2) {x : ℝ}
    (hx : 250000000 ≤ x) (hy : x ≤ 10 ^ 19) : |theta x - x| ≤ x / log x ^ 3 := by
  have log_upper : log (250000000 : ℝ) ≤ 20 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show exp 20 = exp 1 ^ 20 by simpa using exp_nat_mul 1 20]
    have he : (27 / 10 : ℝ) ≤ exp 1 := (by norm_num : (27 / 10 : ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le
    exact (by norm_num : (250000000 : ℝ) ≤ (27 / 10 : ℝ)^20).trans (pow_le_pow_left₀ (by norm_num) he 20)
  have hlog := log_lower (x := 250000000) (by norm_num)
  have hbase : (195 / 100 : ℝ) * log 250000000 ^ 3 ≤ sqrt 250000000 := by
    calc
      _ ≤ (195 / 100 : ℝ) * 20 ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) log_upper 3) (by norm_num)
      _ ≤ sqrt 250000000 := le_sqrt_of_sq_le (by norm_num)
  have hpow := log_pow_le_sqrt (k := 3) (by decide) (by norm_num) hx
    (by norm_num; linarith only [hlog]) (by norm_num) hbase
  refine (h x hx hy).trans ((le_div_iff₀ (pow_pos ?_ 3)).mpr ?_)
  · linarith [log_lower (show (90000000 : ℝ) ≤ x by linarith)]
  · calc
      (195 / 100 : ℝ) * sqrt x * log x ^ 3 = ((195 / 100 : ℝ) * log x ^ 3) * sqrt x := by ring
      _ ≤ sqrt x * sqrt x := mul_le_mul_of_nonneg_right hpow (sqrt_nonneg _)
      _ = x := mul_self_sqrt (by linarith)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1.H1 := by
  intro hFin hMid hPsi hPowers x hx
  by_cases hs : x < 250000000
  · exact finite_range hFin hx hs
  by_cases hm : x ≤ (10 : ℝ)^19
  · exact middle_range hMid (le_of_not_gt hs) hm
  have ht : (10 : ℝ)^19 ≤ x := (lt_of_not_ge hm).le
  have h1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 10^19).trans ht
  have hp := abs_le.mp (hPsi x ht)
  have hpower := (psi_sub_theta_le h1).trans (hPowers x ht)
  have hhalf : x / (2 * log x ^ 3) + x / (2 * log x ^ 3) = x / log x ^ 3 := by
    simp only [div_eq_mul_inv]
    ring
  have hlog : 0 < log x := by linarith [log_lower hx]
  have hnonneg : 0 ≤ x / (2 * log x ^ 3) := by positivity
  exact abs_le.mpr ⟨by linarith only [hp.1, hpower, hhalf],
    by linarith only [hp.2, theta_le_psi x, hhalf, hnonneg]⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1
