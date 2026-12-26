import OMAReductions.R_mse_3286093_R2_H1_R1

-- Reduction mse-3286093.R2.H1.R1.H2.R1 of step mse-3286093.R2.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_mse_3286093_R2_H1_R1_H2_R1

open OMA.S_mse_3286093 Real

/-- Rational two-log estimate, slightly weakened from Laurent (2008).
A positive form less than one for dependent integer bases has size at
least log 2, so the same bound covers that case too. -/
def H1 : Prop :=
  ∀ a b m n : ℕ, 3 ≤ a → a < m → m ≤ n → n < b →
    let z := b * log (a : ℝ) - n * log (m : ℝ)
    0 < z → -(18 * (max 30 (log n + 2))^2 * log a * log m) ≤ log z

/-- Finite strip. No coprimality or auxiliary gcd hypotheses needed. -/
def H2 : Prop :=
  ∀ a m n : ℕ, 3 ≤ a → a < m → m ≤ n → m ≤ a + 14 →
    m < 6291456 → n < 16777216 →
    let b := Nat.log a (m ^ n) + 1
    n < b → L a b ≠ L m n

/-- The outstanding part has separated smaller entries but larger entries
constrained by a polylogarithmic bound on n−m. -/
def H3 : Prop :=
  ∀ a m n : ℕ, 3 ≤ a → a < m → m ≤ n →
    let b := Nat.log a (m ^ n) + 1
    n < b → b.Coprime n →
    (a : ℝ) * (((b : ℝ) - n) * Real.log a - Real.log 2) < n * ((m : ℝ) - a) →
    (a ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ a).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd ((a ^ b).gcd (b ^ a)) = (n ^ m).gcd ((a ^ b).gcd (b ^ a)) →
    a + 15 ≤ m →
    (n : ℝ) - m < 18 * (max 30 (log n + 2))^2 * (log n + 4) →
    (6291456 ≤ n → 17*n < 18*m) →
    L a b ≠ L m n

lemma growth (x : ℝ) (hx : 6291456 ≤ x) :
    324 * (max 30 (log x + 2))^2 * (log x + 4) < x := by
  let t := (log x - log 6291456) / 3
  have px : 0 < x := by linarith
  have ht : 0 ≤ t := div_nonneg
    (sub_nonneg.mpr (log_le_log (by norm_num) hx)) (by norm_num)
  have he : 1 + t ≤ exp t := by linarith [add_one_le_exp t]
  have low : 1 ≤ exp t := by linarith
  have high : log 6291456 ≤ 16 := by
    have q := log_le_log (by norm_num : (0:ℝ) < 6291456)
      (by norm_num : (6291456:ℝ) ≤ 2^23)
    rw [log_pow] at q
    norm_num at q
    linarith [log_two_lt_d9]
  have lin : log x ≤ 16 + 3*t := by unfold t; linarith
  have p : 0 ≤ max (30:ℝ) (log x + 2) := le_max_of_le_left (by norm_num)
  have a : max 30 (log x + 2) ≤ 30 * exp t := max_le (by linarith) (by linarith)
  have c : log x + 4 ≤ 20 * exp t := by linarith
  have cube : (exp t)^3 = x / 6291456 := by
    rw [← exp_nat_mul]
    norm_num
    rw [show 3*t = log x - log 6291456 by unfold t; ring,exp_sub,
      exp_log px,exp_log (by norm_num)]
  calc
    _ ≤ 324 * (30 * exp t)^2 * (20 * exp t) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p a 2)
        (by norm_num)) c (by linarith [log_nonneg (show 1 ≤ x by linarith)]) (by positivity)
    _ = 5832000 * (exp t)^3 := by ring
    _ < x := by rw [cube]; linarith

lemma separate (a m n : ℝ) (np : 0 ≤ n) (hm : 6291456 ≤ m) (ham : m ≤ a+14)
    (hn : 17*n < 18*m) : n*(m-a) < a*(log a - log 2) := by
  have ha : 6291400 ≤ a := by linarith
  have pa : 0 < a := by linarith
  have bound : 4194304 / a ≤ (67:ℝ)/100 := by
    rw [div_le_iff₀ pa]; linarith
  have aux := log_le_sub_one_of_pos (show (0:ℝ) < 2^22/a by positivity)
  rw [log_div (by norm_num) pa.ne',log_pow] at aux
  norm_num at aux
  have h : 1487/100 < log a - log 2 := by linarith [log_two_gt_d9]
  linarith [mul_lt_mul_of_pos_left h pa,mul_le_mul_of_nonneg_left ham np]

lemma gap (h₁ : H1) (a b m n : ℕ) (ha : 3 ≤ a) (ham : a < m) (hmn : m ≤ n)
    (hnb : n < b) (hpow : m^n < a^b) (he : L a b = L m n) :
    (n : ℝ) - m < 18 * (max 30 (log n + 2))^2 * (log n + 4) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have ham' : (a:ℝ) < m := by exact_mod_cast ham
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have pa : 0 < (a:ℝ) := by linarith
  have pm : 0 < (m:ℝ) := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have pb : 0 < b := by omega
  have m4 : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have lm : 4/3 < log m := by
    have q := log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ m by norm_num; exact_mod_cast m4)
    rw [log_pow] at q
    norm_num at q
    linarith [log_two_gt_d9]
  let z := b * log (a:ℝ) - n * log (m:ℝ)
  have zpos : 0 < z := by
    have q := log_lt_log (show (0:ℝ) < (m:ℝ)^n by positivity)
      (by exact_mod_cast hpow : (m:ℝ)^n < (a:ℝ)^b)
    rw [log_pow,log_pow] at q
    exact sub_pos.mpr q
  have small : z < (n:ℝ)^m / (m:ℝ)^n := by
    have t := log_le_sub_one_of_pos (show (0:ℝ) < (a:ℝ)^b / (m:ℝ)^n by positivity)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at t
    refine lt_of_le_of_lt t ?_
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    unfold L at he
    have hr : (a:ℝ)^b + (b:ℝ)^a = (m:ℝ)^n + (n:ℝ)^m := by exact_mod_cast he
    linarith [show (0:ℝ) < (b:ℝ)^a by positivity]
  have high := log_lt_log zpos small
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at high
  have tan := log_le_sub_one_of_pos (div_pos pn pm)
  rw [log_div pn.ne' pm.ne'] at tan
  have step := mul_le_mul_of_nonneg_left tan pm.le
  rw [mul_sub (m:ℝ) ((n:ℝ) / m),mul_div_cancel₀ _ pm.ne'] at step
  have low : -(18 * (max 30 (log n + 2))^2 * log a * log m) ≤ log z :=
    h₁ a b m n ha ham hmn hnb zpos
  have aux : log a * log m ≤ (log n + 4) * (log m - 1) := by
    have m₁ := log_le_log pa ham'.le
    have m₂ := log_le_log pm hmn'
    nlinarith [mul_le_mul_of_nonneg_right m₁ (by linarith : 0 ≤ log m),
      mul_le_mul_of_nonneg_right m₂ (by linarith : 0 ≤ log m - 1)]
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ log m - 1)
  linarith [mul_le_mul_of_nonneg_left aux
    (by positivity : 0 ≤ 18 * (max 30 (log n + 2))^2)]

theorem main : H1 → H2 → H3 → OMA.R_mse_3286093_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃ a m n ha ham hmn b hnb hc hsep hg hj he
  have hpow : m^n < a^b := Nat.lt_pow_succ_log_self (by omega : 1 < a) _
  have g := gap h₁ a b m n ha ham hmn hnb hpow he
  have cut (hn : 6291456 ≤ n) : 17*n < 18*m := by
    have gn := growth n (by exact_mod_cast hn)
    have h : 17*(n:ℝ) < 18*m := by linarith
    exact_mod_cast h
  by_cases near : m ≤ a + 14
  · have mc : m < 6291456 := by
      by_contra! hlarge
      have c := cut (by omega)
      have s := separate a m n (by positivity) (by exact_mod_cast hlarge)
        (by exact_mod_cast near) (by exact_mod_cast c)
      have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
      have hl := log_nonneg (show (1:ℝ) ≤ a by linarith)
      have hb : (n:ℝ) + 1 ≤ b := by exact_mod_cast hnb
      have v := mul_le_mul_of_nonneg_right hb hl
      linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (a:ℝ))]
    have nc : n < 16777216 := by
      by_contra! hn
      have := cut (by omega)
      omega
    exact h₂ a m n ha ham hmn near mc nc hnb he
  · exact h₃ a m n ha ham hmn hnb hc hsep hg hj (by omega) g cut he

end OMA.R_mse_3286093_R2_H1_R1_H2_R1
