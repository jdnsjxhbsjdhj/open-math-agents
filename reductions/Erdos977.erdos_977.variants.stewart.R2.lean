import FormalConjectures.ErdosProblems.«977»

-- Credit: @bigdegenenergy

open Filter
open scoped Topology

namespace OMA.R_Erdos977_erdos_977_variants_stewart_R2

/-- The bound with constant one when the Mersenne number has at most two prime
factors counted with multiplicity. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, (2 ^ n - 1 : ℕ).primeFactorsList.length ≤ 2 →
    (n : ℝ) ^ (1 + 1 / (104 * Real.log (Real.log n))) ≤
      (Nat.maxPrimeFac (2 ^ n - 1) : ℝ)

/-- The remaining bound when the Mersenne number has at least three prime
factors counted with multiplicity. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 3 ≤ (2 ^ n - 1 : ℕ).primeFactorsList.length →
    c * (n : ℝ) ^ (1 + 1 / (104 * Real.log (Real.log n))) ≤
      (Nat.maxPrimeFac (2 ^ n - 1) : ℝ)

lemma prod_le_pow_length {P : ℕ} (l : List ℕ) (h : ∀ p ∈ l, p ≤ P) :
    l.prod ≤ P ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private lemma le_sq_maxPrimeFac {m : ℕ} (hm : 1 < m)
    (h : m.primeFactorsList.length ≤ 2) : m ≤ m.maxPrimeFac ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  calc
    m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList hm0).symm
    _ ≤ m.maxPrimeFac ^ m.primeFactorsList.length :=
      prod_le_pow_length _ fun p hp =>
        Nat.le_maxPrimeFac hm0 (Nat.prime_of_mem_primeFactorsList hp)
          (Nat.dvd_of_mem_primeFactorsList hp)
    _ ≤ m.maxPrimeFac ^ 2 :=
      pow_le_pow_right₀ (Nat.prime_maxPrimeFac_of_one_lt m hm).one_lt.le h

private lemma eventually_fourth_power_le :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (4 : ℕ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 4 (r := 2) (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (4 : ℕ) / (2 : ℝ) ^ n < 1 / 2 :=
    hlim.eventually_lt_const (by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hpow : (2 : ℕ) ≤ 2 ^ n := by
    simpa using (pow_le_pow_right₀ (a := (2 : ℕ)) (by decide) hn1)
  have hpowR : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hpow
  rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 ^ n), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).1 hn
  linarith

private lemma eventually_log_log_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log (n : ℝ)) := by
  have hcast : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)).eventually_ge_atTop 1

/-- The at-most-two-factor branch is elementary: the square of the largest factor
bounds the entire number, so the largest factor eventually exceeds `n^2`. -/
theorem h1_proved : H1 := by
  unfold H1
  filter_upwards [eventually_fourth_power_le, eventually_log_log_ge_one,
    eventually_ge_atTop (2 : ℕ)] with n hpoly hlog hn hlen
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hn
  have hm : 1 < (2 ^ n - 1 : ℕ) := by
    norm_num at hpow
    omega
  have hsq : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast le_sq_maxPrimeFac hm hlen
  have hquad : (n : ℝ) ^ (2 : ℕ) ≤ (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((n : ℝ) ^ (2 : ℕ)) ^ 2 = (n : ℝ) ^ (4 : ℕ) := by ring
      _ ≤ ((2 ^ n - 1 : ℕ) : ℝ) := hpoly
      _ ≤ (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) ^ (2 : ℕ) := hsq
  have hden : 0 < 104 * Real.log (Real.log (n : ℝ)) := by linarith
  have hfrac : 1 / (104 * Real.log (Real.log (n : ℝ))) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith
  calc
    _ ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (n : ℝ) ^ (2 : ℕ) := by rw [Real.rpow_two]
    _ ≤ _ := hquad

/-- The two factor-count ranges cover every index; use the smaller positive constant. -/
theorem main : H1 → H2 → type_of% @Erdos977.erdos_977.variants.stewart := by
  intro h₁ h₂
  rcases h₂ with ⟨c, hc, hc_eventually⟩
  refine ⟨min 1 c, lt_min (by norm_num) hc, ?_⟩
  filter_upwards [h₁, hc_eventually] with n hn₁ hn₂
  have hnonneg : 0 ≤ (n : ℝ) ^ (1 + 1 / (104 * Real.log (Real.log n))) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  by_cases hlen : (2 ^ n - 1 : ℕ).primeFactorsList.length ≤ 2
  · exact (mul_le_mul_of_nonneg_right (min_le_left 1 c) hnonneg).trans
      (by simpa only [one_mul] using hn₁ hlen)
  · exact (mul_le_mul_of_nonneg_right (min_le_right 1 c) hnonneg).trans
      (hn₂ (by omega))

end OMA.R_Erdos977_erdos_977_variants_stewart_R2
