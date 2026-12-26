import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R3
import Mathlib

-- Credit: @GusEllerm

/-!
The number of primes up to n / (log2 n + 1) is o(n / log n).
Below a fixed threshold the count is bounded, and n / log n tends to infinity.
Above the threshold, the Chebyshev upper bound of Mathlib gives at most 2 m / log m primes
up to m, and m is at most n / log n.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R3.H1 := by
  unfold OMA.R_Erdos126_erdos_126_variants_isLittleO_R3.H1
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num))
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℕ, max (max X0 (Real.exp (2 / ε))) 2 ≤ (M1 : ℝ) :=
    ⟨⌈max (max X0 (Real.exp (2 / ε))) 2⌉₊, Nat.le_ceil _⟩
  have hc : (0 : ℝ) < ε / ((M1 : ℝ) + 1) := by positivity
  have hlogN := tendsto_natCast_atTop_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [hlogN, eventually_ge_atTop 3] with n hn hn3
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    have h9 := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log n := by linarith
  have hquot : 0 ≤ (n : ℝ) / Real.log n := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hquot]
  -- the constant bound
  have hconst : (M1 : ℝ) + 1 ≤ ε * ((n : ℝ) / Real.log n) := by
    simp only [id, Real.norm_of_nonneg hlogpos.le, Real.norm_of_nonneg hnpos.le] at hn
    rw [← mul_div_assoc, le_div_iff₀ hlogpos]
    have h1 : Real.log n * ((M1 : ℝ) + 1) ≤ ε / ((M1 : ℝ) + 1) * n * ((M1 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h2 : ε / ((M1 : ℝ) + 1) * n * ((M1 : ℝ) + 1) = ε * n := by
      field_simp
    linarith
  -- the threshold is at most n / log n
  have hL : Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2' : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h2.le
    have h3 : Real.log n ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hnpos h2'
    rw [Real.log_pow] at h3
    have hl2 : Real.log 2 < 1 := by
      have h9 := Real.log_two_lt_d9
      linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h3
    nlinarith
  have hm : ((n / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (n : ℝ) / Real.log n := by
    calc ((n / (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          Nat.cast_div_le
      _ ≤ (n : ℝ) / Real.log n := by
          apply div_le_div_of_nonneg_left hnpos.le hlogpos
          push_cast
          exact hL
  generalize n / (Nat.log 2 n + 1) = m at hm ⊢
  by_cases hmM : M1 ≤ m
  · have hmR : (M1 : ℝ) ≤ m := by exact_mod_cast hmM
    have hmX : X0 ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans hM1 hmR)
    have hmE : Real.exp (2 / ε) ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hM1 hmR)
    have hm2 : (2 : ℝ) ≤ m := le_trans (le_max_right _ _) (le_trans hM1 hmR)
    have hmpos : (0 : ℝ) < m := by linarith
    have hlm : 2 / ε ≤ Real.log m := (Real.le_log_iff_exp_le hmpos).mpr hmE
    have hlmpos : 0 < Real.log m := lt_of_lt_of_le (by positivity) hlm
    have hch := hX0 (m : ℝ) hmX
    rw [Nat.floor_natCast] at hch
    have hcard : ((Finset.range (m + 1)).filter Nat.Prime).card = Nat.primeCounting m := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hcard]
    have hlog4 : Real.log 4 + 1 / 2 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have h9 := Real.log_two_lt_d9
      rw [h4]
      linarith
    have h2e : 2 ≤ ε * Real.log m := by
      have h5 := mul_le_mul_of_nonneg_left hlm hε.le
      have h6 : ε * (2 / ε) = 2 := by field_simp
      linarith
    calc (Nat.primeCounting m : ℝ) ≤ (Real.log 4 + 1 / 2) * m / Real.log m := hch
      _ ≤ 2 * m / Real.log m := by
          apply div_le_div_of_nonneg_right _ hlmpos.le
          exact mul_le_mul_of_nonneg_right hlog4 hmpos.le
      _ ≤ ε * m := by
          rw [div_le_iff₀ hlmpos]
          nlinarith
      _ ≤ ε * ((n : ℝ) / Real.log n) := mul_le_mul_of_nonneg_left hm hε.le
  · have hlt : m + 1 ≤ M1 := by omega
    have hcard : ((Finset.range (m + 1)).filter Nat.Prime).card ≤ m + 1 := by
      calc ((Finset.range (m + 1)).filter Nat.Prime).card ≤ (Finset.range (m + 1)).card :=
            Finset.card_filter_le _ _
        _ = m + 1 := Finset.card_range _
    have hcR : (((Finset.range (m + 1)).filter Nat.Prime).card : ℝ) ≤ (M1 : ℝ) := by
      exact_mod_cast le_trans hcard hlt
    linarith
