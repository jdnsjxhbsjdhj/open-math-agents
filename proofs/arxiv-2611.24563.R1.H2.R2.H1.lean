import OMAReductions.R_arxiv_2611_24563_R1_H2_R2

-- Proof of arxiv-2611.24563.R1.H2.R2.H1 (balanced Schur index ultra-log-concavity)
-- Credit: @Cameron-Lyons
-- Following Dong and Zhao, arXiv:2611.24563, Section 5 (Theorem 5.7, Lemma 5.5, Prop 5.3 at m = 0).

open scoped BigOperators
open Polynomial

namespace Arxiv261124563Balanced

/-! ### Part 1: The sequence `tau q = zeta(2q) / pi^(2q)` and its bounds -/

noncomputable def tau (q : ℕ) : ℚ :=
  if q = 0 then 0
  else (-1 : ℚ) ^ (q + 1) * (2 : ℚ) ^ (2 * q - 1) * _root_.bernoulli (2 * q) / ((2 * q).factorial : ℚ)

lemma hasSum_tau_real (q : ℕ) (hq : 1 ≤ q) :
    HasSum (fun n : ℕ => 1 / ((Real.pi * (n : ℝ)) ^ (2 * q))) (tau q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hq0
  have hpi : (Real.pi : ℝ) ^ (2 * q) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hdiv := hzeta.div_const ((Real.pi : ℝ) ^ (2 * q))
  have hfun : (fun n : ℕ => (1 / (n : ℝ) ^ (2 * q)) / Real.pi ^ (2 * q)) =
      (fun n : ℕ => 1 / (Real.pi * (n : ℝ)) ^ (2 * q)) := by
    ext n
    rw [mul_pow, div_div, mul_comm ((n : ℝ) ^ (2 * q))]
  rw [hfun] at hdiv
  have hval : ((-1 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (2 * q - 1) * Real.pi ^ (2 * q) *
      (_root_.bernoulli (2 * q) : ℝ) / ((2 * q).factorial : ℝ)) / Real.pi ^ (2 * q) = (tau q : ℝ) := by
    simp only [tau, if_neg hq0]
    push_cast
    field_simp [hpi]
  rwa [hval] at hdiv

lemma tau_pos (q : ℕ) (hq : 1 ≤ q) : 0 < tau q := by
  have hsum := hasSum_tau_real q hq
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (Real.pi * (n : ℝ)) ^ (2 * q) := by
    intro n
    positivity
  have h1 : 0 < 1 / (Real.pi * (1 : ℝ)) ^ (2 * q) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hle : 1 / (Real.pi * (1 : ℝ)) ^ (2 * q) ≤ (tau q : ℝ) := by
    have hle' := hsum.summable.le_tsum 1 (fun n _ => hnn n)
    rw [hsum.tsum_eq] at hle'
    simpa using hle'
  have hposR : (0 : ℝ) < (tau q : ℝ) := lt_of_lt_of_le h1 hle
  exact_mod_cast hposR

lemma tau_le_div_six (q : ℕ) (hq : 2 ≤ q) : tau q ≤ tau (q - 1) / 6 := by
  have hq1 : 1 ≤ q := by omega
  have hqm1 : 1 ≤ q - 1 := by omega
  have h1 := hasSum_tau_real q hq1
  have h2 := (hasSum_tau_real (q - 1) hqm1).div_const 6
  have hle : ∀ n : ℕ, 1 / (Real.pi * (n : ℝ)) ^ (2 * q) ≤
      (1 / (Real.pi * (n : ℝ)) ^ (2 * (q - 1))) / 6 := by
    intro n
    rcases n with _ | n
    · have h2q : 2 * q ≠ 0 := by omega
      have h2qm : 2 * (q - 1) ≠ 0 := by omega
      simp [zero_pow h2q, zero_pow h2qm]
    · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpin : (3 : ℝ) < Real.pi * ((n + 1 : ℕ) : ℝ) := by nlinarith
      have hsq : (6 : ℝ) ≤ (Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
      have hexp : 2 * q = 2 * (q - 1) + 2 := by omega
      rw [hexp, pow_add, div_div, one_div_le_one_div (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hreal : (tau q : ℝ) ≤ (tau (q - 1) : ℝ) / 6 := hasSum_le hle h1 h2
  exact_mod_cast hreal

lemma bernoulli_two_val : _root_.bernoulli 2 = 1 / 6 := by
  rw [_root_.bernoulli_two]; norm_num

lemma bernoulli_four_val : _root_.bernoulli 4 = -1 / 30 := by
  have h := _root_.sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two_val, h3] at h
  norm_num [Nat.choose] at h
  linarith

lemma bernoulli_six_val : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two_val, h3, bernoulli_four_val, h5] at h
  norm_num [Nat.choose] at h
  linarith

lemma bernoulli_eight_val : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  have h7 : _root_.bernoulli 7 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two_val, h3, bernoulli_four_val, h5,
    bernoulli_six_val, h7] at h
  norm_num [Nat.choose] at h
  linarith

lemma tau_one : tau 1 = 1 / 6 := by
  simp [tau, Nat.factorial]

lemma tau_two : tau 2 = 1 / 90 := by
  simp [tau, bernoulli_four_val, Nat.factorial]; norm_num

lemma tau_three : tau 3 = 1 / 945 := by
  simp [tau, bernoulli_six_val, Nat.factorial]; norm_num

lemma tau_four : tau 4 = 1 / 9450 := by
  simp [tau, bernoulli_eight_val, Nat.factorial]; norm_num

/-! ### Part 2: Polynomials `H h` and their coefficientwise inequalities -/

noncomputable def H : ℕ → Polynomial ℚ
  | 0 => 1
  | h + 1 =>
    C (1 / ((h + 1 : ℕ) : ℚ)) * ((X + C 2) *
      ∑ k ∈ Finset.range (h + 1), C (tau (k + 1)) * H (h - k))

lemma H_zero : H 0 = 1 := by rw [H]

lemma H_succ (h : ℕ) :
    H (h + 1) = C (1 / ((h + 1 : ℕ) : ℚ)) * ((X + C 2) *
      ∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)) := by
  rw [H]
  congr 2
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k1 _ k2 _ heq; omega
  · intro q hq; rw [Finset.mem_Icc] at hq
    exact ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; simp

lemma mul_H_succ (h : ℕ) :
    C ((h + 1 : ℕ) : ℚ) * H (h + 1) =
      (X + C 2) * ∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q) := by
  rw [H_succ, ← mul_assoc, ← C_mul]
  have hne : ((h + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)
  rw [mul_one_div_cancel hne, C_1, one_mul]

lemma coeff_X_add_C_mul (c : ℚ) (p : Polynomial ℚ) (i : ℕ) :
    ((X + C c) * p).coeff i = (if i = 0 then 0 else p.coeff (i - 1)) + c * p.coeff i := by
  rw [add_mul, coeff_add, coeff_C_mul]
  cases i with
  | zero => simp
  | succ i => simp [coeff_X_mul]

lemma H_coeff_props : ∀ h : ℕ,
    (∀ i, i ≤ h → 0 < (H h).coeff i) ∧ (∀ i, h < i → (H h).coeff i = 0) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero =>
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have : i = 0 := by omega
        subst this; simp [H_zero]
      · rw [H_zero, coeff_one]; simp [show i ≠ 0 by omega]
    | succ h =>
      have hsum_nn : ∀ i, 0 ≤ (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff i := by
        intro i
        rw [finsetSum_coeff]
        refine Finset.sum_nonneg fun q hq => ?_
        rw [Finset.mem_Icc] at hq
        rw [coeff_C_mul]
        have ht : 0 ≤ tau q := le_of_lt (tau_pos q hq.1)
        have hh : 0 ≤ (H (h + 1 - q)).coeff i := by
          by_cases hi : i ≤ h + 1 - q
          · exact le_of_lt ((ih (h + 1 - q) (by omega)).1 i hi)
          · rw [(ih (h + 1 - q) (by omega)).2 i (by omega)]
        exact mul_nonneg ht hh
      have hsum_pos : ∀ i, i ≤ h →
          0 < (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff i := by
        intro i hi
        rw [finsetSum_coeff]
        have hmem : 1 ∈ Finset.Icc 1 (h + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q => (C (tau q) * H (h + 1 - q)).coeff i)
          (fun q hq => ?_) hmem)
        · rw [coeff_C_mul, Nat.add_sub_cancel]
          exact mul_pos (tau_pos 1 le_rfl) ((ih h (by omega)).1 i hi)
        · rw [Finset.mem_Icc] at hq
          rw [coeff_C_mul]
          have ht : 0 ≤ tau q := le_of_lt (tau_pos q hq.1)
          by_cases hij : i ≤ h + 1 - q
          · exact mul_nonneg ht (le_of_lt ((ih (h + 1 - q) (by omega)).1 i hij))
          · rw [(ih (h + 1 - q) (by omega)).2 i (by omega), mul_zero]
      have hsum_zero : ∀ i, h < i →
          (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff i = 0 := by
        intro i hi
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [Finset.mem_Icc] at hq
        rw [coeff_C_mul, (ih (h + 1 - q) (by omega)).2 i (by omega), mul_zero]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [H_succ, coeff_C_mul, coeff_X_add_C_mul]
        have hc : (0 : ℚ) < 1 / ((h + 1 : ℕ) : ℚ) := by positivity
        refine mul_pos hc ?_
        cases i with
        | zero =>
          simp only [↓reduceIte, zero_add]
          exact mul_pos (by norm_num) (hsum_pos 0 (Nat.zero_le h))
        | succ i =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have ha : 0 < (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff i :=
            hsum_pos i (by omega)
          have hb : 0 ≤ 2 * (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff (i + 1) :=
            mul_nonneg (by norm_num) (hsum_nn (i + 1))
          linarith
      · rw [H_succ, coeff_C_mul, coeff_X_add_C_mul]
        have hi0 : i ≠ 0 := by omega
        rw [if_neg hi0, hsum_zero (i - 1) (by omega), hsum_zero i (by omega)]
        ring

lemma H_coeff_nonneg (h i : ℕ) : 0 ≤ (H h).coeff i := by
  by_cases hi : i ≤ h
  · exact le_of_lt ((H_coeff_props h).1 i hi)
  · rw [(H_coeff_props h).2 i (by omega)]

lemma H_lower_succ (h i : ℕ) :
    (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C 2) * H h)).coeff i ≤ (H (h + 1)).coeff i := by
  rw [H_succ, coeff_C_mul, coeff_C_mul]
  have h1 : ∀ j, (1 / 6 : ℚ) * (H h).coeff j ≤
      (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff j := by
    intro j
    rw [finsetSum_coeff]
    have hmem : 1 ∈ Finset.Icc 1 (h + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum
      (f := fun q => (C (tau q) * H (h + 1 - q)).coeff j)
      (fun q hq => by
        rw [Finset.mem_Icc] at hq
        rw [coeff_C_mul]
        exact mul_nonneg (le_of_lt (tau_pos q hq.1)) (H_coeff_nonneg _ _)) hmem
    simpa [coeff_C_mul, tau_one] using hle
  rw [coeff_X_add_C_mul, coeff_X_add_C_mul]
  have hc : (0 : ℚ) < 1 / ((h + 1 : ℕ) : ℚ) := by positivity
  have hcomb : (1 / 6 : ℚ) * ((if i = 0 then 0 else (H h).coeff (i - 1)) + 2 * (H h).coeff i) ≤
      (if i = 0 then 0 else (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff (i - 1)) +
        2 * (∑ q ∈ Finset.Icc 1 (h + 1), C (tau q) * H (h + 1 - q)).coeff i := by
    split_ifs
    · linarith [h1 i]
    · linarith [h1 (i - 1), h1 i]
  have hscale := mul_le_mul_of_nonneg_left hcomb (le_of_lt hc)
  have hring : (1 / (6 * ((h + 1 : ℕ) : ℚ))) *
      ((if i = 0 then 0 else (H h).coeff (i - 1)) + 2 * (H h).coeff i) =
      (1 / ((h + 1 : ℕ) : ℚ)) * ((1 / 6 : ℚ) *
        ((if i = 0 then 0 else (H h).coeff (i - 1)) + 2 * (H h).coeff i)) := by ring
  linarith

lemma H_upper_succ (h i : ℕ) :
    (H (h + 1)).coeff i ≤
      (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h)).coeff i := by
  have htail : ∀ j,
      ((X + C 2) * ∑ q ∈ Finset.Icc 2 (h + 1), C (tau q) * H (h + 1 - q)).coeff j ≤
        (1 / 6 : ℚ) * ((h : ℚ) * (H h).coeff j) := by
    intro j
    cases h with
    | zero =>
      simp
    | succ h' =>
      have hshift : ∀ r, (∑ q ∈ Finset.Icc 2 (h' + 2), C (tau q) * H (h' + 2 - q)).coeff r ≤
          (1 / 6 : ℚ) * (∑ q ∈ Finset.Icc 1 (h' + 1), C (tau q) * H (h' + 1 - q)).coeff r := by
        intro r
        rw [finsetSum_coeff, finsetSum_coeff, Finset.mul_sum]
        have hbij : ∑ q ∈ Finset.Icc 2 (h' + 2), (C (tau q) * H (h' + 2 - q)).coeff r =
            ∑ q ∈ Finset.Icc 1 (h' + 1), (C (tau (q + 1)) * H (h' + 1 - q)).coeff r := by
          refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
          · intro q hq; rw [Finset.mem_Icc] at hq ⊢; omega
          · intro q1 hq1 q2 hq2 heq; rw [Finset.mem_Icc] at hq1 hq2; omega
          · intro q hq; rw [Finset.mem_Icc] at hq
            exact ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro q hq; rw [Finset.mem_Icc] at hq
            have h1 : q - 1 + 1 = q := by omega
            have h2 : h' + 2 - q = h' + 1 - (q - 1) := by omega
            rw [h1, h2]
        rw [hbij]
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_Icc] at hq
        rw [coeff_C_mul, coeff_C_mul]
        have htau : tau (q + 1) ≤ tau q / 6 := by
          simpa using tau_le_div_six (q + 1) (by omega)
        have hnn : 0 ≤ (H (h' + 1 - q)).coeff r := H_coeff_nonneg _ _
        nlinarith
      rw [coeff_X_add_C_mul]
      have hm := congr_arg (fun p : Polynomial ℚ => p.coeff j) (mul_H_succ h')
      rw [coeff_C_mul, coeff_X_add_C_mul] at hm
      rw [hm]
      split_ifs
      · linarith [hshift j]
      · linarith [hshift (j - 1), hshift j]
  have hsplit : Finset.Icc 1 (h + 1) = insert 1 (Finset.Icc 2 (h + 1)) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (h + 1) := by simp
  have hdecomp : ((h + 1 : ℕ) : ℚ) * (H (h + 1)).coeff i =
      (1 / 6 : ℚ) * ((X + C 2) * H h).coeff i +
        ((X + C 2) * ∑ q ∈ Finset.Icc 2 (h + 1), C (tau q) * H (h + 1 - q)).coeff i := by
    have hm := congr_arg (fun p : Polynomial ℚ => p.coeff i) (mul_H_succ h)
    rw [coeff_C_mul] at hm
    rw [hm, hsplit, Finset.sum_insert hnotmem, mul_add, coeff_add, Nat.add_sub_cancel, tau_one]
    have hl : ((X + C 2) * (C (1 / 6 : ℚ) * H h)).coeff i =
        (1 / 6 : ℚ) * ((X + C 2) * H h).coeff i := by
      have : (X + C 2) * (C (1 / 6 : ℚ) * H h) = C (1 / 6 : ℚ) * ((X + C 2) * H h) := by ring
      rw [this, coeff_C_mul]
    rw [hl]
  have hbound : ((h + 1 : ℕ) : ℚ) * (H (h + 1)).coeff i ≤
      (1 / 6 : ℚ) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h).coeff i := by
    rw [hdecomp]
    have hadd : ((X + C 2) * H h).coeff i + (h : ℚ) * (H h).coeff i =
        ((X + C ((h + 2 : ℕ) : ℚ)) * H h).coeff i := by
      rw [coeff_X_add_C_mul, coeff_X_add_C_mul]
      push_cast
      ring
    linarith [htail i]
  rw [coeff_C_mul]
  have hpos : (0 : ℚ) < ((h + 1 : ℕ) : ℚ) := by positivity
  have hdiv : (H (h + 1)).coeff i ≤
      ((1 / 6 : ℚ) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h).coeff i) / ((h + 1 : ℕ) : ℚ) := by
    rwa [le_div_iff₀ hpos, mul_comm]
  have hring : ((1 / 6 : ℚ) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h).coeff i) / ((h + 1 : ℕ) : ℚ) =
      (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h).coeff i := by ring
  linarith

lemma H_balanced_coeff_nonneg (h i : ℕ) :
    0 ≤ ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1) +
      C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h).coeff i := by
  have h1 := H_lower_succ h i
  have h2 : (X * H (h + 1)).coeff i ≤
      (X * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h))).coeff i := by
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_X_mul, coeff_X_mul]
      exact H_upper_succ h i
  have hlo : (C ((h + 2 : ℕ) : ℚ) * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C 2) * H h))).coeff i ≤
      (C ((h + 2 : ℕ) : ℚ) * H (h + 1)).coeff i := by
    conv_lhs => rw [coeff_C_mul]
    conv_rhs => rw [coeff_C_mul]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (h + 2))
  have hcomb : (C ((h + 2 : ℕ) : ℚ) * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C 2) * H h)) -
      X * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h)) +
      C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h).coeff i ≤
      ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1) +
        C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h).coeff i := by
    rw [sub_mul, coeff_add, coeff_sub, coeff_add, coeff_sub]
    linarith
  have hsimp : C ((h + 2 : ℕ) : ℚ) * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C 2) * H h)) -
      X * (C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * ((X + C ((h + 2 : ℕ) : ℚ)) * H h)) +
      C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h =
      C (((h + 2 : ℕ) : ℚ) / (3 * ((h + 1 : ℕ) : ℚ))) * H h +
      C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ) - 1 / (6 * ((h + 1 : ℕ) : ℚ))) * (X ^ 2 * H h) := by
    have hne : ((h + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc1 : C ((h + 2 : ℕ) : ℚ) * C (1 / (6 * ((h + 1 : ℕ) : ℚ))) * C (2 : ℚ) =
        C (((h + 2 : ℕ) : ℚ) / (3 * ((h + 1 : ℕ) : ℚ))) := by
      rw [← C_mul, ← C_mul]
      congr 1
      field_simp [hne]; ring
    rw [C_sub, ← hc1]
    ring
  rw [hsimp, coeff_add, coeff_C_mul, coeff_C_mul] at hcomb
  have hc1 : (0 : ℚ) ≤ ((h + 2 : ℕ) : ℚ) / (3 * ((h + 1 : ℕ) : ℚ)) := by positivity
  have hc2 : (0 : ℚ) ≤ 1 / ((4 * (h + 1) + 2 : ℕ) : ℚ) - 1 / (6 * ((h + 1 : ℕ) : ℚ)) := by
    have hpos1 : (0 : ℚ) < ((4 * (h + 1) + 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℚ) < 6 * ((h + 1 : ℕ) : ℚ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
    rw [sub_nonneg, one_div_le_one_div hpos2 hpos1]
    have : 4 * (h + 1) + 2 ≤ 6 * (h + 1) := by omega
    exact_mod_cast this
  have hx2 : 0 ≤ (X ^ 2 * H h).coeff i := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact H_coeff_nonneg _ _
    · exact le_rfl
  exact le_trans (add_nonneg (mul_nonneg hc1 (H_coeff_nonneg _ _)) (mul_nonneg hc2 hx2)) hcomb

/-! ### Part 3: Formal power series identification of `H h` with central elementary symmetric sums -/

noncomputable def expPS (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => a ^ n / (n.factorial : ℚ)

noncomputable def shcPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 / ((n + 1).factorial : ℚ) else 0

noncomputable def chPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 / (n.factorial : ℚ) else 0

noncomputable def expm1div2PS : PowerSeries ℚ :=
  PowerSeries.mk fun n => (2 : ℚ) ^ n / ((n + 1).factorial : ℚ)

noncomputable def B2uPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => (2 : ℚ) ^ n * _root_.bernoulli n / (n.factorial : ℚ)

lemma coeff_expPS (a : ℚ) (n : ℕ) : PowerSeries.coeff n (expPS a) = a ^ n / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk n _

lemma constantCoeff_expPS (a : ℚ) : PowerSeries.constantCoeff (expPS a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expPS]; simp

lemma deriv_expPS (a : ℚ) : PowerSeries.derivative ℚ (expPS a) = PowerSeries.C a * expPS a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_expPS, coeff_expPS]
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

lemma expPS_mul (a b : ℚ) : expPS a * expPS b = expPS (a + b) := by
  have hzero : PowerSeries.derivative ℚ (expPS (-a - b) * (expPS a * expPS b)) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_expPS, deriv_expPS, deriv_expPS]
    simp only [smul_eq_mul]
    calc
      expPS (-a - b) * (expPS a * (PowerSeries.C b * expPS b) + expPS b * (PowerSeries.C a * expPS a)) +
          expPS a * expPS b * (PowerSeries.C (-a - b) * expPS (-a - b))
        = (PowerSeries.C (-a - b) + PowerSeries.C a + PowerSeries.C b) *
            (expPS (-a - b) * expPS a * expPS b) := by ring
      _ = PowerSeries.C ((-a - b) + a + b) * (expPS (-a - b) * expPS a * expPS b) := by
            rw [← map_add, ← map_add]
      _ = 0 := by rw [show (-a - b) + a + b = 0 by ring, map_zero, zero_mul]
  have hconst : PowerSeries.constantCoeff (expPS (-a - b) * (expPS a * expPS b)) =
      PowerSeries.constantCoeff (1 : PowerSeries ℚ) := by
    simp [constantCoeff_expPS]
  have h1 : expPS (-a - b) * (expPS a * expPS b) = 1 :=
    PowerSeries.derivative.ext (by rw [hzero, PowerSeries.derivative_one]) hconst
  have h2 : expPS (-a - b) * expPS (a + b) = 1 := by
    have hzero2 : PowerSeries.derivative ℚ (expPS (-a - b) * expPS (a + b)) = 0 := by
      rw [Derivation.leibniz, deriv_expPS, deriv_expPS]
      simp only [smul_eq_mul]
      calc
        expPS (-a - b) * (PowerSeries.C (a + b) * expPS (a + b)) +
            expPS (a + b) * (PowerSeries.C (-a - b) * expPS (-a - b))
          = (PowerSeries.C (-a - b) + PowerSeries.C (a + b)) *
              (expPS (-a - b) * expPS (a + b)) := by ring
        _ = PowerSeries.C ((-a - b) + (a + b)) * (expPS (-a - b) * expPS (a + b)) := by
              rw [← map_add]
        _ = 0 := by rw [show (-a - b) + (a + b) = 0 by ring, map_zero, zero_mul]
    exact PowerSeries.derivative.ext (by rw [hzero2, PowerSeries.derivative_one])
      (by simp [constantCoeff_expPS])
  have hne : expPS (-a - b) ≠ 0 := by
    intro h
    have := congr_arg PowerSeries.constantCoeff h
    simp [constantCoeff_expPS] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma two_X_mul_expm1div2 :
    PowerSeries.C (2 : ℚ) * PowerSeries.X * expm1div2PS = expPS 2 - 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expPS]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, coeff_expPS, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]
    simp only [expm1div2PS, PowerSeries.coeff_mk, pow_succ]
    ring

lemma two_X_mul_shc :
    PowerSeries.C (2 : ℚ) * PowerSeries.X * shcPS = expPS 1 - expPS (-1) := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expPS]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, coeff_expPS, coeff_expPS]
    simp only [shcPS, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with he | ho
    · rw [if_pos he, Odd.neg_one_pow (he.add_one)]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), Even.neg_one_pow (ho.add_odd odd_one)]
      ring

lemma two_mul_ch :
    PowerSeries.C (2 : ℚ) * chPS = expPS 1 + expPS (-1) := by
  ext n
  rw [PowerSeries.coeff_C_mul, map_add, coeff_expPS, coeff_expPS]
  simp only [chPS, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with he | ho
  · rw [if_pos he, he.neg_one_pow]; ring
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]; ring

lemma expm1div2_mul_B2u : expm1div2PS * B2uPS = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [expm1div2PS, B2uPS, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (2 : ℚ) ^ i / ((i + 1).factorial : ℚ) * ((2 : ℚ) ^ j * _root_.bernoulli j / (j.factorial : ℚ)))]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (2 : ℚ) ^ k / ((k + 1).factorial : ℚ) *
        ((2 : ℚ) ^ (n - k) * _root_.bernoulli (n - k) / ((n - k).factorial : ℚ)) =
      (2 : ℚ) ^ n / ((n + 1).factorial : ℚ) *
        (((n + 1).choose (n - k) : ℚ) * _root_.bernoulli (n - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hcho : ((n + 1).choose (n - k) : ℚ) * ((n - k).factorial : ℚ) * ((k + 1).factorial : ℚ) =
        ((n + 1).factorial : ℚ) := by
      have hsub : n + 1 - (n - k) = k + 1 := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + 1 by omega)
      rw [hsub] at hnat
      exact_mod_cast hnat
    have hpow : (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) = (2 : ℚ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hf1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2, hf3]
    rw [← hcho, ← hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrev : ∑ k ∈ Finset.range (n + 1), (((n + 1).choose (n - k) : ℚ) * _root_.bernoulli (n - k)) =
      ∑ j ∈ Finset.range (n + 1), (((n + 1).choose j : ℚ) * _root_.bernoulli j) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_range] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hrev, _root_.sum_bernoulli (n + 1)]
  cases n with
  | zero => simp
  | succ n => simp

lemma exp_neg_one_mul_expm1div2 : expPS (-1) * expm1div2PS = shcPS := by
  have h2X : PowerSeries.C (2 : ℚ) * PowerSeries.X ≠ 0 := by
    intro h
    have := congr_arg (PowerSeries.coeff 1) h
    simp at this
  refine mul_left_cancel₀ h2X ?_
  calc
    PowerSeries.C 2 * PowerSeries.X * (expPS (-1) * expm1div2PS)
      = expPS (-1) * (PowerSeries.C 2 * PowerSeries.X * expm1div2PS) := by ring
    _ = expPS (-1) * (expPS 2 - 1) := by rw [two_X_mul_expm1div2]
    _ = expPS (-1) * expPS 2 - expPS (-1) := by ring
    _ = expPS 1 - expPS (-1) := by rw [expPS_mul]; norm_num
    _ = PowerSeries.C 2 * PowerSeries.X * shcPS := two_X_mul_shc.symm

lemma shc_mul_B2u_add_X : shcPS * (B2uPS + PowerSeries.X) = chPS := by
  have h2 : PowerSeries.C (2 : ℚ) ≠ 0 := by
    intro h; have := congr_arg PowerSeries.constantCoeff h; simp at this
  refine mul_left_cancel₀ h2 ?_
  have h1 : shcPS * B2uPS = expPS (-1) := by
    rw [← exp_neg_one_mul_expm1div2, mul_assoc, expm1div2_mul_B2u, mul_one]
  calc
    PowerSeries.C 2 * (shcPS * (B2uPS + PowerSeries.X))
      = PowerSeries.C 2 * (shcPS * B2uPS) + PowerSeries.C 2 * PowerSeries.X * shcPS := by ring
    _ = PowerSeries.C 2 * expPS (-1) + (expPS 1 - expPS (-1)) := by rw [h1, two_X_mul_shc]
    _ = expPS 1 + expPS (-1) := by
      have : PowerSeries.C (2 : ℚ) = 1 + 1 := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      rw [this]; ring
    _ = PowerSeries.C 2 * chPS := two_mul_ch.symm

lemma isUnit_shcPS : IsUnit shcPS := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [shcPS]

noncomputable def gPS : PowerSeries ℚ := (↑isUnit_shcPS.unit⁻¹ : PowerSeries ℚ)

lemma shc_mul_g : shcPS * gPS = 1 := by unfold gPS; exact isUnit_shcPS.mul_val_inv
lemma g_mul_shc : gPS * shcPS = 1 := by unfold gPS; exact isUnit_shcPS.val_inv_mul

lemma constantCoeff_gPS : PowerSeries.constantCoeff gPS = 1 := by
  have h1 := congr_arg PowerSeries.constantCoeff shc_mul_g
  rw [map_mul, map_one] at h1
  have hc0 : PowerSeries.constantCoeff shcPS = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [shcPS]
  rw [hc0, one_mul] at h1
  exact h1

lemma ch_mul_g : chPS * gPS = B2uPS + PowerSeries.X := by
  calc
    chPS * gPS = shcPS * (B2uPS + PowerSeries.X) * gPS := by rw [shc_mul_B2u_add_X]
    _ = (B2uPS + PowerSeries.X) * (shcPS * gPS) := by ring
    _ = B2uPS + PowerSeries.X := by rw [shc_mul_g, mul_one]

lemma deriv_X_mul_shc :
    PowerSeries.derivative ℚ (PowerSeries.X * shcPS) = chPS := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
  simp only [shcPS, chPS, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [Nat.factorial_succ]; push_cast
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h1, h2]
  · ring

lemma X_mul_deriv_shc :
    PowerSeries.X * PowerSeries.derivative ℚ shcPS = chPS - shcPS := by
  have h := deriv_X_mul_shc
  rw [Derivation.leibniz, PowerSeries.derivative_X] at h
  simp only [smul_eq_mul, mul_one] at h
  linear_combination h

lemma deriv_ch : PowerSeries.derivative ℚ chPS = PowerSeries.X * shcPS := by
  ext n
  rw [PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    simp [chPS]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [chPS, shcPS, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with he | ho
    · have he2 : Even (n + 2) := he.add even_two
      rw [if_pos he2, if_pos he, Nat.factorial_succ]; push_cast
      have hne1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
    · have ho1 : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      have ho2 : ¬ Even (n + 2) := Nat.not_even_iff_odd.mpr (ho.add_even even_two)
      rw [if_neg ho2, if_neg ho1]; ring

lemma ch_sq_sub_X_sq_shc_sq : chPS ^ 2 - PowerSeries.X ^ 2 * shcPS ^ 2 = 1 := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [map_sub, PowerSeries.derivative_pow, Derivation.leibniz,
      PowerSeries.derivative_pow, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, deriv_ch, PowerSeries.derivative_one]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    have hX := X_mul_deriv_shc
    linear_combination -2 * PowerSeries.X * shcPS * hX
  · simp only [map_sub, map_pow, map_mul, map_one, PowerSeries.constantCoeff_X,
      zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [chPS]

lemma X_mul_deriv_g :
    PowerSeries.X * PowerSeries.derivative ℚ gPS = gPS * (1 - chPS * gPS) := by
  have hdg : PowerSeries.derivative ℚ gPS = -gPS ^ 2 * PowerSeries.derivative ℚ shcPS := by
    unfold gPS
    exact PowerSeries.derivative_inv isUnit_shcPS.unit
  calc
    PowerSeries.X * PowerSeries.derivative ℚ gPS
      = -gPS ^ 2 * (PowerSeries.X * PowerSeries.derivative ℚ shcPS) := by rw [hdg]; ring
    _ = -gPS ^ 2 * (chPS - shcPS) := by rw [X_mul_deriv_shc]
    _ = gPS * (gPS * shcPS - chPS * gPS) := by ring
    _ = gPS * (1 - chPS * gPS) := by rw [g_mul_shc]

lemma X_mul_deriv_g_pow (m : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (gPS ^ m) =
      PowerSeries.C (m : ℚ) * gPS ^ m * (1 - chPS * gPS) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.derivative_pow]
    calc
      PowerSeries.X * (↑(m + 1) * gPS ^ m * PowerSeries.derivative ℚ gPS)
        = PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ m *
            (PowerSeries.X * PowerSeries.derivative ℚ gPS) := by
          simp only [map_natCast]; ring
      _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ m * (gPS * (1 - chPS * gPS)) := by
          rw [X_mul_deriv_g]
      _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 1) * (1 - chPS * gPS) := by
          rw [pow_succ]; ring

lemma coeff_one_sub_ch_mul_g (n : ℕ) :
    PowerSeries.coeff n (1 - chPS * gPS) =
      if Even n ∧ n ≠ 0 then (-1 : ℚ) ^ (n / 2) * 2 * tau (n / 2) else 0 := by
  rw [ch_mul_g, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  simp only [B2uPS, PowerSeries.coeff_mk]
  rcases n with _ | _ | n
  · simp [_root_.bernoulli_zero]
  · simp [_root_.bernoulli_one]; norm_num
  · have hne0 : n + 2 ≠ 0 := by omega
    have hne1 : n + 2 ≠ 1 := by omega
    rw [if_neg hne0, if_neg hne1]
    rcases Nat.even_or_odd (n + 2) with he | ho
    · rw [if_pos ⟨he, hne0⟩]
      obtain ⟨q, hq⟩ := he
      have hq1 : q ≠ 0 := by omega
      have hdiv : (n + 2) / 2 = q := by omega
      have h2q : 2 * q = n + 2 := by omega
      rw [hdiv, tau, if_neg hq1, h2q]
      have hpow2 : (2 : ℚ) * (2 : ℚ) ^ (n + 2 - 1) = (2 : ℚ) ^ (n + 2) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hsign : (-1 : ℚ) ^ q * (-1 : ℚ) ^ (q + 1) = -1 := by
        rw [← pow_add, show q + (q + 1) = 2 * q + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hfac : ((n + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnum : -(2 : ℚ) ^ (n + 2) * _root_.bernoulli (n + 2) =
          (-1 : ℚ) ^ q * 2 * ((-1 : ℚ) ^ (q + 1) * (2 : ℚ) ^ (n + 2 - 1) * _root_.bernoulli (n + 2)) := by
        calc
          -(2 : ℚ) ^ (n + 2) * _root_.bernoulli (n + 2)
            = (-1 : ℚ) * ((2 : ℚ) * (2 : ℚ) ^ (n + 2 - 1)) * _root_.bernoulli (n + 2) := by
              rw [hpow2]; ring
          _ = (-1 : ℚ) ^ q * (-1 : ℚ) ^ (q + 1) * ((2 : ℚ) * (2 : ℚ) ^ (n + 2 - 1)) *
                _root_.bernoulli (n + 2) := by rw [hsign]
          _ = (-1 : ℚ) ^ q * 2 * ((-1 : ℚ) ^ (q + 1) * (2 : ℚ) ^ (n + 2 - 1) *
                _root_.bernoulli (n + 2)) := by ring
      field_simp [hfac]
      linarith
    · rw [if_neg (fun h => Nat.not_even_iff_odd.mpr ho h.1)]
      rw [_root_.bernoulli_eq_zero_of_odd ho (by omega)]
      simp

lemma H_eval_eq_gPS_coeff (d h : ℕ) :
    (H h).eval (d : ℚ) = (-1 : ℚ) ^ h * PowerSeries.coeff (2 * h) (gPS ^ (d + 2)) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero =>
      simp [H_zero, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
    | succ h =>
      have hdiff := congr_arg (PowerSeries.coeff (2 * (h + 1))) (X_mul_deriv_g_pow (d + 2))
      have hsucc : 2 * (h + 1) = (2 * h + 1) + 1 := by omega
      have hlhs : PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2)) * ((2 * (h + 1) : ℕ) : ℚ) =
          PowerSeries.coeff (2 * (h + 1))
            (PowerSeries.C ((d + 2 : ℕ) : ℚ) * gPS ^ (d + 2) * (1 - chPS * gPS)) := by
        rw [← hdiff]
        conv_rhs => rw [hsucc]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        rw [← hsucc]
        push_cast; ring
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a (gPS ^ (d + 2)) * PowerSeries.coeff b (1 - chPS * gPS))] at hlhs
      have hsum_eq : ∑ x ∈ Finset.range (2 * (h + 1) + 1),
          PowerSeries.coeff x (gPS ^ (d + 2)) *
            PowerSeries.coeff (2 * (h + 1) - x) (1 - chPS * gPS) =
          ∑ q ∈ Finset.Icc 1 (h + 1),
            PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)) *
              ((-1 : ℚ) ^ q * 2 * tau q) := by
        have honly : ∑ x ∈ Finset.range (2 * (h + 1) + 1),
            PowerSeries.coeff x (gPS ^ (d + 2)) *
              PowerSeries.coeff (2 * (h + 1) - x) (1 - chPS * gPS) =
            ∑ x ∈ (Finset.range (2 * (h + 1) + 1)).filter
              (fun x => Even (2 * (h + 1) - x) ∧ 2 * (h + 1) - x ≠ 0),
              PowerSeries.coeff x (gPS ^ (d + 2)) *
                ((-1 : ℚ) ^ ((2 * (h + 1) - x) / 2) * 2 * tau ((2 * (h + 1) - x) / 2)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [coeff_one_sub_ch_mul_g]
          split_ifs <;> ring
        rw [honly]
        refine Finset.sum_bij (fun x _ => (2 * (h + 1) - x) / 2) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          rw [Finset.mem_Icc]
          obtain ⟨r, hr⟩ := hx.2.1
          omega
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_filter, Finset.mem_range] at hx1 hx2
          obtain ⟨r1, hr1⟩ := hx1.2.1
          obtain ⟨r2, hr2⟩ := hx2.2.1
          omega
        · intro q hq
          rw [Finset.mem_Icc] at hq
          refine ⟨2 * (h + 1 - q), ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨q, by omega⟩, by omega⟩
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          obtain ⟨r, hr⟩ := hx.2.1
          have hx_eq : 2 * (h + 1 - (2 * (h + 1) - x) / 2) = x := by omega
          rw [hx_eq]
      rw [hsum_eq] at hlhs
      have hrec := congr_arg (Polynomial.eval (d : ℚ)) (mul_H_succ h)
      simp only [eval_mul, eval_C, eval_add, eval_X, eval_finsetSum] at hrec
      have hmul2 : ((h + 1 : ℕ) : ℚ) * (H (h + 1)).eval (d : ℚ) =
          ((h + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (h + 1) * PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2))) := by
        rw [hrec]
        have hlhs2 : ((h + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (h + 1) *
            PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2))) =
            ((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
              tau q * ((-1 : ℚ) ^ (h + 1 - q) * PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2))) := by
          have hlhs' : PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2)) * (2 * ((h + 1 : ℕ) : ℚ)) =
              ((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
                PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)) *
                  ((-1 : ℚ) ^ q * 2 * tau q) := by
            push_cast at hlhs ⊢; linarith
          have hsign : ∀ q ∈ Finset.Icc 1 (h + 1),
              (-1 : ℚ) ^ (h + 1) * (PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)) *
                ((-1 : ℚ) ^ q * 2 * tau q)) =
              2 * (tau q * ((-1 : ℚ) ^ (h + 1 - q) * PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by
            intro q hq
            rw [Finset.mem_Icc] at hq
            have hp : (-1 : ℚ) ^ (h + 1) * (-1 : ℚ) ^ q = (-1 : ℚ) ^ (h + 1 - q) := by
              rw [← pow_add]
              have : h + 1 + q = (h + 1 - q) + 2 * q := by omega
              rw [this, pow_add, pow_mul]; norm_num
            calc
              (-1 : ℚ) ^ (h + 1) * (PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)) *
                ((-1 : ℚ) ^ q * 2 * tau q))
                = 2 * (tau q * (((-1 : ℚ) ^ (h + 1) * (-1 : ℚ) ^ q) *
                    PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by ring
              _ = 2 * (tau q * ((-1 : ℚ) ^ (h + 1 - q) *
                    PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by rw [hp]
          have h2eq : 2 * (((h + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (h + 1) *
              PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2)))) =
              2 * (((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
                tau q * ((-1 : ℚ) ^ (h + 1 - q) * PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by
            calc
              2 * (((h + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (h + 1) *
                  PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2))))
                = (-1 : ℚ) ^ (h + 1) * (PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2)) *
                    (2 * ((h + 1 : ℕ) : ℚ))) := by ring
              _ = ((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
                    (-1 : ℚ) ^ (h + 1) * (PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)) *
                      ((-1 : ℚ) ^ q * 2 * tau q)) := by
                  rw [hlhs', ← mul_assoc, mul_comm ((-1 : ℚ) ^ (h + 1)), mul_assoc, Finset.mul_sum]
              _ = ((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
                    2 * (tau q * ((-1 : ℚ) ^ (h + 1 - q) *
                      PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by
                  rw [Finset.sum_congr rfl hsign]
              _ = 2 * (((d : ℚ) + 2) * ∑ q ∈ Finset.Icc 1 (h + 1),
                    tau q * ((-1 : ℚ) ^ (h + 1 - q) *
                      PowerSeries.coeff (2 * (h + 1 - q)) (gPS ^ (d + 2)))) := by
                  rw [← Finset.mul_sum]; ring
          linarith
        rw [hlhs2]
        congr 1
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_Icc] at hq
        rw [ih (h + 1 - q) (by omega)]
      have hne : ((h + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne hmul2

/-! Second-order ODE identity for `gPS ^ m`: `(D - m - 1)(D - m) F_m = m(m+1) F_{m+2} + m^2 X^2 F_m` -/

lemma gPS_second_order_ode (m : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (PowerSeries.X * PowerSeries.derivative ℚ (gPS ^ m) -
        PowerSeries.C (m : ℚ) * gPS ^ m) -
      PowerSeries.C ((m + 1 : ℕ) : ℚ) *
        (PowerSeries.X * PowerSeries.derivative ℚ (gPS ^ m) - PowerSeries.C (m : ℚ) * gPS ^ m) =
      PowerSeries.C (((m * (m + 1) : ℕ) : ℚ)) * gPS ^ (m + 2) +
        PowerSeries.C (((m ^ 2 : ℕ) : ℚ)) * PowerSeries.X ^ 2 * gPS ^ m := by
  have h1 : PowerSeries.X * PowerSeries.derivative ℚ (gPS ^ m) - PowerSeries.C (m : ℚ) * gPS ^ m =
      -PowerSeries.C (m : ℚ) * gPS ^ (m + 1) * chPS := by
    rw [X_mul_deriv_g_pow m, pow_succ]; ring
  rw [h1]
  have h2 : PowerSeries.X * PowerSeries.derivative ℚ (-PowerSeries.C (m : ℚ) * gPS ^ (m + 1) * chPS) =
      PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 2) * chPS ^ 2 -
      PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 1) * chPS -
      PowerSeries.C (m : ℚ) * PowerSeries.X ^ 2 * gPS ^ m := by
    have hD : PowerSeries.derivative ℚ (-PowerSeries.C (m : ℚ) * gPS ^ (m + 1) * chPS) =
        -PowerSeries.C (m : ℚ) * (PowerSeries.derivative ℚ (gPS ^ (m + 1)) * chPS +
          gPS ^ (m + 1) * PowerSeries.derivative ℚ chPS) := by
      rw [mul_assoc, neg_mul, map_neg, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C]
      simp only [smul_eq_mul]; ring
    rw [hD, deriv_ch]
    have hmul : PowerSeries.X * (-PowerSeries.C (m : ℚ) * (PowerSeries.derivative ℚ (gPS ^ (m + 1)) * chPS +
          gPS ^ (m + 1) * (PowerSeries.X * shcPS))) =
        -PowerSeries.C (m : ℚ) * (PowerSeries.X * PowerSeries.derivative ℚ (gPS ^ (m + 1))) * chPS -
        PowerSeries.C (m : ℚ) * PowerSeries.X ^ 2 * (gPS ^ m * (gPS * shcPS)) := by
      rw [pow_succ]; ring
    rw [hmul, X_mul_deriv_g_pow (m + 1), g_mul_shc, mul_one,
      show gPS ^ (m + 2) = gPS ^ (m + 1) * gPS by rw [pow_succ]]
    ring
  rw [h2]
  have hch2 : chPS ^ 2 = 1 + PowerSeries.X ^ 2 * shcPS ^ 2 := by
    linear_combination ch_sq_sub_X_sq_shc_sq
  have hgsh : gPS ^ (m + 2) * shcPS ^ 2 = gPS ^ m := by
    rw [pow_add, mul_assoc, ← mul_pow, g_mul_shc, one_pow, mul_one]
  calc
    PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 2) * chPS ^ 2 -
        PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 1) * chPS -
        PowerSeries.C (m : ℚ) * PowerSeries.X ^ 2 * gPS ^ m -
        PowerSeries.C ((m + 1 : ℕ) : ℚ) * (-PowerSeries.C (m : ℚ) * gPS ^ (m + 1) * chPS)
      = PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 2) *
          (1 + PowerSeries.X ^ 2 * shcPS ^ 2) -
        PowerSeries.C (m : ℚ) * PowerSeries.X ^ 2 * gPS ^ m := by rw [hch2]; ring
    _ = PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) * gPS ^ (m + 2) +
        (PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ) - PowerSeries.C (m : ℚ)) *
          PowerSeries.X ^ 2 * gPS ^ m := by
        have : gPS ^ (m + 2) * (1 + PowerSeries.X ^ 2 * shcPS ^ 2) =
            gPS ^ (m + 2) + PowerSeries.X ^ 2 * (gPS ^ (m + 2) * shcPS ^ 2) := by ring
        rw [mul_assoc (PowerSeries.C (m : ℚ) * PowerSeries.C ((m + 1 : ℕ) : ℚ)), this, hgsh]; ring
    _ = PowerSeries.C (((m * (m + 1) : ℕ) : ℚ)) * gPS ^ (m + 2) +
        PowerSeries.C (((m ^ 2 : ℕ) : ℚ)) * PowerSeries.X ^ 2 * gPS ^ m := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, map_mul, map_add,
          map_one, map_pow]
        ring

lemma gPS_coeff_rec (m h : ℕ) (hh : 1 ≤ h) :
    (((2 * h : ℕ) : ℚ) - (m : ℚ) - 1) * (((2 * h : ℕ) : ℚ) - (m : ℚ)) *
      PowerSeries.coeff (2 * h) (gPS ^ m) =
    ((m * (m + 1) : ℕ) : ℚ) * PowerSeries.coeff (2 * h) (gPS ^ (m + 2)) +
      ((m ^ 2 : ℕ) : ℚ) * PowerSeries.coeff (2 * (h - 1)) (gPS ^ m) := by
  have heq := congr_arg (PowerSeries.coeff (2 * h)) (gPS_second_order_ode m)
  have hX_deriv : ∀ f : PowerSeries ℚ, ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℚ f) =
        (n : ℚ) * PowerSeries.coeff n f := by
    intro f n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  rw [map_sub, hX_deriv, map_sub, hX_deriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    map_sub, hX_deriv, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at heq
  have h2h : 2 ≤ 2 * h := by omega
  rw [if_pos h2h] at heq
  have hsub : 2 * h - 2 = 2 * (h - 1) := by omega
  rw [hsub] at heq
  push_cast at heq ⊢
  linarith

noncomputable def polyE (d : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range (d + 1), (1 + C (2 * (i : ℚ) - (d : ℚ)) * X)

lemma polyE_coeff_eq_symE (d r : ℕ) :
    (polyE d).coeff r =
      ∑ I ∈ (Finset.range (d + 1)).powersetCard r, ∏ i ∈ I, (2 * (i : ℚ) - (d : ℚ)) := by
  have hgen : ∀ (s : Finset ℕ) (a : ℕ → ℚ) (r : ℕ),
      (∏ i ∈ s, (1 + C (a i) * X)).coeff r = ∑ I ∈ s.powersetCard r, ∏ i ∈ I, a i := by
    intro s a
    induction s using Finset.induction_on with
    | empty =>
      intro r
      cases r with
      | zero => simp
      | succ r =>
        rw [Finset.prod_empty, coeff_one, if_neg (Nat.succ_ne_zero r)]
        symm
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [Finset.mem_powersetCard, Finset.subset_empty] at hI
        rcases hI with ⟨rfl, hc⟩
        simp at hc
    | @insert x s hxs ih =>
      intro r
      rw [Finset.prod_insert hxs, one_add_mul, coeff_add, mul_assoc, coeff_C_mul, ih]
      cases r with
      | zero =>
        simp
      | succ r =>
        rw [coeff_X_mul, ih, Finset.powersetCard_succ_insert hxs, Finset.sum_union]
        · rw [Finset.sum_image (fun A hA B hB h => by
            have hxA : x ∉ A := fun hx => hxs ((Finset.mem_powersetCard.mp hA).1 hx)
            have hxB : x ∉ B := fun hx => hxs ((Finset.mem_powersetCard.mp hB).1 hx)
            calc A = (insert x A).erase x := (Finset.erase_insert hxA).symm
              _ = (insert x B).erase x := by rw [h]
              _ = B := Finset.erase_insert hxB)]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun I hI => ?_
          have hxI : x ∉ I := fun hx => hxs ((Finset.mem_powersetCard.mp hI).1 hx)
          rw [Finset.prod_insert hxI]
        · rw [Finset.disjoint_left]
          intro A hA hA'
          rw [Finset.mem_image] at hA'
          obtain ⟨B, _, rfl⟩ := hA'
          exact hxs ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_insert_self x B))
  exact hgen (Finset.range (d + 1)) (fun i => 2 * (i : ℚ) - (d : ℚ)) r

lemma coeff_comp_neg_X_Q (p : Polynomial ℚ) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1 : ℚ) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, coeff_add, ihp, ihq]; ring
  | monomial n a =>
    rw [monomial_comp, neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : i = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma polyE_comp_neg_X (d : ℕ) : (polyE d).comp (-X) = polyE d := by
  unfold polyE
  rw [prod_comp]
  refine Finset.prod_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_range] at hi1 hi2; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [add_comp, one_comp, mul_comp, C_comp, X_comp]
    have hle : i ≤ d := by omega
    have hcast : ((d - i : ℕ) : ℚ) = (d : ℚ) - (i : ℚ) := Nat.cast_sub hle
    rw [hcast]
    have hcoef : 2 * ((d : ℚ) - (i : ℚ)) - (d : ℚ) = -(2 * (i : ℚ) - (d : ℚ)) := by ring
    rw [hcoef, map_neg]; ring

lemma polyE_coeff_odd (d h : ℕ) : (polyE d).coeff (2 * h + 1) = 0 := by
  have heq := congr_arg (fun p : Polynomial ℚ => p.coeff (2 * h + 1)) (polyE_comp_neg_X d)
  rw [coeff_comp_neg_X_Q] at heq
  have hneg : (-1 : ℚ) ^ (2 * h + 1) = -1 := Odd.neg_one_pow ⟨h, rfl⟩
  rw [hneg] at heq
  linarith

lemma polyE_add_two (d : ℕ) :
    polyE (d + 2) = (1 - C (((d + 2 : ℕ) : ℚ) ^ 2) * X ^ 2) * polyE d := by
  unfold polyE
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  have hmid : ∏ k ∈ Finset.range (d + 1), (1 + C (2 * ((k + 1 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X) =
      ∏ i ∈ Finset.range (d + 1), (1 + C (2 * (i : ℚ) - (d : ℚ)) * X) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 2; congr 1; push_cast; ring
  rw [hmid]
  have hends : (1 + C (2 * ((0 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X) *
      (1 + C (2 * ((d + 2 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X) =
      1 - C (((d + 2 : ℕ) : ℚ) ^ 2) * X ^ 2 := by
    have h0 : 2 * ((0 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ) = -((d + 2 : ℕ) : ℚ) := by ring
    have h1 : 2 * ((d + 2 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ) = ((d + 2 : ℕ) : ℚ) := by ring
    rw [h0, h1, map_neg, map_pow]; ring
  calc
    (∏ k ∈ Finset.range (d + 1), (1 + C (2 * (k : ℚ) - (d : ℚ)) * X)) *
        (1 + C (2 * ((0 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X) *
        (1 + C (2 * ((d + 2 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X)
      = ((1 + C (2 * ((0 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X) *
          (1 + C (2 * ((d + 2 : ℕ) : ℚ) - ((d + 2 : ℕ) : ℚ)) * X)) *
        ∏ k ∈ Finset.range (d + 1), (1 + C (2 * (k : ℚ) - (d : ℚ)) * X) := by ring
    _ = (1 - C (((d + 2 : ℕ) : ℚ) ^ 2) * X ^ 2) *
        ∏ k ∈ Finset.range (d + 1), (1 + C (2 * (k : ℚ) - (d : ℚ)) * X) := by rw [hends]

noncomputable def fallQ (d k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))

lemma fallQ_eq_descFactorial (d k : ℕ) : fallQ d k = ((d + 1).descFactorial k : ℚ) := by
  induction k with
  | zero => simp [fallQ]
  | succ k ih =>
    rw [fallQ, Finset.prod_range_succ, ← fallQ, ih, Nat.descFactorial_succ]
    by_cases h : k ≤ d + 1
    · rw [Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
    · have hgt : d + 1 < k := by omega
      have h0 : (d + 1).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      rw [h0]; simp

lemma descFactorial_add_eq (n a b : ℕ) :
    (n - a).descFactorial b * n.descFactorial a = n.descFactorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, ← add_assoc, Nat.descFactorial_succ, Nat.sub_sub, ← ih]
    ring

lemma fallQ_add_two (d h : ℕ) (hh : 1 ≤ h) :
    fallQ (d + 2) (2 * h) =
      (((d + 2) * (d + 3) : ℕ) : ℚ) * fallQ d (2 * (h - 1)) := by
  rw [fallQ_eq_descFactorial, fallQ_eq_descFactorial]
  have h2h : 2 * h = 2 * (h - 1) + 2 := by omega
  rw [h2h]
  have hnat : (d + 3).descFactorial (2 * (h - 1) + 2) =
      (d + 2) * (d + 3) * (d + 1).descFactorial (2 * (h - 1)) := by
    rw [show 2 * (h - 1) + 2 = (2 * (h - 1) + 1) + 1 by omega]
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    ring
  exact_mod_cast hnat

lemma fallQ_step_two (d h : ℕ) (hh : 1 ≤ h) :
    fallQ d (2 * h) =
      (((d : ℚ) + 3 - (2 * h : ℕ)) * ((d : ℚ) + 2 - (2 * h : ℕ))) * fallQ d (2 * (h - 1)) := by
  have h2h : 2 * h = 2 * (h - 1) + 2 := by omega
  conv_lhs => rw [fallQ, h2h, Finset.prod_range_succ, Finset.prod_range_succ, ← fallQ]
  have hc1 : ((2 * (h - 1) : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - 2 := by
    have : 2 * (h - 1) + 2 = 2 * h := by omega
    have hq : ((2 * (h - 1) : ℕ) : ℚ) + 2 = ((2 * h : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  have hc2 : ((2 * (h - 1) + 1 : ℕ) : ℚ) = ((2 * h : ℕ) : ℚ) - 1 := by
    have : (2 * (h - 1) + 1) + 1 = 2 * h := by omega
    have hq : ((2 * (h - 1) + 1 : ℕ) : ℚ) + 1 = ((2 * h : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  rw [hc1, hc2]; ring

lemma polyE_coeff_zero (d : ℕ) : (polyE d).coeff 0 = 1 := by
  unfold polyE
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

lemma polyE_coeff_eq_fallQ_mul_gPS (d h : ℕ) :
    (polyE d).coeff (2 * h) = fallQ d (2 * h) * PowerSeries.coeff (2 * h) (gPS ^ (d + 2)) := by
  induction d using Nat.strongRecOn generalizing h with
  | ind d ih =>
    rcases d with _ | _ | d
    · cases h with
      | zero =>
        simp [polyE_coeff_zero, fallQ, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
      | succ h =>
        rw [fallQ_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp [polyE, coeff_one, show 2 * (h + 1) ≠ 0 by omega]
    · rcases h with _ | _ | h
      · simp [polyE_coeff_zero, fallQ, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
      · have hg2 : PowerSeries.coeff 2 (gPS ^ 3) = -1 / 2 := by
          have hev := H_eval_eq_gPS_coeff 1 1
          have hH1 : (H 1).eval (1 : ℚ) = 1 / 2 := by
            rw [H_succ, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.sub_self,
              H_zero, tau_one]
            simp only [eval_mul, eval_C, eval_add, eval_X, mul_one]
            norm_num
          simp only [Nat.cast_one] at hev
          rw [hH1] at hev
          norm_num at hev
          linarith
        have hp1 : (polyE 1).coeff 2 = -1 := by
          unfold polyE
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
          simp only [one_mul, Nat.cast_zero, Nat.cast_one]
          have hmul : (1 + C (2 * (0 : ℚ) - 1) * X) * (1 + C (2 * (1 : ℚ) - 1) * X) = 1 - X ^ 2 := by
            rw [show (2 * (0 : ℚ) - 1) = -1 by norm_num, show (2 * (1 : ℚ) - 1) = 1 by norm_num,
              map_neg, map_one]
            ring
          rw [hmul, coeff_sub, coeff_one, coeff_X_pow]
          norm_num
        rw [hp1, hg2, fallQ_eq_descFactorial]
        norm_num [Nat.descFactorial]
      · rw [fallQ_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp only [Nat.cast_zero, zero_mul]
        have hdeg : (polyE 1).natDegree ≤ 2 := by
          simp only [polyE, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
          compute_degree!
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
    · cases h with
      | zero =>
        simp [polyE_coeff_zero, fallQ, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
      | succ h =>
        have hh1 : 1 ≤ h + 1 := by omega
        have hstep := congr_arg (fun p : Polynomial ℚ => p.coeff (2 * (h + 1))) (polyE_add_two d)
        rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
          if_pos (by omega)] at hstep
        have hsub : 2 * (h + 1) - 2 = 2 * h := by omega
        rw [hsub] at hstep
        rw [hstep, ih d (by omega) (h + 1), ih d (by omega) h]
        have hode := gPS_coeff_rec (d + 2) (h + 1) hh1
        have hode' : ((d + 2) * (d + 3) : ℚ) * PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 4)) =
            (((d : ℚ) + 3 - ((2 * (h + 1) : ℕ) : ℚ)) * ((d : ℚ) + 2 - ((2 * (h + 1) : ℕ) : ℚ))) *
              PowerSeries.coeff (2 * (h + 1)) (gPS ^ (d + 2)) -
            (((d + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.coeff (2 * h) (gPS ^ (d + 2)) := by
          have : h + 1 - 1 = h := by omega
          rw [this] at hode
          push_cast at hode ⊢
          linarith
        rw [fallQ_add_two d (h + 1) hh1, fallQ_step_two d (h + 1) hh1]
        have : h + 1 - 1 = h := by omega
        rw [this]
        have hmul := congr_arg (fun x => fallQ d (2 * h) * x) hode'
        push_cast at hmul ⊢
        linarith

lemma polyE_coeff_eq_H_eval (d h : ℕ) :
    (-1 : ℚ) ^ h * (polyE d).coeff (2 * h) = fallQ d (2 * h) * (H h).eval (d : ℚ) := by
  rw [polyE_coeff_eq_fallQ_mul_gPS, H_eval_eq_gPS_coeff]
  ring

/-! ### Part 4: Closed-form balanced Schur polynomial `P_{2n+eps, n}(d)` -/

lemma sum_powersetCard_prod_add {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (A : R) (c : α → R) :
    ∑ I ∈ s.powersetCard k, ∏ i ∈ I, (A + c i) =
      ∑ r ∈ Finset.range (k + 1),
        ((s.card - r).choose (k - r) : R) * A ^ (k - r) *
          ∑ J ∈ s.powersetCard r, ∏ j ∈ J, c j := by
  have hexp : ∀ I ∈ s.powersetCard k,
      ∏ i ∈ I, (A + c i) =
        ∑ J ∈ I.powerset, A ^ (k - J.card) * ∏ j ∈ J, c j := by
    intro I hI
    have hcomm : ∏ i ∈ I, (A + c i) = ∏ i ∈ I, (c i + A) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_powerset] at hJ
    rw [Finset.mem_powersetCard] at hI
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hJ, hI.2, mul_comm]
  rw [Finset.sum_congr rfl hexp]
  have hpair : ∑ I ∈ s.powersetCard k, ∑ J ∈ I.powerset, A ^ (k - J.card) * ∏ j ∈ J, c j =
      ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
        ∑ I ∈ (s.powersetCard k).filter (fun I => J ⊆ I),
          A ^ (k - J.card) * ∏ j ∈ J, c j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨I, J⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.mem_filter] at hp ⊢
      exact ⟨⟨hp.2.trans hp.1.1, by have := Finset.card_le_card hp.2; omega⟩, hp.1, hp.2⟩
    · intro ⟨I1, J1⟩ _ ⟨I2, J2⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro ⟨J, I⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powersetCard] at hp
      refine ⟨⟨I, J⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
      exact ⟨hp.2.1, hp.2.2⟩
    · intro _ _; rfl
  rw [hpair]
  have hcount : ∀ J ∈ s.powerset.filter (fun J => J.card ≤ k),
      ((s.powersetCard k).filter (fun I => J ⊆ I)).card =
        (s.card - J.card).choose (k - J.card) := by
    intro J hJ
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    have hcard : ((s \ J).powersetCard (k - J.card)).card =
        (s.card - J.card).choose (k - J.card) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hJ.1]
    rw [← hcard]
    refine Finset.card_bij (fun I _ => I \ J) ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hI.1.1 le_rfl,
        by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI.2, hI.1.2]⟩
    · intro I1 hI1 I2 hI2 heq
      rw [Finset.mem_filter] at hI1 hI2
      rw [← Finset.sdiff_union_of_subset hI1.2, ← Finset.sdiff_union_of_subset hI2.2, heq]
    · intro K hK
      rw [Finset.mem_powersetCard] at hK
      refine ⟨K ∪ J, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint K J := Finset.disjoint_of_subset_left hK.1 Finset.sdiff_disjoint
        refine ⟨⟨Finset.union_subset (hK.1.trans Finset.sdiff_subset) hJ.1, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hK.2]; omega
      · have hdisj : Disjoint K J := Finset.disjoint_of_subset_left hK.1 Finset.sdiff_disjoint
        rw [Finset.union_sdiff_cancel_right hdisj]
  have hinner : ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
      ∑ I ∈ (s.powersetCard k).filter (fun I => J ⊆ I),
        A ^ (k - J.card) * ∏ j ∈ J, c j =
      ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
        ((s.card - J.card).choose (k - J.card) : R) * A ^ (k - J.card) * ∏ j ∈ J, c j := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const, hcount J hJ, nsmul_eq_mul, mul_assoc]
  rw [hinner]
  have hgroup : ∑ r ∈ Finset.range (k + 1),
      ((s.card - r).choose (k - r) : R) * A ^ (k - r) * ∑ J ∈ s.powersetCard r, ∏ j ∈ J, c j =
      ∑ r ∈ Finset.range (k + 1), ∑ J ∈ s.powersetCard r,
        ((s.card - J.card).choose (k - J.card) : R) * A ^ (k - J.card) * ∏ j ∈ J, c j := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hgroup, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro ⟨r, J⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp
    rw [Finset.mem_filter, Finset.mem_powerset]
    dsimp only
    exact ⟨hp.2.1, by omega⟩
  · intro ⟨r1, J1⟩ hp1 ⟨r2, J2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp1 hp2
    dsimp only at heq
    have hr : r1 = r2 := by rw [← hp1.2.2, ← hp2.2.2, heq]
    exact Sigma.ext hr (heq_of_eq heq)
  · intro J hJ
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    refine ⟨⟨J.card, J⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨by omega, hJ.1, trivial⟩
  · intro _ _; rfl

lemma coeff_balanced_binom (eps n h : ℕ) (heps : eps ≤ 1) (hh : h ≤ n) :
    (((1 + X : Polynomial ℚ) ^ (2 * n + eps - 2 * h) * (1 - X) ^ (2 * h + 1)).coeff n) =
      (-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
        (((2 * n + eps - 2 * h).factorial : ℚ) * ((2 * h + 1).factorial : ℚ) /
          ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) * (n.choose h : ℚ) := by
  induction n generalizing h with
  | zero =>
    have hh0 : h = 0 := by omega
    subst hh0
    interval_cases eps <;> simp [Nat.factorial]
  | succ n ih =>
    induction h with
    | zero =>
      have hsub : 2 * (n + 1) + eps - 0 = 2 * (n + 1) + eps := Nat.sub_zero _
      rw [mul_zero, hsub, zero_add, pow_one, mul_sub, mul_one, coeff_sub, coeff_mul_X,
        coeff_one_add_X_pow ℚ, coeff_one_add_X_pow ℚ]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.factorial_one]
      have hcho1 : ((2 * (n + 1) + eps).choose (n + 1) : ℚ) *
          ((n + 1).factorial : ℚ) * ((n + 1 + eps).factorial : ℚ) =
          ((2 * (n + 1) + eps).factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) + eps by omega)
        rw [show 2 * (n + 1) + eps - (n + 1) = n + 1 + eps by omega] at hnat
        exact_mod_cast hnat
      have hcho2 : ((2 * (n + 1) + eps).choose n : ℚ) *
          (n.factorial : ℚ) * ((n + 2 + eps).factorial : ℚ) =
          ((2 * (n + 1) + eps).factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * (n + 1) + eps by omega)
        rw [show 2 * (n + 1) + eps - n = n + 2 + eps by omega] at hnat
        exact_mod_cast hnat
      have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((n + 2 + eps).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((n + 1 + eps).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf4 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hstep1 : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep2 : ((n + 2 + eps).factorial : ℚ) =
          ((n + 2 + eps : ℕ) : ℚ) * ((n + 1 + eps).factorial : ℚ) := by
        rw [show n + 2 + eps = (n + 1 + eps) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hstep2' : ((n + 1 + 1 + eps).factorial : ℚ) = ((n + 2 + eps).factorial : ℚ) := rfl
      rw [hstep2']
      have hc1 : ((2 * (n + 1) + eps).choose (n + 1) : ℚ) =
          ((2 * (n + 1) + eps).factorial : ℚ) / (((n + 1).factorial : ℚ) * ((n + 1 + eps).factorial : ℚ)) := by
        field_simp [hf1, hf3]; linarith
      have hc2 : ((2 * (n + 1) + eps).choose n : ℚ) =
          ((2 * (n + 1) + eps).factorial : ℚ) / ((n.factorial : ℚ) * ((n + 2 + eps).factorial : ℚ)) := by
        field_simp [hf4, hf2]; linarith
      rw [hc1, hc2, hstep1, hstep2]
      interval_cases eps
      · field_simp [hf4, hf3]; push_cast; ring
      · field_simp [hf4, hf3]; push_cast; ring
    | succ h ihh =>
      have hpoly : (1 + X : Polynomial ℚ) ^ (2 * (n + 1) + eps - 2 * h) * (1 - X) ^ (2 * h + 1) -
          (1 + X) ^ (2 * (n + 1) + eps - 2 * (h + 1)) * (1 - X) ^ (2 * (h + 1) + 1) =
          C 4 * X * ((1 + X) ^ (2 * n + eps - 2 * h) * (1 - X) ^ (2 * h + 1)) := by
        have he1 : 2 * (n + 1) + eps - 2 * h = (2 * n + eps - 2 * h) + 2 := by omega
        have he2 : 2 * (n + 1) + eps - 2 * (h + 1) = 2 * n + eps - 2 * h := by omega
        have he3 : 2 * (h + 1) + 1 = (2 * h + 1) + 2 := by omega
        rw [he1, he2, he3]
        rw [pow_add (1 + X : Polynomial ℚ) (2 * n + eps - 2 * h) 2,
          pow_add (1 - X : Polynomial ℚ) (2 * h + 1) 2]
        have h4 : (1 + X : Polynomial ℚ) ^ 2 - (1 - X) ^ 2 = C 4 * X := by
          have : (C (4 : ℚ) : Polynomial ℚ) = 4 := map_ofNat C 4
          rw [this]; ring
        calc
          (1 + X : Polynomial ℚ) ^ (2 * n + eps - 2 * h) * (1 + X) ^ 2 * (1 - X) ^ (2 * h + 1) -
              (1 + X) ^ (2 * n + eps - 2 * h) * ((1 - X) ^ (2 * h + 1) * (1 - X) ^ 2)
            = ((1 + X) ^ 2 - (1 - X) ^ 2) *
                ((1 + X) ^ (2 * n + eps - 2 * h) * (1 - X) ^ (2 * h + 1)) := by ring
          _ = C 4 * X * ((1 + X) ^ (2 * n + eps - 2 * h) * (1 - X) ^ (2 * h + 1)) := by rw [h4]
      have hrec := congr_arg (fun p : Polynomial ℚ => p.coeff (n + 1)) hpoly
      rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul] at hrec
      rw [ihh (by omega), ih h (by omega)] at hrec
      have hsol : (((1 + X : Polynomial ℚ) ^ (2 * (n + 1) + eps - 2 * (h + 1)) *
          (1 - X) ^ (2 * (h + 1) + 1)).coeff (n + 1)) =
          (-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
            (((2 * (n + 1) + eps - 2 * h).factorial : ℚ) * ((2 * h + 1).factorial : ℚ) /
              (((n + 1).factorial : ℚ) * ((n + 1 + 1 + eps).factorial : ℚ))) * ((n + 1).choose h : ℚ) -
          4 * ((-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
            (((2 * n + eps - 2 * h).factorial : ℚ) * ((2 * h + 1).factorial : ℚ) /
              ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) * (n.choose h : ℚ)) := by
        linarith
      rw [hsol]
      have hA : ((2 * (n + 1) + eps - 2 * h).factorial : ℚ) =
          (((2 * n + eps - 2 * h) + 2 : ℕ) : ℚ) * (((2 * n + eps - 2 * h) + 1 : ℕ) : ℚ) *
            ((2 * n + eps - 2 * h).factorial : ℚ) := by
        rw [show 2 * (n + 1) + eps - 2 * h = ((2 * n + eps - 2 * h) + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hB : ((2 * (h + 1) + 1).factorial : ℚ) =
          ((2 * h + 3 : ℕ) : ℚ) * ((2 * h + 2 : ℕ) : ℚ) * ((2 * h + 1).factorial : ℚ) := by
        rw [show 2 * (h + 1) + 1 = (2 * h + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * h + 2 = (2 * h + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hC : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hD : ((n + 1 + 1 + eps).factorial : ℚ) =
          ((n + 2 + eps : ℕ) : ℚ) * ((n + 1 + eps).factorial : ℚ) := by
        rw [show n + 1 + 1 + eps = (n + 1 + eps) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hch1 : ((n + 1).choose h : ℚ) * ((n + 1 - h : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) := by
        have hnat : (n + 1).choose h * (n + 1 - h) = (n + 1) * n.choose h := by
          have h3 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n + 1 by omega)
          have h4 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
          have h5 : (n + 1 - h).factorial = (n + 1 - h) * (n - h).factorial := by
            rw [show n + 1 - h = (n - h) + 1 by omega, Nat.factorial_succ]
          have h6 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          rw [h5, h6] at h3
          have hpos : 0 < h.factorial * (n - h).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          nlinarith
        exact_mod_cast hnat
      have hch2 : ((n + 1).choose (h + 1) : ℚ) * ((h + 1 : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) := by
        have hnat : (n + 1).choose (h + 1) * (h + 1) = (n + 1) * n.choose h := by
          have h3 := Nat.choose_mul_factorial_mul_factorial (show h + 1 ≤ n + 1 by omega)
          have h4 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
          have h5 : (h + 1).factorial = (h + 1) * h.factorial := Nat.factorial_succ h
          have h6 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          have h7 : n + 1 - (h + 1) = n - h := by omega
          rw [h5, h6, h7] at h3
          have hpos : 0 < h.factorial * (n - h).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          nlinarith
        exact_mod_cast hnat
      have hsub_eq : 2 * (n + 1) + eps - 2 * (h + 1) = 2 * n + eps - 2 * h := by omega
      rw [hsub_eq, hA, hB, hC, hD, pow_succ]
      have hf1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((n + 1 + eps).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2 : ((n + 2 + eps : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hh1 : ((h + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnh : ((n + 1 - h : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch1' : ((n + 1).choose h : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) / ((n + 1 - h : ℕ) : ℚ) := by
        rw [eq_div_iff hnh]; linarith
      have hch2' : ((n + 1).choose (h + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) / ((h + 1 : ℕ) : ℚ) := by
        rw [eq_div_iff hh1]; linarith
      rw [hch1', hch2']
      set M : ℚ := (-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
        ((((2 * n + eps - 2 * h).factorial : ℚ) * ((2 * h + 1).factorial : ℚ)) /
          ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) * (n.choose h : ℚ)
      have hL : (-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
            ((((2 * n + eps - 2 * h + 2 : ℕ) : ℚ) * ((2 * n + eps - 2 * h + 1 : ℕ) : ℚ) *
              ((2 * n + eps - 2 * h).factorial : ℚ)) * ((2 * h + 1).factorial : ℚ) /
              ((((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ)) *
                (((n + 2 + eps : ℕ) : ℚ) * ((n + 1 + eps).factorial : ℚ)))) *
            (((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) / ((n + 1 - h : ℕ) : ℚ)) -
          4 * M =
          M * (((((2 * n + eps - 2 * h + 2 : ℕ) : ℚ) * ((2 * n + eps - 2 * h + 1 : ℕ) : ℚ)) /
            (((n + 2 + eps : ℕ) : ℚ) * ((n + 1 - h : ℕ) : ℚ))) - 4) := by
        dsimp only [M]; field_simp [hf1, hf2, hn1, hn2, hnh]
      have hR : (-1 : ℚ) ^ h * (-1 : ℚ) * (2 : ℚ) ^ eps *
            (((2 * n + eps - 2 * h).factorial : ℚ) *
              (((2 * h + 3 : ℕ) : ℚ) * ((2 * h + 2 : ℕ) : ℚ) * ((2 * h + 1).factorial : ℚ)) /
              ((((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ)) *
                (((n + 2 + eps : ℕ) : ℚ) * ((n + 1 + eps).factorial : ℚ)))) *
            (((n + 1 : ℕ) : ℚ) * (n.choose h : ℚ) / ((h + 1 : ℕ) : ℚ)) =
          M * (-((((2 * h + 3 : ℕ) : ℚ) * ((2 * h + 2 : ℕ) : ℚ)) /
            (((n + 2 + eps : ℕ) : ℚ) * ((h + 1 : ℕ) : ℚ)))) := by
        dsimp only [M]; field_simp [hf1, hf2, hn1, hn2, hh1]
      rw [hL, hR]
      congr 1
      have hcast1 : ((n + 1 - h : ℕ) : ℚ) = (n : ℚ) + 1 - (h : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hcast2 : ((2 * n + eps - 2 * h : ℕ) : ℚ) = 2 * (n : ℚ) + (eps : ℚ) - 2 * (h : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      field_simp [hn2, hnh, hh1]
      push_cast
      rw [hcast1, hcast2]
      interval_cases eps <;> push_cast <;> ring

noncomputable def S (n : ℕ) : Polynomial ℚ :=
  ∑ h ∈ Finset.range (n + 1),
    C ((n.choose h : ℚ) * ((2 * h + 1).factorial : ℚ)) * X ^ (2 * n - 2 * h) * H h

noncomputable def kappa (n : ℕ) : ℚ :=
  1 / ((4 : ℚ) ^ n * (n.factorial : ℚ) * ((n + 1).factorial : ℚ))

noncomputable def Pbal (n eps : ℕ) : Polynomial ℚ :=
  C (kappa n / (((n + 2 : ℕ) : ℚ) ^ eps)) * X ^ eps * S n

noncomputable def Fbal (n eps : ℕ) : Polynomial ℚ :=
  (Pbal n eps).comp (X + C ((2 * n + eps - 1 : ℕ) : ℚ))

lemma schurCoefficient_balanced_eq (n eps d : ℕ) (hn : 1 ≤ n) (heps : eps ≤ 1) :
    (OMA.S_arxiv_2611_24563.schurCoefficient (2 * n + eps) n d : ℚ) =
      fallQ d (2 * n + eps) * (Pbal n eps).eval (d : ℚ) := by
  set k := 2 * n + eps
  have hschur : (OMA.S_arxiv_2611_24563.schurCoefficient k n d : ℚ) =
      ((1 - X) * (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)).coeff n := by
    unfold OMA.S_arxiv_2611_24563.schurCoefficient
    rw [if_neg (by omega), Int.cast_sub, sub_mul, one_mul, coeff_sub]
    have hX : (X * (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)).coeff n =
        ((OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)).coeff (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      exact coeff_X_mul _ _
    rw [hX]
    simp [Polynomial.coeff_map]
  rw [hschur]
  have hchern : (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) =
      ∑ r ∈ Finset.range (k + 1),
        C (((d + 1 - r).choose (k - r) : ℚ) * ((d : ℚ) / 2) ^ (k - r) * (1 / 2 : ℚ) ^ r *
            (polyE d).coeff r) *
          (1 + X) ^ (k - r) * (1 - X) ^ r := by
    unfold OMA.S_arxiv_2611_24563.chernAtOne
    rw [Polynomial.map_sum]
    have hmap_range : ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∏ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).map (Int.castRingHom ℚ) =
        ∑ I ∈ (Finset.range (d + 1)).powersetCard k,
          ∏ i ∈ I, (C ((d : ℚ) / 2) * (1 + X) + C ((2 * (i : ℚ) - (d : ℚ)) / 2) * (1 - X)) := by
      have huniv := OMA.R_arxiv_2611_24563_R1.univ_fin_map_val (d + 1)
      rw [← huniv, Finset.powersetCard_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Polynomial.map_prod]
      change ∏ i ∈ I, _ = ∏ i ∈ I.map ⟨Fin.val, Fin.val_injective⟩, _
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X]
      simp only [eq_intCast, Int.cast_natCast, Function.Embedding.coeFn_mk]
      have hle : i.val ≤ d := by omega
      rw [Nat.cast_sub hle]
      have ha : C ((d : ℚ) / 2) + C ((2 * (i.val : ℚ) - (d : ℚ)) / 2) = C (i.val : ℚ) := by
        rw [← C_add]; congr 1; ring
      have hb : C ((d : ℚ) / 2) - C ((2 * (i.val : ℚ) - (d : ℚ)) / 2) =
          C ((d : ℚ) - (i.val : ℚ)) := by
        rw [← C_sub]; congr 1; ring
      linear_combination -(ha + hb * X)
    rw [hmap_range]
    rw [sum_powersetCard_prod_add (Finset.range (d + 1)) k
      (C ((d : ℚ) / 2) * (1 + X)) (fun i => C ((2 * (i : ℚ) - (d : ℚ)) / 2) * (1 - X))]
    rw [Finset.card_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hJprod : ∑ J ∈ (Finset.range (d + 1)).powersetCard r,
        ∏ j ∈ J, (C ((2 * (j : ℚ) - (d : ℚ)) / 2) * (1 - X)) =
        C ((1 / 2 : ℚ) ^ r * (polyE d).coeff r) * (1 - X) ^ r := by
      rw [polyE_coeff_eq_symE, C_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
      have hCprod : ∏ j ∈ J, C ((2 * (j : ℚ) - (d : ℚ)) / 2) =
          C ((1 / 2 : ℚ) ^ r * ∏ j ∈ J, (2 * (j : ℚ) - (d : ℚ))) := by
        rw [← map_prod]
        congr 1
        have : ∀ j ∈ J, (2 * (j : ℚ) - (d : ℚ)) / 2 = (1 / 2 : ℚ) * (2 * (j : ℚ) - (d : ℚ)) :=
          fun _ _ => by ring
        rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
          (Finset.mem_powersetCard.mp hJ).2]
      rw [hCprod, C_mul]
    rw [hJprod, mul_pow, ← C_pow]
    simp only [map_mul, C_eq_natCast]
    ring
  rw [hchern, Finset.mul_sum, finsetSum_coeff]
  have heven_only : ∑ r ∈ Finset.range (k + 1),
      ((1 - X) * (C (((d + 1 - r).choose (k - r) : ℚ) * ((d : ℚ) / 2) ^ (k - r) * (1 / 2 : ℚ) ^ r *
          (polyE d).coeff r) * (1 + X) ^ (k - r) * (1 - X) ^ r)).coeff n =
      ∑ h ∈ Finset.range (n + 1),
        ((1 - X) * (C (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
            (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h)) *
          (1 + X) ^ (k - 2 * h) * (1 - X) ^ (2 * h))).coeff n := by
    have hfilt : ∑ r ∈ Finset.range (k + 1),
        ((1 - X) * (C (((d + 1 - r).choose (k - r) : ℚ) * ((d : ℚ) / 2) ^ (k - r) * (1 / 2 : ℚ) ^ r *
            (polyE d).coeff r) * (1 + X) ^ (k - r) * (1 - X) ^ r)).coeff n =
        ∑ r ∈ (Finset.range (k + 1)).filter Even,
          ((1 - X) * (C (((d + 1 - r).choose (k - r) : ℚ) * ((d : ℚ) / 2) ^ (k - r) * (1 / 2 : ℚ) ^ r *
              (polyE d).coeff r) * (1 + X) ^ (k - r) * (1 - X) ^ r)).coeff n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases Nat.even_or_odd r with he | ho
      · rw [if_pos he]
      · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
        obtain ⟨m, rfl⟩ := ho
        rw [polyE_coeff_odd d m]; simp
    rw [hfilt]
    refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_filter, Finset.mem_range] at hr; rw [Finset.mem_range]; omega
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_filter] at hr1 hr2
      obtain ⟨a1, ha1⟩ := hr1.2; obtain ⟨a2, ha2⟩ := hr2.2; omega
    · intro h hh; rw [Finset.mem_range] at hh
      exact ⟨2 * h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨h, by omega⟩⟩, by omega⟩
    · intro r hr; rw [Finset.mem_filter] at hr
      obtain ⟨a, ha⟩ := hr.2
      have : 2 * (r / 2) = r := by omega
      rw [this]
  rw [heven_only]
  simp only [Pbal, S, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_range] at hh
  have hrearr : ((1 - X) * (C (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
      (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h)) *
      (1 + X) ^ (k - 2 * h) * (1 - X) ^ (2 * h))).coeff n =
      ((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
        (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h) *
        (((1 + X : Polynomial ℚ) ^ (k - 2 * h) * (1 - X) ^ (2 * h + 1)).coeff n) := by
    have : (1 - X) * (C (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
        (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h)) *
        (1 + X) ^ (k - 2 * h) * (1 - X) ^ (2 * h)) =
        C (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
          (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h)) *
          ((1 + X) ^ (k - 2 * h) * (1 - X) ^ (2 * h + 1)) := by
      rw [pow_succ]; ring
    rw [this, coeff_C_mul]
  rw [hrearr, coeff_balanced_binom eps n h heps (by omega)]
  have hfall_split : ((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((k - 2 * h).factorial : ℚ) *
      fallQ d (2 * h) = fallQ d k := by
    rw [fallQ_eq_descFactorial, fallQ_eq_descFactorial]
    have hnat : (d + 1 - 2 * h).choose (k - 2 * h) * (k - 2 * h).factorial *
        (d + 1).descFactorial (2 * h) = (d + 1).descFactorial k := by
      rw [mul_comm ((d + 1 - 2 * h).choose (k - 2 * h)),
        ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_add_eq]
      congr 1; omega
    exact_mod_cast hnat
  have hpow2 : ((d : ℚ) / 2) ^ (k - 2 * h) * (1 / 2 : ℚ) ^ (2 * h) * (2 : ℚ) ^ eps =
      (d : ℚ) ^ (2 * n - 2 * h) * (d : ℚ) ^ eps / (4 : ℚ) ^ n := by
    have hk1 : k - 2 * h = (2 * n - 2 * h) + eps := by omega
    rw [hk1, div_pow, pow_add, pow_add, one_div_pow]
    have h4 : (2 : ℚ) ^ (2 * n - 2 * h) * (2 : ℚ) ^ (2 * h) = (4 : ℚ) ^ n := by
      rw [← pow_add, show 2 * n - 2 * h + 2 * h = 2 * n by omega, pow_mul]; norm_num
    have h2ne : (2 : ℚ) ^ eps ≠ 0 := by positivity
    have h4ne : (4 : ℚ) ^ n ≠ 0 := by positivity
    field_simp [h2ne, h4ne]
    rw [← h4]; ring
  have hkap : kappa n / (((n + 2 : ℕ) : ℚ) ^ eps) =
      1 / ((4 : ℚ) ^ n * (n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ)) := by
    unfold kappa
    interval_cases eps
    · simp
    · rw [pow_one]
      have hfac : ((n + 1 + 1).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hf0, hf1, h4, hn2]
  have hE := polyE_coeff_eq_H_eval d h
  rw [hkap]
  have hf1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n + 1 + eps).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4ne : (4 : ℚ) ^ n ≠ 0 := by positivity
  calc
    ((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((d : ℚ) / 2) ^ (k - 2 * h) *
        (1 / 2 : ℚ) ^ (2 * h) * (polyE d).coeff (2 * h) *
        ((-1 : ℚ) ^ h * (2 : ℚ) ^ eps *
          (((k - 2 * h).factorial : ℚ) * ((2 * h + 1).factorial : ℚ) /
            ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) * (n.choose h : ℚ))
      = (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((k - 2 * h).factorial : ℚ)) *
          ((-1 : ℚ) ^ h * (polyE d).coeff (2 * h)) *
          (((d : ℚ) / 2) ^ (k - 2 * h) * (1 / 2 : ℚ) ^ (2 * h) * (2 : ℚ) ^ eps) *
          (((n.choose h : ℚ) * ((2 * h + 1).factorial : ℚ)) /
            ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) := by ring
    _ = (((d + 1 - 2 * h).choose (k - 2 * h) : ℚ) * ((k - 2 * h).factorial : ℚ) *
          fallQ d (2 * h)) * (H h).eval (d : ℚ) *
          ((d : ℚ) ^ (2 * n - 2 * h) * (d : ℚ) ^ eps / (4 : ℚ) ^ n) *
          (((n.choose h : ℚ) * ((2 * h + 1).factorial : ℚ)) /
            ((n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ))) := by
        rw [hE, hpow2]; ring
    _ = fallQ d k *
          (1 / ((4 : ℚ) ^ n * (n.factorial : ℚ) * ((n + 1 + eps).factorial : ℚ)) *
            (d : ℚ) ^ eps *
            ((n.choose h : ℚ) * ((2 * h + 1).factorial : ℚ) * (d : ℚ) ^ (2 * n - 2 * h) *
              (H h).eval (d : ℚ))) := by
        rw [hfall_split]; field_simp [hf1, hf2, h4ne]

lemma eq_Fbal_of_eval_eq (n eps : ℕ) (hn : 1 ≤ n) (heps : eps ≤ 1) (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient (2 * n + eps) n d : ℚ) =
      ((Finset.range (2 * n + eps)).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - ((2 * n + eps : ℕ) : ℚ))) :
    F = Fbal n eps := by
  have hinf : ∀ s : ℕ, F.eval (s : ℚ) = (Fbal n eps).eval (s : ℚ) := by
    intro s
    set d := s + (2 * n + eps) - 1
    have hd1 : (d : ℚ) + 1 - ((2 * n + eps : ℕ) : ℚ) = (s : ℚ) := by
      have : d + 1 = s + (2 * n + eps) := by omega
      have hq : (d : ℚ) + 1 = (s : ℚ) + ((2 * n + eps : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    have hd2 : (s : ℚ) + ((2 * n + eps - 1 : ℕ) : ℚ) = (d : ℚ) := by
      have : s + (2 * n + eps - 1) = d := by omega
      exact_mod_cast this
    have h1 := hF d
    have h2 := schurCoefficient_balanced_eq n eps d hn heps
    have hfall_ne : fallQ d (2 * n + eps) ≠ 0 := by
      rw [fallQ_eq_descFactorial]
      exact Nat.cast_ne_zero.mpr (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
    have heq : fallQ d (2 * n + eps) * F.eval (s : ℚ) =
        fallQ d (2 * n + eps) * (Fbal n eps).eval (s : ℚ) := by
      unfold fallQ at *
      rw [← hd1, ← h1, h2, Fbal, eval_comp, eval_add, eval_X, eval_C, hd1, hd2]
    exact mul_left_cancel₀ hfall_ne heq
  have hsub : (F - Fbal n eps) = 0 := by
    by_contra hne
    have hroots : ∀ s : ℕ, (s : ℚ) ∈ (F - Fbal n eps).roots := fun s =>
      (mem_roots hne).mpr (by simp [hinf s])
    let m := (F - Fbal n eps).roots.card + 1
    have hsub_fin : ((Finset.range m).image (fun s : ℕ => (s : ℚ))).val ⊆ (F - Fbal n eps).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨s, _, rfl⟩ := hx
      exact hroots s
    have hle : ((Finset.range m).image (fun s : ℕ => (s : ℚ))).card ≤ (F - Fbal n eps).roots.card := by
      exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub_fin)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
    omega
  exact sub_eq_zero.mp hsub

/-! ### Part 5: Coefficient monotonicity of `S n` and Enestrom-Kakeya disk bound -/

lemma S_coeff_props (n : ℕ) :
    (∀ i, i ≤ 2 * n → 0 < (S n).coeff i) ∧ (∀ i, 2 * n < i → (S n).coeff i = 0) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold S
    rw [finsetSum_coeff]
    have hnn : ∀ h ∈ Finset.range (n + 1),
        0 ≤ (C ((n.choose h : ℚ) * ((2 * h + 1).factorial : ℚ)) * X ^ (2 * n - 2 * h) * H h).coeff i := by
      intro h _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact H_coeff_nonneg _ _
      · exact le_rfl
    set h0 := n - i / 2
    have hh0 : h0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hh0)
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    have hch : 0 < (n.choose h0 : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hfac : 0 < ((2 * h0 + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hH : 0 < (H h0).coeff (i - (2 * n - 2 * h0)) := (H_coeff_props h0).1 _ (by omega)
    positivity
  · unfold S
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [Finset.mem_range] at hh
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [(H_coeff_props h).2 _ (by omega), mul_zero]
    · rw [mul_zero]

lemma S_natDegree (n : ℕ) : (S n).natDegree = 2 * n := by
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact fun i hi => (S_coeff_props n).2 i hi
  · exact le_natDegree_of_ne_zero (ne_of_gt ((S_coeff_props n).1 (2 * n) le_rfl))

lemma S_coeff_ratio (n i : ℕ) (hi : i < 2 * n) :
    (S n).coeff i ≤ ((n + 1 : ℕ) : ℚ) * (S n).coeff (i + 1) := by
  have hident : (C ((n + 1 : ℕ) : ℚ) - X) * S n =
      (1 - X) * X ^ (2 * n) +
      ∑ h ∈ Finset.range n,
        C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) * X ^ (2 * n - 2 * (h + 1)) *
          ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1) +
            C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h) := by
    unfold S
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, zero_add, Nat.factorial_one,
      mul_one, Nat.sub_zero, C_1, one_mul, H_zero]
    have hsplit : ∀ h ∈ Finset.range n,
        (C ((n + 1 : ℕ) : ℚ) - X) *
          (C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
            X ^ (2 * n - 2 * (h + 1)) * H (h + 1)) =
        C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
          X ^ (2 * n - 2 * (h + 1)) * ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1)) +
        C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) * ((n - (h + 1) : ℕ) : ℚ)) *
          X ^ (2 * n - 2 * (h + 1)) * H (h + 1) := by
      intro h hh
      rw [Finset.mem_range] at hh
      have hcast : ((n + 1 : ℕ) : ℚ) = ((h + 2 : ℕ) : ℚ) + ((n - (h + 1) : ℕ) : ℚ) := by
        have : n + 1 = (h + 2) + (n - (h + 1)) := by omega
        exact_mod_cast this
      rw [hcast]
      simp only [map_add, map_mul]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h0 : (C ((n + 1 : ℕ) : ℚ) - X) * X ^ (2 * n) =
        (1 - X) * X ^ (2 * n) + C (n : ℚ) * X ^ (2 * n) := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    rw [h0]
    have hshift : C (n : ℚ) * X ^ (2 * n) +
        ∑ h ∈ Finset.range n,
          C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) * ((n - (h + 1) : ℕ) : ℚ)) *
            X ^ (2 * n - 2 * (h + 1)) * H (h + 1) =
        ∑ h ∈ Finset.range n,
          C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
            X ^ (2 * n - 2 * (h + 1)) *
              (C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ (f := fun h =>
          C ((Nat.choose (m + 1) (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) *
            (((m + 1) - (h + 1) : ℕ) : ℚ)) * X ^ (2 * (m + 1) - 2 * (h + 1)) * H (h + 1))]
        simp only [Nat.sub_self, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (f := fun h =>
          C ((Nat.choose (m + 1) (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
            X ^ (2 * (m + 1) - 2 * (h + 1)) *
              (C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h))]
        rw [add_comm (C ((m + 1 : ℕ) : ℚ) * X ^ (2 * (m + 1)))]
        congr 1
        · refine Finset.sum_congr rfl fun h hh => ?_
          rw [Finset.mem_range] at hh
          have hch : ((m + 1).choose (h + 1) : ℚ) * ((m + 1 - (h + 1) : ℕ) : ℚ) =
              ((m + 1).choose (h + 2) : ℚ) * ((h + 2 : ℕ) : ℚ) := by
            have hnat : (m + 1).choose (h + 1) * (m - h) = (m + 1).choose (h + 2) * (h + 2) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial (show h + 1 ≤ m + 1 by omega)
              have h2 := Nat.choose_mul_factorial_mul_factorial (show h + 2 ≤ m + 1 by omega)
              have hf1 : (h + 2).factorial = (h + 2) * (h + 1).factorial := Nat.factorial_succ _
              have hf2 : (m + 1 - (h + 1)).factorial = (m - h) * (m + 1 - (h + 2)).factorial := by
                rw [show m + 1 - (h + 1) = (m + 1 - (h + 2)) + 1 by omega, Nat.factorial_succ]
                congr 1; omega
              rw [hf2] at h1; rw [hf1] at h2
              have hpos : 0 < (h + 1).factorial * (m + 1 - (h + 2)).factorial :=
                Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
              nlinarith
            have hsub : m + 1 - (h + 1) = m - h := by omega
            rw [hsub]; exact_mod_cast hnat
          have hfac : ((2 * (h + 2) + 1).factorial : ℚ) =
              ((4 * (h + 2) + 2 : ℕ) : ℚ) * ((h + 2 : ℕ) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) := by
            rw [show 2 * (h + 2) + 1 = (2 * (h + 1) + 2) + 1 by omega, Nat.factorial_succ,
              show 2 * (h + 1) + 2 = (2 * (h + 1) + 1) + 1 by omega, Nat.factorial_succ]
            push_cast; ring
          have hpow : X ^ (2 * (m + 1) - 2 * (h + 2)) * X ^ 2 =
              (X ^ (2 * (m + 1) - 2 * (h + 1)) : Polynomial ℚ) := by
            rw [← pow_add]; congr 1; omega
          have hne : ((4 * (h + 2) + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hcoef : ((m + 1).choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) *
              ((m + 1 - (h + 1) : ℕ) : ℚ) =
              ((m + 1).choose (h + 2) : ℚ) * ((2 * (h + 2) + 1).factorial : ℚ) *
                (1 / ((4 * (h + 2) + 2 : ℕ) : ℚ)) := by
            rw [hfac]; field_simp [hne]; linarith
          calc
            C (((m + 1).choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) *
                ((m + 1 - (h + 1) : ℕ) : ℚ)) * X ^ (2 * (m + 1) - 2 * (h + 1)) * H (h + 1)
              = C (((m + 1).choose (h + 2) : ℚ) * ((2 * (h + 2) + 1).factorial : ℚ)) *
                  C (1 / ((4 * (h + 2) + 2 : ℕ) : ℚ)) *
                  (X ^ (2 * (m + 1) - 2 * (h + 2)) * X ^ 2) * H (h + 1) := by
                rw [hcoef, C_mul, hpow]
            _ = C (((m + 1).choose (h + 2) : ℚ) * ((2 * (h + 2) + 1).factorial : ℚ)) *
                  X ^ (2 * (m + 1) - 2 * (h + 2)) *
                  (C (1 / ((4 * (h + 2) + 2 : ℕ) : ℚ)) * X ^ 2 * H (h + 1)) := by ring
        · simp only [zero_add, Nat.choose_one_right, H_zero, mul_one]
          have hpow : X ^ (2 * (m + 1) - 2) * X ^ 2 = (X ^ (2 * (m + 1)) : Polynomial ℚ) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hc : C (((m + 1 : ℕ) : ℚ) * ((2 + 1).factorial : ℚ)) *
              C (1 / ((4 + 2 : ℕ) : ℚ)) = C ((m + 1 : ℕ) : ℚ) := by
            rw [← C_mul]; congr 1; norm_num [Nat.factorial]; ring
          rw [← hpow, ← hc]; ring
    calc
      (∑ h ∈ Finset.range n,
          C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
            X ^ (2 * n - 2 * (h + 1)) * ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1))) +
        (∑ h ∈ Finset.range n,
          C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) * ((n - (h + 1) : ℕ) : ℚ)) *
            X ^ (2 * n - 2 * (h + 1)) * H (h + 1)) +
        ((1 - X) * X ^ (2 * n) + C (n : ℚ) * X ^ (2 * n))
        = (1 - X) * X ^ (2 * n) +
          ((∑ h ∈ Finset.range n,
            C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) *
              X ^ (2 * n - 2 * (h + 1)) * ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1))) +
          (C (n : ℚ) * X ^ (2 * n) +
            ∑ h ∈ Finset.range n,
              C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ) * ((n - (h + 1) : ℕ) : ℚ)) *
                X ^ (2 * n - 2 * (h + 1)) * H (h + 1))) := by abel
      _ = (1 - X) * X ^ (2 * n) +
          ∑ h ∈ Finset.range n,
            C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) * X ^ (2 * n - 2 * (h + 1)) *
              ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1) +
                C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h) := by
          rw [hshift, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun h _ => by ring
  have hc := congr_arg (fun p : Polynomial ℚ => p.coeff (i + 1)) hident
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul] at hc
  have hrhs_nn : 0 ≤ ((1 - X) * X ^ (2 * n) +
      ∑ h ∈ Finset.range n,
        C ((n.choose (h + 1) : ℚ) * ((2 * (h + 1) + 1).factorial : ℚ)) * X ^ (2 * n - 2 * (h + 1)) *
          ((C ((h + 2 : ℕ) : ℚ) - X) * H (h + 1) +
            C (1 / ((4 * (h + 1) + 2 : ℕ) : ℚ)) * X ^ 2 * H h)).coeff (i + 1) := by
    rw [coeff_add, finsetSum_coeff]
    refine add_nonneg ?_ (Finset.sum_nonneg fun h _ => ?_)
    · rw [sub_mul, one_mul, coeff_sub, coeff_X_pow, coeff_X_mul, coeff_X_pow]
      have hne : i ≠ 2 * n := by omega
      rw [if_neg hne]
      split_ifs <;> norm_num
    · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact H_balanced_coeff_nonneg _ _
      · exact le_rfl
  linarith

lemma enestrom_kakeya_disk (p : Polynomial ℚ) (D : ℕ) (R : ℝ) (hR : 0 < R)
    (hdeg : p.natDegree = D) (hpos : ∀ i, i ≤ D → 0 < p.coeff i)
    (hratio : ∀ i, i < D → (p.coeff i : ℝ) ≤ R * (p.coeff (i + 1) : ℝ))
    (z : ℂ) (hz : (p.map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖z‖ ≤ R := by
  by_contra hgt
  push Not at hgt
  set w : ℂ := z / (R : ℂ)
  have hw : 1 < ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)]
    rwa [one_lt_div hR]
  set c : ℕ → ℝ := fun i => R ^ i * (p.coeff i : ℝ)
  have hc_pos : ∀ i, i ≤ D → 0 < c i := fun i hi =>
    mul_pos (pow_pos hR i) (by exact_mod_cast hpos i hi)
  have hc_mono : ∀ i, i < D → c i ≤ c (i + 1) := by
    intro i hi
    show R ^ i * (p.coeff i : ℝ) ≤ R ^ (i + 1) * (p.coeff (i + 1) : ℝ)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hratio i hi) (pow_nonneg (le_of_lt hR) i)
  have hsum_zero : ∑ i ∈ Finset.range (D + 1), (c i : ℂ) * w ^ i = 0 := by
    have hev : (p.map (algebraMap ℚ ℂ)).eval z =
        ∑ i ∈ Finset.range (D + 1), ((p.coeff i : ℚ) : ℂ) * z ^ i := by
      rw [eval_eq_sum_range' (show (p.map (algebraMap ℚ ℂ)).natDegree < D + 1 by
        rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hdeg]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map]; rfl
    rw [hev] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast, w, div_pow]
    have hRne : (R : ℂ) ^ i ≠ 0 := pow_ne_zero i (Complex.ofReal_ne_zero.mpr (ne_of_gt hR))
    field_simp [hRne]
  have hab : (c D : ℂ) * w ^ (D + 1) =
      (c 0 : ℂ) + ∑ i ∈ Finset.range D, ((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1) := by
    have h0 : (1 - w) * ∑ i ∈ Finset.range (D + 1), (c i : ℂ) * w ^ i = 0 := by
      rw [hsum_zero, mul_zero]
    have htel : (1 - w) * ∑ i ∈ Finset.range (D + 1), (c i : ℂ) * w ^ i =
        (c 0 : ℂ) + (∑ i ∈ Finset.range D, ((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1)) -
          (c D : ℂ) * w ^ (D + 1) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      rw [Finset.sum_range_succ' (f := fun i => (c i : ℂ) * w ^ i),
        Finset.sum_range_succ (f := fun i => w * ((c i : ℂ) * w ^ i))]
      simp only [pow_zero, mul_one, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      have hshift : ∑ x ∈ Finset.range D, w * ((c x : ℂ) * w ^ x) =
          ∑ x ∈ Finset.range D, (c x : ℂ) * w ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
      rw [hshift, pow_succ]; ring
    linear_combination -h0 + htel
  have hnorm_lhs : c D * ‖w‖ ^ (D + 1) = ‖(c D : ℂ) * w ^ (D + 1)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hc_pos D le_rfl))]
  have hnorm_rhs : ‖(c 0 : ℂ) + ∑ i ∈ Finset.range D, ((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
      c D * ‖w‖ ^ D := by
    have h1 := norm_add_le (c 0 : ℂ) (∑ i ∈ Finset.range D, ((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1))
    have h2 := norm_sum_le (Finset.range D) (fun i => ((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1))
    have h3 : ‖(c 0 : ℂ)‖ ≤ c 0 * ‖w‖ ^ D := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hc_pos 0 (Nat.zero_le D)))]
      have : 1 ≤ ‖w‖ ^ D := one_le_pow₀ (le_of_lt hw)
      nlinarith [hc_pos 0 (Nat.zero_le D)]
    have h4 : ∑ i ∈ Finset.range D, ‖((c (i + 1) - c i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
        ∑ i ∈ Finset.range D, (c (i + 1) - c i) * ‖w‖ ^ D := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hdiff : 0 ≤ c (i + 1) - c i := sub_nonneg.mpr (hc_mono i hi)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hw) (by omega)) hdiff
    have h5 : c 0 * ‖w‖ ^ D + ∑ i ∈ Finset.range D, (c (i + 1) - c i) * ‖w‖ ^ D = c D * ‖w‖ ^ D := by
      rw [← Finset.sum_mul, Finset.sum_range_sub c D]; ring
    linarith
  rw [hab] at hnorm_lhs
  have hle : c D * ‖w‖ ^ (D + 1) ≤ c D * ‖w‖ ^ D := by linarith
  rw [pow_succ] at hle
  have hposD : 0 < c D * ‖w‖ ^ D := mul_pos (hc_pos D le_rfl) (pow_pos (by linarith) D)
  nlinarith

/-! ### Part 6: Open sector Gauss-Lucas & Turan derivative ULC -/

def InSector (z : ℂ) : Prop :=
  z.re + z.im < 0 ∧ z.re - z.im < 0

lemma inSector_ne_zero {z : ℂ} (hz : InSector z) : z ≠ 0 := by
  intro h; rw [h] at hz; simp [InSector] at hz

lemma inSector_of_shift_disk (c R : ℝ) (h2R : 2 * R ^ 2 < c ^ 2) (hc : 0 < c)
    (z : ℂ) (hdisk : ‖z + (c : ℂ)‖ ≤ R) : InSector z := by
  set w : ℂ := z + (c : ℂ)
  have hre : z.re = w.re - c := by simp [w]
  have him : z.im = w.im := by simp [w]
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ R ^ 2 := by
    have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    have hRnn : 0 ≤ R := le_trans hnn hdisk
    nlinarith
  constructor <;> rw [hre, him]
  · have : (w.re + w.im) ^ 2 ≤ 2 * (w.re ^ 2 + w.im ^ 2) := by nlinarith [sq_nonneg (w.re - w.im)]
    nlinarith
  · have : (w.re - w.im) ^ 2 ≤ 2 * (w.re ^ 2 + w.im ^ 2) := by nlinarith [sq_nonneg (w.re + w.im)]
    nlinarith

lemma inSector_neg_nat (m : ℕ) (hm : 0 < m) : InSector (-(m : ℂ)) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor <;> simp <;> linarith

lemma deriv_mul_X_sub_C_eval (a z : ℂ) (q : Polynomial ℂ) :
    ((X - C a) * q).derivative.eval z = q.eval z + (z - a) * q.derivative.eval z := by
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C]

lemma prod_list_deriv_div_eval (c : ℂ) (L : List ℂ) (z : ℂ)
    (hne : ∀ a ∈ L, z ≠ a) :
    (C c * (L.map (fun a => X - C a)).prod).derivative.eval z =
      (C c * (L.map (fun a => X - C a)).prod).eval z * (L.map (fun a => (z - a)⁻¹)).sum := by
  induction L with
  | nil =>
    simp
  | cons a L ih =>
    have hza : z ≠ a := hne a List.mem_cons_self
    have hL : ∀ b ∈ L, z ≠ b := fun b hb => hne b (List.mem_cons_of_mem a hb)
    have hih := ih hL
    have hp : C c * ((a :: L).map (fun b => X - C b)).prod =
        (X - C a) * (C c * (L.map (fun b => X - C b)).prod) := by
      simp only [List.map_cons, List.prod_cons]; ring
    rw [hp, deriv_mul_X_sub_C_eval, eval_mul (p := X - C a), eval_sub, eval_X, eval_C, hih]
    simp only [List.map_cons, List.sum_cons]
    have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
    field_simp [hsub]

lemma deriv_roots_inSector (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, p.eval z = 0 → InSector z) :
    ∀ z : ℂ, p.derivative.eval z = 0 → InSector z := by
  intro z hz
  by_contra hnot
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hsplits := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplits
  obtain ⟨L, hL⟩ := Quotient.exists_rep p.roots
  have hLprod : p = C p.leadingCoeff * (L.map (fun a => X - C a)).prod := by
    conv_lhs => rw [← hfac, ← hL]
    rfl
  have hmem : ∀ a ∈ L, InSector a := by
    intro a ha
    have ham : a ∈ p.roots := by rw [← hL]; exact Multiset.mem_coe.mpr ha
    exact hroots a ((mem_roots hp0).mp ham)
  have hne : ∀ a ∈ L, z ≠ a := by
    intro a ha hza; rw [hza] at hnot; exact hnot (hmem a ha)
  have hpz : p.eval z ≠ 0 := fun h0 => hnot (hroots z h0)
  have hder := prod_list_deriv_div_eval p.leadingCoeff L z hne
  rw [← hLprod, hz] at hder
  have hsum0 : (L.map (fun a => (z - a)⁻¹)).sum = 0 :=
    (mul_eq_zero.mp hder.symm).resolve_left hpz
  cases L with
  | nil =>
    have hdeg0 : p.natDegree = 0 := by rw [← hsplits, ← hL]; rfl
    omega
  | cons a0 L' =>
    have hnot' : 0 ≤ z.re + z.im ∨ 0 ≤ z.re - z.im := by
      unfold InSector at hnot; push Not at hnot
      by_cases h1 : z.re + z.im < 0
      · exact Or.inr (hnot h1)
      · exact Or.inl (not_lt.mp h1)
    rcases hnot' with hplus | hminus
    · have hterm_pos : ∀ a ∈ (a0 :: L'), 0 < ((z - a)⁻¹).re - ((z - a)⁻¹).im := by
        intro a ha
        have hia := hmem a ha
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne a ha)
        have hns : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr hza
        rw [Complex.inv_re, Complex.inv_im]
        have hnum : 0 < (z - a).re + (z - a).im := by
          simp only [Complex.sub_re, Complex.sub_im]; linarith [hia.1]
        have hrew : (z - a).re / Complex.normSq (z - a) -
            (-(z - a).im / Complex.normSq (z - a)) =
            ((z - a).re + (z - a).im) / Complex.normSq (z - a) := by ring
        rw [hrew]
        exact div_pos hnum hns
      have hsum_pos : ∀ (M : List ℂ), M ≠ [] → (∀ a ∈ M, 0 < ((z - a)⁻¹).re - ((z - a)⁻¹).im) →
          0 < ((M.map (fun a => (z - a)⁻¹)).sum).re - ((M.map (fun a => (z - a)⁻¹)).sum).im := by
        intro M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons x xs ihM =>
          intro _ hM
          simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im]
          have hx := hM x List.mem_cons_self
          cases xs with
          | nil => simpa using hx
          | cons y ys =>
            have hxs := ihM (List.cons_ne_nil y ys) (fun b hb => hM b (List.mem_cons_of_mem x hb))
            linarith
      have hpos := hsum_pos (a0 :: L') (List.cons_ne_nil a0 L') hterm_pos
      rw [hsum0] at hpos; simp at hpos
    · have hterm_pos : ∀ a ∈ (a0 :: L'), 0 < ((z - a)⁻¹).re + ((z - a)⁻¹).im := by
        intro a ha
        have hia := hmem a ha
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne a ha)
        have hns : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr hza
        rw [Complex.inv_re, Complex.inv_im]
        have hnum : 0 < (z - a).re - (z - a).im := by
          simp only [Complex.sub_re, Complex.sub_im]; linarith [hia.2]
        have hrew : (z - a).re / Complex.normSq (z - a) +
            (-(z - a).im / Complex.normSq (z - a)) =
            ((z - a).re - (z - a).im) / Complex.normSq (z - a) := by ring
        rw [hrew]
        exact div_pos hnum hns
      have hsum_pos : ∀ (M : List ℂ), M ≠ [] → (∀ a ∈ M, 0 < ((z - a)⁻¹).re + ((z - a)⁻¹).im) →
          0 < ((M.map (fun a => (z - a)⁻¹)).sum).re + ((M.map (fun a => (z - a)⁻¹)).sum).im := by
        intro M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons x xs ihM =>
          intro _ hM
          simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im]
          have hx := hM x List.mem_cons_self
          cases xs with
          | nil => simpa using hx
          | cons y ys =>
            have hxs := ihM (List.cons_ne_nil y ys) (fun b hb => hM b (List.mem_cons_of_mem x hb))
            linarith
      have hpos := hsum_pos (a0 :: L') (List.cons_ne_nil a0 L') hterm_pos
      rw [hsum0] at hpos; simp at hpos

lemma natDegree_derivative_complex (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
    have hlc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      have : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = ((p.natDegree - 1 + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlc hcast

lemma iterate_deriv_natDegree_complex (p : Polynomial ℂ) (r : ℕ) (hr : r ≤ p.natDegree) :
    (derivative^[r] p).natDegree = p.natDegree - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 1 ≤ (derivative^[r] p).natDegree := by rw [ih (by omega)]; omega
    rw [natDegree_derivative_complex _ h1, ih (by omega)]; omega

lemma iterate_deriv_roots_inSector (p : Polynomial ℂ) (r : ℕ) (hr : r < p.natDegree)
    (hroots : ∀ z : ℂ, p.eval z = 0 → InSector z) :
    ∀ z : ℂ, (derivative^[r] p).eval z = 0 → InSector z := by
  induction r with
  | zero => simpa using hroots
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hdeg : 1 ≤ (derivative^[r] p).natDegree := by
      rw [iterate_deriv_natDegree_complex p r (by omega)]; omega
    exact deriv_roots_inSector _ hdeg (ih (by omega))

lemma deriv2_mul_X_sub_C_eval (a : ℂ) (q : Polynomial ℂ) :
    ((X - C a) * q).derivative.derivative.eval 0 =
      2 * q.derivative.eval 0 - a * q.derivative.derivative.eval 0 := by
  have h1 : ((X - C a) * q).derivative = q + (X - C a) * q.derivative := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [h1, derivative_add, eval_add, deriv_mul_X_sub_C_eval]
  ring

lemma turan_identity (c : ℂ) (L : List ℂ) (hne : ∀ a ∈ L, a ≠ 0) :
    ((C c * (L.map (fun a => X - C a)).prod).derivative.eval 0) ^ 2 -
      (C c * (L.map (fun a => X - C a)).prod).eval 0 *
        (C c * (L.map (fun a => X - C a)).prod).derivative.derivative.eval 0 =
      ((C c * (L.map (fun a => X - C a)).prod).eval 0) ^ 2 *
        (L.map (fun a => (a ^ 2)⁻¹)).sum := by
  induction L with
  | nil =>
    simp
  | cons a L ih =>
    have ha : a ≠ 0 := hne a List.mem_cons_self
    have hL : ∀ b ∈ L, b ≠ 0 := fun b hb => hne b (List.mem_cons_of_mem a hb)
    have hih := ih hL
    have hV : C c * ((a :: L).map (fun b => X - C b)).prod =
        (X - C a) * (C c * (L.map (fun b => X - C b)).prod) := by
      simp only [List.map_cons, List.prod_cons]; ring
    rw [hV, deriv_mul_X_sub_C_eval, deriv2_mul_X_sub_C_eval, eval_mul (p := X - C a),
      eval_sub, eval_X, eval_C]
    simp only [zero_sub, List.map_cons, List.sum_cons]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    set Q : Polynomial ℂ := C c * (L.map (fun b => X - C b)).prod
    calc
      (Q.eval 0 + -a * Q.derivative.eval 0) ^ 2 -
          -a * Q.eval 0 * (2 * Q.derivative.eval 0 - a * Q.derivative.derivative.eval 0)
        = (Q.eval 0) ^ 2 + a ^ 2 * ((Q.derivative.eval 0) ^ 2 -
            Q.eval 0 * Q.derivative.derivative.eval 0) := by ring
      _ = (Q.eval 0) ^ 2 + a ^ 2 * ((Q.eval 0) ^ 2 * (L.map (fun b => (b ^ 2)⁻¹)).sum) := by
          rw [hih]
      _ = (-a * Q.eval 0) ^ 2 * ((a ^ 2)⁻¹ + (L.map (fun b => (b ^ 2)⁻¹)).sum) := by
          field_simp [ha2]

lemma re_inv_sq_pos {a : ℂ} (ha : InSector a) : 0 < ((a ^ 2)⁻¹).re := by
  have ha0 : a ≠ 0 := inSector_ne_zero ha
  have hns : 0 < Complex.normSq (a ^ 2) := Complex.normSq_pos.mpr (pow_ne_zero 2 ha0)
  rw [Complex.inv_re]
  have hre : (a ^ 2).re = (a.re + a.im) * (a.re - a.im) := by
    rw [sq, Complex.mul_re]; ring
  rw [hre]
  exact div_pos (mul_pos_of_neg_of_neg ha.1 ha.2) hns

lemma iterate_deriv_map (p : Polynomial ℚ) (r : ℕ) :
    derivative^[r] (p.map (algebraMap ℚ ℂ)) = (derivative^[r] p).map (algebraMap ℚ ℂ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]

lemma ulc_of_roots_inSector (p : Polynomial ℚ) (r : ℕ) (hr : r + 2 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, (p.map (algebraMap ℚ ℂ)).eval z = 0 → InSector z) :
    ((r + 2 : ℕ) : ℚ) * p.coeff r * p.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (p.coeff (r + 1)) ^ 2 := by
  set pC : Polynomial ℂ := p.map (algebraMap ℚ ℂ)
  have hdegC : pC.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p
  set V : Polynomial ℂ := derivative^[r] pC
  have hVdeg : 2 ≤ V.natDegree := by
    rw [iterate_deriv_natDegree_complex pC r (by omega), hdegC]; omega
  have hVne : V ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hVroots : ∀ z : ℂ, V.eval z = 0 → InSector z :=
    iterate_deriv_roots_inSector pC r (by omega) hroots
  have hsplits := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits V)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplits
  obtain ⟨L, hL⟩ := Quotient.exists_rep V.roots
  have hLprod : V = C V.leadingCoeff * (L.map (fun a => X - C a)).prod := by
    conv_lhs => rw [← hfac, ← hL]
    rfl
  have hLsec : ∀ a ∈ L, InSector a := by
    intro a ha
    have ham : a ∈ V.roots := by rw [← hL]; exact Multiset.mem_coe.mpr ha
    exact hVroots a ((mem_roots hVne).mp ham)
  have htur := turan_identity V.leadingCoeff L (fun a ha => inSector_ne_zero (hLsec a ha))
  rw [← hLprod] at htur
  have hsum_nn : 0 ≤ ((L.map (fun a => (a ^ 2)⁻¹)).sum).re := by
    have hgen : ∀ (M : List ℂ), (∀ a ∈ M, InSector a) →
        0 ≤ ((M.map (fun a => (a ^ 2)⁻¹)).sum).re := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ihM =>
        intro hM
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        exact add_nonneg (le_of_lt (re_inv_sq_pos (hM x List.mem_cons_self)))
          (ihM (fun b hb => hM b (List.mem_cons_of_mem x hb)))
    exact hgen L hLsec
  have heval_k : ∀ k : ℕ, (derivative^[k] pC).eval 0 =
      ((((k.factorial : ℚ) * p.coeff k : ℚ) : ℝ) : ℂ) := by
    intro k
    rw [iterate_deriv_map, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    simp only [eq_ratCast, Complex.ofReal_ratCast]
  have hV0 : V.eval 0 = ((((r.factorial : ℚ) * p.coeff r : ℚ) : ℝ) : ℂ) := heval_k r
  have hV1 : V.derivative.eval 0 =
      (((((r + 1).factorial : ℚ) * p.coeff (r + 1) : ℚ) : ℝ) : ℂ) := by
    have : V.derivative = derivative^[r + 1] pC := (Function.iterate_succ_apply' derivative r pC).symm
    rw [this]; exact heval_k (r + 1)
  have hV2 : V.derivative.derivative.eval 0 =
      (((((r + 2).factorial : ℚ) * p.coeff (r + 2) : ℚ) : ℝ) : ℂ) := by
    have : V.derivative.derivative = derivative^[r + 2] pC := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [this]; exact heval_k (r + 2)
  have hre_tur := congr_arg Complex.re htur
  rw [hV0, hV1, hV2] at hre_tur
  have hrhs_nn : 0 ≤ ((((((r.factorial : ℚ) * p.coeff r : ℚ) : ℝ) : ℂ) ^ 2 *
      (L.map (fun a => (a ^ 2)⁻¹)).sum)).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg _) hsum_nn
  have hlhs_re : ((((((r + 1).factorial : ℚ) * p.coeff (r + 1) : ℚ) : ℝ) : ℂ) ^ 2 -
      ((((r.factorial : ℚ) * p.coeff r : ℚ) : ℝ) : ℂ) *
        (((((r + 2).factorial : ℚ) * p.coeff (r + 2) : ℚ) : ℝ) : ℂ)).re =
      (((((r + 1).factorial : ℚ) * p.coeff (r + 1)) ^ 2 -
        ((r.factorial : ℚ) * p.coeff r) * (((r + 2).factorial : ℚ) * p.coeff (r + 2)) : ℚ) : ℝ) := by
    norm_cast
  rw [hlhs_re] at hre_tur
  have hq_nn : (0 : ℚ) ≤ (((r + 1).factorial : ℚ) * p.coeff (r + 1)) ^ 2 -
      ((r.factorial : ℚ) * p.coeff r) * (((r + 2).factorial : ℚ) * p.coeff (r + 2)) := by
    have : (0 : ℝ) ≤ (((((r + 1).factorial : ℚ) * p.coeff (r + 1)) ^ 2 -
        ((r.factorial : ℚ) * p.coeff r) * (((r + 2).factorial : ℚ) * p.coeff (r + 2)) : ℚ) : ℝ) := by
      linarith
    exact_mod_cast this
  have hf1 : ((r + 1).factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((r + 2).factorial : ℚ) =
      ((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hf1, hf2] at hq_nn
  have hfactor : (((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) * p.coeff (r + 1)) ^ 2 -
      ((r.factorial : ℚ) * p.coeff r) *
        (((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) * p.coeff (r + 2)) =
      ((r.factorial : ℚ) ^ 2 * ((r + 1 : ℕ) : ℚ)) *
        (((r + 1 : ℕ) : ℚ) * (p.coeff (r + 1)) ^ 2 -
          ((r + 2 : ℕ) : ℚ) * p.coeff r * p.coeff (r + 2)) := by ring
  rw [hfactor] at hq_nn
  have hpos : (0 : ℚ) < (r.factorial : ℚ) ^ 2 * ((r + 1 : ℕ) : ℚ) := by
    have : (0 : ℚ) < (r.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    positivity
  have hsub_nn : 0 ≤ ((r + 1 : ℕ) : ℚ) * (p.coeff (r + 1)) ^ 2 -
      ((r + 2 : ℕ) : ℚ) * p.coeff r * p.coeff (r + 2) :=
    nonneg_of_mul_nonneg_right hq_nn hpos
  linarith

lemma Fbal_natDegree (n eps : ℕ) : (Fbal n eps).natDegree = 2 * n + eps := by
  unfold Fbal Pbal
  have hkap_pos : (0 : ℚ) < kappa n / (((n + 2 : ℕ) : ℚ) ^ eps) := by
    unfold kappa
    have hf1 : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hf2 : (0 : ℚ) < ((n + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    positivity
  have hS_ne : S n ≠ 0 := by
    intro h
    have := (S_coeff_props n).1 0 (Nat.zero_le _)
    rw [h] at this; simp at this
  have hX_ne : (X : Polynomial ℚ) ^ eps ≠ 0 := pow_ne_zero eps X_ne_zero
  have hPdeg : (C (kappa n / (((n + 2 : ℕ) : ℚ) ^ eps)) * X ^ eps * S n).natDegree =
      2 * n + eps := by
    rw [mul_assoc, natDegree_C_mul (ne_of_gt hkap_pos), natDegree_mul hX_ne hS_ne,
      natDegree_X_pow, S_natDegree]
    omega
  rw [natDegree_comp, hPdeg, natDegree_X_add_C, mul_one]

lemma S_roots_disk (n : ℕ) (z : ℂ) (hz : ((S n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖z‖ ≤ ((n + 1 : ℕ) : ℝ) := by
  refine enestrom_kakeya_disk (S n) (2 * n) ((n + 1 : ℕ) : ℝ) (by positivity)
    (S_natDegree n) (S_coeff_props n).1 ?_ z hz
  intro i hi
  exact_mod_cast S_coeff_ratio n i hi

lemma Fbal_roots_inSector (n eps : ℕ) (hn : 5 ≤ n) (heps : eps ≤ 1)
    (z : ℂ) (hz : ((Fbal n eps).map (algebraMap ℚ ℂ)).eval z = 0) :
    InSector z := by
  set cNat := 2 * n + eps - 1
  have hmap : (Fbal n eps).map (algebraMap ℚ ℂ) =
      C ((kappa n / (((n + 2 : ℕ) : ℚ) ^ eps) : ℚ) : ℂ) * (X + C (cNat : ℂ)) ^ eps *
        ((S n).map (algebraMap ℚ ℂ)).comp (X + C (cNat : ℂ)) := by
    unfold Fbal Pbal
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    simp only [mul_comp, C_comp, pow_comp, X_comp, eq_ratCast, map_natCast, cNat]
  rw [hmap, eval_mul, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C, eval_comp,
    eval_add, eval_X, eval_C] at hz
  have hkap_ne : ((kappa n / (((n + 2 : ℕ) : ℚ) ^ eps) : ℚ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℚ) < kappa n / (((n + 2 : ℕ) : ℚ) ^ eps) := by
      unfold kappa
      have hf1 : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hf2 : (0 : ℚ) < ((n + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
      positivity
    exact Rat.cast_ne_zero.mpr (ne_of_gt hpos)
  rcases mul_eq_zero.mp hz with hleft | hSroot
  · rcases mul_eq_zero.mp hleft with h0 | hpow
    · exact absurd h0 hkap_ne
    · have hz0 : z + (cNat : ℂ) = 0 := eq_zero_of_pow_eq_zero hpow
      have hzeq : z = -(cNat : ℂ) := eq_neg_of_add_eq_zero_left hz0
      rw [hzeq]
      exact inSector_neg_nat cNat (by omega)
  · have hdisk : ‖z + ((cNat : ℝ) : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa using S_roots_disk n (z + (cNat : ℂ)) hSroot
    have h2R : 2 * (((n + 1 : ℕ) : ℝ)) ^ 2 < ((cNat : ℝ)) ^ 2 := by
      have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcge : 2 * (n : ℝ) - 1 ≤ (cNat : ℝ) := by
        have : 2 * n - 1 ≤ cNat := by omega
        have hq : ((2 * n - 1 : ℕ) : ℝ) ≤ (cNat : ℝ) := by exact_mod_cast this
        have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      push_cast
      nlinarith
    have hcpos : (0 : ℝ) < (cNat : ℝ) := Nat.cast_pos.mpr (by omega)
    exact inSector_of_shift_disk (cNat : ℝ) ((n + 1 : ℕ) : ℝ) h2R hcpos z hdisk

lemma ulc_Fbal_ge_five (n eps : ℕ) (hn : 5 ≤ n) (heps : eps ≤ 1)
    (r : ℕ) (hr : r + 2 ≤ 2 * n + eps) :
    ((r + 2 : ℕ) : ℚ) * (Fbal n eps).coeff r * (Fbal n eps).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Fbal n eps).coeff (r + 1)) ^ 2 := by
  refine ulc_of_roots_inSector (Fbal n eps) r ?_ (Fbal_roots_inSector n eps hn heps)
  rw [Fbal_natDegree]; exact hr

/-! ### Part 7: Finite base cases `n = 1, 2, 3, 4` (`k = 2..9`) -/

lemma ulc_of_C_mul (c : ℚ) (Q : Polynomial ℚ) (r : ℕ)
    (h : ((r + 2 : ℕ) : ℚ) * Q.coeff r * Q.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (Q.coeff (r + 1)) ^ 2) :
    ((r + 2 : ℕ) : ℚ) * (C c * Q).coeff r * (C c * Q).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((C c * Q).coeff (r + 1)) ^ 2 := by
  simp only [coeff_C_mul]
  have h1 : ((r + 2 : ℕ) : ℚ) * (c * Q.coeff r) * (c * Q.coeff (r + 2)) =
      c ^ 2 * (((r + 2 : ℕ) : ℚ) * Q.coeff r * Q.coeff (r + 2)) := by ring
  have h2 : ((r + 1 : ℕ) : ℚ) * (c * Q.coeff (r + 1)) ^ 2 =
      c ^ 2 * (((r + 1 : ℕ) : ℚ) * (Q.coeff (r + 1)) ^ 2) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

lemma coeff_comp_X_add_C (p : Polynomial ℚ) (D : ℕ) (c : ℚ) (hD : p.natDegree ≤ D) (i : ℕ) :
    (p.comp (X + C c)).coeff i =
      ∑ j ∈ Finset.range (D + 1), p.coeff j * (c ^ (j - i) * (j.choose i : ℚ)) := by
  have hp : p = ∑ j ∈ Finset.range (D + 1), C (p.coeff j) * X ^ j := by
    have hmon : ∑ j ∈ Finset.range (D + 1), C (p.coeff j) * X ^ j =
        ∑ j ∈ Finset.range (D + 1), monomial j (p.coeff j) :=
      Finset.sum_congr rfl fun j _ => C_mul_X_pow_eq_monomial
    rw [hmon]
    exact as_sum_range' p (D + 1) (by omega)
  have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (q : Polynomial ℚ),
      (∑ j ∈ s, f j).comp q = ∑ j ∈ s, (f j).comp q := by
    intro s f q
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_comp, ih]
  conv_lhs => rw [hp]
  rw [hsum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_C_pow]

noncomputable def Qe (n : ℕ) : Polynomial ℚ := (S n).comp (X + C ((2 * n - 1 : ℕ) : ℚ))
noncomputable def Qo (n : ℕ) : Polynomial ℚ := (X * S n).comp (X + C ((2 * n : ℕ) : ℚ))

lemma Fbal_even_eq (n : ℕ) : Fbal n 0 = C (kappa n) * Qe n := by
  unfold Fbal Pbal Qe
  simp only [pow_zero, div_one, mul_one, add_zero, mul_comp, C_comp]

lemma Fbal_odd_eq (n : ℕ) :
    Fbal n 1 = C (kappa n / ((n + 2 : ℕ) : ℚ)) * Qo n := by
  unfold Fbal Pbal Qo
  simp only [pow_one, Nat.add_sub_cancel, mul_assoc, mul_comp, C_comp]

lemma H_one_eq : H 1 = C (1 / 3) + C (1 / 6) * X := by
  apply Polynomial.ext; intro i
  rw [H_succ, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.sub_self,
    H_zero, tau_one, mul_one]
  rcases i with _ | _ | i <;>
    (simp [coeff_X, coeff_C]; try norm_num)

lemma H_two_eq : H 2 = C (1 / 15) + C (11 / 180) * X + C (1 / 72) * X ^ 2 := by
  apply Polynomial.ext; intro i
  rw [H_succ, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [Nat.reduceAdd, Nat.reduceSub, H_one_eq, H_zero, tau_one, tau_two, mul_one]
  rcases i with _ | _ | _ | i <;>
    (simp [coeff_C_mul, coeff_X_add_C_mul, coeff_add, coeff_X_pow, coeff_X, coeff_C]; try norm_num)

lemma H_three_eq :
    H 3 = C (2 / 189) + C (151 / 11340) * X + C (1 / 180) * X ^ 2 + C (1 / 1296) * X ^ 3 := by
  apply Polynomial.ext; intro i
  rw [H_succ, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [Nat.reduceAdd, Nat.reduceSub, H_two_eq, H_one_eq, H_zero,
    tau_one, tau_two, tau_three, mul_one]
  rcases i with _ | _ | _ | _ | i <;>
    (simp [coeff_C_mul, coeff_X_add_C_mul, coeff_add, coeff_X_pow, coeff_X, coeff_C]; try norm_num)

lemma H_four_eq :
    H 4 = C (1 / 675) + C (31 / 13608) * X + C (1781 / 1360800) * X ^ 2 +
      C (13 / 38880) * X ^ 3 + C (1 / 31104) * X ^ 4 := by
  apply Polynomial.ext; intro i
  rw [H_succ, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  simp only [Nat.reduceAdd, Nat.reduceSub, H_three_eq, H_two_eq, H_one_eq, H_zero,
    tau_one, tau_two, tau_three, tau_four, mul_one]
  rcases i with _ | _ | _ | _ | _ | i <;>
    (simp [coeff_C_mul, coeff_X_add_C_mul, coeff_add, coeff_X_pow, coeff_X, coeff_C]; try norm_num)

lemma S_one_coeff (j : ℕ) :
    (S 1).coeff j = match j with
      | 0 => 2
      | 1 => 1
      | 2 => 1
      | _ => 0 := by
  unfold S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, H_zero, H_one_eq, Nat.choose, Nat.factorial]
  rcases j with _ | _ | _ | j <;>
    (simp [coeff_add, coeff_C_mul, coeff_X, coeff_C]; try norm_num)

lemma S_two_coeff (j : ℕ) :
    (S 2).coeff j = match j with
      | 0 => 8
      | 1 => 22 / 3
      | 2 => 17 / 3
      | 3 => 2
      | 4 => 1
      | _ => 0 := by
  unfold S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, H_zero, H_one_eq, H_two_eq, Nat.choose, Nat.factorial]
  rcases j with _ | _ | _ | _ | _ | j <;>
    simp [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C, mul_assoc] <;>
    norm_num

lemma S_three_coeff (j : ℕ) :
    (S 3).coeff j = match j with
      | 0 => 160 / 3
      | 1 => 604 / 9
      | 2 => 52
      | 3 => 233 / 9
      | 4 => 11
      | 5 => 3
      | 6 => 1
      | _ => 0 := by
  unfold S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, H_zero, H_one_eq, H_two_eq, H_three_eq, Nat.choose, Nat.factorial]
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;>
    simp [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C, mul_assoc] <;>
    norm_num

lemma S_four_coeff (j : ℕ) :
    (S 4).coeff j = match j with
      | 0 => 2688 / 5
      | 1 => 2480 / 3
      | 2 => 10324 / 15
      | 3 => 3508 / 9
      | 4 => 515 / 3
      | 5 => 536 / 9
      | 6 => 18
      | 7 => 4
      | 8 => 1
      | _ => 0 := by
  unfold S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, H_zero, H_one_eq, H_two_eq, H_three_eq, H_four_eq, Nat.choose, Nat.factorial]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C, mul_assoc] <;>
    norm_num

lemma coeff_Qe (n i : ℕ) :
    (Qe n).coeff i =
      ∑ j ∈ Finset.range (2 * n + 1),
        (S n).coeff j * ((((2 * n - 1 : ℕ) : ℚ) ^ (j - i)) * (j.choose i : ℚ)) :=
  coeff_comp_X_add_C (S n) (2 * n) ((2 * n - 1 : ℕ) : ℚ) (by rw [S_natDegree]) i

lemma coeff_Qo (n i : ℕ) :
    (Qo n).coeff i =
      ∑ j ∈ Finset.range (2 * n + 2),
        (if j = 0 then 0 else (S n).coeff (j - 1)) * ((((2 * n : ℕ) : ℚ) ^ (j - i)) * (j.choose i : ℚ)) := by
  have hS_ne : S n ≠ 0 := by
    intro h; have := (S_coeff_props n).1 0 (Nat.zero_le _); rw [h] at this; simp at this
  have hdeg : (X * S n).natDegree ≤ 2 * n + 1 := by
    rw [natDegree_mul X_ne_zero hS_ne, natDegree_X, S_natDegree]; omega
  rw [Qo, coeff_comp_X_add_C (X * S n) (2 * n + 1) ((2 * n : ℕ) : ℚ) hdeg i]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp
  | succ j => simp [coeff_X_mul]

lemma ulc_Qe_1 (r : ℕ) (hr : r + 2 ≤ 2) :
    ((r + 2 : ℕ) : ℚ) * (Qe 1).coeff r * (Qe 1).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qe 1).coeff (r + 1)) ^ 2 := by
  have hr0 : r = 0 := by omega
  subst hr0
  simp only [coeff_Qe, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    Finset.sum_range_succ, Finset.sum_range_zero, S_one_coeff]
  norm_num [Nat.choose]

lemma ulc_Qo_1 (r : ℕ) (hr : r + 2 ≤ 3) :
    ((r + 2 : ℕ) : ℚ) * (Qo 1).coeff r * (Qo 1).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qo 1).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 1 := by omega
  interval_cases r <;>
    (simp only [coeff_Qo, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_one_coeff]; norm_num [Nat.choose])

lemma ulc_Qe_2 (r : ℕ) (hr : r + 2 ≤ 4) :
    ((r + 2 : ℕ) : ℚ) * (Qe 2).coeff r * (Qe 2).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qe 2).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 2 := by omega
  interval_cases r <;>
    (simp only [coeff_Qe, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_two_coeff]; norm_num [Nat.choose])

lemma ulc_Qo_2 (r : ℕ) (hr : r + 2 ≤ 5) :
    ((r + 2 : ℕ) : ℚ) * (Qo 2).coeff r * (Qo 2).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qo 2).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 3 := by omega
  interval_cases r <;>
    (simp only [coeff_Qo, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_two_coeff]; norm_num [Nat.choose])

lemma ulc_Qe_3 (r : ℕ) (hr : r + 2 ≤ 6) :
    ((r + 2 : ℕ) : ℚ) * (Qe 3).coeff r * (Qe 3).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qe 3).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 4 := by omega
  interval_cases r <;>
    (simp only [coeff_Qe, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_three_coeff]; norm_num [Nat.choose])

lemma ulc_Qo_3 (r : ℕ) (hr : r + 2 ≤ 7) :
    ((r + 2 : ℕ) : ℚ) * (Qo 3).coeff r * (Qo 3).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qo 3).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 5 := by omega
  interval_cases r <;>
    (simp only [coeff_Qo, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_three_coeff]; norm_num [Nat.choose])

lemma ulc_Qe_4 (r : ℕ) (hr : r + 2 ≤ 8) :
    ((r + 2 : ℕ) : ℚ) * (Qe 4).coeff r * (Qe 4).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qe 4).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 6 := by omega
  interval_cases r <;>
    (simp only [coeff_Qe, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_four_coeff]; norm_num [Nat.choose])

lemma ulc_Qo_4 (r : ℕ) (hr : r + 2 ≤ 9) :
    ((r + 2 : ℕ) : ℚ) * (Qo 4).coeff r * (Qo 4).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Qo 4).coeff (r + 1)) ^ 2 := by
  have hr' : r ≤ 7 := by omega
  interval_cases r <;>
    (simp only [coeff_Qo, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.sum_range_zero, S_four_coeff]; norm_num [Nat.choose])

/-! ### Part 8: Assembly of `OMA.solution` -/

lemma ulc_Fbal_all (n eps : ℕ) (hn : 1 ≤ n) (heps : eps ≤ 1)
    (r : ℕ) (hr : r + 2 ≤ 2 * n + eps) :
    ((r + 2 : ℕ) : ℚ) * (Fbal n eps).coeff r * (Fbal n eps).coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * ((Fbal n eps).coeff (r + 1)) ^ 2 := by
  by_cases h5 : 5 ≤ n
  · exact ulc_Fbal_ge_five n eps h5 heps r hr
  · interval_cases n <;> interval_cases eps
    · rw [Fbal_even_eq 1]; exact ulc_of_C_mul _ _ r (ulc_Qe_1 r hr)
    · rw [Fbal_odd_eq 1]; exact ulc_of_C_mul _ _ r (ulc_Qo_1 r hr)
    · rw [Fbal_even_eq 2]; exact ulc_of_C_mul _ _ r (ulc_Qe_2 r hr)
    · rw [Fbal_odd_eq 2]; exact ulc_of_C_mul _ _ r (ulc_Qo_2 r hr)
    · rw [Fbal_even_eq 3]; exact ulc_of_C_mul _ _ r (ulc_Qe_3 r hr)
    · rw [Fbal_odd_eq 3]; exact ulc_of_C_mul _ _ r (ulc_Qo_3 r hr)
    · rw [Fbal_even_eq 4]; exact ulc_of_C_mul _ _ r (ulc_Qe_4 r hr)
    · rw [Fbal_odd_eq 4]; exact ulc_of_C_mul _ _ r (ulc_Qo_4 r hr)

end Arxiv261124563Balanced

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R2.H1 := by
  intro k hk F hF r hr
  set n := k / 2
  set eps := k % 2
  have hk_eq : k = 2 * n + eps := by omega
  have hn : 1 ≤ n := by omega
  have heps : eps ≤ 1 := by omega
  have hF' : ∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient (2 * n + eps) n d : ℚ) =
      ((Finset.range (2 * n + eps)).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - ((2 * n + eps : ℕ) : ℚ)) := by
    intro d
    simpa [← hk_eq] using hF d
  have hFeq : F = Arxiv261124563Balanced.Fbal n eps :=
    Arxiv261124563Balanced.eq_Fbal_of_eval_eq n eps hn heps F hF'
  rw [hFeq]
  exact Arxiv261124563Balanced.ulc_Fbal_all n eps hn heps r (by omega)
