import OMAReductions.R_oeis_a209272_R1_H2_R1_H3_R1
import Mathlib

open Finset

private lemma nat_lt_four_pow (k : ℕ) : k < 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma sum_odd_eq_sq (t : ℕ) :
    ∑ j ∈ range t, (2 * (j : ℝ) + 1) = (t : ℝ) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma two_mul_add_one_le_two_mul_pow (j : ℕ) :
    2 * j + 1 ≤ 2 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

private lemma sum_two_div_two_pow (M : ℕ) :
    ∑ j ∈ range M, (2 : ℝ) / (2 : ℝ) ^ j = 4 - 4 / (2 : ℝ) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp [hpos]
    ring

private lemma sum_odd_div_four_pow_le_four (M : ℕ) :
    ∑ j ∈ range M, (2 * (j : ℝ) + 1) / (4 : ℝ) ^ j ≤ 4 := by
  have h1 : ∑ j ∈ range M, (2 * (j : ℝ) + 1) / (4 : ℝ) ^ j ≤
      ∑ j ∈ range M, (2 : ℝ) / (2 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    rw [h4]
    have hle : (2 * (j : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ j := by
      exact_mod_cast two_mul_add_one_le_two_mul_pow j
    have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith
  calc ∑ j ∈ range M, (2 * (j : ℝ) + 1) / (4 : ℝ) ^ j
      ≤ ∑ j ∈ range M, (2 : ℝ) / (2 : ℝ) ^ j := h1
    _ = 4 - 4 / (2 : ℝ) ^ M := sum_two_div_two_pow M
    _ ≤ 4 := by
      have : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ M := by positivity
      linarith

private lemma log_sq_le_sum_odd {m M : ℕ} (hm : m ≤ 4 ^ M) :
    (Real.log (m : ℝ)) ^ 2 ≤
      (Real.log 4) ^ 2 * ∑ j ∈ range M, if 4 ^ j < m then (2 * (j : ℝ) + 1) else 0 := by
  by_cases hm0 : m ≤ 1
  · have hlog : Real.log (m : ℝ) = 0 := by
      interval_cases m <;> simp
    rw [hlog, zero_pow (by norm_num)]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
    split_ifs <;> positivity
  · push Not at hm0
    let S := (range M).filter (fun j => 4 ^ j < m)
    let t := S.card
    have hS_eq : S = range t := by
      have hdown : ∀ a b, b ∈ S → a < b → a ∈ S := by
        intro a b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
        refine ⟨hab.trans hb.1, lt_trans ?_ hb.2⟩
        exact Nat.pow_lt_pow_right (by norm_num) hab
      have hsub : range t ⊆ S := by
        intro a ha
        rw [Finset.mem_range] at ha
        by_contra hna
        have hSsub : S ⊆ range a := by
          intro b hb
          rw [Finset.mem_range]
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact hna hb
          · exact hna (hdown a b hb hlt)
        have hcard := Finset.card_le_card hSsub
        rw [Finset.card_range] at hcard
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [t])).symm
    have hle_pow : m ≤ 4 ^ t := by
      by_cases htM : t < M
      · have hnt : t ∉ S := by rw [hS_eq]; simp
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnt
        exact hnt htM
      · have hMt : M ≤ t := le_of_not_gt htM
        exact hm.trans (Nat.pow_le_pow_right (by norm_num) hMt)
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ (t : ℝ) * Real.log 4 := by
      calc Real.log (m : ℝ)
          ≤ Real.log ((4 : ℝ) ^ t) := by
            apply Real.log_le_log (by positivity)
            exact_mod_cast hle_pow
        _ = (t : ℝ) * Real.log 4 := Real.log_pow 4 t
    have hsq : (Real.log (m : ℝ)) ^ 2 ≤ ((t : ℝ) * Real.log 4) ^ 2 := by
      nlinarith [hlog_nonneg, hlog_le]
    have hsum_eq : (∑ j ∈ range M, if 4 ^ j < m then (2 * (j : ℝ) + 1) else 0) = (t : ℝ) ^ 2 := by
      rw [← Finset.sum_filter]
      change ∑ j ∈ S, (2 * (j : ℝ) + 1) = (t : ℝ) ^ 2
      rw [hS_eq, sum_odd_eq_sq]
    rw [hsum_eq]
    nlinarith [hsq]

theorem OMA.solution : OMA.R_oeis_a209272_R1_H2_R1_H3_R1.H1 := by
  intro f n D hD htail
  let M : ℕ := (Icc 1 n).sup f + 1
  have hbound_f : ∀ i ∈ Icc 1 n, f i ≤ 4 ^ M := by
    intro i hi
    have h1 : f i < M := Nat.lt_succ_of_le (Finset.le_sup hi)
    exact le_of_lt (h1.trans (nat_lt_four_pow M))
  calc ∑ i ∈ Icc 1 n, (Real.log (f i : ℝ)) ^ 2
      ≤ ∑ i ∈ Icc 1 n, (Real.log 4) ^ 2 *
          ∑ j ∈ range M, if 4 ^ j < f i then (2 * (j : ℝ) + 1) else 0 :=
        Finset.sum_le_sum fun i hi => log_sq_le_sum_odd (hbound_f i hi)
    _ = (Real.log 4) ^ 2 *
          ∑ i ∈ Icc 1 n, ∑ j ∈ range M, if 4 ^ j < f i then (2 * (j : ℝ) + 1) else 0 := by
        rw [← Finset.mul_sum]
    _ = (Real.log 4) ^ 2 *
          ∑ j ∈ range M, (2 * (j : ℝ) + 1) * (((Icc 1 n).filter fun i => 4 ^ j < f i).card : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (Real.log 4) ^ 2 *
          ∑ j ∈ range M, ((2 * (j : ℝ) + 1) / (4 : ℝ) ^ j) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        have hcard : (((Icc 1 n).filter fun i => 4 ^ j < f i).card : ℝ) ≤ D / (4 : ℝ) ^ j := by
          rw [le_div_iff₀ h4pos, mul_comm]
          exact htail j
        calc (2 * (j : ℝ) + 1) * (((Icc 1 n).filter fun i => 4 ^ j < f i).card : ℝ)
            ≤ (2 * (j : ℝ) + 1) * (D / (4 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = ((2 * (j : ℝ) + 1) / (4 : ℝ) ^ j) * D := by ring
    _ = (Real.log 4) ^ 2 * D * ∑ j ∈ range M, (2 * (j : ℝ) + 1) / (4 : ℝ) ^ j := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ (Real.log 4) ^ 2 * D * 4 :=
        mul_le_mul_of_nonneg_left (sum_odd_div_four_pow_le_four M) (mul_nonneg (sq_nonneg _) hD)
    _ = 4 * (Real.log 4) ^ 2 * D := by ring
