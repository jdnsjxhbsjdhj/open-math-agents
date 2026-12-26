import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H1

open Finset Real
open scoped Classical

lemma two_mul_log_pow_four_lt (x : ℝ) (hx : 30004 ≤ x) : 2 * (Real.log x) ^ 4 < x := by
  have hx0 : 0 < x := by linarith
  have hexp1_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp10_eq : Real.exp 10 = (Real.exp 1) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp10_lt : Real.exp 10 < 30004 := by
    rw [hexp10_eq]
    have h1 : (Real.exp 1) ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ 10 < 30004 := by norm_num
    linarith
  have hexp10_gt : (20000 : ℝ) < Real.exp 10 := by
    rw [hexp10_eq]
    have h1 : (2.7182818283 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1_gt (by norm_num) (by norm_num)
    have h2 : (20000 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
    linarith
  set y : ℝ := Real.log x
  have hy10 : 10 < y := (Real.lt_log_iff_exp_lt hx0).mpr (lt_of_lt_of_le hexp10_lt hx)
  set t : ℝ := y - 10
  have ht : 0 < t := by linarith
  have hy_eq : y = 10 + t := by ring
  have hadd : 1 + t / 10 ≤ Real.exp (t / 10) := by
    linarith [Real.add_one_le_exp (t / 10)]
  have hpow : (1 + t / 10) ^ 4 ≤ Real.exp (4 * (t / 10)) := by
    calc
      (1 + t / 10) ^ 4 ≤ (Real.exp (t / 10)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hadd 4
      _ = Real.exp ((4 : ℕ) * (t / 10)) := (Real.exp_nat_mul (t / 10) 4).symm
      _ = Real.exp (4 * (t / 10)) := by norm_num
  have hexp_le : Real.exp (4 * (t / 10)) ≤ Real.exp t :=
    Real.exp_le_exp.mpr (by linarith)
  have h1t_le : (1 + t / 10) ^ 4 ≤ Real.exp t := le_trans hpow hexp_le
  have h1t_pos : (0 : ℝ) < (1 + t / 10) ^ 4 := by positivity
  calc
    2 * y ^ 4 = 20000 * (1 + t / 10) ^ 4 := by rw [hy_eq]; ring
    _ < Real.exp 10 * (1 + t / 10) ^ 4 := mul_lt_mul_of_pos_right hexp10_gt h1t_pos
    _ ≤ Real.exp 10 * Real.exp t := mul_le_mul_of_nonneg_left h1t_le (Real.exp_pos 10).le
    _ = Real.exp (10 + t) := (Real.exp_add 10 t).symm
    _ = Real.exp y := by rw [← hy_eq]
    _ = x := Real.exp_log hx0

lemma two_mul_Q_sq_lt (N : ℕ) (hN : 30004 ≤ N) :
    2 * (⌊(Real.log (N : ℝ)) ^ 2⌋₊) ^ 2 < N + 1 := by
  set Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  have hQ_le : (Q : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hN_real : (30004 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : 2 * (Q : ℝ) ^ 2 < (N : ℝ) := by
    calc
      2 * (Q : ℝ) ^ 2 ≤ 2 * ((Real.log (N : ℝ)) ^ 2) ^ 2 := by gcongr
      _ = 2 * (Real.log (N : ℝ)) ^ 4 := by ring
      _ < (N : ℝ) := two_mul_log_pow_four_lt (N : ℝ) hN_real
  have hlt' : (2 * Q ^ 2 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlt'

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H1

open scoped Classical in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1.H1 := by
  open Finset in
  intro N f hN Q
  have h2Q2 : 2 * Q ^ 2 < N + 1 := OMA.P_mo_466230_R1_H2_R1_H3_R1_H1.two_mul_Q_sq_lt N hN
  let idx : Finset (Σ _q : ℕ, ℕ) :=
    (Icc 1 Q).sigma (fun q => (Icc 0 q).filter (fun b => Nat.Coprime b q))
  let arc (p : Σ _q : ℕ, ℕ) : Finset ℕ :=
    (range (N + 1)).filter (fun a : ℕ => |(a * p.1 : ℤ) - (p.2 * (N + 1) : ℤ)| ≤ (Q : ℤ))
  have hset : (range (N + 1)).filter (fun a : ℕ =>
      ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 0 q, Nat.Coprime b q ∧
        |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)) = idx.biUnion arc := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, idx, Finset.mem_sigma, arc]
    constructor
    · rintro ⟨ha, q, hq, b, hb, hcop, habs⟩
      exact ⟨⟨q, b⟩, ⟨hq, hb, hcop⟩, ha, habs⟩
    · rintro ⟨⟨q, b⟩, ⟨hq, hb, hcop⟩, ha, habs⟩
      exact ⟨ha, q, hq, b, hb, hcop, habs⟩
  have hdisj : (idx : Set (Σ _q : ℕ, ℕ)).PairwiseDisjoint arc := by
    rintro ⟨q1, b1⟩ h1 ⟨q2, b2⟩ h2 hne
    simp only [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    simp only [arc, Finset.mem_filter] at ha1 ha2
    have hneq_prod : (b1 : ℤ) * (q2 : ℤ) ≠ (b2 : ℤ) * (q1 : ℤ) := by
      intro heq
      have hnat : b1 * q2 = b2 * q1 := by exact_mod_cast heq
      have hd1 : q1 ∣ q2 := by
        have : q1 ∣ b1 * q2 := ⟨b2, by linarith⟩
        exact (h1.2.2.symm.dvd_mul_left).mp this
      have hd2 : q2 ∣ q1 := by
        have : q2 ∣ b2 * q1 := ⟨b1, by linarith⟩
        exact (h2.2.2.symm.dvd_mul_left).mp this
      have hqeq : q1 = q2 := Nat.dvd_antisymm hd1 hd2
      have hbeq : b1 = b2 := by
        rw [hqeq] at hnat
        exact Nat.eq_of_mul_eq_mul_right (by omega) hnat
      exact hne (by cases hqeq; cases hbeq; rfl)
    have hdiff_ge : (1 : ℤ) ≤ |(b1 : ℤ) * (q2 : ℤ) - (b2 : ℤ) * (q1 : ℤ)| := by
      have hne0 : (b1 : ℤ) * (q2 : ℤ) - (b2 : ℤ) * (q1 : ℤ) ≠ 0 := sub_ne_zero.mpr hneq_prod
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    have hid :
        ((b1 : ℤ) * (q2 : ℤ) - (b2 : ℤ) * (q1 : ℤ)) * ((N + 1 : ℕ) : ℤ) =
        (q1 : ℤ) * ((a * q2 : ℤ) - (b2 * (N + 1) : ℤ)) -
        (q2 : ℤ) * ((a * q1 : ℤ) - (b1 * (N + 1) : ℤ)) := by
      push_cast
      ring
    have hN1_pos : (0 : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by positivity
    have hq1_le : (q1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast h1.1.2
    have hq2_le : (q2 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast h2.1.2
    have hq1_nn : (0 : ℤ) ≤ (q1 : ℤ) := by positivity
    have hq2_nn : (0 : ℤ) ≤ (q2 : ℤ) := by positivity
    have hle1 : |(q1 : ℤ) * ((a * q2 : ℤ) - (b2 * (N + 1) : ℤ))| ≤ (Q : ℤ) * (Q : ℤ) := by
      rw [abs_mul, abs_of_nonneg hq1_nn]
      exact mul_le_mul hq1_le ha2.2 (abs_nonneg _) (by positivity)
    have hle2 : |(q2 : ℤ) * ((a * q1 : ℤ) - (b1 * (N + 1) : ℤ))| ≤ (Q : ℤ) * (Q : ℤ) := by
      rw [abs_mul, abs_of_nonneg hq2_nn]
      exact mul_le_mul hq2_le ha1.2 (abs_nonneg _) (by positivity)
    have hlow : ((N + 1 : ℕ) : ℤ) ≤ |((b1 : ℤ) * (q2 : ℤ) - (b2 : ℤ) * (q1 : ℤ)) * ((N + 1 : ℕ) : ℤ)| := by
      rw [abs_mul, abs_of_nonneg hN1_pos]
      nlinarith
    have hhi : |((b1 : ℤ) * (q2 : ℤ) - (b2 : ℤ) * (q1 : ℤ)) * ((N + 1 : ℕ) : ℤ)| ≤ 2 * (Q : ℤ) * (Q : ℤ) := by
      rw [hid]
      have htri := abs_sub ((q1 : ℤ) * ((a * q2 : ℤ) - (b2 * (N + 1) : ℤ)))
        ((q2 : ℤ) * ((a * q1 : ℤ) - (b1 * (N + 1) : ℤ)))
      linarith
    have hcontra : ((N + 1 : ℕ) : ℤ) ≤ 2 * (Q : ℤ) * (Q : ℤ) := le_trans hlow hhi
    have h2Q2_z : 2 * (Q : ℤ) * (Q : ℤ) < ((N + 1 : ℕ) : ℤ) := by
      have : 2 * Q * Q < N + 1 := by simpa [sq, mul_assoc] using h2Q2
      exact_mod_cast this
    omega
  rw [hset, Finset.sum_biUnion hdisj]
  simp only [idx, Finset.sum_sigma, arc]
