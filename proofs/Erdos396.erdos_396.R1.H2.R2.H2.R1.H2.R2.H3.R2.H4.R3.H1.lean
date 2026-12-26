import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3
-- adapted from proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3.H4.R1.H1.lean by @parker-spec
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H1 := by
  intro k n p hp hkn _ hdvd
  have hmul : (Nat.factorial (k + 1)).factorization p + (n.choose (k + 1)).factorization p =
      (Nat.descFactorial n (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne',
      Finsupp.add_apply]
  rw [hmul]
  have hdesc : (Nat.descFactorial n (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by rw [Finset.mem_range] at hi; omega),
      Finsupp.finsetSum_apply]
  have hterm : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = (i + 1).factorization p := by
    intro i hi
    rw [Finset.mem_range] at hi
    set a := (i + 1).factorization p
    have hpa_le : p ^ a ≤ i + 1 :=
      Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
    have ha_lt : a < k + 1 := by
      apply (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      calc
        p ^ a ≤ i + 1 := hpa_le
        _ ≤ k + 1 := by omega
        _ < 2 ^ (k + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
    have hpa1_dvd : p ^ (a + 1) ∣ n + 1 := (pow_dvd_pow p ha_lt).trans hdvd
    have hpa_dvd_sub : p ^ a ∣ n - i := by
      have hsub : n - i = (n + 1) - (i + 1) := by omega
      rw [hsub]
      exact Nat.dvd_sub
        ((pow_dvd_pow p (Nat.le_succ a)).trans hpa1_dvd)
        ((hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
    have hge : a ≤ (n - i).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa_dvd_sub
    have hle : (n - i).factorization p ≤ a := by
      by_contra hgt
      push_neg at hgt
      have hd1 : p ^ (a + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hgt
      have hd2 : p ^ (a + 1) ∣ i + 1 := by
        have heq : i + 1 = (n + 1) - (n - i) := by omega
        rw [heq]
        exact Nat.dvd_sub hpa1_dvd hd1
      have hcontra : a + 1 ≤ a :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hd2
      omega
    omega
  have hsum_eq : ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p =
      (k + 1).factorial.factorization p := by
    induction k + 1 with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
        Finsupp.add_apply, add_comm]
  rw [hdesc, Finset.sum_congr rfl hterm, hsum_eq]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self _ _)
