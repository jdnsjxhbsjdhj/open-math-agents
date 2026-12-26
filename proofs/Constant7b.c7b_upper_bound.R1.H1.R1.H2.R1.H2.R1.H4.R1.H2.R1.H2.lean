import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2
-- Credit: @bigdegenenergy
-- Proves Pillar H2: prime-power LCM denominator bound D(S, K) <= exp((log K + 12) * S).

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

open Real Finset BigOperators Nat

private lemma mul_le_pow_of_pos {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) : e * p ≤ p ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have h1 := ih hk1
      have h2 : k + 1 ≤ k * p := by nlinarith
      rw [pow_succ]
      calc (k + 1) * p ≤ (k * p) * p := Nat.mul_le_mul_right p h2
        _ ≤ p ^ k * p := Nat.mul_le_mul_right p h1

private lemma padic_mul_le {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    m.factorization p * p ≤ m := by
  by_cases he : m.factorization p = 0
  · simp [he]
  · have he1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero he
    have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    have hle : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd hm hdvd
    exact le_trans (mul_le_pow_of_pos hp.two_le he1) hle

private lemma am_gm_prod_le {k S : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hm1 : ∀ j, 1 ≤ m j) (hsum : (∑ j, m j) ≤ S) :
    ((∏ j, m j : ℕ) : ℝ) ≤ ((S : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS_ge_k : k ≤ S := by
    calc k = ∑ _j : Fin k, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin k, m j := Finset.sum_le_sum fun j _ => hm1 j
      _ ≤ S := hsum
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hS_ge_k)
  set μ : ℝ := (S : ℝ) / (k : ℝ)
  have hμ_pos : 0 < μ := div_pos hS_pos hk_pos
  have hprod : ∏ j : Fin k, ((m j : ℝ) / μ) ≤ 1 := by
    have hle : ∏ j : Fin k, ((m j : ℝ) / μ) ≤ ∏ j : Fin k, Real.exp ((m j : ℝ) / μ - 1) := by
      refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
      linarith [Real.add_one_le_exp ((m j : ℝ) / μ - 1)]
    rw [← Real.exp_sum] at hle
    refine hle.trans ?_
    rw [Real.exp_le_one_iff]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.sum_div]
    have hsum_r : (∑ j : Fin k, (m j : ℝ)) ≤ (S : ℝ) := by exact_mod_cast hsum
    have hdiv : (∑ j : Fin k, (m j : ℝ)) / μ ≤ (k : ℝ) := by
      rw [div_le_iff₀ hμ_pos]
      dsimp [μ]
      have : (k : ℝ) * ((S : ℝ) / (k : ℝ)) = (S : ℝ) := mul_div_cancel₀ _ hk_pos.ne'
      linarith
    linarith
  have hprod_eq : ∏ j : Fin k, ((m j : ℝ) / μ) = ((∏ j : Fin k, m j : ℕ) : ℝ) / μ ^ k := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  rw [hprod_eq, div_le_one (pow_pos hμ_pos k)] at hprod
  exact hprod

private lemma pow_div_mono {k K S : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) (hKS : 10 * K ≤ S) :
    ((S : ℝ) / (k : ℝ)) ^ k ≤ ((S : ℝ) / (K : ℝ)) ^ K := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hkK)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hSK_ge10 : (10 : ℝ) ≤ (S : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    exact_mod_cast hKS
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((S : ℝ) / (K : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog_Kk : (k : ℝ) * Real.log ((K : ℝ) / (k : ℝ)) ≤ (K : ℝ) - (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hK_pos hk_pos)
    have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    have h3 : (k : ℝ) * ((K : ℝ) / (k : ℝ) - 1) = (K : ℝ) - (k : ℝ) := by
      field_simp [hk_pos.ne']
    linarith
  have hlog_le : (k : ℝ) * Real.log ((S : ℝ) / (k : ℝ)) ≤ (K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) := by
    have heq : Real.log ((S : ℝ) / (k : ℝ)) = Real.log ((S : ℝ) / (K : ℝ)) + Real.log ((K : ℝ) / (k : ℝ)) := by
      rw [← Real.log_mul (div_pos hS_pos hK_pos).ne' (div_pos hK_pos hk_pos).ne']
      congr 1; field_simp [hK_pos.ne', hk_pos.ne']
    rw [heq]
    have hKk_nn : 0 ≤ (K : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      linarith
    nlinarith
  rw [← Real.exp_log (pow_pos (div_pos hS_pos hk_pos) k),
    ← Real.exp_log (pow_pos (div_pos hS_pos hK_pos) K),
    Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hlog_le

private lemma log_le_two_fifths_mul {x : ℝ} (hx : 0 < x) : Real.log x ≤ (2 / 5 : ℝ) * x := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  have h2 : x / Real.exp 1 ≤ x / (5 / 2 : ℝ) := div_le_div_of_nonneg_left hx.le (by norm_num) he
  linarith

private lemma log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      le_trans (Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => div_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (Nat.cast_nonneg _)) hmem) hsum
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hfac_pos] at hsingle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (div_pos (pow_pos hn_pos n) (Real.exp_pos _)) h1
  rw [Real.log_div (pow_pos hn_pos n).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  exact hlog

private lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
    (Nat.factorization_prod_pow_eq_self hfac_ne).symm
  have hpf_eq : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hfac_ne, not_false_eq_true, and_true,
      Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hd⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle⟩⟩
  rw [hpf_eq] at hprod
  conv_lhs => rw [hprod]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  · intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero)

private lemma legendre_factorization_ge (n p : ℕ) (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
  by_cases h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1)
  · have hsingle := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simpa using hsingle
  · simp only [Finset.mem_Ico, le_refl, true_and, not_lt] at h1
    have hlog0 : Nat.log p n = 0 := by omega
    have hlt : n < p := by
      by_contra hge
      push_neg at hge
      have := Nat.le_log_of_pow_le hp.one_lt (by simpa using hge : p ^ 1 ≤ n)
      omega
    rw [Nat.div_eq_of_lt hlt]
    exact Nat.zero_le _

private lemma legendre_factorization_le_real (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
  push_cast
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ i)
    simpa using this
  have hgeom : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i ≤
      (n : ℝ) / ((p : ℝ) - 1) := by
    have hshift : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i =
        ((n : ℝ) / (p : ℝ)) * ∑ k ∈ Finset.range (Nat.log p n), (1 / (p : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at h; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have hi_eq : i = (i - 1) + 1 := by omega
        conv_lhs => rw [hi_eq]
        rw [_root_.pow_succ', one_div_pow]
        field_simp [hp_pos.ne']
    rw [hshift]
    have hr1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
    have hgs := geom_sum_eq hr1.ne (Nat.log p n)
    have hgs_le : ∑ k ∈ Finset.range (Nat.log p n), (1 / (p : ℝ)) ^ k ≤ 1 / (1 - 1 / (p : ℝ)) := by
      rw [hgs]
      have h1mr : 0 < 1 - 1 / (p : ℝ) := by linarith
      have heq : ((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ Nat.log p n) / (1 - 1 / (p : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (Nat.log p n)]) h1mr.le
    calc ((n : ℝ) / (p : ℝ)) * ∑ k ∈ Finset.range (Nat.log p n), (1 / (p : ℝ)) ^ k
        ≤ ((n : ℝ) / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hgs_le (by positivity)
      _ = (n : ℝ) / ((p : ℝ) - 1) := by
          field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
  have hsplit : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
  linarith

private lemma sum_log_div_mul_sub_le (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
  have hsub : Nat.primesLE M ⊆ Finset.Icc 2 M := by
    intro p hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩
  have h1 : ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ n ∈ Finset.Icc 2 M, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog (by nlinarith)
  have h2 : ∑ n ∈ Finset.Icc 2 M, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      ∑ n ∈ Finset.Icc 2 M, 4 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsn1_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - 1) := by
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have h := Real.log_le_sub_one_of_pos hsn_pos
      calc Real.log (n : ℝ) = Real.log ((Real.sqrt (n : ℝ)) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (n : ℝ) - 1) := by linarith
    have hdiff_eq : 1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) =
        1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
      have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have hsqn1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
      have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by linarith
      field_simp [hsn_pos.ne', hsn1_pos.ne', hsum_pos.ne']
      nlinarith [hsqn, hsqn1]
    have hfact : (n : ℝ) - 1 = (Real.sqrt (n : ℝ) - 1) * (Real.sqrt (n : ℝ) + 1) := by
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ))]
    have hsn_gt1 : 1 < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hstep1 : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / ((n : ℝ) * (Real.sqrt (n : ℝ) + 1)) := by
      have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      calc Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ (2 * (Real.sqrt (n : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hlog_le hden_pos.le
        _ = 2 / ((n : ℝ) * (Real.sqrt (n : ℝ) + 1)) := by
            rw [hfact]
            field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : Real.sqrt (n : ℝ) - 1 ≠ 0),
              (by linarith : Real.sqrt (n : ℝ) + 1 ≠ 0)]
    rw [hdiff_eq]
    have hstep2 : 2 / ((n : ℝ) * (Real.sqrt (n : ℝ) + 1)) ≤
        4 * (1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)))) := by
      have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hle_sn : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      have hprod_le : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤
          2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
        have ha : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right hle_sn hsn_pos.le
            _ = (n : ℝ) := hsqn
        have hb : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
        calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))
            ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := mul_le_mul ha hb hsum_pos.le (by linarith)
          _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
      nlinarith [hprod_le, hsn_pos]
    exact hstep1.trans hstep2
  have htel : ∑ n ∈ Finset.Icc 2 M, 4 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) ≤ 4 := by
    rw [← Finset.mul_sum]
    suffices h : ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) ≤ 1 by linarith
    induction M with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < 1
      · have hI : Finset.Icc 2 (m + 1) = ∅ := by ext x; simp; omega
        rw [hI, Finset.sum_empty]; norm_num
      · push_neg at hm
        have hsum_eq : ∑ n ∈ Finset.Icc 2 (m + 1), (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
            1 - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          clear ih h1 h2 hsub
          induction m with
          | zero => omega
          | succ k ihk =>
            by_cases hk : k = 0
            · subst hk
              have hI : Finset.Icc 2 2 = {2} := by decide
              rw [hI, Finset.sum_singleton]
              norm_num
            · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
              have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : (k + 2) ∉ Finset.Icc 2 (k + 1) := by simp
              rw [hsplit, Finset.sum_insert hnot, ihk hk1]
              push_cast
              rw [show ((k : ℝ) + 2 - 1) = (k : ℝ) + 1 by ring,
                show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring]
              ring
        rw [hsum_eq]
        have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
  exact h1.trans (h2.trans htel)

private lemma sum_log_div_p_le (S : ℕ) (hS : 1 ≤ S) :
    ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (S : ℝ) + 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (S : ℝ) * ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (S.factorial : ℝ) + Chebyshev.theta (S : ℝ) := by
    rw [Finset.mul_sum, log_factorial_eq_sum_primes S, Chebyshev.theta_eq_sum_primesLE_log S,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv : (S : ℝ) / (p : ℝ) ≤ ((S / p : ℕ) : ℝ) + 1 := by
      have hmod := Nat.div_add_mod S p
      have hlt : S % p < p := Nat.mod_lt S hp_prime.pos
      have hreal : (S : ℝ) < (p : ℝ) * ((S / p : ℕ) : ℝ) + (p : ℝ) := by
        have h1' : S < p * (S / p) + p := by omega
        exact_mod_cast h1'
      rw [div_le_iff₀ hp_pos]
      linarith
    have hleg : ((S / p : ℕ) : ℝ) ≤ ((S.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast legendre_factorization_ge S p hp_prime
    calc (S : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        = ((S : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (((S.factorial.factorization p : ℕ) : ℝ) + 1) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nn
      _ = ((S.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
  have hth : Chebyshev.theta (S : ℝ) ≤ 2 * (S : ℝ) := by
    have h2 := Chebyshev.theta_le_log4_mul_x hS_pos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1' : (4 : ℝ) ≤ (271 / 100 : ℝ) ^ 2 := by norm_num
      have h2' : (271 / 100 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      linarith
    nlinarith
  have hfac := log_factorial_le S
  have hcomb : (S : ℝ) * ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) / (p : ℝ) ≤
      (S : ℝ) * (Real.log (S : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hcomb hS_pos

private lemma sum_log_div_p_ge (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) - 5 ≤ ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : Real.log (M.factorial : ℝ) ≤
      (M : ℝ) * ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) +
      (M : ℝ) * ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_primes M, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hleg := legendre_factorization_le_real M p hp_prime
    calc ((M.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ((M : ℝ) / (p : ℝ) + (M : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hleg hlog_nn
      _ = (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (M : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
  have hfac := log_factorial_ge M hM
  have htail := sum_log_div_mul_sub_le M
  have hcomb : (M : ℝ) * (Real.log (M : ℝ) - 5) ≤
      (M : ℝ) * ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hM_pos

theorem main_H2 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro K S hK hKS
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  set M : ℕ := S / K
  have hM_ge10 : 10 ≤ M := by
    dsimp [M]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKM_le_S : K * M ≤ S := Nat.mul_div_le S K
  have hM_le_S : M ≤ S := le_trans (Nat.le_mul_of_pos_left M (by omega)) hKM_le_S
  let e : ℕ → ℕ := fun p =>
    if p ≤ M then Nat.floor ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) / Real.log (p : ℝ))
    else S / p
  let D : ℕ := ∏ p ∈ Nat.primesLE S, p ^ e p
  have hD_pos : 1 ≤ D := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero
  refine ⟨D, hD_pos, ?_, ?_⟩
  · -- Divisibility
    intro k m hkK hm1 hmsum
    have hprod_ne : (∏ j : Fin k, m j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (Nat.one_le_iff_ne_zero.mp (hm1 j))
    rw [← Nat.factorization_le_iff_dvd hprod_ne (by omega : D ≠ 0)]
    intro p
    by_cases hp : p.Prime
    · by_cases hpS : p ≤ S
      · have hp_mem : p ∈ Nat.primesLE S := Nat.mem_primesLE.mpr ⟨hpS, hp⟩
        have hD_fac : D.factorization p = e p := by
          dsimp [D]
          rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.mem_primesLE.mp hq).2.ne_zero)]
          simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Nat.factorization_pow, Finsupp.smul_apply,
            smul_eq_mul]
          have hterm : ∀ q ∈ Nat.primesLE S,
              e q * q.factorization p = if q = p then e p else 0 := by
            intro q hq
            have hq_pr : q.Prime := (Nat.mem_primesLE.mp hq).2
            by_cases hqp : q = p
            · subst hqp; simp [hp.factorization_self]
            · have hnotdvd : ¬ p ∣ q := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hd).symm
              simp [hqp, Nat.factorization_eq_zero_of_not_dvd hnotdvd]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Nat.primesLE S) p, if_pos hp_mem]
        rw [hD_fac]
        dsimp [e]
        split_ifs with hpM
        · rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have ham := am_gm_prod_le hk1 m hm1 hmsum
            have hmono := pow_div_mono hk1 hkK hKS
            have hpow_le : (p : ℝ) ^ ((∏ j : Fin k, m j).factorization p) ≤ ((S : ℝ) / (K : ℝ)) ^ K := by
              have hdvd : p ^ ((∏ j : Fin k, m j).factorization p) ∣ ∏ j : Fin k, m j :=
                Nat.ordProj_dvd _ p
              have hle_n : p ^ ((∏ j : Fin k, m j).factorization p) ≤ ∏ j : Fin k, m j :=
                Nat.le_of_dvd (Nat.pos_of_ne_zero hprod_ne) hdvd
              have hle_r : (p : ℝ) ^ ((∏ j : Fin k, m j).factorization p) ≤ ((∏ j : Fin k, m j : ℕ) : ℝ) := by
                exact_mod_cast hle_n
              exact hle_r.trans (ham.trans hmono)
            have hp_log_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
            have hlog_ineq : (((∏ j : Fin k, m j).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
                (K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) := by
              have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow_le
              rwa [Real.log_pow, Real.log_pow] at h1
            have hlogSK_nn : 0 ≤ Real.log ((S : ℝ) / (K : ℝ)) := by
              apply Real.log_nonneg; rw [one_le_div hK_pos]; exact_mod_cast (by omega : K ≤ S)
            rw [Nat.le_floor_iff (div_nonneg (mul_nonneg hK_pos.le hlogSK_nn) hp_log_pos.le)]
            exact (le_div_iff₀ hp_log_pos).mpr hlog_ineq
        · rw [Nat.factorization_prod (fun j _ => (Nat.one_le_iff_ne_zero.mp (hm1 j)))]
          simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
          rw [Nat.le_div_iff_mul_le hp.pos, Finset.sum_mul]
          calc ∑ j : Fin k, (m j).factorization p * p
              ≤ ∑ j : Fin k, m j := Finset.sum_le_sum fun j _ => padic_mul_le hp (hm1 j)
            _ ≤ S := hmsum
      · have hzero : (∏ j : Fin k, m j).factorization p = 0 := by
          rw [Nat.factorization_prod (fun j _ => (Nat.one_le_iff_ne_zero.mp (hm1 j)))]
          simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          have hle : p ≤ m j := Nat.le_of_dvd (hm1 j) hdvd
          have hmj_le : m j ≤ S := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hmsum
          omega
        rw [hzero]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  · -- Upper bound: log D <= (log K + 12) * S
    have hD_r_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    rw [← Real.exp_log hD_r_pos]
    apply Real.exp_le_exp.mpr
    have hlogD : Real.log (D : ℝ) = ∑ p ∈ Nat.primesLE S, (e p : ℝ) * Real.log (p : ℝ) := by
      dsimp [D]
      push_cast
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
      · intro p hp; exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)
    rw [hlogD]
    let Plo := (Nat.primesLE S).filter (fun p => p ≤ M)
    let Phi := (Nat.primesLE S).filter (fun p => ¬ p ≤ M)
    have hsplit_sum : ∑ p ∈ Nat.primesLE S, (e p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ Plo, (e p : ℝ) * Real.log (p : ℝ)) + (∑ p ∈ Phi, (e p : ℝ) * Real.log (p : ℝ)) := by
      exact (Finset.sum_filter_add_sum_filter_not (Nat.primesLE S) (fun p => p ≤ M) _).symm
    rw [hsplit_sum]
    have hPlo_eq : Plo = Nat.primesLE M := by
      ext p
      simp only [Plo, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hp⟩, hM'⟩ => ⟨hM', hp⟩, fun ⟨hM', hp⟩ => ⟨⟨le_trans hM' hM_le_S, hp⟩, hM'⟩⟩
    -- Part A: bound on Plo = primesLE M
    have hPartA : ∑ p ∈ Plo, (e p : ℝ) * Real.log (p : ℝ) ≤ 4 * (S : ℝ) := by
      rw [hPlo_eq]
      have hlogSK_nn : 0 ≤ Real.log ((S : ℝ) / (K : ℝ)) := by
        apply Real.log_nonneg; rw [one_le_div hK_pos]; exact_mod_cast (by omega : K ≤ S)
      have hterm : ∑ p ∈ Nat.primesLE M, (e p : ℝ) * Real.log (p : ℝ) ≤
          ((Nat.primesLE M).card : ℝ) * ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ))) := by
        calc ∑ p ∈ Nat.primesLE M, (e p : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _p ∈ Nat.primesLE M, (K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have ⟨hpM, hp_pr⟩ := Nat.mem_primesLE.mp hp
              have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
              dsimp [e]; rw [if_pos hpM]
              have hfl : (Nat.floor ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) / Real.log (p : ℝ)) : ℝ) ≤
                  (K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) / Real.log (p : ℝ) :=
                Nat.floor_le (by positivity)
              calc (Nat.floor ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) / Real.log (p : ℝ)) : ℝ) * Real.log (p : ℝ)
                  ≤ ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) / Real.log (p : ℝ)) * Real.log (p : ℝ) :=
                    mul_le_mul_of_nonneg_right hfl hlogp_pos.le
                _ = (K : ℝ) * Real.log ((S : ℝ) / (K : ℝ)) := div_mul_cancel₀ _ hlogp_pos.ne'
          _ = ((Nat.primesLE M).card : ℝ) * ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      -- Bound card_primesLE M <= sqrt(M) + 2 * theta(M) / log M
      have hM_r10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
      have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
      have hlogM_ge2 : (2 : ℝ) ≤ Real.log (M : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have h1' : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        linarith [show (272 / 100 : ℝ) ^ 2 ≤ 10 by norm_num]
      let P1 := (Nat.primesLE M).filter (fun p => p ≤ Nat.sqrt M)
      let P2 := (Nat.primesLE M).filter (fun p => ¬ p ≤ Nat.sqrt M)
      have hcard_split : ((Nat.primesLE M).card : ℝ) = (P1.card : ℝ) + (P2.card : ℝ) := by
        have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE M) (fun p => p ≤ Nat.sqrt M) (fun _ => (1 : ℝ))
        simpa [P1, P2] using h.symm
      have hP1 : (P1.card : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have hsub : P1 ⊆ Finset.Icc 1 (Nat.sqrt M) := by
          intro p hp
          simp only [P1, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.1.2.one_le, hp.2⟩
        have h1 : P1.card ≤ Nat.sqrt M := by
          have := Finset.card_le_card hsub; simpa using this
        have h2 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hM_pos.le]
          exact_mod_cast Nat.sqrt_le' M
        exact le_trans (by exact_mod_cast h1) h2
      have hP2 : (P2.card : ℝ) * (Real.log (M : ℝ) / 2) ≤ Chebyshev.theta (M : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log M]
        calc (P2.card : ℝ) * (Real.log (M : ℝ) / 2)
            = ∑ _p ∈ P2, Real.log (M : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ P2, Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              simp only [P2, Finset.mem_filter, Nat.mem_primesLE, not_le] at hp
              have hp_gt : Real.sqrt (M : ℝ) < (p : ℝ) := by
                rw [Real.sqrt_lt' (by exact_mod_cast hp.1.2.pos)]
                have hlt : M < p ^ 2 := by
                  have := Nat.lt_succ_sqrt M
                  have hle : Nat.sqrt M + 1 ≤ p := hp.2
                  nlinarith
                exact_mod_cast hlt
              have hsq : Real.log (Real.sqrt (M : ℝ)) = Real.log (M : ℝ) / 2 := by
                rw [Real.log_sqrt hM_pos.le]
              rw [← hsq]
              exact (Real.log_lt_log (Real.sqrt_pos.mpr hM_pos) hp_gt).le
          _ ≤ ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      have hthM : Chebyshev.theta (M : ℝ) ≤ (14 / 10 : ℝ) * (M : ℝ) := by
        have h1 := Chebyshev.theta_le_log4_mul_x hM_pos.le
        have hlog4 : Real.log 4 ≤ 14 / 10 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hsq : (4 : ℝ) ^ 5 ≤ Real.exp 7 := by
            have ha : (4 : ℝ) ^ 5 ≤ (271 / 100 : ℝ) ^ 7 := by norm_num
            have hb' : (271 / 100 : ℝ) ^ 7 < Real.exp 7 := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
            linarith
          have hpow : (Real.exp (14 / 10 : ℝ)) ^ 5 = Real.exp 7 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [← hpow] at hsq
          exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hsq
        nlinarith
      have hP2_le : (P2.card : ℝ) * Real.log (M : ℝ) ≤ (28 / 10 : ℝ) * (M : ℝ) := by linarith
      have hlogSK_le : Real.log ((S : ℝ) / (K : ℝ)) ≤ (11 / 10 : ℝ) * Real.log (M : ℝ) := by
        have hSK_le : (S : ℝ) / (K : ℝ) ≤ (11 / 10 : ℝ) * (M : ℝ) := by
          rw [div_le_iff₀ hK_pos]
          have hdiv_lt : S < K * (M + 1) := by
            have := Nat.lt_mul_div_succ S (by omega : 0 < K)
            simpa [M, Nat.mul_comm] using this
          have hreal : (S : ℝ) ≤ (K : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hdiv_lt.le
          nlinarith
        have h1 : Real.log ((S : ℝ) / (K : ℝ)) ≤ Real.log ((11 / 10 : ℝ) * (M : ℝ)) :=
          Real.log_le_log (div_pos hS_pos hK_pos) hSK_le
        rw [Real.log_mul (by norm_num) hM_pos.ne'] at h1
        have hlog11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10); linarith
        linarith
      have hP1_log : (P1.card : ℝ) * Real.log (M : ℝ) ≤ (4 / 5 : ℝ) * (M : ℝ) := by
        have hlog_sq : Real.log (M : ℝ) = 2 * Real.log (Real.sqrt (M : ℝ)) := by
          rw [Real.log_sqrt hM_pos.le]; ring
        have hlog_b := log_le_two_fifths_mul (Real.sqrt_pos.mpr hM_pos)
        calc (P1.card : ℝ) * Real.log (M : ℝ)
            ≤ Real.sqrt (M : ℝ) * (2 * ((2 / 5 : ℝ) * Real.sqrt (M : ℝ))) := by
              exact mul_le_mul hP1 (by linarith [hlog_sq, hlog_b]) hlogM_pos.le (Real.sqrt_nonneg _)
          _ = (4 / 5 : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
          _ = (4 / 5 : ℝ) * (M : ℝ) := by rw [Real.mul_self_sqrt hM_pos.le]
      have hcard_log : ((Nat.primesLE M).card : ℝ) * Real.log (M : ℝ) ≤ (36 / 10 : ℝ) * (M : ℝ) := by
        rw [hcard_split, add_mul]; linarith
      have hKM_r : (K : ℝ) * (M : ℝ) ≤ (S : ℝ) := by exact_mod_cast hKM_le_S
      calc ∑ p ∈ Nat.primesLE M, (e p : ℝ) * Real.log (p : ℝ)
          ≤ ((Nat.primesLE M).card : ℝ) * ((K : ℝ) * Real.log ((S : ℝ) / (K : ℝ))) := hterm
        _ ≤ ((Nat.primesLE M).card : ℝ) * ((K : ℝ) * ((11 / 10 : ℝ) * Real.log (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogSK_le hK_pos.le) (Nat.cast_nonneg _)
        _ = (11 / 10 : ℝ) * (K : ℝ) * (((Nat.primesLE M).card : ℝ) * Real.log (M : ℝ)) := by ring
        _ ≤ (11 / 10 : ℝ) * (K : ℝ) * ((36 / 10 : ℝ) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_log (by positivity)
        _ = (396 / 100 : ℝ) * ((K : ℝ) * (M : ℝ)) := by ring
        _ ≤ 4 * (S : ℝ) := by nlinarith
    -- Part B: bound on Phi = primesLE S \ primesLE M
    have hPartB : ∑ p ∈ Phi, (e p : ℝ) * Real.log (p : ℝ) ≤ (Real.log (K : ℝ) + 8) * (S : ℝ) := by
      have h1 : ∑ p ∈ Phi, (e p : ℝ) * Real.log (p : ℝ) ≤
          (S : ℝ) * ∑ p ∈ Phi, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have ⟨hpS, hnotM⟩ := Finset.mem_filter.mp hp
        have hp_pr : p.Prime := (Nat.mem_primesLE.mp hpS).2
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
        dsimp [e]; rw [if_neg hnotM]
        have hdiv : ((S / p : ℕ) : ℝ) ≤ (S : ℝ) / (p : ℝ) := Nat.cast_div_le
        calc ((S / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ ((S : ℝ) / (p : ℝ)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv hlogp_nn
          _ = (S : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have hdiff_sum : ∑ p ∈ Phi, Real.log (p : ℝ) / (p : ℝ) =
          (∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) := by
        have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE S) (fun p => p ≤ M)
          (fun p => Real.log (p : ℝ) / (p : ℝ))
        change (∑ p ∈ Plo, Real.log (p : ℝ) / (p : ℝ)) + (∑ p ∈ Phi, Real.log (p : ℝ) / (p : ℝ)) =
          ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) / (p : ℝ) at h
        rw [hPlo_eq] at h
        linarith
      have hup := sum_log_div_p_le S (by omega)
      have hlo := sum_log_div_p_ge M (by omega)
      have hlog_SM : Real.log (S : ℝ) - Real.log (M : ℝ) ≤ Real.log (K : ℝ) + 1 / 10 := by
        rw [← Real.log_div hS_pos.ne' hM_pos.ne']
        have hSM_le : (S : ℝ) / (M : ℝ) ≤ (11 / 10 : ℝ) * (K : ℝ) := by
          rw [div_le_iff₀ hM_pos]
          have hdiv_lt : S < K * (M + 1) := by
            have := Nat.lt_mul_div_succ S (by omega : 0 < K)
            simpa [M, Nat.mul_comm] using this
          have hreal : (S : ℝ) ≤ (K : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hdiv_lt.le
          have hM_r10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
          nlinarith
        have h1' := Real.log_le_log (div_pos hS_pos hM_pos) hSM_le
        rw [Real.log_mul (by norm_num) hK_pos.ne'] at h1'
        have hlog11 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10); linarith
        linarith
      have hPhi_le' : ∑ p ∈ Phi, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (K : ℝ) + 8 := by
        linarith
      calc ∑ p ∈ Phi, (e p : ℝ) * Real.log (p : ℝ)
          ≤ (S : ℝ) * ∑ p ∈ Phi, Real.log (p : ℝ) / (p : ℝ) := h1
        _ ≤ (S : ℝ) * (Real.log (K : ℝ) + 8) := mul_le_mul_of_nonneg_left hPhi_le' hS_pos.le
        _ = (Real.log (K : ℝ) + 8) * (S : ℝ) := mul_comm _ _
    linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2.main_H2
