import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H3`:
elementary Mertens-totient ratio bound showing that rough `m` with a prime factor
exceeding `x ^ β` contribute at most `log ((1 - θ) / β) + ε` of the full totient-weighted
sum over the four-factor modulus box.
-/

-- Step Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H3
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H3

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log ((n.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hm1 : 1 ≤ k + 1 := by omega
      have hih := ih hm1
      have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, Real.log_mul (by positivity) (by positivity)]
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hratio_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (by positivity) (by positivity)] at hlog_step
      have hmul := mul_le_mul_of_nonneg_left hlog_step (le_of_lt hm_pos)
      have hrhs : ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = 1 := by
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp
        ring
      rw [hrhs] at hmul
      have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      change ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) ≤ _
      rw [hcast2] at hmul ⊢
      rw [hcast1] at hmul hih
      linarith

private lemma log_factorial_le (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (n.factorial : ℝ) ≤ ((n : ℝ) ^ n) := by
    exact_mod_cast Nat.factorial_le_pow n
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_pow] at h2

private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    have hnat : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
      Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
    conv_lhs => rw [hnat]
    push_cast
    rfl
  rw [hprod, Real.log_prod]
  · have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hp, hdvd, _⟩
        exact ⟨⟨hp.one_lt.le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
      · intro ⟨⟨_, hle⟩, hp⟩
        exact ⟨hp, (hp.dvd_factorial).mpr hle, Nat.factorial_ne_zero n⟩
    rw [hpf]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def _ hpp]
  · intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 6 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        6 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hsq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_sqrt (le_of_lt hm_pos)]
        ring
      rw [hsq]
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
      linarith
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hdiff : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
      have hsq_sub : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        have h2 : (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 = ((m - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (le_of_lt hm1_pos)
        nlinarith [hm1_cast]
      field_simp
      linarith
    rw [hdiff]
    have hle2 : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      have hm_le : (m : ℝ) ≤ 4 * ((m - 1 : ℕ) : ℝ) := by
        rw [hm1_cast]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt (4 * ((m - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hm_le
        _ = 2 * Real.sqrt ((m - 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]
          norm_num
    have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
        3 * Real.sqrt ((m - 1 : ℕ) : ℝ) := by linarith
    have hden_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
        3 * Real.sqrt (m : ℝ) * ((m : ℝ) - 1) := by
      calc Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))
          ≤ Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (3 * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by gcongr
        _ = 3 * Real.sqrt (m : ℝ) * (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 := by ring
        _ = 3 * Real.sqrt (m : ℝ) * ((m : ℝ) - 1) := by
            rw [Real.sq_sqrt (le_of_lt hm1_pos), hm1_cast]
    have hden_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by positivity
    have hmul_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith [hm1_cast, hm1_pos]
    calc Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by gcongr
      _ = 6 / (3 * Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) := by
          have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
          field_simp
          rw [hsq]
          ring
      _ ≤ 6 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
          gcongr
      _ = 6 * (1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)))) := by ring
  calc ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 n, 6 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 6 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 6 * 1 := by
        gcongr
        have htele : ∀ k : ℕ, ∑ m ∈ Finset.Icc 2 k,
            (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
          intro k
          cases k with
          | zero => simp
          | succ k =>
            cases k with
            | zero => simp
            | succ j =>
              have hbase : ∑ m ∈ Finset.Icc 2 (j + 2),
                  (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
                  1 - 1 / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
                induction j with
                | zero => simp
                | succ r ihr =>
                  have hs : Finset.Icc 2 (r + 3) = insert (r + 3) (Finset.Icc 2 (r + 2)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hs, Finset.sum_insert (by simp), ihr]
                  simp only [show r + 3 - 1 = r + 2 by omega]
                  ring
              rw [hbase]
              have : 0 ≤ 1 / Real.sqrt ((j + 2 : ℕ) : ℝ) := by positivity
              linarith
        exact htele n
    _ = 6 := by ring

private lemma nat_div_ge_div_sub_one (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) - 1 ≤ ((a / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmod : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt a hd
  have hdm : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.div_add_mod a d
  rw [sub_le_iff_le_add]
  exact (div_le_iff₀ hd_pos).mpr (by linarith)

private lemma mertens_first (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 7 ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set P := (Finset.Icc 1 n).filter Nat.Prime
  set M := ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)
  constructor
  · have hlb := log_factorial_ge n hn
    rw [log_factorial_eq_sum n] at hlb
    have hub_sum : ∑ p ∈ P, ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (n : ℝ) * M + (n : ℝ) * ∑ m ∈ Finset.Icc 2 n,
          Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hterm : ∀ p ∈ P,
          ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) ≤
            (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have : Fact p.Prime := ⟨hpp⟩
        have hval : (p - 1) * padicValNat p n.factorial ≤ n := by
          have hleg := sub_one_mul_padicValNat_factorial (p := p) n
          omega
        have hp2 : 2 ≤ p := hpp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        have hval_r : ((padicValNat p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
          rw [le_div_iff₀ hp1_pos]
          have h1 : (((p - 1 : ℕ) : ℝ)) * ((padicValNat p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hval
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
          linarith
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
        have hsplit : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp
          ring
        calc ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hval_r hlog_nn
          _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
              rw [hsplit]; ring
      have hP_sub : P ⊆ Finset.Icc 2 n := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.two_le, hp.1.2⟩
      calc ∑ p ∈ P, ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ P, ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * M + (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (n : ℝ) * M + (n : ℝ) * ∑ m ∈ Finset.Icc 2 n,
              Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_of_lt hn_pos))
            refine Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun m hm _ => ?_)
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
            have hden_pos : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
            exact div_nonneg hlog_nn hden_pos
    have h6 := sum_log_div_mul_pred_le n
    have hmul : (n : ℝ) * (Real.log (n : ℝ) - 7) ≤ (n : ℝ) * M := by nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos
  · have hub := log_factorial_le n
    rw [log_factorial_eq_sum n] at hub
    have hlb_sum : (n : ℝ) * M - Chebyshev.theta (n : ℝ) ≤
        ∑ p ∈ P, ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have htheta : Chebyshev.theta (n : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
        rw [Chebyshev.theta_eq_sum_Icc (n : ℝ), Nat.floor_natCast]
        have hset : (Finset.Icc 0 n).filter Nat.Prime = P := by
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_lt.le, hle⟩, hp⟩
          · intro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
        rw [hset]
      rw [htheta, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hpp⟩
      have hval_ge : n / p ≤ padicValNat p n.factorial := by
        have hlt : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
        rw [padicValNat_factorial hlt]
        have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
        simpa using this
      have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) :=
        nat_div_ge_div_sub_one n p hpp.pos
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hval_r : (n : ℝ) / (p : ℝ) - 1 ≤ ((padicValNat p n.factorial : ℕ) : ℝ) :=
        le_trans hdiv_ge (by exact_mod_cast hval_ge)
      calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
          = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
        _ ≤ ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hval_r hlog_nn
    have hth_ub : Chebyshev.theta (n : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      nlinarith
    have hmul : (n : ℝ) * M ≤ (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
    exact le_of_mul_le_mul_left hmul hn_pos

private lemma mertens_second (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 22 / Real.log (A : ℝ) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  by_cases hEq : A = B
  · subst hEq
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, div_self (ne_of_gt hlogA_pos),
      Real.log_one, zero_add]
    positivity
  have hAltB : A < B := lt_of_le_of_ne hAB hEq
  let M : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hM_step : ∀ k : ℕ, 1 ≤ k → M k - M (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hsplit : (Finset.Icc 1 k).filter Nat.Prime =
        (if k.Prime then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      ext p
      split_ifs with hkp
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpk : p = k
          · exact Or.inl hpk
          · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hk, le_rfl⟩, hkp⟩
          · exact ⟨⟨h1, by omega⟩, hp⟩
      · simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro ⟨⟨h1, h2⟩, hp⟩
          have : p ≠ k := fun h => hkp (h ▸ hp)
          exact ⟨⟨h1, by omega⟩, hp⟩
        · intro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨h1, by omega⟩, hp⟩
    dsimp [M]
    rw [hsplit, Finset.sum_union]
    · split_ifs <;> simp
    · split_ifs
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      · exact Finset.disjoint_empty_left _
  have hsum_eq : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc A B, (M k - M (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    rw [hM_step k (by omega)]
    split_ifs with hkp
    · field_simp
    · simp
  have hab : ∑ k ∈ Finset.Ioc A B, (M k - M (k - 1)) / Real.log (k : ℝ) =
      M B / Real.log (B : ℝ) - M A / Real.log ((A + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (A + 1) B, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    clear hsum_eq hM_step hAB hEq hlogB_pos
    induction B, hAltB using Nat.le_induction with
    | base =>
      have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
      simp only [Nat.add_sub_cancel]
      ring
    | succ m hm ih =>
      have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      ring
  rw [hsum_eq, hab]
  have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))
  have hlogA_le_A1 : Real.log (A : ℝ) ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : A ≤ A + 1))
  have hlogA_le_B : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hAB)
  have hMB : M B / Real.log (B : ℝ) ≤ 1 + 2 / Real.log (A : ℝ) := by
    have h1 := (mertens_first B (by omega)).2
    have h2 : M B / Real.log (B : ℝ) ≤ (Real.log (B : ℝ) + 2) / Real.log (B : ℝ) := by gcongr
    have h3 : (Real.log (B : ℝ) + 2) / Real.log (B : ℝ) = 1 + 2 / Real.log (B : ℝ) := by
      field_simp
    have h4 : 2 / Real.log (B : ℝ) ≤ 2 / Real.log (A : ℝ) := by gcongr
    linarith
  have hMA : - (M A / Real.log ((A + 1 : ℕ) : ℝ)) ≤ -1 + 8 / Real.log (A : ℝ) := by
    have h1 := (mertens_first A (by omega)).1
    have hdiff : Real.log ((A + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤ 1 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) / (A : ℝ))
      have hsub : ((A + 1 : ℕ) : ℝ) / (A : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
        push_cast; linarith
      linarith
    have h2 : (Real.log ((A + 1 : ℕ) : ℝ) - 8) / Real.log ((A + 1 : ℕ) : ℝ) ≤
        M A / Real.log ((A + 1 : ℕ) : ℝ) := by
      gcongr; linarith
    have h3 : (Real.log ((A + 1 : ℕ) : ℝ) - 8) / Real.log ((A + 1 : ℕ) : ℝ) =
        1 - 8 / Real.log ((A + 1 : ℕ) : ℝ) := by field_simp
    have h4 : 8 / Real.log ((A + 1 : ℕ) : ℝ) ≤ 8 / Real.log (A : ℝ) := by gcongr
    linarith
  have hmid : ∑ k ∈ Finset.Ico (A + 1) B,
      M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 2 / Real.log (A : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ico (A + 1) B,
        M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ k + 1))
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        gcongr
      have hMk := (mertens_first k (by omega)).2
      have h1 : M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hMk hdiff_nn
      have h2 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp
      have h3 : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        have hlt := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
        rw [Real.log_div (ne_of_gt hlk_pos) (ne_of_gt hlk1_pos)] at hlt
        linarith
      linarith
    have htele1 : ∑ k ∈ Finset.Ico (A + 1) B,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) := by
      clear hterm hMA hMB hab hsum_eq hM_step hAB hEq hlogB_pos hlogA_le_B
      induction B, hAltB using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        ring
    have htele2 : ∑ k ∈ Finset.Ico (A + 1) B,
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ) := by
      clear hterm htele1 hMA hMB hab hsum_eq hM_step hAB hEq hlogB_pos hlogA_le_B
      induction B, hAltB using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        ring
    calc ∑ k ∈ Finset.Ico (A + 1) B, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico (A + 1) B,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) +
            2 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele1, htele2]
      _ ≤ (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) +
            2 / Real.log (A : ℝ) := by
          have h1 : Real.log (Real.log (A : ℝ)) ≤ Real.log (Real.log ((A + 1 : ℕ) : ℝ)) :=
            Real.log_le_log hlogA_pos hlogA_le_A1
          have h2 : 1 / Real.log ((A + 1 : ℕ) : ℝ) ≤ 1 / Real.log (A : ℝ) := by gcongr
          have h3 : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
          have h4 : 2 * (1 / Real.log (A : ℝ)) = 2 / Real.log (A : ℝ) := by ring
          linarith
      _ = Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 2 / Real.log (A : ℝ) := by
          rw [Real.log_div (ne_of_gt hlogB_pos) (ne_of_gt hlogA_pos)]
  have h12 : 2 / Real.log (A : ℝ) + 8 / Real.log (A : ℝ) + 2 / Real.log (A : ℝ) ≤ 22 / Real.log (A : ℝ) := by
    have hpos : 0 ≤ 10 / Real.log (A : ℝ) := by positivity
    have heq : 2 / Real.log (A : ℝ) + 8 / Real.log (A : ℝ) + 2 / Real.log (A : ℝ) + 10 / Real.log (A : ℝ) =
        22 / Real.log (A : ℝ) := by ring
    linarith
  linarith

private lemma le_two_mul_totient_sq (d : ℕ) (hd : 1 ≤ d) :
    d ≤ 2 * (Nat.totient d) ^ 2 := by
  have hd0 : d ≠ 0 := by omega
  have h1 : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hd0
  have h2 : Nat.totient d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hd0, Nat.prod_factorization_eq_prod_primeFactors]
  rw [h2, ← Finset.prod_pow]
  conv_lhs => rw [h1]
  by_cases h2mem : 2 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h2mem]
    rw [← Nat.mul_assoc]
    refine Nat.mul_le_mul ?_ ?_
    · set e := d.factorization 2
      have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2mem)
      have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he]
        rw [pow_succ, mul_comm]
      have hle : 2 ^ (e - 1) ≤ (2 ^ (e - 1) * (2 - 1)) ^ 2 := by
        simp only [Nat.reduceSub, mul_one, sq]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      rw [hpow]
      exact Nat.mul_le_mul_left 2 hle
    · refine Finset.prod_le_prod' (fun p hp => ?_)
      have hpmem : p ∈ d.primeFactors := Finset.mem_of_mem_erase hp
      have hpne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      set e := d.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpmem)
      have hbase : p ≤ (p - 1) ^ 2 := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp3
        have : 3 + t - 1 = t + 2 := by omega
        rw [this]
        nlinarith
      have hexp : p ^ e = p ^ (e - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel he]
        rw [pow_succ]
      rw [hexp, mul_pow]
      have hsq : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
      exact Nat.mul_le_mul hsq hbase
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2))
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hpne2 : p ≠ 2 := fun h => h2mem (h ▸ hp)
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    set e := d.factorization p
    have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hbase : p ≤ (p - 1) ^ 2 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp3
      have : 3 + t - 1 = t + 2 := by omega
      rw [this]
      nlinarith
    have hexp : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel he]
      rw [pow_succ]
    rw [hexp, mul_pow]
    have hsq : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact Nat.mul_le_mul hsq hbase

private lemma sum_inv_totient_le (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.totient d : ℝ) ≤ 3 * Real.sqrt (B : ℝ) := by
  have hterm : ∀ d ∈ Finset.Icc 1 B,
      (1 : ℝ) / (Nat.totient d : ℝ) ≤
        2 * Real.sqrt 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hle := le_two_mul_totient_sq d hd1
    have hle_r : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by exact_mod_cast hle
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.sqrt 2 * (Nat.totient d : ℝ) := by
      calc Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_r
        _ = Real.sqrt 2 * Real.sqrt ((Nat.totient d : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (Nat.totient d : ℝ) := by rw [Real.sqrt_sq (le_of_lt hphi_pos)]
    have h1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ Real.sqrt 2 / Real.sqrt (d : ℝ) := by
      rw [div_le_div_iff₀ hphi_pos (Real.sqrt_pos.mpr hd_pos)]
      linarith
    have h2 : 1 / Real.sqrt (d : ℝ) ≤ 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
      have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
      have hsq_sub : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
        have hsq1 : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
        have hsq2 : (Real.sqrt ((d - 1 : ℕ) : ℝ)) ^ 2 = ((d - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith [hd1_cast]
      have hsum_le : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
        linarith
      have hsum_pos : 0 < Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) := by
        have : 0 ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
        have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        linarith
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      nlinarith
    calc (1 : ℝ) / (Nat.totient d : ℝ) ≤ Real.sqrt 2 / Real.sqrt (d : ℝ) := h1
      _ = Real.sqrt 2 * (1 / Real.sqrt (d : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by ring
  have htele : ∑ d ∈ Finset.Icc 1 B, (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) =
      Real.sqrt (B : ℝ) := by
    clear hterm
    induction B with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  calc ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.totient d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 B,
          2 * Real.sqrt 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.sqrt 2 * ∑ d ∈ Finset.Icc 1 B,
          (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ = 2 * Real.sqrt 2 * Real.sqrt (B : ℝ) := by rw [htele]
    _ ≤ 3 * Real.sqrt (B : ℝ) := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)

private lemma sum_inv_mul_totient_tail_le (B C : ℕ) (hB : 1 ≤ B) (hBC : B ≤ C) :
    ∑ d ∈ Finset.Ioc B C, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      3 / Real.sqrt (B : ℝ) := by
  have hterm : ∀ d ∈ Finset.Ioc B C,
      (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        2 * Real.sqrt 2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
    intro d hd
    have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hle_r : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_totient_sq d (by omega)
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.sqrt 2 * (Nat.totient d : ℝ) := by
      calc Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_r
        _ = Real.sqrt 2 * (Nat.totient d : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hphi_pos)]
    have h1 : (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsq1_pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
    have hdiff : 1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ) =
        1 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by
      have hsq_sub : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
        have h1' : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
        have h2' : (Real.sqrt ((d - 1 : ℕ) : ℝ)) ^ 2 = ((d - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (le_of_lt hd1_pos)
        nlinarith [hd1_cast]
      field_simp
      linarith
    have hden_le : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
        (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤
        2 * (d : ℝ) * Real.sqrt (d : ℝ) := by
      have hle_sq : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
      have h1' : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤
          Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) := by
        gcongr; linarith
      have h2' : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) =
          2 * (d : ℝ) * Real.sqrt (d : ℝ) := by
        rw [Real.mul_self_sqrt (le_of_lt hd_pos)]; ring
      linarith
    have h2 : 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
        2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
      rw [hdiff]
      have hden_pos : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) := by positivity
      calc 1 / ((d : ℝ) * Real.sqrt (d : ℝ))
          = 2 / (2 * (d : ℝ) * Real.sqrt (d : ℝ)) := by field_simp
        _ ≤ 2 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
              (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by gcongr
        _ = 2 * (1 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
              (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)))) := by ring
    calc (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
        ≤ Real.sqrt 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by linarith [show Real.sqrt 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) = Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) by ring]
      _ ≤ Real.sqrt 2 * (2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt 2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by ring
  have htele : ∑ d ∈ Finset.Ioc B C,
      (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) =
      1 / Real.sqrt (B : ℝ) - 1 / Real.sqrt (C : ℝ) := by
    clear hterm
    induction C, hBC using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsplit : Finset.Ioc B (k + 1) = insert (k + 1) (Finset.Ioc B k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  calc ∑ d ∈ Finset.Ioc B C, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
      ≤ ∑ d ∈ Finset.Ioc B C,
          2 * Real.sqrt 2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.sqrt 2 * (1 / Real.sqrt (B : ℝ) - 1 / Real.sqrt (C : ℝ)) := by
        rw [← Finset.mul_sum, htele]
    _ ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt (B : ℝ)) := by
        gcongr
        have : 0 ≤ 1 / Real.sqrt (C : ℝ) := by positivity
        linarith
    _ ≤ 3 * (1 / Real.sqrt (B : ℝ)) := by gcongr
    _ = 3 / Real.sqrt (B : ℝ) := by ring

private lemma div_totient_eq_prod (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hnat := Nat.totient_mul_prod_primeFactors n
  have hr : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h1 : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    have h2 : ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h2] at h1
    exact h1
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hden_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt hphi_pos) (ne_of_gt hden_pos)]
  linarith

private lemma prod_primes_totient {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hd =>
        hne (((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hp)).mp hd)))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime ha_prime, ih hs_prime]

private lemma prod_primes_squarefree {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hd =>
        hne (((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hp)).mp hd)))
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hne : ∏ p ∈ s, p ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_prime p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hne,
      ha_prime.primeFactors, ih hs_prime]
    simp

private lemma div_totient_eq_sum_squarefree (l k : ℕ) (hl : 0 < l) (hk : 0 < k) :
    ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) =
      ((l : ℝ) / (Nat.totient l : ℝ)) *
        ∑ d ∈ k.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d l),
          (1 : ℝ) / (Nat.totient d : ℝ) := by
  rw [div_totient_eq_prod (l * k) (Nat.mul_pos hl hk), div_totient_eq_prod l hl]
  have hpf : (l * k).primeFactors = l.primeFactors ∪ (k.primeFactors \ l.primeFactors) := by
    rw [Nat.primeFactors_mul (Nat.ne_of_gt hl) (Nat.ne_of_gt hk), Finset.union_sdiff_self_eq_union]
  rw [hpf, Finset.prod_union disjoint_sdiff_self_right]
  congr 1
  set S := k.primeFactors \ l.primeFactors
  have hprod_eq : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      linarith
    field_simp
    ring
  rw [hprod_eq, Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (hTS hp)).1).1
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, Nat.ne_of_gt hk⟩, prod_primes_squarefree hT_prime, ?_⟩
    · have hsub : T ⊆ k.primeFactors := fun p hp => (Finset.mem_sdiff.mp (hTS hp)).1
      have hdvd_pf : (∏ p ∈ T, p) ∣ ∏ p ∈ k.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset T k.primeFactors _ hsub
      exact dvd_trans hdvd_pf (Nat.prod_primeFactors_dvd k)
    · refine Nat.Coprime.prod_left (fun p hp => ?_)
      have hpp := hT_prime p hp
      have hnotl : p ∉ l.primeFactors := (Finset.mem_sdiff.mp (hTS hp)).2
      refine (hpp.coprime_iff_not_dvd).mpr (fun hd => hnotl ?_)
      exact Nat.mem_primeFactors.mpr ⟨hpp, hd, Nat.ne_of_gt hl⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1p : ∀ p ∈ T₁, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hp)).1).1
    have h2p : ∀ p ∈ T₂, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hp)).1).1
    calc T₁ = (∏ p ∈ T₁, p).primeFactors := (primeFactors_prod_primes h1p).symm
      _ = (∏ p ∈ T₂, p).primeFactors := by rw [heq]
      _ = T₂ := primeFactors_prod_primes h2p
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdk, _⟩, hsq, hcop⟩ := hd
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro p hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd hdk, Nat.ne_of_gt hk⟩
      · intro hpl
        have hpl_dvd : p ∣ l := (Nat.mem_primeFactors.mp hpl).2.1
        have hpgcd : p ∣ Nat.gcd d l := Nat.dvd_gcd hpd hpl_dvd
        rw [hcop.gcd_eq_one] at hpgcd
        exact hpp.not_dvd_one hpgcd
    · exact Nat.prod_primeFactors_of_squarefree hsq
  · intro T hT
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hp)).1).1
    rw [prod_primes_totient hT_prime, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (hT_prime p hp).one_lt.le, Nat.cast_one]

private lemma sum_f_Ioc_bounds (l : ℕ) (hl : 0 < l) (A B : ℕ) (hAB : A ≤ B) :
    let w : ℕ → ℝ := fun d => if Squarefree d ∧ Nat.Coprime d l then (1 : ℝ) / (Nat.totient d : ℝ) else 0
    (((l : ℝ) / (Nat.totient l : ℝ)) *
        ((B - A : ℝ) * (∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)) - 3 * Real.sqrt (B : ℝ)) ≤
      ∑ k ∈ Finset.Ioc A B, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ)) ∧
    (∑ k ∈ Finset.Ioc A B, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) ≤
      ((l : ℝ) / (Nat.totient l : ℝ)) *
        ((B - A : ℝ) * (∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)) + 3 * Real.sqrt (B : ℝ))) := by
  intro w
  have hl_pos : 0 < (l : ℝ) / (Nat.totient l : ℝ) := by
    have : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    positivity
  have hrew : ∑ k ∈ Finset.Ioc A B, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) =
      ((l : ℝ) / (Nat.totient l : ℝ)) *
        ∑ d ∈ Finset.Icc 1 B, w d * (((B / d - A / d : ℕ) : ℝ)) := by
    have h1 : ∑ k ∈ Finset.Ioc A B, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) =
        ((l : ℝ) / (Nat.totient l : ℝ)) *
          ∑ k ∈ Finset.Ioc A B, ∑ d ∈ Finset.Icc 1 B, if d ∣ k then w d else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hkB : k ≤ B := (Finset.mem_Ioc.mp hk).2
      rw [div_totient_eq_sum_squarefree l k hl hk_pos]
      congr 1
      rw [← Finset.sum_filter]
      have hsub : k.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime d l) ⊆
          (Finset.Icc 1 B).filter (fun d => d ∣ k) := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 hk_pos, le_trans (Nat.le_of_dvd hk_pos hd.1.1) hkB⟩, hd.1.1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun d hd => ?_)
        have hcond := (Finset.mem_filter.mp hd).2
        simp [w, hcond]
      · intro d hd hnot
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd hnot
        have hnc : ¬ (Squarefree d ∧ Nat.Coprime d l) := fun hc =>
          hnot ⟨⟨hd.2, Nat.ne_of_gt hk_pos⟩, hc⟩
        simp [w, hnc]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.Ioc A B).filter (fun k => d ∣ k)).card = B / d - A / d := by
      have hbij : ((Finset.Ioc A B).filter (fun k => d ∣ k)).card =
          (Finset.Ioc (A / d) (B / d)).card := by
        refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
          refine ⟨?_, Nat.div_le_div_right hk.1.2⟩
          by_contra hle
          push Not at hle
          have h1' : k = d * (k / d) := (Nat.mul_div_cancel' hk.2).symm
          have h2' : d * (k / d) ≤ d * (A / d) := Nat.mul_le_mul_left d hle
          have h3' : d * (A / d) ≤ A := Nat.mul_div_le A d
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter] at hk₁ hk₂
          calc k₁ = d * (k₁ / d) := (Nat.mul_div_cancel' hk₁.2).symm
            _ = d * (k₂ / d) := by rw [heq]
            _ = k₂ := Nat.mul_div_cancel' hk₂.2
        · intro q hq
          simp only [Finset.mem_Ioc] at hq
          refine ⟨d * q, ?_, Nat.mul_div_cancel_left q hd_pos⟩
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
          · by_contra hle
            push Not at hle
            have : q ≤ A / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])
            omega
          · exact le_trans (Nat.mul_le_mul_left d hq.2) (Nat.mul_div_le B d)
      rw [hbij, Nat.card_Ioc]
    exact_mod_cast hcard
  rw [hrew]
  have hw_nn : ∀ d, 0 ≤ w d := fun d => by
    dsimp [w]; split_ifs <;> positivity
  have hw_le : ∀ d ∈ Finset.Icc 1 B, w d ≤ (1 : ℝ) / (Nat.totient d : ℝ) := fun d _ => by
    dsimp [w]; split_ifs
    · exact le_rfl
    · positivity
  have hsum_w_le : ∑ d ∈ Finset.Icc 1 B, w d ≤ 3 * Real.sqrt (B : ℝ) :=
    le_trans (Finset.sum_le_sum hw_le) (sum_inv_totient_le B)
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl_pos)
    have hlb_d : ∀ d ∈ Finset.Icc 1 B,
        w d * ((B - A : ℝ) / (d : ℝ) - 1) ≤ w d * (((B / d - A / d : ℕ) : ℝ)) := by
      intro d hd
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn d)
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdiv_le : A / d ≤ B / d := Nat.div_le_div_right hAB
      rw [Nat.cast_sub hdiv_le]
      have hAd : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hBd : (B : ℝ) / (d : ℝ) - 1 ≤ ((B / d : ℕ) : ℝ) := nat_div_ge_div_sub_one B d hd_pos
      have hsub_eq : (B - A : ℝ) / (d : ℝ) = (B : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) := sub_div _ _ _
      linarith
    have hsum := Finset.sum_le_sum hlb_d
    have hrew2 : ∑ d ∈ Finset.Icc 1 B, w d * ((B - A : ℝ) / (d : ℝ) - 1) =
        (B - A : ℝ) * (∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 B, w d := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [hrew2] at hsum
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl_pos)
    have hub_d : ∀ d ∈ Finset.Icc 1 B,
        w d * (((B / d - A / d : ℕ) : ℝ)) ≤ w d * ((B - A : ℝ) / (d : ℝ) + 1) := by
      intro d hd
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn d)
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdiv_le : A / d ≤ B / d := Nat.div_le_div_right hAB
      rw [Nat.cast_sub hdiv_le]
      have hBd : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hAd : (A : ℝ) / (d : ℝ) - 1 ≤ ((A / d : ℕ) : ℝ) := nat_div_ge_div_sub_one A d hd_pos
      have hsub_eq : (B - A : ℝ) / (d : ℝ) = (B : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) := sub_div _ _ _
      linarith
    have hsum := Finset.sum_le_sum hub_d
    have hrew2 : ∑ d ∈ Finset.Icc 1 B, w d * ((B - A : ℝ) / (d : ℝ) + 1) =
        (B - A : ℝ) * (∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)) + ∑ d ∈ Finset.Icc 1 B, w d := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [hrew2] at hsum
    linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg _ _ f hf) (add_le_add le_rfl ih)

private lemma totient_mul_ge (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  have hgcd : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hphi_pos : 0 < Nat.totient (a.gcd b) := Nat.totient_pos.mpr hgcd
  have h1 := Nat.totient_gcd_mul_totient_mul a b
  have h2 : Nat.totient (a.gcd b) * (Nat.totient a * Nat.totient b) ≤
      Nat.totient (a.gcd b) * Nat.totient (a * b) := by
    rw [h1, mul_comm (Nat.totient a * Nat.totient b)]
    exact Nat.mul_le_mul_right _ (Nat.totient_le (a.gcd b))
  exact Nat.le_of_mul_le_mul_left h2 hphi_pos

private lemma denom_lb_aux (l : ℕ) (hl : 0 < l) (M : ℝ) (hM_ge : Real.exp 2500 ≤ M) :
    let A := ⌊M⌋₊
    let B := ⌊(9 / 8 : ℝ) * M⌋₊
    let w : ℕ → ℝ := fun d => if Squarefree d ∧ Nat.Coprime d l then (1 : ℝ) / (Nat.totient d : ℝ) else 0
    let C_B : ℝ := ∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)
    1 ≤ C_B ∧
      ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (1 - 20 / Real.sqrt (Real.log M)) ≤
        ∑ m ∈ Finset.Ioc A B, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) := by
  intro A B w C_B
  have hM_ge16 : Real.exp 16 ≤ M := le_trans (Real.exp_le_exp.mpr (by norm_num)) hM_ge
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 2500) hM_ge
  have hlogM_ge : 16 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos 16) hM_ge16
    rwa [Real.log_exp] at this
  have hlogM_pos : 0 < Real.log M := by linarith
  have hl_pos : 0 < (l : ℝ) / (Nat.totient l : ℝ) := by
    have : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    positivity
  have hAB : A ≤ B := Nat.floor_mono (by linarith)
  have hM_ge_1000 : 1000 ≤ M := by
    have h2 : (2 : ℝ) ^ 16 ≤ Real.exp 16 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
        _ = Real.exp (16 * 1) := (Real.exp_nat_mul 1 16).symm
        _ = Real.exp 16 := by norm_num
    linarith
  have hB_ge1 : 1 ≤ B := Nat.le_floor (by linarith)
  have hCB_ge1 : 1 ≤ C_B := by
    have h1mem : 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, hB_ge1⟩
    have := Finset.single_le_sum (f := fun d => w d / (d : ℝ))
      (fun d _ => by dsimp [w]; split_ifs <;> positivity) h1mem
    simpa [C_B, w] using this
  refine ⟨hCB_ge1, ?_⟩
  have hBA_ge : M / 8 - 1 ≤ (B - A : ℝ) := by
    have h1 : (A : ℝ) ≤ M := Nat.floor_le (le_of_lt hM_pos)
    have h2 : (9 / 8 : ℝ) * M - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hB_le : (B : ℝ) ≤ (9 / 8 : ℝ) * M := Nat.floor_le (by positivity)
  have hlb := (sum_f_Ioc_bounds l hl A B hAB).1
  have hsqrtB : Real.sqrt (B : ℝ) ≤ 2 * Real.sqrt M := by
    calc Real.sqrt (B : ℝ) ≤ Real.sqrt ((9 / 8 : ℝ) * M) := Real.sqrt_le_sqrt hB_le
      _ ≤ Real.sqrt (4 * M) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt M := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrtM_ge : Real.sqrt (Real.log M) ≤ Real.sqrt M / 4 := by
    have h1 : 16 * Real.log M ≤ M := by
      have hlm : Real.log M = 2 * Real.log (Real.sqrt M) := by
        rw [Real.log_sqrt (le_of_lt hM_pos)]; ring
      have h2 : Real.log (Real.sqrt M) ≤ Real.sqrt M := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)]
      have hsq : Real.sqrt M ≥ 32 := by
        have : (32 : ℝ) ^ 2 ≤ M := by
          have h2p : (2 : ℝ) ^ 16 ≤ Real.exp 16 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
              _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        exact Real.le_sqrt_of_sq_le this
      have hsq2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
      nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num)] at h2
    norm_num at h2
    linarith
  have h1_err : 1 + 6 * Real.sqrt M ≤ (M / 8) * (20 / Real.sqrt (Real.log M)) := by
    have hsq_pos : 0 < Real.sqrt (Real.log M) := Real.sqrt_pos.mpr hlogM_pos
    have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hsqM2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
    rw [show (M / 8) * (20 / Real.sqrt (Real.log M)) = (5 / 2 : ℝ) * M / Real.sqrt (Real.log M) by ring]
    rw [le_div_iff₀ hsq_pos]
    nlinarith
  calc ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (1 - 20 / Real.sqrt (Real.log M))
      = ((l : ℝ) / (Nat.totient l : ℝ)) *
          ((M / 8) * C_B - (M / 8) * (20 / Real.sqrt (Real.log M)) * C_B) := by ring
    _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * ((B - A : ℝ) * C_B - 3 * Real.sqrt (B : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl_pos)
        have hsub : (M / 8 - 1) * C_B ≤ (B - A : ℝ) * C_B :=
          mul_le_mul_of_nonneg_right hBA_ge (by linarith)
        have h6 : 3 * Real.sqrt (B : ℝ) ≤ 6 * Real.sqrt M := by linarith
        have hprod : (1 + 6 * Real.sqrt M) * C_B ≤ (M / 8) * (20 / Real.sqrt (Real.log M)) * C_B :=
          mul_le_mul_of_nonneg_right h1_err (by linarith)
        have h6c : 6 * Real.sqrt M ≤ 6 * Real.sqrt M * C_B :=
          le_mul_of_one_le_right (by positivity) hCB_ge1
        linarith
    _ ≤ ∑ m ∈ Finset.Ioc A B, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) := hlb

private lemma small_q_ub_aux (l : ℕ) (hl : 0 < l) (M Y : ℝ)
    (hY : 16 ≤ Y) (hYM : Y ≤ M / Real.log M) (hM_ge : Real.exp 2500 ≤ M) :
    let B := ⌊(9 / 8 : ℝ) * M⌋₊
    let w : ℕ → ℝ := fun d => if Squarefree d ∧ Nat.Coprime d l then (1 : ℝ) / (Nat.totient d : ℝ) else 0
    let C_B : ℝ := ∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)
    let Q_mid : ℕ := ⌊M / Real.log M⌋₊
    let P_small := (Finset.Ioc ⌊Y⌋₊ Q_mid).filter Nat.Prime
    ∑ q ∈ P_small, ((q : ℝ) / ((q : ℝ) - 1)) *
        ∑ k ∈ Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊,
          ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) ≤
      ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
        ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M)) *
          (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 24 / Real.log Y)) := by
  intro B w C_B Q_mid P_small
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 2500) hM_ge
  have hM_ge_4 : 4 ≤ M := le_trans (by linarith [Real.add_one_le_exp (2500 : ℝ)]) hM_ge
  have hlogM_ge : 16 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos 2500) hM_ge
    rw [Real.log_exp] at this; linarith
  have hlogM_pos : 0 < Real.log M := by linarith
  have hY_pos : 0 < Y := by linarith
  have hl_pos : 0 < (l : ℝ) / (Nat.totient l : ℝ) := by
    have : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    positivity
  have hCB_ge1 : 1 ≤ C_B := (denom_lb_aux l hl M hM_ge).1
  have hY_le_Qmid : ⌊Y⌋₊ ≤ Q_mid := Nat.floor_mono hYM
  have hq_term : ∀ q ∈ P_small,
      ((q : ℝ) / ((q : ℝ) - 1)) *
        ∑ k ∈ Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊,
          ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) ≤
      ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
        ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) * ((1 : ℝ) / (q : ℝ)) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_gt : Y < (q : ℝ) := (Nat.floor_lt (le_of_lt hY_pos)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hq_le : (q : ℝ) ≤ M / Real.log M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    set Z : ℝ := M / (q : ℝ)
    have hZ_ge : Real.log M ≤ Z := (le_div_iff₀ hq_pos).mpr (by
      have := (le_div_iff₀ hlogM_pos).mp hq_le; linarith)
    have hZ_pos : 0 < Z := by linarith
    set Aq := ⌊Z⌋₊
    set Bq := ⌊(9 / 8 : ℝ) * Z⌋₊
    have hAqBq : Aq ≤ Bq := Nat.floor_mono (by linarith)
    have hBq_le_B : Bq ≤ B := Nat.floor_mono (by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_lt.le
      have : Z ≤ M := div_le_self (le_of_lt hM_pos) hq1
      linarith)
    have hub := (sum_f_Ioc_bounds l hl Aq Bq hAqBq).2
    have hCBq_le : ∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ) ≤ C_B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hBq_le_B)
        (fun d _ _ => by dsimp [w]; split_ifs <;> positivity)
    have hBqAq_le : (Bq - Aq : ℝ) ≤ Z / 8 + 1 := by
      have h1 : (Bq : ℝ) ≤ (9 / 8 : ℝ) * Z := Nat.floor_le (by positivity)
      have h2 : Z - 1 < (Aq : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hBq_le : (Bq : ℝ) ≤ (9 / 8 : ℝ) * Z := Nat.floor_le (by positivity)
    have hsqrtBq : Real.sqrt (Bq : ℝ) ≤ 2 * Real.sqrt Z := by
      calc Real.sqrt (Bq : ℝ) ≤ Real.sqrt ((9 / 8 : ℝ) * Z) := Real.sqrt_le_sqrt hBq_le
        _ ≤ Real.sqrt (4 * Z) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt Z := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have hsqrtZ_ge : Real.sqrt (Real.log M) ≤ Real.sqrt Z := Real.sqrt_le_sqrt hZ_ge
    have hsqrtZ_ge4 : 4 ≤ Real.sqrt Z := Real.le_sqrt_of_sq_le (by linarith)
    have hinner_ub : (Bq - Aq : ℝ) * (∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ)) + 3 * Real.sqrt (Bq : ℝ) ≤
        (Z / 8) * C_B * (1 + 56 / Real.sqrt (Real.log M)) := by
      have h1 : (Bq - Aq : ℝ) * (∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ)) ≤ (Z / 8 + 1) * C_B := by
        have hnn1 : 0 ≤ ∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ) :=
          Finset.sum_nonneg (fun d _ => by dsimp [w]; split_ifs <;> positivity)
        calc (Bq - Aq : ℝ) * (∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ))
            ≤ (Z / 8 + 1) * (∑ d ∈ Finset.Icc 1 Bq, w d / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hBqAq_le hnn1
          _ ≤ (Z / 8 + 1) * C_B := mul_le_mul_of_nonneg_left hCBq_le (by positivity)
      have h2 : 1 + 6 * Real.sqrt Z ≤ (Z / 8) * (56 / Real.sqrt (Real.log M)) := by
        have hsqZ2 : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt (le_of_lt hZ_pos)
        have hsq_pos : 0 < Real.sqrt (Real.log M) := Real.sqrt_pos.mpr hlogM_pos
        rw [show (Z / 8) * (56 / Real.sqrt (Real.log M)) = 7 * Z / Real.sqrt (Real.log M) by ring]
        rw [le_div_iff₀ hsq_pos]
        nlinarith
      have h6c : 6 * Real.sqrt Z ≤ 6 * Real.sqrt Z * C_B :=
        le_mul_of_one_le_right (by positivity) hCB_ge1
      have hprod : (1 + 6 * Real.sqrt Z) * C_B ≤ (Z / 8) * (56 / Real.sqrt (Real.log M)) * C_B :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      linarith
    have hq_fac : (q : ℝ) / ((q : ℝ) - 1) ≤ 1 + 2 / Y := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (q : ℝ) * (2 / Y) = 2 * ((q : ℝ) / Y) := by ring
      have h2 : (1 : ℝ) < (q : ℝ) / Y := (one_lt_div hY_pos).mpr hq_gt
      have h3 : (2 : ℝ) / Y ≤ 1 := (div_le_one hY_pos).mpr (by linarith)
      nlinarith
    have hsum_eq_Z : (9 / 8 : ℝ) * M / (q : ℝ) = (9 / 8 : ℝ) * Z := by dsimp [Z]; ring
    rw [hsum_eq_Z]
    have hstep1 : ∑ k ∈ Finset.Ioc Aq Bq, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) ≤
        ((l : ℝ) / (Nat.totient l : ℝ)) * ((Z / 8) * C_B * (1 + 56 / Real.sqrt (Real.log M))) :=
      le_trans hub (mul_le_mul_of_nonneg_left hinner_ub (le_of_lt hl_pos))
    calc ((q : ℝ) / ((q : ℝ) - 1)) * ∑ k ∈ Finset.Ioc Aq Bq, ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ)
        ≤ (1 + 2 / Y) * (((l : ℝ) / (Nat.totient l : ℝ)) *
            ((Z / 8) * C_B * (1 + 56 / Real.sqrt (Real.log M)))) :=
          mul_le_mul hq_fac hstep1 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
            ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) * ((1 : ℝ) / (q : ℝ)) := by
          dsimp [Z]; ring
  have hP_small_sum : ∑ q ∈ P_small, (1 : ℝ) / (q : ℝ) ≤
      Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 24 / Real.log Y := by
    have hYfl2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hms := mertens_second ⌊Y⌋₊ Q_mid hYfl2 hY_le_Qmid
    have hYfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Y⌋₊)
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlogYfl_pos : 0 < Real.log (⌊Y⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊Y⌋₊))
    have hQmid_pos : (0 : ℝ) < (Q_mid : ℝ) := by exact_mod_cast (by omega : 0 < Q_mid)
    have hQmid_le : (Q_mid : ℝ) ≤ (9 / 8 : ℝ) * M := by
      have h1 : (Q_mid : ℝ) ≤ M / Real.log M := Nat.floor_le (by positivity)
      have h2 : M / Real.log M ≤ M := div_le_self (le_of_lt hM_pos) (by linarith)
      linarith
    have hlogQ_le : Real.log (Q_mid : ℝ) ≤ Real.log ((9 / 8 : ℝ) * M) :=
      Real.log_le_log hQmid_pos hQmid_le
    have hlogY_diff_sharp : Real.log Y - Real.log (⌊Y⌋₊ : ℝ) ≤ 1 / 8 := by
      rw [← Real.log_div (ne_of_gt hY_pos) (ne_of_gt hYfl_pos)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hY_pos hYfl_pos)
      have hsub : Y / (⌊Y⌋₊ : ℝ) - 1 ≤ 1 / 8 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hYfl_pos]
        have := Nat.sub_one_lt_floor Y
        linarith
      linarith
    have hlogYfl_sharp : (15 / 16 : ℝ) * Real.log Y ≤ Real.log (⌊Y⌋₊ : ℝ) := by
      have hlogY_ge : 2 ≤ Real.log Y := by
        have : Real.exp 2 ≤ 16 := by
          have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        have := Real.log_le_log (Real.exp_pos 2) (le_trans this hY)
        rwa [Real.log_exp] at this
      linarith
    have h22_bound : 22 / Real.log (⌊Y⌋₊ : ℝ) ≤ 23.6 / Real.log Y := by
      calc 22 / Real.log (⌊Y⌋₊ : ℝ) ≤ 22 / ((15 / 16 : ℝ) * Real.log Y) := by gcongr
        _ = (352 / 15 : ℝ) / Real.log Y := by ring
        _ ≤ 23.6 / Real.log Y := by gcongr; norm_num
    have hlog_ratio_sharp : Real.log (Real.log (Q_mid : ℝ) / Real.log (⌊Y⌋₊ : ℝ)) ≤
        Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 0.4 / Real.log Y := by
      have h1 : Real.log (Real.log (Q_mid : ℝ) / Real.log (⌊Y⌋₊ : ℝ)) ≤
          Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log (⌊Y⌋₊ : ℝ)) := by
        apply Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < Q_mid))) hlogYfl_pos)
        gcongr
      have h2 : Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log (⌊Y⌋₊ : ℝ)) -
          Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) =
          Real.log (Real.log Y / Real.log (⌊Y⌋₊ : ℝ)) := by
        have hlog9M_pos : 0 < Real.log ((9 / 8 : ℝ) * M) := Real.log_pos (by linarith)
        rw [Real.log_div (ne_of_gt hlog9M_pos) (ne_of_gt hlogYfl_pos),
            Real.log_div (ne_of_gt hlog9M_pos) (ne_of_gt hlogY_pos),
            Real.log_div (ne_of_gt hlogY_pos) (ne_of_gt hlogYfl_pos)]
        ring
      have h3 : Real.log (Real.log Y / Real.log (⌊Y⌋₊ : ℝ)) ≤ 0.4 / Real.log Y := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hlogY_pos hlogYfl_pos)
        have hsub : Real.log Y / Real.log (⌊Y⌋₊ : ℝ) - 1 =
            (Real.log Y - Real.log (⌊Y⌋₊ : ℝ)) / Real.log (⌊Y⌋₊ : ℝ) := by field_simp
        rw [hsub] at hle
        have hdiff_nn : 0 ≤ Real.log Y - Real.log (⌊Y⌋₊ : ℝ) := by
          linarith [Real.log_le_log hYfl_pos (Nat.floor_le (le_of_lt hY_pos))]
        calc Real.log (Real.log Y / Real.log (⌊Y⌋₊ : ℝ))
            ≤ (Real.log Y - Real.log (⌊Y⌋₊ : ℝ)) / Real.log (⌊Y⌋₊ : ℝ) := hle
          _ ≤ (1 / 8 : ℝ) / ((15 / 16 : ℝ) * Real.log Y) := by gcongr
          _ = (2 / 15 : ℝ) / Real.log Y := by ring
          _ ≤ 0.4 / Real.log Y := by gcongr; norm_num
      linarith
    have hsum24 : 0.4 / Real.log Y + 23.6 / Real.log Y = 24 / Real.log Y := by ring
    linarith
  calc ∑ q ∈ P_small, ((q : ℝ) / ((q : ℝ) - 1)) *
          ∑ k ∈ Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊,
            ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ)
      ≤ ∑ q ∈ P_small, ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
          ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) * ((1 : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum hq_term
    _ = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
          ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) * ∑ q ∈ P_small, (1 : ℝ) / (q : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
          ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M)) *
            (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 24 / Real.log Y)) := by
        have hfac_nn : 0 ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
            ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) := by positivity
        calc _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B *
              ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M))) *
                (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 24 / Real.log Y) :=
            mul_le_mul_of_nonneg_left hP_small_sum hfac_nn
          _ = _ := by ring

private lemma large_q_ub_aux (l : ℕ) (hl : 0 < l) (M : ℝ) (hM_ge : Real.exp 2500 ≤ M) :
    let B := ⌊(9 / 8 : ℝ) * M⌋₊
    let w : ℕ → ℝ := fun d => if Squarefree d ∧ Nat.Coprime d l then (1 : ℝ) / (Nat.totient d : ℝ) else 0
    let C_B : ℝ := ∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)
    ∑ k ∈ Finset.Icc 1 ⌊2 * Real.log M⌋₊,
        ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
          (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) ≤
      ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (720 / Real.sqrt (Real.log M)) := by
  intro B w C_B
  have hM_ge16 : Real.exp 16 ≤ M := le_trans (Real.exp_le_exp.mpr (by norm_num)) hM_ge
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 2500) hM_ge
  have hlogM_ge : 16 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos 16) hM_ge16
    rwa [Real.log_exp] at this
  have hlogM_pos : 0 < Real.log M := by linarith
  have hl_pos : 0 < (l : ℝ) / (Nat.totient l : ℝ) := by
    have : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    positivity
  have hCB_ge1 : 1 ≤ C_B := (denom_lb_aux l hl M hM_ge).1
  have hM_ge_4096 : 4096 ≤ M := by
    have h2 : (2 : ℝ) ^ 16 ≤ Real.exp 16 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
        _ = Real.exp (16 * 1) := (Real.exp_nat_mul 1 16).symm
        _ = Real.exp 16 := by norm_num
    linarith
  set K_max := ⌊2 * Real.log M⌋₊
  have hterm_k : ∀ k ∈ Finset.Icc 1 K_max,
      ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
        (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) ≤
      ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : (k : ℝ) ≤ 2 * Real.log M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have htot_ge : Nat.totient l * Nat.totient k ≤ Nat.totient (l * k) :=
      totient_mul_ge l k hl (by omega)
    have hfk_le : ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) ≤
        ((l : ℝ) / (Nat.totient l : ℝ)) * ((k : ℝ) / (Nat.totient k : ℝ)) := by
      have hpl : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
      have hpk : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hplk : (0 : ℝ) < (Nat.totient (l * k) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl (by omega))
      rw [div_mul_div_comm, div_le_div_iff₀ hplk (mul_pos hpl hpk)]
      have htot_r : (Nat.totient l : ℝ) * (Nat.totient k : ℝ) ≤ (Nat.totient (l * k) : ℝ) := by
        exact_mod_cast htot_ge
      push_cast
      exact mul_le_mul_of_nonneg_left htot_r (by positivity)
    set W : ℝ := (9 / 8 : ℝ) * M / (k : ℝ)
    have hW_ge : Real.sqrt M ≤ W := by
      have hsq_le : 2 * Real.log M ≤ Real.sqrt M := by
        have h1 : Real.log M = 4 * Real.log (Real.sqrt (Real.sqrt M)) := by
          rw [Real.log_sqrt (Real.sqrt_nonneg M), Real.log_sqrt (le_of_lt hM_pos)]; ring
        have h2 : Real.log (Real.sqrt (Real.sqrt M)) ≤ Real.sqrt (Real.sqrt M) / 2 := by
          have hpos := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM_pos)
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have hpos2 : 0 < Real.sqrt (Real.sqrt M) / 2 := div_pos hpos (by norm_num)
          have hsplit : Real.log (Real.sqrt (Real.sqrt M)) =
              Real.log 2 + Real.log (Real.sqrt (Real.sqrt M) / 2) := by
            rw [← Real.log_mul (by norm_num) (ne_of_gt hpos2)]
            ring_nf
          rw [hsplit]
          linarith [Real.log_le_sub_one_of_pos hpos2]
        have h4 : 4 ≤ Real.sqrt (Real.sqrt M) := by
          have h2p : (2 : ℝ) ^ 16 ≤ Real.exp 16 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
              _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
          exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        have hsq4 : Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt M) = Real.sqrt M :=
          Real.mul_self_sqrt (Real.sqrt_nonneg M)
        nlinarith
      have hsqM2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
      rw [le_div_iff₀ hk_pos]
      nlinarith
    have hW_gt1 : 1 < W := by
      have : 32 ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have hpi_card : (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊W⌋₊).filter Nat.Prime).card : ℝ) ≤
        (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
      have hsub : (Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊W⌋₊).filter Nat.Prime ⊆
          (Finset.range (⌊W⌋₊ + 1)).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hcnt : Nat.primeCounting ⌊W⌋₊ = ((Finset.range (⌊W⌋₊ + 1)).filter Nat.Prime).card := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [hcnt]
      exact_mod_cast Finset.card_le_card hsub
    have hpi_ub : (Nat.primeCounting ⌊W⌋₊ : ℝ) ≤ 8 * W / Real.log M := by
      have hch := Chebyshev.pi_le_log4_mul_div hW_gt1
      have hlogW_ge : Real.log M / 2 ≤ Real.log W := by
        have := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hW_ge
        rw [Real.log_sqrt (le_of_lt hM_pos)] at this
        linarith
      have hlogsqW : Real.log (Real.sqrt W) = Real.log W / 2 := Real.log_sqrt (by linarith)
      have hlogsqW_ge : Real.log M / 4 ≤ Real.log (Real.sqrt W) := by linarith
      have hterm1 : Real.log 4 * W / Real.log (Real.sqrt W) ≤ 6 * W / Real.log M := by
        have hlog4_15 : Real.log 4 ≤ 1.5 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have hpow : (Real.exp 1.5) ^ 2 = Real.exp 3 := by rw [sq, ← Real.exp_add]; norm_num
          have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1.5]
        calc Real.log 4 * W / Real.log (Real.sqrt W)
            ≤ 1.5 * W / (Real.log M / 4) := by gcongr
          _ = 6 * W / Real.log M := by ring
      have hterm2 : Real.sqrt W ≤ 2 * W / Real.log M := by
        have h1 : Real.log M ≤ 2 * Real.sqrt W := by
          have hlog_eq : Real.log M = 4 * Real.log (Real.sqrt (Real.sqrt M)) := by
            rw [Real.log_sqrt (Real.sqrt_nonneg M), Real.log_sqrt (le_of_lt hM_pos)]; ring
          have hpos := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM_pos)
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have hpos2 : 0 < Real.sqrt (Real.sqrt M) / 2 := div_pos hpos (by norm_num)
          have hsplit : Real.log (Real.sqrt (Real.sqrt M)) =
              Real.log 2 + Real.log (Real.sqrt (Real.sqrt M) / 2) := by
            rw [← Real.log_mul (by norm_num) (ne_of_gt hpos2)]
            ring_nf
          have hle_half : Real.log (Real.sqrt (Real.sqrt M)) ≤ Real.sqrt (Real.sqrt M) / 2 := by
            rw [hsplit]
            linarith [Real.log_le_sub_one_of_pos hpos2]
          have hle_sqW : Real.sqrt (Real.sqrt M) ≤ Real.sqrt W := Real.sqrt_le_sqrt hW_ge
          linarith
        have hsqW2 : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt (by linarith)
        rw [le_div_iff₀ hlogM_pos]
        nlinarith
      have h62 : 6 * W / Real.log M + 2 * W / Real.log M = 8 * W / Real.log M := by ring
      linarith
    have hpi_ub' : 2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊W⌋₊).filter Nat.Prime).card : ℝ) ≤
        (18 * M / (k : ℝ)) / Real.log M := by
      have h1 : 2 * (8 * W / Real.log M) = (18 * M / (k : ℝ)) / Real.log M := by dsimp [W]; ring
      linarith
    have hnn2 : 0 ≤ 2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊W⌋₊).filter Nat.Prime).card : ℝ) := by positivity
    calc ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
          (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊W⌋₊).filter Nat.Prime).card : ℝ))
        ≤ (((l : ℝ) / (Nat.totient l : ℝ)) * ((k : ℝ) / (Nat.totient k : ℝ))) *
            ((18 * M / (k : ℝ)) / Real.log M) := mul_le_mul hfk_le hpi_ub' hnn2 (by positivity)
      _ = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) *
            ((1 : ℝ) / (Nat.totient k : ℝ)) := by field_simp; ring
  have hK_sqrt : 3 * Real.sqrt (K_max : ℝ) ≤ 5 * Real.sqrt (Real.log M) := by
    have hK_le : (K_max : ℝ) ≤ 2 * Real.log M := Nat.floor_le (by positivity)
    have h1 : Real.sqrt (K_max : ℝ) ≤ Real.sqrt 2 * Real.sqrt (Real.log M) := by
      calc Real.sqrt (K_max : ℝ) ≤ Real.sqrt (2 * Real.log M) := Real.sqrt_le_sqrt hK_le
        _ = Real.sqrt 2 * Real.sqrt (Real.log M) := Real.sqrt_mul (by norm_num) _
    have hsq2 : 3 * Real.sqrt 2 ≤ 5 := by
      have : (3 * Real.sqrt 2) ^ 2 ≤ 5 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg (Real.log M)]
  calc ∑ k ∈ Finset.Icc 1 K_max,
        ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
          (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 K_max,
          ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) *
            ((1 : ℝ) / (Nat.totient k : ℝ)) := Finset.sum_le_sum hterm_k
    _ = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) *
          ∑ k ∈ Finset.Icc 1 K_max, (1 : ℝ) / (Nat.totient k : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) *
          (3 * Real.sqrt (K_max : ℝ)) := by gcongr; exact sum_inv_totient_le K_max
    _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (144 / Real.log M) *
          (5 * Real.sqrt (Real.log M)) := by gcongr
    _ = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (720 / Real.sqrt (Real.log M)) := by
        have hsqM2 : Real.sqrt (Real.log M) * Real.sqrt (Real.log M) = Real.log M :=
          Real.mul_self_sqrt (le_of_lt hlogM_pos)
        have hsq_ne : Real.sqrt (Real.log M) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogM_pos)
        field_simp
        nlinarith
    _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (720 / Real.sqrt (Real.log M)) := by
        have hfac_nn : 0 ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) := by positivity
        have h720_nn : 0 ≤ 720 / Real.sqrt (Real.log M) := by positivity
        calc ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * (720 / Real.sqrt (Real.log M))
            = ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * 1 * (720 / Real.sqrt (Real.log M)) := by ring
          _ ≤ ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (720 / Real.sqrt (Real.log M)) := by gcongr

private lemma single_l_ratio_bound (l : ℕ) (hl : 0 < l) (M Y : ℝ)
    (hY : 16 ≤ Y) (hYM : Y ≤ M / Real.log M) (hlY : (l : ℝ) < Y)
    (hM_ge : Real.exp 2500 ≤ M) (hsqY : (9 / 8 : ℝ) * M < Y ^ 2) :
    let Im := Finset.Ioc ⌊M⌋₊ ⌊(9 / 8 : ℝ) * M⌋₊
    let E1 := 56 / Real.sqrt (Real.log M)
    let E2 := 24 / Real.log Y
    let E3 := 2 / Y
    ∑ m ∈ Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q),
        ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) ≤
      ((1 + E1) * ((1 + E3) * (1 + E1) *
          (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + E2) +
          720 / Real.sqrt (Real.log M))) *
        ∑ m ∈ Im, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) := by
  intro Im E1 E2 E3
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 2500) hM_ge
  have hlogM_ge2500 : 2500 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos 2500) hM_ge
    rwa [Real.log_exp] at this
  have hlogM_pos : 0 < Real.log M := by linarith
  have hY_pos : 0 < Y := by linarith
  have hl_pos : 0 < (l : ℝ) / (Nat.totient l : ℝ) := by
    have : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    positivity
  set A := ⌊M⌋₊
  set B := ⌊(9 / 8 : ℝ) * M⌋₊
  set w : ℕ → ℝ := fun d => if Squarefree d ∧ Nat.Coprime d l then (1 : ℝ) / (Nat.totient d : ℝ) else 0
  set C_B : ℝ := ∑ d ∈ Finset.Icc 1 B, w d / (d : ℝ)
  have hdenom_pair := denom_lb_aux l hl M hM_ge
  have hCB_ge1 : 1 ≤ C_B := hdenom_pair.1
  have hdenom_lb : ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B * (1 - 20 / Real.sqrt (Real.log M)) ≤
      ∑ m ∈ Im, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) := hdenom_pair.2
  set Q_mid : ℕ := ⌊M / Real.log M⌋₊
  set P_small := (Finset.Ioc ⌊Y⌋₊ Q_mid).filter Nat.Prime
  have hnum_split : ∑ m ∈ Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q),
      ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) ≤
      (∑ q ∈ P_small, ((q : ℝ) / ((q : ℝ) - 1)) *
        ∑ k ∈ Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊,
          ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ)) +
      (∑ k ∈ Finset.Icc 1 ⌊2 * Real.log M⌋₊,
        ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
          (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ))) := by
    set S_rough := Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q)
    set S_small := S_rough.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q ∧ q ≤ Q_mid)
    set S_large := S_rough.filter (fun m => ∃ q ∈ m.primeFactors, Q_mid < q)
    have hcov : S_rough ⊆ S_small ∪ S_large := by
      intro m hm
      obtain ⟨q, hqmem, hqgt⟩ := (Finset.mem_filter.mp hm).2
      by_cases hle : q ≤ Q_mid
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, q, hqmem, hqgt, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, q, hqmem, by omega⟩)
    have hsum_cov : ∑ m ∈ S_rough, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) ≤
        (∑ m ∈ S_small, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)) +
        (∑ m ∈ S_large, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)) := by
      calc ∑ m ∈ S_rough, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)
          ≤ ∑ m ∈ S_small ∪ S_large, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ ≤ (∑ m ∈ S_small, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)) +
            (∑ m ∈ S_large, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)) :=
            sum_union_le_of_nonneg _ _ _ (fun _ => by positivity)
    refine le_trans hsum_cov (add_le_add ?_ ?_)
    · have hsub1 : S_small ⊆ P_small.biUnion (fun q =>
          (Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊).image (fun k => q * k)) := by
        intro m hm
        have hmIm : m ∈ Im := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        obtain ⟨q, hqmem, hqgt, hqle⟩ := (Finset.mem_filter.mp hm).2
        have hqp : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
        have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hqmem).2.1
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqgt, hqle⟩, hqp⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨m / q, ?_, Nat.mul_div_cancel' hqdvd⟩
        have hm_gt : M < (m : ℝ) := (Nat.floor_lt (le_of_lt hM_pos)).mp (Finset.mem_Ioc.mp hmIm).1
        have hm_le : (m : ℝ) ≤ (9 / 8 : ℝ) * M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hmIm).2
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hcast : ((m / q : ℕ) : ℝ) = (m : ℝ) / (q : ℝ) := by
          rw [eq_div_iff (ne_of_gt hq_pos)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hqdvd)
        rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity), hcast]
        exact ⟨(div_lt_div_iff_of_pos_right hq_pos).mpr hm_gt,
          (div_le_div_iff_of_pos_right hq_pos).mpr hm_le⟩
      calc ∑ m ∈ S_small, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)
          ≤ ∑ m ∈ P_small.biUnion (fun q =>
              (Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊).image (fun k => q * k)),
              ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ P_small, ∑ m ∈ (Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊).image
              (fun k => q * k), ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
            sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
        _ = ∑ q ∈ P_small, ((q : ℝ) / ((q : ℝ) - 1)) *
              ∑ k ∈ Finset.Ioc ⌊M / (q : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (q : ℝ)⌋₊,
                ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hqp : q.Prime := (Finset.mem_filter.mp hq).2
            have hq_gt : Y < (q : ℝ) := (Nat.floor_lt (le_of_lt hY_pos)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            rw [Finset.sum_image (fun k₁ _ k₂ _ h => Nat.eq_of_mul_eq_mul_left hqp.pos h), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
            have hk_le : (k : ℝ) ≤ (9 / 8 : ℝ) * M / (q : ℝ) :=
              (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hk).2
            have hk_lt_q : (k : ℝ) < (q : ℝ) := by
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
              calc (k : ℝ) ≤ (9 / 8 : ℝ) * M / (q : ℝ) := hk_le
                _ < Y ^ 2 / (q : ℝ) := by gcongr
                _ < (q : ℝ) ^ 2 / (q : ℝ) := by gcongr
                _ = (q : ℝ) := by field_simp
            have hcop_l : Nat.Coprime q l := (hqp.coprime_iff_not_dvd).mpr (fun hd => by
              have : (q : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.le_of_dvd hl hd
              linarith)
            have hcop_k : Nat.Coprime q k := (hqp.coprime_iff_not_dvd).mpr (fun hd => by
              have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd hk_pos hd
              linarith)
            have hcop : Nat.Coprime q (l * k) := hcop_l.mul_right hcop_k
            have hmul_eq : l * (q * k) = q * (l * k) := by ring
            rw [hmul_eq, Nat.totient_mul hcop, Nat.totient_prime hqp]
            push_cast
            rw [Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
            have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
              linarith
            have hphi_ne : (Nat.totient (l * k) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hl hk_pos)).ne'
            field_simp
    · set K_max := ⌊2 * Real.log M⌋₊
      have hsub2 : S_large ⊆ (Finset.Icc 1 K_max).biUnion (fun k =>
          ((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).image (fun q => q * k)) := by
        intro m hm
        have hmIm : m ∈ Im := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        obtain ⟨q, hqmem, hqgt⟩ := (Finset.mem_filter.mp hm).2
        have hqp : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
        have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hqmem).2.1
        have hm_gt : M < (m : ℝ) := (Nat.floor_lt (le_of_lt hM_pos)).mp (Finset.mem_Ioc.mp hmIm).1
        have hm_le : (m : ℝ) ≤ (9 / 8 : ℝ) * M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hmIm).2
        have hq_gt_r : M / Real.log M < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hqgt
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        set k := m / q
        have hk_pos : 0 < k := by
          have hqm : q ≤ m := Nat.le_of_dvd (by have := (Finset.mem_Ioc.mp hmIm).1; omega) hqdvd
          exact Nat.div_pos hqm hqp.pos
        have hk_cast : (k : ℝ) = (m : ℝ) / (q : ℝ) := by
          rw [eq_div_iff (ne_of_gt hq_pos)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hqdvd)
        have hk_le_K : k ≤ K_max := by
          rw [Nat.le_floor_iff (by positivity), hk_cast, div_le_iff₀ hq_pos]
          have h1 : (9 / 8 : ℝ) * M < 2 * Real.log M * (q : ℝ) := by
            have := (div_lt_iff₀ hlogM_pos).mp hq_gt_r
            nlinarith
          linarith
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le_K⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨q, ?_, Nat.mul_div_cancel' hqdvd⟩
        refine Finset.mem_filter.mpr ⟨?_, hqp⟩
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have hq_cast : (q : ℝ) = (m : ℝ) / (k : ℝ) := by
          rw [eq_div_iff (ne_of_gt hk_pos_r)]
          exact_mod_cast Nat.mul_div_cancel' hqdvd
        rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity), hq_cast]
        exact ⟨(div_lt_div_iff_of_pos_right hk_pos_r).mpr hm_gt,
          (div_le_div_iff_of_pos_right hk_pos_r).mpr hm_le⟩
      calc ∑ m ∈ S_large, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)
          ≤ ∑ m ∈ (Finset.Icc 1 K_max).biUnion (fun k =>
              ((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).image
                (fun q => q * k)),
              ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 K_max,
              ∑ m ∈ ((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).image
                (fun q => q * k), ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
            sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 K_max,
              ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
                (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
            rw [Finset.sum_image (fun q₁ _ q₂ _ h => Nat.eq_of_mul_eq_mul_right hk_pos h)]
            have hbound : ∀ q ∈ (Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime,
                ((l * (q * k) : ℕ) : ℝ) / (Nat.totient (l * (q * k)) : ℝ) ≤
                  ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) * 2 := by
              intro q hq
              have hqp : q.Prime := (Finset.mem_filter.mp hq).2
              have hmul_eq : l * (q * k) = q * (l * k) := by ring
              rw [hmul_eq]
              by_cases hdvd : q ∣ l * k
              · rw [Nat.totient_mul_of_prime_of_dvd hqp hdvd]
                push_cast
                have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne_zero
                rw [mul_div_mul_left _ _ hq_ne]
                have : 0 ≤ (l : ℝ) * (k : ℝ) / (Nat.totient (l * k) : ℝ) := by positivity
                linarith
              · rw [Nat.totient_mul_of_prime_of_not_dvd hqp hdvd]
                push_cast
                rw [Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
                have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
                have hq_ratio : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                have hnn : 0 ≤ (l : ℝ) * (k : ℝ) / (Nat.totient (l * k) : ℝ) := by positivity
                calc (q : ℝ) * ((l : ℝ) * (k : ℝ)) / (((q : ℝ) - 1) * (Nat.totient (l * k) : ℝ))
                    = (l : ℝ) * (k : ℝ) / (Nat.totient (l * k) : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) := by
                        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
                        have hphi_ne : (Nat.totient (l * k) : ℝ) ≠ 0 := by
                          exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hl hk_pos)).ne'
                        field_simp
                  _ ≤ (l : ℝ) * (k : ℝ) / (Nat.totient (l * k) : ℝ) * 2 :=
                      mul_le_mul_of_nonneg_left hq_ratio hnn
            calc ∑ q ∈ (Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime,
                    ((l * (q * k) : ℕ) : ℝ) / (Nat.totient (l * (q * k)) : ℝ)
                ≤ ∑ _q ∈ (Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime,
                    (((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) * 2) := Finset.sum_le_sum hbound
              _ = ((l * k : ℕ) : ℝ) / (Nat.totient (l * k) : ℝ) *
                    (2 * (((Finset.Ioc ⌊M / (k : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * M / (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsmall_ub := small_q_ub_aux l hl M Y hY hYM hM_ge
  have hlarge_ub := large_q_ub_aux l hl M hM_ge
  set D : ℝ := ((l : ℝ) / (Nat.totient l : ℝ)) * (M / 8) * C_B
  have hD_pos : 0 < D := by positivity
  set R_coeff : ℝ := (1 + E3) * (1 + E1) *
    (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + E2) + 720 / Real.sqrt (Real.log M)
  have hR_nn : 0 ≤ R_coeff := by
    have hlog9M_ge_Y : Real.log Y ≤ Real.log ((9 / 8 : ℝ) * M) := by
      have : Y ≤ M := le_trans hYM (div_le_self (le_of_lt hM_pos) (by linarith))
      exact Real.log_le_log hY_pos (by linarith)
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlog_rat_nn : 0 ≤ Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) :=
      Real.log_nonneg ((one_le_div hlogY_pos).mpr hlog9M_ge_Y)
    dsimp [R_coeff, E1, E2, E3]
    positivity
  have hnum_total : ∑ m ∈ Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q),
      ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) ≤ D * R_coeff := by
    calc _ ≤ D * ((1 + 2 / Y) * (1 + 56 / Real.sqrt (Real.log M)) *
            (Real.log (Real.log ((9 / 8 : ℝ) * M) / Real.log Y) + 24 / Real.log Y)) +
            D * (720 / Real.sqrt (Real.log M)) := le_trans hnum_split (add_le_add hsmall_ub hlarge_ub)
      _ = D * R_coeff := by dsimp [R_coeff, E1, E2, E3]; ring
  have hinv_le : 1 ≤ (1 + E1) * (1 - 20 / Real.sqrt (Real.log M)) := by
    have hsq50 : 50 ≤ Real.sqrt (Real.log M) := Real.le_sqrt_of_sq_le (by linarith)
    have h20_le : 20 / Real.sqrt (Real.log M) ≤ 2 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    dsimp [E1]
    have h1 : 56 / Real.sqrt (Real.log M) = (14 / 5 : ℝ) * (20 / Real.sqrt (Real.log M)) := by ring
    rw [h1]
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 20) (Real.sqrt_nonneg (Real.log M))]
  calc ∑ m ∈ Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊Y⌋₊ < q),
        ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ)
      ≤ D * R_coeff := hnum_total
    _ = 1 * (D * R_coeff) := (one_mul _).symm
    _ ≤ ((1 + E1) * (1 - 20 / Real.sqrt (Real.log M))) * (D * R_coeff) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (le_of_lt hD_pos) hR_nn)
    _ = ((1 + E1) * R_coeff) * (D * (1 - 20 / Real.sqrt (Real.log M))) := by ring
    _ ≤ ((1 + E1) * R_coeff) * ∑ m ∈ Im, ((l * m : ℕ) : ℝ) / (Nat.totient (l * m) : ℝ) :=
        mul_le_mul_of_nonneg_left hdenom_lb (mul_nonneg (by dsimp [E1]; positivity) hR_nn)

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1.H3 := by
  intro θ hθ1 hθ2 β hβ1 hβ2 ε hε
  set αr : ℝ := 1 / 32 - (17 / 32 - θ) / 2
  set αs : ℝ := 1 / 64 - 3 * (17 / 32 - θ) / 4
  set αm : ℝ := 1 - θ
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  have hβ_lt_αm : β < αm := by dsimp [αm]; linarith
  have h2θ_lt_β : αr + 2 * αs < β := by
    have h028 : (0.28 : ℝ) < β := by
      have hs : Real.sqrt (Real.exp 1) < (1.65 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have h15 : (0.28 : ℝ) < 15 / (32 * Real.sqrt (Real.exp 1)) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    dsimp [αr, αs]
    linarith
  have hαm_lt_2β : αm < 2 * β := by
    have h028 : (0.28 : ℝ) < β := by
      have hs : Real.sqrt (Real.exp 1) < (1.65 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have h15 : (0.28 : ℝ) < 15 / (32 * Real.sqrt (Real.exp 1)) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    dsimp [αm]
    linarith
  -- Limits as x → ∞ of all error terms
  have hM_atTop : Tendsto (fun x : ℝ => x ^ αm) atTop atTop := tendsto_rpow_atTop hαm_pos
  have hY_atTop : Tendsto (fun x : ℝ => x ^ β) atTop atTop := tendsto_rpow_atTop hβ_pos
  have hlogM_atTop : Tendsto (fun x : ℝ => Real.log (x ^ αm)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM_atTop
  have hlogY_atTop : Tendsto (fun x : ℝ => Real.log (x ^ β)) atTop atTop :=
    Real.tendsto_log_atTop.comp hY_atTop
  have hE1_zero : Tendsto (fun x : ℝ => 56 / Real.sqrt (Real.log (x ^ αm))) atTop (nhds 0) := by
    have hsq : Tendsto (fun x : ℝ => Real.sqrt (Real.log (x ^ αm))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogM_atTop |>.congr (fun x => by
        rw [Real.sqrt_eq_rpow]; rfl)
    exact tendsto_const_nhds.div_atTop hsq
  have h720_zero : Tendsto (fun x : ℝ => 720 / Real.sqrt (Real.log (x ^ αm))) atTop (nhds 0) := by
    have hsq : Tendsto (fun x : ℝ => Real.sqrt (Real.log (x ^ αm))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogM_atTop |>.congr (fun x => by
        rw [Real.sqrt_eq_rpow]; rfl)
    exact tendsto_const_nhds.div_atTop hsq
  have hE2_zero : Tendsto (fun x : ℝ => 24 / Real.log (x ^ β)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogY_atTop
  have hE3_zero : Tendsto (fun x : ℝ => 2 / x ^ β) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hY_atTop
  have hlog_ratio_lim :
      Tendsto (fun x : ℝ => Real.log (Real.log ((9 / 8 : ℝ) * x ^ αm) / Real.log (x ^ β)))
        atTop (nhds (Real.log (αm / β))) := by
    have hinner : Tendsto (fun x : ℝ => Real.log ((9 / 8 : ℝ) * x ^ αm) / Real.log (x ^ β))
        atTop (nhds (αm / β)) := by
      have h1 : Tendsto (fun x : ℝ => αm / β + Real.log (9 / 8 : ℝ) / (β * Real.log x))
          atTop (nhds (αm / β + 0)) := by
        refine tendsto_const_nhds.add ?_
        exact tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop hβ_pos Real.tendsto_log_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hx0 : 0 < x := by linarith
      have hlogx_ne : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hx0 _)),
          Real.log_rpow hx0, Real.log_rpow hx0]
      field_simp
      ring
    exact (Real.continuousAt_log (ne_of_gt (div_pos hαm_pos hβ_pos))).tendsto.comp hinner
  have hcoeff_lim :
      Tendsto (fun x : ℝ =>
        (1 + 56 / Real.sqrt (Real.log (x ^ αm))) *
          ((1 + 2 / x ^ β) * (1 + 56 / Real.sqrt (Real.log (x ^ αm))) *
            (Real.log (Real.log ((9 / 8 : ℝ) * x ^ αm) / Real.log (x ^ β)) + 24 / Real.log (x ^ β)) +
            720 / Real.sqrt (Real.log (x ^ αm))))
        atTop (nhds (Real.log (αm / β))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hE1_zero).mul
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hE3_zero).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hE1_zero)).mul
          (hlog_ratio_lim.add hE2_zero) |>.add h720_zero)
    simpa using h1
  have hcoeff_ev : ∀ᶠ x : ℝ in atTop,
      (1 + 56 / Real.sqrt (Real.log (x ^ αm))) *
        ((1 + 2 / x ^ β) * (1 + 56 / Real.sqrt (Real.log (x ^ αm))) *
          (Real.log (Real.log ((9 / 8 : ℝ) * x ^ αm) / Real.log (x ^ β)) + 24 / Real.log (x ^ β)) +
          720 / Real.sqrt (Real.log (x ^ αm))) ≤ Real.log (αm / β) + ε :=
    hcoeff_lim.eventually (ge_mem_nhds (by linarith))
  have hYM_ev : ∀ᶠ x : ℝ in atTop, x ^ β ≤ x ^ αm / Real.log (x ^ αm) := by
    have hd : 0 < αm - β := by linarith
    have hlim : Tendsto (fun x : ℝ => Real.log (x ^ αm) / x ^ (αm - β)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => αm * (Real.log x / x ^ (αm - β))) atTop (nhds (αm * 0)) :=
        (tendsto_const_nhds.mul (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      rw [Real.log_rpow (by linarith)]
      ring
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlogM_atTop.eventually_gt_atTop (0 : ℝ),
      hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx1 hlm_pos hrat
    have hx0 : 0 < x := by linarith
    rw [le_div_iff₀ hlm_pos]
    have hmul : Real.log (x ^ αm) ≤ x ^ (αm - β) := (div_le_one (by positivity)).mp hrat
    calc x ^ β * Real.log (x ^ αm) ≤ x ^ β * x ^ (αm - β) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = x ^ αm := by rw [← Real.rpow_add hx0]; ring_nf
  have hlY_ev : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) ^ 3 * x ^ (αr + 2 * αs) < x ^ β := by
    have hd : 0 < β - (αr + 2 * αs) := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hd).eventually_gt_atTop ((9 / 8 : ℝ) ^ 3)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) ^ 3 * x ^ (αr + 2 * αs)
        < x ^ (β - (αr + 2 * αs)) * x ^ (αr + 2 * αs) :=
          mul_lt_mul_of_pos_right hxpow (by positivity)
      _ = x ^ β := by rw [← Real.rpow_add hx0]; ring_nf
  have hsqY_ev : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ αm < (x ^ β) ^ 2 := by
    have hd : 0 < 2 * β - αm := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hd).eventually_gt_atTop (9 / 8 : ℝ)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) * x ^ αm < x ^ (2 * β - αm) * x ^ αm :=
          mul_lt_mul_of_pos_right hxpow (by positivity)
      _ = x ^ (2 * β) := by rw [← Real.rpow_add hx0]; ring_nf
      _ = (x ^ β) ^ 2 := by rw [sq, ← Real.rpow_add hx0]; ring_nf
  filter_upwards [hcoeff_ev, hYM_ev, hlY_ev, hsqY_ev,
    hM_atTop.eventually_ge_atTop (Real.exp 2500),
    hY_atTop.eventually_ge_atTop (16 : ℝ),
    eventually_gt_atTop (1 : ℝ)] with x hcoeff hYM hlY hsqY hMge hYge hx1
  have hx0 : 0 < x := by linarith
  set Ir := Finset.Ioc ⌊x ^ αr⌋₊ ⌊(9 / 8 : ℝ) * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊x ^ αs⌋₊ ⌊(9 / 8 : ℝ) * x ^ αs⌋₊
  set Im := Finset.Ioc ⌊x ^ αm⌋₊ ⌊(9 / 8 : ℝ) * x ^ αm⌋₊
  have hrew_lhs :
      ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β⌋₊ < q),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) =
      ∑ r ∈ Ir, ∑ s ∈ Is, ∑ t ∈ Is,
        ∑ m ∈ Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ β⌋₊ < q),
          (((r * s * t) * m : ℕ) : ℝ) / ((Nat.totient ((r * s * t) * m) : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ =>
      Finset.sum_congr rfl (fun t _ => by rw [Finset.sum_filter])))
  have hrew_rhs :
      ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) =
      ∑ r ∈ Ir, ∑ s ∈ Is, ∑ t ∈ Is,
        ∑ m ∈ Im, (((r * s * t) * m : ℕ) : ℝ) / ((Nat.totient ((r * s * t) * m) : ℕ) : ℝ) := by
    simp_rw [Finset.sum_product]
  dsimp only
  rw [hrew_lhs, hrew_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum (fun r hr => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s hs => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun t ht => ?_)
  have hr_pos : 0 < r := by have := (Finset.mem_Ioc.mp hr).1; omega
  have hs_pos : 0 < s := by have := (Finset.mem_Ioc.mp hs).1; omega
  have ht_pos : 0 < t := by have := (Finset.mem_Ioc.mp ht).1; omega
  have hl_pos : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr_pos hs_pos) ht_pos
  have hr_le : (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hr).2
  have hs_le : (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hs).2
  have ht_le : (t : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp ht).2
  have hl_lt_Y : ((r * s * t : ℕ) : ℝ) < x ^ β := by
    push_cast
    calc (r : ℝ) * s * t ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) := by
          have : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
          have : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
          have : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
          gcongr
      _ = (9 / 8 : ℝ) ^ 3 * (x ^ αr * x ^ αs * x ^ αs) := by ring
      _ = (9 / 8 : ℝ) ^ 3 * x ^ (αr + 2 * αs) := by
          congr 1
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          ring_nf
      _ < x ^ β := hlY
  have hsingle := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H3.single_l_ratio_bound
    (r * s * t) hl_pos (x ^ αm) (x ^ β) hYge hYM hl_lt_Y hMge hsqY
  refine le_trans hsingle ?_
  refine mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg (fun _ _ => by positivity))

