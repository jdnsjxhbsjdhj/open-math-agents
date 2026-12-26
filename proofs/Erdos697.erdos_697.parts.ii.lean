import FormalConjectures.ErdosProblems.«697»
import Mathlib

-- Credit: @GusEllerm

/-
# Erdős Problem 697 (part ii): `lim_{m → ∞} δ(m, α) = 1` for `α > 1 / log 2`

Proof of R. R. Hall's theorem (J. Number Theory 42 (1992), 313–319):
1. Elementary Mertens estimates and real-variable `L(σ, χ)` upper bound on
   `∑_{m < p ≤ Y} Re(χ(p)) / p` (`namespace Erdos697LChi`).
2. Elementary Selberg upper-bound sieve in arithmetic progressions for dyadic intervals
   and reciprocal prime sums (`namespace Erdos697Sieve`).
3. Finite CRT independent prime model on `P₁ ∪ P₂`, miraculous `2^{-|S₁|}` weighted Parseval
   identity on `(ZMod m)ˣ`, and union bound over the 4 bad events (`namespace Erdos697Main`).
-/

namespace Erdos697LChi

open Finset BigOperators

/- ### Part 1: Elementary Mertens 1st Theorem -/

private noncomputable def mertens1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hpn, hne⟩
  have hprod : n.factorial =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
    rw [Finsupp.prod, Nat.support_factorization, hpf]
  conv_lhs => rw [hprod]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)

private lemma log_factorial_le (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    Real.log ((n.factorial : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
      Real.log_le_log hpos (Nat.cast_le.mpr hfac)
    _ = (n : ℝ) * Real.log (n : ℝ) := by
      push_cast
      rw [Real.log_pow]

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log ((n.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm1
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hfac_succ : Real.log (((m + 2).factorial : ℕ) : ℝ) =
          Real.log (((m + 1).factorial : ℕ) : ℝ) + Real.log ((m + 2 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), add_comm]
      have hlog_step : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog_step
      have hmul : ((m + 1 : ℕ) : ℝ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step hpos1.le
        rwa [mul_one_div_cancel hpos1.ne'] at this
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hdecomp : ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) + 1 =
          (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) +
            Real.log ((m + 2 : ℕ) : ℝ) +
            (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) - 1) := by
        rw [hcast]; ring
      rw [hfac_succ]
      linarith

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hnonneg : ∀ k ∈ Finset.Icc 2 n,
      0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    apply div_nonneg
    · exact Real.log_nonneg (by linarith)
    · nlinarith
  calc
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk
    _ ≤ ∑ k ∈ Finset.Icc 2 n,
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        positivity
      have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have hsq : (k : ℝ) = (Real.sqrt (k : ℝ)) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
        have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)
        calc
          Real.log (k : ℝ) = Real.log ((Real.sqrt (k : ℝ)) ^ 2) := by rw [← hsq]
          _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.sqrt (k : ℝ) := by linarith
      have hk_pred : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hdenom1 : 0 < (k : ℝ) * ((k : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith
        have hdenom2 : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos (Real.sqrt_pos.mpr hk_pos)
        rw [div_le_div_iff₀ hdenom1 hdenom2]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have h1 : Real.log (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
            2 * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_le hdenom2.le
        nlinarith [hk_pred, hsq]
      have hstep2 : 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
        have hs1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hs2 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hsle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
          apply Real.sqrt_le_sqrt
          rw [hcast_k1]
          linarith
        have hdiff_mul : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
          have h1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          have h2 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) - 1 := by
            rw [Real.sq_sqrt hk1_pos.le, hcast_k1]
          nlinarith
        have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          nlinarith
        have hsub : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
            (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
          field_simp
        rw [hsub]
        have hdenom1 : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos hs2
        have hdenom2 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) := mul_pos hs1 hs2
        rw [mul_div_assoc', div_le_div_iff₀ hdenom1 hdenom2]
        have hpos_sum : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
        have hkey : 4 * (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
            8 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
              ((k : ℝ) * Real.sqrt (k : ℝ)) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          have hL : 4 * (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
              4 * Real.sqrt (k : ℝ) * (Real.sqrt ((k - 1 : ℕ) : ℝ) *
                (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by ring
          have hR : 8 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
              ((k : ℝ) * Real.sqrt (k : ℝ)) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
              8 * ((k : ℝ) * Real.sqrt (k : ℝ)) *
                ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
                  (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by ring
          rw [hL, hR, hdiff_mul, mul_one]
          nlinarith [hprod_le, hs2]
        nlinarith [hkey, hpos_sum]
      exact hstep1.trans hstep2
    _ ≤ 8 := by
      rw [← Finset.mul_sum]
      have hsum_tel : ∀ N : ℕ, 1 ≤ N →
          ∑ k ∈ Finset.Icc 2 N,
            (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
            1 - 1 / Real.sqrt (N : ℝ) := by
        intro N hN
        induction N with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero =>
            simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1),
              Finset.sum_empty, Nat.cast_one, Real.sqrt_one, div_one, sub_self]
          | succ s =>
            rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ s + 2), iht (by omega : 1 ≤ s + 1)]
            simp only [Nat.add_sub_cancel]
            ring
      suffices htel : ∑ k ∈ Finset.Icc 2 n,
          (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) ≤ 1 by
        linarith
      cases n with
      | zero => simp
      | succ m =>
        rw [hsum_tel (m + 1) (by omega)]
        have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma mertens1_le (n : ℕ) (hn : 1 ≤ n) :
    mertens1 n ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  suffices h : (n : ℝ) * mertens1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) by
    exact le_of_mul_le_mul_left h hn_pos
  have h1 : (n : ℝ) * mertens1 n - Chebyshev.theta (n : ℝ) ≤
      Real.log ((n.factorial : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum_factorization n, mertens1, Finset.mul_sum]
    have htheta : Chebyshev.theta (n : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      have hset : Finset.Ioc 0 n = Finset.Icc 1 n := by
        ext p
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hset]
    rw [htheta, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hprime : p.Prime := hp.2
    have hpn : p ≤ n := hp.1.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
    have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hprime.one_lt (by simpa using hpn)
    have hfac_ge : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (Nat.lt_add_one (Nat.log p n))]
      have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsingle := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
      simpa using hsingle
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        nlinarith
      have hlt_r : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hcoef : (n : ℝ) / (p : ℝ) - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) :=
      hdiv_ge.trans (Nat.cast_le.mpr hfac_ge)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogp_nn
  have h2 : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x hn_pos.le
  have h3 : Real.log ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
    log_factorial_le n
  linarith

private lemma mertens1_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ mertens1 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  suffices h : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤ (n : ℝ) * mertens1 n by
    exact le_of_mul_le_mul_left h hn_pos
  have h1 : Real.log ((n.factorial : ℕ) : ℝ) ≤
      (n : ℝ) * mertens1 n + (n : ℝ) * 8 := by
    rw [log_factorial_eq_sum_factorization n, mertens1, Finset.mul_sum]
    have hsum_le :
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hfac_le : n.factorial.factorization p ≤ n / (p - 1) :=
        Nat.factorization_factorial_le_div_pred hprime n
      have hdiv_le : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        have h1 : (p - 1) * (n / (p - 1)) ≤ n := Nat.mul_div_le n (p - 1)
        have h1r : ((p : ℝ) - 1) * ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
          rw [← this]
          exact_mod_cast h1
        exact (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hcoef : ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
        (Nat.cast_le.mpr hfac_le).trans hdiv_le
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hsplit : (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      calc
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hlogp_nn
        _ = _ := hsplit
    calc
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ _ := hsum_le
      _ = (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) +
          (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) +
          (n : ℝ) * 8 := by
          gcongr
          exact sum_log_div_mul_pred_le n
  have h2 := log_factorial_ge n hn
  linarith

private lemma mertens1_nonneg (n : ℕ) : 0 ≤ mertens1 n := by
  refine Finset.sum_nonneg fun p hp => ?_
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)

private lemma mertens1_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    mertens1 n ≤ 3 * Real.log (n : ℝ) := by
  have h1 := mertens1_le n (by omega)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

theorem sum_log_div_prime_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Y : ℕ, 2 ≤ Y →
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ C₁ * Real.log (Y : ℝ) :=
  ⟨3, by norm_num, fun _ hY => mertens1_le_three_mul_log hY⟩

/- ### Part 2: Mertens 2nd Theorem via Abel Summation -/

private lemma abs_mertens1_floor_sub_log_le {t : ℝ} (ht : 2 ≤ t) :
    |mertens1 ⌊t⌋₊ - Real.log t| ≤ 10 := by
  have hfl_ge : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by positivity
  have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have ht_le_two : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
    have : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl_ge
    linarith
  have hup : mertens1 ⌊t⌋₊ ≤ Real.log t + 10 := by
    have h1 := mertens1_le ⌊t⌋₊ (by omega)
    have h2 : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log hfl_pos hfl_le
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    linarith
  have hlo : Real.log t - 10 ≤ mertens1 ⌊t⌋₊ := by
    have h1 := mertens1_ge ⌊t⌋₊ (by omega)
    have h2 : Real.log t ≤ Real.log (2 * (⌊t⌋₊ : ℝ)) := Real.log_le_log (by linarith) ht_le_two
    rw [Real.log_mul (by norm_num) hfl_pos.ne'] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_prime_Ioc_approx {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
      3 + 10 / Real.log 2 := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hA_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAB_r : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hsum_c : ∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, c k = mertens1 N := by
    intro N
    rw [mertens1, Finset.sum_filter]
    have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    simp [c, Nat.not_prime_zero]
  have hf_diff : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    change DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t
    exact (Real.differentiableAt_log ht0).inv hlog0
  have hderiv_f : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ),
      deriv f t = -(t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt f (-(t⁻¹) / (Real.log t) ^ 2) t := h1.inv hlog0
    rw [h2.deriv]
    field_simp
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (A : ℝ) (B : ℝ)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).congr_fun
      (fun t ht => (hderiv_f t ht).symm) measurableSet_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hdenom : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have habel := sum_mul_eq_sub_sub_integral_mul' c hAB hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc A B, f (k : ℝ) * c k =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hp : k.Prime
    · have hlog0 : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [f, c, hp, ↓reduceIte]
      field_simp
    · simp [c, hp]
  rw [hlhs, hsum_c B, hsum_c A, ← intervalIntegral.integral_of_le hAB_r] at habel
  have hint_eq :
      ∫ t in (A : ℝ)..(B : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hAB_r] at ht
    rw [hderiv_f t ht, hsum_c ⌊t⌋₊]
    ring
  rw [hint_eq, sub_neg_eq_add] at habel
  -- FTC for log (log t)
  have hftc1 : ∫ t in (A : ℝ)..(B : ℝ), 1 / (t * Real.log t) =
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log (Real.log x))
      (f' := fun x => 1 / (x * Real.log x))
    · intro t ht
      rw [Set.uIcc_of_le hAB_r] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have h2 : HasDerivAt (fun x => Real.log (Real.log x)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlog0).comp t h1
      have h3 : (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) := by
        rw [one_div, mul_inv, mul_comm]
      rwa [h3] at h2
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hAB_r] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hdenom : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  -- FTC for -(log t)⁻¹
  have hftc2 : ∫ t in (A : ℝ)..(B : ℝ), 1 / (t * (Real.log t) ^ 2) =
      1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(Real.log t)⁻¹)
      (f' := fun t => 1 / (t * (Real.log t) ^ 2))
      (a := (A : ℝ)) (b := (B : ℝ))
      (fun t ht => by
        rw [Set.uIcc_of_le hAB_r] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        have h1 : HasDerivAt (fun x => -(Real.log x)⁻¹) (-(-(t⁻¹) / (Real.log t) ^ 2)) t :=
          ((Real.hasDerivAt_log ht0).inv hlog0).neg
        have h2 : -(-(t⁻¹) / (Real.log t) ^ 2) = 1 / (t * (Real.log t) ^ 2) := by
          rw [neg_div, neg_neg, div_eq_mul_inv, one_div, mul_inv]
        rwa [h2] at h1)
      (ContinuousOn.intervalIntegrable fun t ht => by
        rw [Set.uIcc_of_le hAB_r] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        have hdenom : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
        exact ContinuousAt.continuousWithinAt (by fun_prop))
    rw [h]
    ring
  -- Integrability of mertens1 ⌊t⌋₊ / (t * (log t)^2)
  have hint_m : IntervalIntegrable (fun t => mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (A : ℝ) (B : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB_r]
    have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹)
        (Set.Icc (A : ℝ) (B : ℝ)) := by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hdenom : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have h1 := integrableOn_mul_sum_Icc c (m := 0) (show (0 : ℝ) ≤ (A : ℝ) by linarith) hg_int
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Icc
    dsimp only
    rw [hsum_c ⌊t⌋₊]
    ring
  have hint_log : IntervalIntegrable (fun t => 1 / (t * Real.log t))
      MeasureTheory.volume (A : ℝ) (B : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hAB_r] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hdenom : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_inv_sq : IntervalIntegrable (fun t => 10 * (1 / (t * (Real.log t) ^ 2)))
      MeasureTheory.volume (A : ℝ) (B : ℝ) := by
    apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hAB_r] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hdenom : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  -- Bound the integral difference
  have hint_diff :
      |(∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 10 / Real.log 2 := by
    rw [← hftc1, ← intervalIntegral.integral_sub hint_m hint_log]
    calc
      |∫ t in (A : ℝ)..(B : ℝ), (mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2) - 1 / (t * Real.log t))|
        ≤ ∫ t in (A : ℝ)..(B : ℝ),
            |mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2) - 1 / (t * Real.log t)| :=
          intervalIntegral.abs_integral_le_integral_abs hAB_r
      _ ≤ ∫ t in (A : ℝ)..(B : ℝ), 10 * (1 / (t * (Real.log t) ^ 2)) := by
          refine intervalIntegral.integral_mono_on hAB_r (hint_m.sub hint_log).abs hint_inv_sq ?_
          intro t ht
          have ht2 : 2 ≤ t := le_trans hA_r ht.1
          have ht_pos : 0 < t := by linarith
          have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
          have hdenom_pos : 0 < t * (Real.log t) ^ 2 := by positivity
          have hrew : mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2) - 1 / (t * Real.log t) =
              (mertens1 ⌊t⌋₊ - Real.log t) / (t * (Real.log t) ^ 2) := by
            field_simp
          rw [hrew, abs_div, abs_of_pos hdenom_pos, mul_one_div]
          exact div_le_div_of_nonneg_right (abs_mertens1_floor_sub_log_le ht2) hdenom_pos.le
      _ = 10 * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, hftc2]
      _ ≤ 10 / Real.log 2 := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogA : Real.log 2 ≤ Real.log (A : ℝ) := Real.log_le_log (by norm_num) hA_r
          have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
          have h1 : 1 / Real.log (A : ℝ) ≤ 1 / Real.log 2 :=
            one_div_le_one_div_of_le hlog2 hlogA
          have h2 : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
          have h3 : 10 * (1 / Real.log 2) = 10 / Real.log 2 := by ring
          linarith
  -- Bound the boundary terms
  have hbdry : |f (B : ℝ) * mertens1 B - f (A : ℝ) * mertens1 A| ≤ 3 := by
    have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
    have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
    have hA_lo : 0 ≤ f (A : ℝ) * mertens1 A :=
      mul_nonneg (inv_nonneg.mpr hlogA.le) (mertens1_nonneg A)
    have hB_lo : 0 ≤ f (B : ℝ) * mertens1 B :=
      mul_nonneg (inv_nonneg.mpr hlogB.le) (mertens1_nonneg B)
    have hA_hi : f (A : ℝ) * mertens1 A ≤ 3 := by
      simp only [f]
      rw [inv_mul_le_iff₀ hlogA]
      linarith [mertens1_le_three_mul_log hA]
    have hB_hi : f (B : ℝ) * mertens1 B ≤ 3 := by
      simp only [f]
      rw [inv_mul_le_iff₀ hlogB]
      linarith [mertens1_le_three_mul_log (le_trans hA hAB)]
    rw [abs_le]
    constructor <;> linarith
  -- Combine
  rw [habel]
  have htri :
      |(f (B : ℝ) * mertens1 B - f (A : ℝ) * mertens1 A) +
        ((∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) -
          (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))))| ≤
      |f (B : ℝ) * mertens1 B - f (A : ℝ) * mertens1 A| +
      |(∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| :=
    abs_add_le _ _
  have heq :
      f (B : ℝ) * mertens1 B - f (A : ℝ) * mertens1 A +
        (∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) =
      (f (B : ℝ) * mertens1 B - f (A : ℝ) * mertens1 A) +
        ((∫ t in (A : ℝ)..(B : ℝ), mertens1 ⌊t⌋₊ / (t * (Real.log t) ^ 2)) -
          (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) := by ring
  rw [heq]
  linarith

theorem sum_inv_prime_lower :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - C₂ ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  refine ⟨3 + 10 / Real.log 2, by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity, ?_⟩
  intro A B hA hAB
  have h := (abs_le.mp (sum_inv_prime_Ioc_approx hA hAB)).1
  linarith

theorem sum_inv_prime_upper :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (N : ℝ)) + C₃ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
    _ = 1 := Real.log_exp 1
  have hloglog2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2_pos hlog2_lt1
  have hC3_pos : 0 < 1 / 2 - Real.log (Real.log 2) + (3 + 10 / Real.log 2) := by
    have : 0 < 10 / Real.log 2 := by positivity
    linarith
  refine ⟨1 / 2 - Real.log (Real.log 2) + (3 + 10 / Real.log 2), hC3_pos, ?_⟩
  intro N hN
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpN⟩, hprime⟩
      have hp2 := hprime.two_le
      rcases eq_or_lt_of_le hp2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, hpN⟩, hprime⟩
    · rintro (rfl | ⟨⟨h2p, hpN⟩, hprime⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hprime⟩
  rw [hsplit, Finset.sum_insert (by simp)]
  have h := (abs_le.mp (sum_inv_prime_Ioc_approx (le_refl 2) (by omega : 2 ≤ N))).2
  norm_num at h ⊢
  linarith

/- ### Part 3: Dirichlet L-series bound for non-principal characters -/

private lemma sum_harmonic_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2)]
      have hih := ih (by omega : 1 ≤ r + 1)
      have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hdiff : ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 = -(1 / ((r + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      have hcast_eq : ((r + 1 + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := rfl
      rw [hcast_eq]
      linarith

private lemma dirichletChar_sum_univ_eq_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∑ r : ZMod m, χ r = 0 := by
  have hex : ∃ a : (ZMod m)ˣ, χ a ≠ 1 := by
    by_contra! h
    apply hχ
    ext x
    rw [h x, MulChar.one_apply x.isUnit]
  rcases hex with ⟨a, ha⟩
  have hmul : χ a * ∑ r : ZMod m, χ r = ∑ r : ZMod m, χ r := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_bijective (fun r : ZMod m => (a : ZMod m) * r)
      (Units.mulLeft_bijective a) _ _ fun _ => rfl
  have hsub : (χ a - 1) * ∑ r : ZMod m, χ r = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)

private lemma norm_sum_dirichletChar_Ioc_le {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (a k : ℕ) :
    ‖∑ n ∈ Finset.Ioc a k, χ (n : ZMod m)‖ ≤ (m : ℝ) := by
  have hblock : ∀ s : ℕ, ∑ i ∈ Finset.range m, χ ((s + i : ℕ) : ZMod m) = 0 := by
    intro s
    have hsum_zmod : ∑ r : ZMod m, χ ((s : ZMod m) + r) = 0 := by
      have hb : Function.Bijective (fun r : ZMod m => (s : ZMod m) + r) :=
        (Equiv.addLeft (s : ZMod m)).bijective
      rw [Fintype.sum_bijective _ hb _ _ (fun _ => rfl)]
      exact dirichletChar_sum_univ_eq_zero χ hχ
    rw [← hsum_zmod]
    have hbij : ∑ i ∈ Finset.range m, χ ((s + i : ℕ) : ZMod m) =
        ∑ r : ZMod m, χ ((s : ZMod m) + r) := by
      refine Finset.sum_bij (fun i _ => (i : ZMod m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i hi j hj hij
        rw [Finset.mem_range] at hi hj
        have := congr_arg ZMod.val hij
        rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
      · intro r _
        exact ⟨r.val, Finset.mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩
      · intro i _
        push_cast
        rfl
    exact hbij
  have hrange : ∀ d s : ℕ, ‖∑ i ∈ Finset.range d, χ ((s + i : ℕ) : ZMod m)‖ ≤ (m : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro s
      by_cases hdm : d < m
      · calc
          ‖∑ i ∈ Finset.range d, χ ((s + i : ℕ) : ZMod m)‖
            ≤ ∑ i ∈ Finset.range d, ‖χ ((s + i : ℕ) : ZMod m)‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => χ.norm_le_one _
          _ = (d : ℝ) := by simp
          _ ≤ (m : ℝ) := by exact_mod_cast hdm.le
      · push Not at hdm
        have hsplit : d = (d - m) + m := (Nat.sub_add_cancel hdm).symm
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        have hzero : ∑ i ∈ Finset.range m, χ ((s + (d - m + i) : ℕ) : ZMod m) = 0 := by
          convert hblock (s + (d - m)) using 2 with i
          rw [Nat.add_assoc]
        rw [hzero, add_zero]
        exact ih (d - m) (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos m) hdm) (NeZero.pos m)) s
  by_cases hak : a ≤ k
  · have hrew : ∑ n ∈ Finset.Ioc a k, χ (n : ZMod m) =
        ∑ i ∈ Finset.range (k - a), χ (((a + 1) + i : ℕ) : ZMod m) := by
      refine Finset.sum_bij (fun n _ => n - (a + 1)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ioc, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [Finset.mem_Ioc] at hn₁ hn₂
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine ⟨a + 1 + i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Ioc] at hn
        congr 2
        omega
    rw [hrew]
    exact hrange (k - a) (a + 1)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

private lemma norm_LSeries_dirichletChar_le {m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ‖LSeries (fun n => χ (n : ZMod m)) (σ : ℂ)‖ ≤ 2 + Real.log (m : ℝ) := by
  have hs_re : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hsumm : LSeriesSummable (fun n => χ (n : ZMod m)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs_re
  have htend : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ) n)
      Filter.atTop (nhds (LSeries (fun n => χ (n : ZMod m)) (σ : ℂ))) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto htend.norm ?_
  filter_upwards [Filter.eventually_ge_atTop m] with N hN
  have hrange_eq : ∑ n ∈ Finset.range (N + 1), LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ) n =
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [Finset.range_eq_Ico, show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv]
    congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_inv, Real.rpow_neg (Nat.cast_nonneg n)]
  rw [hrange_eq]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Ioc m N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Head bound
  have hhead : ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤
      1 + Real.log (m : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 m, ‖χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        have h1 : ‖χ (n : ZMod m)‖ ≤ 1 := χ.norm_le_one _
        have h2 : (n : ℝ) ^ (-σ) ≤ (1 : ℝ) / (n : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        calc
          ‖χ (n : ZMod m)‖ * (n : ℝ) ^ (-σ) ≤ 1 * (n : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = (n : ℝ) ^ (-σ) := one_mul _
          _ ≤ (1 : ℝ) / (n : ℝ) := h2
      _ ≤ 1 + Real.log (m : ℝ) := sum_harmonic_le m hm
  -- Tail bound via summation by parts
  have htail : ‖∑ n ∈ Finset.Ioc m N, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ 1 := by
    rcases eq_or_lt_of_le hN with rfl | hlt
    · simp
    let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Ioc m k, χ (j : ZMod m)
    have hS_bound : ∀ k, ‖S k‖ ≤ (m : ℝ) := fun k => norm_sum_dirichletChar_Ioc_le χ hχ m k
    have hsbp : ∑ n ∈ Finset.Ioc m N, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ioc m (N - 1),
          S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
      clear hS_bound hhead hrange_eq hsplit hdisj htend
      induction N with
      | zero => omega
      | succ K ih =>
        by_cases hKm : m < K
        · rw [Finset.sum_Ioc_succ_top (by omega : m ≤ K), ih (by omega) hKm]
          rw [Nat.add_sub_cancel]
          have hKsub : K - 1 + 1 = K := by omega
          conv_rhs => rw [← hKsub]
          rw [Finset.sum_Ioc_succ_top (by omega : m ≤ K - 1), hKsub]
          have hSK : S (K + 1) = S K + χ ((K + 1 : ℕ) : ZMod m) := by
            simp only [S]
            rw [Finset.sum_Ioc_succ_top (by omega : m ≤ K)]
          rw [hSK]
          push_cast
          ring
        · have hKm_eq : K = m := by omega
          subst K
          simp only [Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty, add_zero, S]
          rw [Finset.sum_Ioc_succ_top (le_refl m), Finset.sum_Ioc_succ_top (le_refl m),
            Finset.Ioc_self, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add]
    rw [hsbp]
    have hnorm_sum :
        ‖∑ n ∈ Finset.Ioc m (N - 1),
            S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖ ≤
        (m : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) := by
      calc
        ‖∑ n ∈ Finset.Ioc m (N - 1),
            S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖
          ≤ ∑ n ∈ Finset.Ioc m (N - 1),
              ‖S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc m (N - 1),
              (m : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Ioc.mp hn).1
            exact_mod_cast (by omega : 0 < n)
          have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
            have : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by linarith)
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hS_bound n) hdiff_nn
        _ = (m : ℝ) * ∑ n ∈ Finset.Ioc m (N - 1),
              ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by rw [← Finset.mul_sum]
        _ = (m : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) := by
          congr 1
          have htel : ∀ r : ℕ, m ≤ r →
              ∑ n ∈ Finset.Ioc m r, ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
                ((m + 1 : ℕ) : ℝ) ^ (-σ) - ((r + 1 : ℕ) : ℝ) ^ (-σ) := by
            intro r hr
            induction r with
            | zero =>
              have hm0 : m = 0 := by omega
              subst hm0
              simp
            | succ t iht =>
              rcases eq_or_lt_of_le hr with rfl | hmt
              · simp
              · rw [Finset.sum_Ioc_succ_top (by omega : m ≤ t), iht (by omega)]
                ring
          have h := htel (N - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h
    have hnorm_head : ‖S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ (m : ℝ) * (N : ℝ) ^ (-σ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      exact mul_le_mul_of_nonneg_right (hS_bound N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    calc
      ‖S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ioc m (N - 1),
          S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖
        ≤ ‖S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ)‖ +
          ‖∑ n ∈ Finset.Ioc m (N - 1),
            S n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (N : ℝ) ^ (-σ) +
          (m : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) := add_le_add hnorm_head hnorm_sum
      _ = (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by ring
      _ ≤ (m : ℝ) * ((m : ℝ) ^ (-1 : ℝ)) := by
          gcongr
          calc
            ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by linarith)
            _ ≤ (m : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ m) (by norm_num)
      _ = 1 := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
  calc
    ‖(∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Ioc m N, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Ioc m N, χ (n : ZMod m) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 + Real.log (m : ℝ)) + 1 := add_le_add hhead htail
    _ = 2 + Real.log (m : ℝ) := by ring

private lemma re_le_neg_log_norm_one_sub {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    z.re ≤ -Real.log ‖1 - z‖ + ‖z‖ ^ 2 / 2 := by
  have h1z_pos : 0 < ‖1 - z‖ := by
    have htri : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      simpa using this
    linarith
  have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      mul_neg, neg_mul, neg_neg]
    ring
  have hlog_sq : Real.log (‖1 - z‖ ^ 2) ≤ -2 * z.re + ‖z‖ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos h1z_pos)
    linarith [h, hnorm_sq]
  rw [Real.log_pow] at hlog_sq
  norm_num at hlog_sq
  linarith

private lemma tsum_inv_sq_primes_le :
    ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hs_nat : Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    refine h.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · rw [Real.rpow_two, one_div]
    · positivity
  have htsum_eq : ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 =
      ∑' n : ℕ, if n.Prime then (1 : ℝ) / (n : ℝ) ^ 2 else 0 :=
    Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
  rw [htsum_eq]
  refine le_of_tendsto hs_nat.hasSum.tendsto_sum_nat ?_
  filter_upwards with N
  have hsub : (Finset.range N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.le⟩
  rw [← Finset.sum_filter]
  calc
    ∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc 2 N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', one_mul, mul_one]
      have hnum : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk1_pos hk_pos) (by nlinarith)
    _ ≤ 1 := by
      have htel : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Icc 2 M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
            1 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero =>
            simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1),
              Finset.sum_empty, Nat.cast_one, div_one, sub_self]
          | succ s =>
            rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ s + 2), iht (by omega : 1 ≤ s + 1)]
            simp only [Nat.add_sub_cancel]
            ring
      cases N with
      | zero => simp
      | succ M =>
        rw [htel (M + 1) (by omega)]
        have : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma tsum_re_char_div_prime_rpow_le {m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ∑' p : Nat.Primes, (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ ≤
      Real.log (2 + Real.log (m : ℝ)) + 1 := by
  have hs_re : 1 < ((σ : ℂ)).re := by simpa using hσ
  have heuler := DirichletCharacter.LSeries_eulerProduct_exp_log χ hs_re
  have hnorm_L := norm_LSeries_dirichletChar_le hm χ hχ hσ
  have hL_pos : 0 < ‖LSeries (fun n => χ (n : ZMod m)) (σ : ℂ)‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs_re)
  have h2m_pos : 0 < 2 + Real.log (m : ℝ) := by
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    linarith
  have hre_euler :
      (∑' p : Nat.Primes, -Complex.log (1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))).re ≤
      Real.log (2 + Real.log (m : ℝ)) := by
    let S_euler : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))
    have h1 : Real.exp S_euler.re = ‖LSeries (fun n => χ (n : ZMod m)) (σ : ℂ)‖ := by
      rw [← Complex.norm_exp, heuler]
    calc
      S_euler.re = Real.log (Real.exp S_euler.re) := (Real.log_exp _).symm
      _ = Real.log ‖LSeries (fun n => χ (n : ZMod m)) (σ : ℂ)‖ := by rw [h1]
      _ ≤ Real.log (2 + Real.log (m : ℝ)) := Real.log_le_log hL_pos hnorm_L
  -- Summability of the complex log series
  have hsumm_z : Summable (fun p : Nat.Primes => χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) := by
    have hnorm : Summable (fun p : Nat.Primes => ‖χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖) := by
      refine ((Nat.Primes.summable_rpow (r := -σ)).mpr (by linarith)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun p => ?_
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos)]
      simp only [Complex.neg_re, Complex.ofReal_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)
    exact hnorm.of_norm
  have hsumm_clog : Summable
      (fun p : Nat.Primes => -Complex.log (1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))) :=
    hsumm_z.clog_one_sub.neg
  have hre_tsum :
      (∑' p : Nat.Primes, -Complex.log (1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))).re =
      ∑' p : Nat.Primes, -Real.log ‖1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ := by
    have := Complex.reCLM.map_tsum hsumm_clog
    simpa [Complex.reCLM_apply, Complex.log_re] using this
  rw [hre_tsum] at hre_euler
  have hsumm_lognorm : Summable
      (fun p : Nat.Primes => -Real.log ‖1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖) := by
    simpa [Complex.reCLM_apply, Complex.log_re] using (Complex.reCLM.summable hsumm_clog)
  have hsumm_lhs : Summable (fun p : Nat.Primes => (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ) := by
    refine Summable.of_norm_bounded ((Nat.Primes.summable_rpow (r := -σ)).mpr (by linarith)) fun p => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) σ),
      Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    rw [div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) σ)]
    exact (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hsumm_sq : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
    have h := (Nat.Primes.summable_rpow (r := -2)).mpr (by norm_num)
    refine h.congr fun p => ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast, one_div]
  have hpt : ∀ p : Nat.Primes,
      (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ ≤
        -Real.log ‖1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ +
          (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
    intro p
    let z : ℂ := χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hz_cpow : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
    have hz_re : z.re = (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ := by
      simp only [z, hz_cpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Real.rpow_neg hp_pos.le, div_eq_mul_inv]
    have hz_norm : ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
      simp only [z, hz_cpow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (χ.norm_le_one _)
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      calc
        ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := hz_norm
        _ ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / ((p : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hsq_le : ‖z‖ ^ 2 / 2 ≤ (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
      have h1 : ‖z‖ ≤ 1 / ((p : ℕ) : ℝ) := by
        calc
          ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := hz_norm
          _ ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / ((p : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
      have h2 : ‖z‖ ^ 2 ≤ (1 / ((p : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) h1 2
      rw [div_pow, one_pow] at h2
      linarith [sq_nonneg ‖z‖]
    have hmain := re_le_neg_log_norm_one_sub hz_half
    rw [hz_re] at hmain
    linarith
  calc
    ∑' p : Nat.Primes, (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ
      ≤ ∑' p : Nat.Primes,
          (-Real.log ‖1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ +
            (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
        hsumm_lhs.tsum_le_tsum hpt (hsumm_lognorm.add hsumm_sq)
    _ = (∑' p : Nat.Primes, -Real.log ‖1 - χ (p : ZMod m) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖) +
        (∑' p : Nat.Primes, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
        hsumm_lognorm.tsum_add hsumm_sq
    _ ≤ Real.log (2 + Real.log (m : ℝ)) + 1 := add_le_add hre_euler tsum_inv_sq_primes_le

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
  _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he

private lemma tail_prime_rpow_le {Y : ℕ} (hY : 3 ≤ Y) :
    let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
    ∑' k : ℕ, (if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) ≤ 8 := by
  intro σ
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hσ_gt1 : 1 < σ := by
    simp only [σ]
    linarith [one_div_pos.mpr hlogY_pos]
  have hsumm_all : Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ_gt1
    refine h.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    split_ifs
    · rw [one_div]
    · positivity
  have hsumm_tail : Summable
      (fun k : ℕ => if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) :=
    hsumm_all.comp_injective (add_left_injective (Y + 1))
  refine le_of_tendsto hsumm_tail.hasSum.tendsto_sum_nat ?_
  filter_upwards with N
  -- Find K such that N + Y + 1 ≤ 2^K * Y
  obtain ⟨K, hK⟩ : ∃ K : ℕ, N + Y + 1 ≤ 2 ^ K * Y := by
    refine ⟨N + 2, ?_⟩
    have hpow : N + 2 ≤ 2 ^ (N + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
    nlinarith
  have hle_dyadic :
      ∑ k ∈ Finset.range N,
        (if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) ≤
      ∑ p ∈ (Finset.Ioc Y (2 ^ K * Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ := by
    have hshift :
        ∑ k ∈ Finset.range N,
          (if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) =
        ∑ p ∈ (Finset.Ioc Y (Y + N)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k + (Y + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Ioc] at hk ⊢
        omega
      · intro a _ b _ h; omega
      · intro p hp
        simp only [Finset.mem_Ioc] at hp
        exact ⟨p - (Y + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  -- Split Ioc Y (2^K * Y) into dyadic blocks
  let r : ℝ := Real.exp (-(Real.log 2 / Real.log (Y : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lt1 : Real.log 2 / Real.log (Y : ℝ) < 1 := by
    rw [div_lt_one hlogY_pos]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < Y))
  have hr_le : r ≤ 1 / (1 + Real.log 2 / Real.log (Y : ℝ)) := by
    have hx_nn : 0 < 1 + Real.log 2 / Real.log (Y : ℝ) := by positivity
    rw [le_div_iff₀ hx_nn]
    have h1 := Real.add_one_le_exp (Real.log 2 / Real.log (Y : ℝ))
    have h2 : r * Real.exp (Real.log 2 / Real.log (Y : ℝ)) = 1 := by
      simp only [r, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [hr_pos]
  have h1sub_r : Real.log 2 / (2 * Real.log (Y : ℝ)) ≤ 1 - r := by
    have hx_pos : 0 < Real.log 2 / Real.log (Y : ℝ) := div_pos hlog2_pos hlogY_pos
    have h1 : 1 - 1 / (1 + Real.log 2 / Real.log (Y : ℝ)) =
        (Real.log 2 / Real.log (Y : ℝ)) / (1 + Real.log 2 / Real.log (Y : ℝ)) := by
      field_simp
      ring
    have h2 : Real.log 2 / (2 * Real.log (Y : ℝ)) ≤
        (Real.log 2 / Real.log (Y : ℝ)) / (1 + Real.log 2 / Real.log (Y : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Real.log 2 * (1 + Real.log 2 / Real.log (Y : ℝ)) ≤
          Real.log 2 * 2 := by
        gcongr
        linarith
      have hrew : Real.log 2 / Real.log (Y : ℝ) * (2 * Real.log (Y : ℝ)) = Real.log 2 * 2 := by
        field_simp
      linarith
    linarith
  have hdyadic_block : ∀ k : ℕ,
      ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ σ ≤
      (4 * Real.log 2 / Real.log (Y : ℝ)) * r ^ k := by
    intro k
    have h2kY_pos : (0 : ℝ) < ((2 ^ k * Y : ℕ) : ℝ) := by positivity
    have hsum_le :
        ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ^ σ ≤
        (1 / (Real.log (Y : ℝ) * ((2 ^ k * Y : ℕ) : ℝ) ^ σ)) *
          ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
            Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_gt : ((2 ^ k * Y : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.1
      have hY_le_p : (Y : ℝ) ≤ (p : ℝ) := by
        have h1 : Y ≤ 2 ^ k * Y := Nat.le_mul_of_pos_left Y (by positivity)
        have h2 : Y ≤ p := by omega
        exact_mod_cast h2
      have hlog_le : Real.log (Y : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hY_le_p
      have hpow_le : ((2 ^ k * Y : ℕ) : ℝ) ^ σ ≤ (p : ℝ) ^ σ :=
        Real.rpow_le_rpow h2kY_pos.le hp_gt.le (by linarith)
      rw [one_div_mul_eq_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) σ)
        (mul_pos hlogY_pos (Real.rpow_pos_of_pos h2kY_pos σ))]
      nlinarith [Real.rpow_pos_of_pos h2kY_pos σ]
    have htheta_le :
        ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
          Real.log (p : ℝ) ≤ Real.log 4 * ((2 ^ (k + 1) * Y : ℕ) : ℝ) := by
      have hsub :
          (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime ⊆
            (Finset.Ioc 0 (2 ^ (k + 1) * Y)).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      calc
        ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Ioc 0 (2 ^ (k + 1) * Y)).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
        _ = Chebyshev.theta ((2 ^ (k + 1) * Y : ℕ) : ℝ) := by
            rw [Chebyshev.theta, Nat.floor_natCast]
        _ ≤ Real.log 4 * ((2 ^ (k + 1) * Y : ℕ) : ℝ) :=
            Chebyshev.theta_le_log4_mul_x (by positivity)
    have hpow_split :
        ((2 ^ k * Y : ℕ) : ℝ) ^ σ =
          ((2 ^ k * Y : ℕ) : ℝ) * (Real.exp (Real.log 2 / Real.log (Y : ℝ))) ^ k *
            Real.exp 1 := by
      rw [show σ = 1 + 1 / Real.log (Y : ℝ) from rfl,
        Real.rpow_add h2kY_pos, Real.rpow_one]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.mul_rpow (by positivity) (by positivity)]
      have hY_pow : (Y : ℝ) ^ (1 / Real.log (Y : ℝ)) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (Y : ℝ)),
          mul_one_div_cancel hlogY_pos.ne']
      have h2k_pow : ((2 : ℝ) ^ k) ^ (1 / Real.log (Y : ℝ)) =
          (Real.exp (Real.log 2 / Real.log (Y : ℝ))) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hY_pow, h2k_pow]
      ring
    have hrk_inv : ((Real.exp (Real.log 2 / Real.log (Y : ℝ))) ^ k)⁻¹ = r ^ k := by
      simp only [r, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ
        ≤ (1 / (Real.log (Y : ℝ) * ((2 ^ k * Y : ℕ) : ℝ) ^ σ)) *
            (Real.log 4 * ((2 ^ (k + 1) * Y : ℕ) : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left htheta_le (by positivity))
      _ = (4 * Real.log 2 / Real.log (Y : ℝ)) * r ^ k * (Real.exp 1)⁻¹ := by
          rw [hpow_split, hlog4]
          have hcast2 : ((2 ^ (k + 1) * Y : ℕ) : ℝ) = 2 * ((2 ^ k * Y : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hcast2, ← hrk_inv]
          have hne1 : ((2 ^ k * Y : ℕ) : ℝ) ≠ 0 := h2kY_pos.ne'
          have hne2 : (Real.exp (Real.log 2 / Real.log (Y : ℝ))) ^ k ≠ 0 := by positivity
          have hne3 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp
          ring
      _ ≤ (4 * Real.log 2 / Real.log (Y : ℝ)) * r ^ k * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ hexp1
      _ = (4 * Real.log 2 / Real.log (Y : ℝ)) * r ^ k := mul_one _
  have hsum_dyadic : ∀ M : ℕ,
      ∑ p ∈ (Finset.Ioc Y (2 ^ M * Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ =
      ∑ k ∈ Finset.range M,
        ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ^ σ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : Y ≤ 2 ^ M * Y := Nat.le_mul_of_pos_left Y (by positivity)
      have h2 : 2 ^ M * Y ≤ 2 ^ (M + 1) * Y := by
        rw [pow_succ]
        nlinarith
      have hsplit_ioc : Finset.Ioc Y (2 ^ (M + 1) * Y) =
          Finset.Ioc Y (2 ^ M * Y) ∪ Finset.Ioc (2 ^ M * Y) (2 ^ (M + 1) * Y) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_Ioc]
        omega
      have hsplit : (Finset.Ioc Y (2 ^ (M + 1) * Y)).filter Nat.Prime =
          (Finset.Ioc Y (2 ^ M * Y)).filter Nat.Prime ∪
            (Finset.Ioc (2 ^ M * Y) (2 ^ (M + 1) * Y)).filter Nat.Prime := by
        rw [hsplit_ioc, Finset.filter_union]
      have hdisj : Disjoint ((Finset.Ioc Y (2 ^ M * Y)).filter Nat.Prime)
          ((Finset.Ioc (2 ^ M * Y) (2 ^ (M + 1) * Y)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
        omega
      rw [hsplit, Finset.sum_union hdisj]
  have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
    have hr_lt1 : r < 1 := by
      have : 0 < 1 - r := lt_of_lt_of_le (by positivity) h1sub_r
      linarith
    rw [geom_sum_eq hr_lt1.ne]
    have hnum : r ^ K - 1 ≤ 0 := by
      have : r ^ K ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
      linarith
    have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      have hne : 1 - r ≠ 0 := by linarith
      have hne' : r - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) (by linarith)
  calc
    ∑ k ∈ Finset.range N,
      (if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0)
      ≤ ∑ p ∈ (Finset.Ioc Y (2 ^ K * Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ σ := hle_dyadic
    _ = ∑ k ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (2 ^ k * Y) (2 ^ (k + 1) * Y)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ) ^ σ := hsum_dyadic K
    _ ≤ ∑ k ∈ Finset.range K, (4 * Real.log 2 / Real.log (Y : ℝ)) * r ^ k :=
        Finset.sum_le_sum fun k _ => hdyadic_block k
    _ = (4 * Real.log 2 / Real.log (Y : ℝ)) * ∑ k ∈ Finset.range K, r ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (4 * Real.log 2 / Real.log (Y : ℝ)) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (4 * Real.log 2 / Real.log (Y : ℝ)) * (1 / (Real.log 2 / (2 * Real.log (Y : ℝ)))) := by
        gcongr
    _ = 8 := by
        field_simp
        ring

theorem sum_re_char_div_prime_le :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (m : ℕ) [NeZero m], 3 ≤ m →
      ∀ (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∀ Y : ℕ, m ≤ Y →
        ∑ p ∈ (Finset.Ioc m Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ≤
          2 * Real.log (Real.log (m : ℝ)) + C₄ := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_inv_prime_upper
  refine ⟨Real.log 3 + C₃ + 12, by have := one_lt_log_three; linarith, ?_⟩
  intro m hm_ne hm3 χ hχ Y hmY
  have hY3 : 3 ≤ Y := le_trans hm3 hmY
  have hlogm_gt1 : 1 < Real.log (m : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hm3))
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hY3))
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hσ_gt1 : 1 < σ := by
    simp only [σ]
    linarith [one_div_pos.mpr hlogY_pos]
  -- Define g on ℕ
  let g : ℕ → ℝ := fun n => if n.Prime then (χ (n : ZMod m)).re / (n : ℝ) ^ σ else 0
  have hsumm_g : Summable g := by
    have h := Real.summable_nat_rpow_inv.mpr hσ_gt1
    refine Summable.of_norm_bounded h fun n => ?_
    by_cases hp : n.Prime
    · simp only [g, hp, ↓reduceIte, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) σ)]
      rw [← one_div, div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) σ)]
      exact (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    · simp [g, hp]
      positivity
  -- Piece (I): tsum of g
  have hI : ∑' n : ℕ, g n ≤ Real.log (2 + Real.log (m : ℝ)) + 1 := by
    have htsum_eq : ∑' n : ℕ, g n =
        ∑' p : Nat.Primes, (χ (p : ZMod m)).re / ((p : ℕ) : ℝ) ^ σ :=
      (Nat.Primes.tsum_eq_tsum_ite (fun n => (χ (n : ZMod m)).re / (n : ℝ) ^ σ)).symm
    rw [htsum_eq]
    exact tsum_re_char_div_prime_rpow_le (by omega) χ hχ hσ_gt1
  -- Split tsum g at Y + 1
  have htsum_split := hsumm_g.sum_add_tsum_nat_add (Y + 1)
  have hrange_Y : ∑ n ∈ Finset.range (Y + 1), g n =
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ^ σ := by
    rw [Finset.sum_filter]
    have h0 : Finset.range (Y + 1) = insert 0 (Finset.Icc 1 Y) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    simp [g, Nat.not_prime_zero]
  -- Piece (IV): tail bound
  have hIV : -(∑' k : ℕ, g (k + (Y + 1))) ≤ 8 := by
    have hsumm_abs : Summable
        (fun k : ℕ => if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ_gt1
      have h1 : Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by
        refine h.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
        split_ifs
        · rw [one_div]
        · positivity
      exact h1.comp_injective (add_left_injective (Y + 1))
    have hsumm_g_tail : Summable (fun k : ℕ => g (k + (Y + 1))) :=
      hsumm_g.comp_injective (add_left_injective (Y + 1))
    have hneg_le : -(∑' k : ℕ, g (k + (Y + 1))) ≤
        ∑' k : ℕ, (if (k + (Y + 1)).Prime then (1 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) ^ σ else 0) := by
      rw [← tsum_neg]
      refine hsumm_g_tail.neg.tsum_le_tsum (fun k => ?_) hsumm_abs
      by_cases hp : (k + (Y + 1)).Prime
      · simp only [g, hp, ↓reduceIte]
        have hpow_pos : 0 < ((k + (Y + 1) : ℕ) : ℝ) ^ σ :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) σ
        rw [← neg_div, div_le_div_iff_of_pos_right hpow_pos]
        have hre := (abs_le.mp ((Complex.abs_re_le_norm (χ ((k + (Y + 1) : ℕ) : ZMod m))).trans
          (χ.norm_le_one _))).1
        linarith
      · simp [g, hp]
    exact hneg_le.trans (tail_prime_rpow_le hY3)
  -- Piece (II): difference 1/p - 1/p^σ for p ≤ Y
  have hII : ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime,
      (χ (p : ZMod m)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) ≤ 3 := by
    calc
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime,
        (χ (p : ZMod m)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ)
        ≤ ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime,
            (Real.log (p : ℝ) / (p : ℝ)) / Real.log (Y : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hprime : p.Prime := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
          have hdiff_nn : 0 ≤ 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ := by
            have h1 : (p : ℝ) ≤ (p : ℝ) ^ σ := by
              conv_lhs => rw [← Real.rpow_one (p : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hprime.one_le) hσ_gt1.le
            have := one_div_le_one_div_of_le hp_pos h1
            linarith
          have hre_le : (χ (p : ZMod m)).re ≤ 1 :=
            (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
          have hdiff_le : 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ ≤
              (Real.log (p : ℝ) / (p : ℝ)) / Real.log (Y : ℝ) := by
            have hpow : (p : ℝ) ^ σ = (p : ℝ) * Real.exp (Real.log (p : ℝ) / Real.log (Y : ℝ)) := by
              rw [show σ = 1 + 1 / Real.log (Y : ℝ) from rfl,
                Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos]
              congr 2
              ring
            have hexp : 1 - Real.log (p : ℝ) / Real.log (Y : ℝ) ≤
                Real.exp (-(Real.log (p : ℝ) / Real.log (Y : ℝ))) := by
              have := Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log (Y : ℝ)))
              linarith
            have hrew : 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ =
                (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log (Y : ℝ)))) := by
              rw [hpow, Real.exp_neg]
              field_simp
            rw [hrew]
            have hstep : (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log (Y : ℝ)))) ≤
                (1 / (p : ℝ)) * (Real.log (p : ℝ) / Real.log (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            calc
              (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log (Y : ℝ))))
                ≤ (1 / (p : ℝ)) * (Real.log (p : ℝ) / Real.log (Y : ℝ)) := hstep
              _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log (Y : ℝ) := by ring
          calc
            (χ (p : ZMod m)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ)
              ≤ 1 * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) :=
                mul_le_mul_of_nonneg_right hre_le hdiff_nn
            _ = 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ := one_mul _
            _ ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log (Y : ℝ) := hdiff_le
      _ = mertens1 Y / Real.log (Y : ℝ) := by
          rw [mertens1, Finset.sum_div]
      _ ≤ (3 * Real.log (Y : ℝ)) / Real.log (Y : ℝ) :=
          div_le_div_of_nonneg_right (mertens1_le_three_mul_log (by omega)) hlogY_pos.le
      _ = 3 := mul_div_cancel_right₀ 3 hlogY_pos.ne'
  -- Piece (III): sum over p ≤ m
  have hIII : -(∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) ≤
      Real.log (Real.log (m : ℝ)) + C₃ := by
    calc
      -(∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ))
        = ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (-(χ (p : ZMod m)).re) / (p : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun _ _ => (neg_div _ _).symm
      _ ≤ ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
          rw [div_le_div_iff_of_pos_right hp_pos]
          have hre := (abs_le.mp ((Complex.abs_re_le_norm (χ (p : ZMod m))).trans (χ.norm_le_one _))).1
          linarith
      _ ≤ Real.log (Real.log (m : ℝ)) + C₃ := hC₃ m hm3
  -- Algebraic identity splitting ∑_{m < p ≤ Y}
  have hsplit_sum :
      ∑ p ∈ (Finset.Ioc m Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ^ σ) +
      (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime,
        (χ (p : ZMod m)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ)) -
      (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) := by
    have hset_ioc : Finset.Icc 1 Y = Finset.Icc 1 m ∪ Finset.Ioc m Y := by
      ext p
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hset : (Finset.Icc 1 Y).filter Nat.Prime =
        (Finset.Icc 1 m).filter Nat.Prime ∪ (Finset.Ioc m Y).filter Nat.Prime := by
      rw [hset_ioc, Finset.filter_union]
    have hdisj : Disjoint ((Finset.Icc 1 m).filter Nat.Prime)
        ((Finset.Ioc m Y).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    have hadd :
        (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ^ σ) +
        (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime,
          (χ (p : ZMod m)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ)) =
        ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hadd, hset, Finset.sum_union hdisj, add_sub_cancel_left]
  -- log(2 + log m) ≤ log 3 + log(log m)
  have hlog_combine : Real.log (2 + Real.log (m : ℝ)) ≤ Real.log 3 + Real.log (Real.log (m : ℝ)) := by
    calc
      Real.log (2 + Real.log (m : ℝ)) ≤ Real.log (3 * Real.log (m : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 3 + Real.log (Real.log (m : ℝ)) :=
        Real.log_mul (by norm_num) (by linarith)
  rw [hsplit_sum]
  rw [hrange_Y] at htsum_split
  linarith

end Erdos697LChi

namespace Erdos697Sieve

section ArithmeticLemmas

private def rad (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma squarefree_rad (k : ℕ) : Squarefree (rad k) := by
  unfold rad
  have h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert p s hps ih =>
      intro hprime
      rw [Finset.prod_insert hps]
      have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp : q.Prime := hs q hq
        exact (Nat.coprime_primes hp hqp).mpr (fun h => hps (h ▸ hq))
      rw [Nat.squarefree_mul hcop]
      exact ⟨hp.squarefree, ih hs⟩
  exact h k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma rad_dvd (k : ℕ) : rad k ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  · unfold rad
    have h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ k) → (∏ p ∈ S, p) ∣ k := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ _
        simp
      | insert p s hps ih =>
        intro hprime hdvd
        rw [Finset.prod_insert hps]
        have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
        have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          exact (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
          (ih hs (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))
    exact h k.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => Nat.dvd_of_mem_primeFactors hp)

private lemma primeFactors_rad (k : ℕ) : (rad k).primeFactors = k.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, (rad_pos k).ne', not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hpdvd⟩
    refine ⟨hp, hpdvd.trans (rad_dvd k), ?_⟩
    intro hk0
    subst hk0
    simp [rad] at hpdvd
    exact hp.ne_one hpdvd
  · rintro ⟨hp, hpdvd, hk0⟩
    refine ⟨hp, ?_⟩
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hk0⟩)

private lemma totient_of_squarefree {e : ℕ} (he : Squarefree e) :
    e.totient = ∏ p ∈ e.primeFactors, (p - 1) := by
  have he0 : e ≠ 0 := he.ne_zero
  have h := Nat.totient_eq_prod_factorization he0
  rw [h, Finsupp.prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 : e.factorization p = 1 := by
    have hpos : 0 < e.factorization p := Finsupp.mem_support_iff.mp hp |> Nat.pos_of_ne_zero
    have hle : e.factorization p ≤ 1 := by
      by_contra hgt
      have h2ge : 2 ≤ e.factorization p := by omega
      have h2 : p ^ 2 ∣ e := (Nat.pow_dvd_pow p h2ge).trans (Nat.ordProj_dvd e p)
      have hunit : IsUnit p := he p (by simpa [sq] using h2)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      exact hp_prime.ne_one (Nat.isUnit_iff.mp hunit)
    omega
  rw [h1]
  simp

private lemma div_totient_eq_sum_inv_totient {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (d.totient : ℝ) = ∑ r ∈ d.divisors, (1 : ℝ) / (r.totient : ℝ) := by
  have hmain : ∀ n : ℕ, ∀ d : ℕ, d.primeFactors.card = n → Squarefree d →
      (d : ℝ) / (d.totient : ℝ) = ∑ r ∈ d.divisors, (1 : ℝ) / (r.totient : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro d hcard hd
      have hd0 : d ≠ 0 := hd.ne_zero
      have hpf : d.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      have hd1 : d = 1 := by
        by_contra h1
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
        have : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd0⟩
        rw [hpf] at this
        exact Finset.notMem_empty p this
      subst hd1
      simp
    | succ n ih =>
      intro d hcard hd
      have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
      obtain ⟨d', hd_eq⟩ := hpdvd
      have hnotdvd : ¬ p ∣ d' := by
        intro hpd'
        have hp2 : p * p ∣ d := by
          rw [hd_eq]
          exact mul_dvd_mul_left p hpd'
        exact hp.ne_one (Nat.isUnit_iff.mp (hd p hp2))
      have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hnotdvd
      have hd'sq : Squarefree d' := by
        rw [hd_eq, Nat.squarefree_mul hcop] at hd
        exact hd.2
      have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul hp.ne_zero hd'sq.ne_zero, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ d'.primeFactors := by
        intro hmem
        exact hnotdvd (Nat.dvd_of_mem_primeFactors hmem)
      have hcard' : d'.primeFactors.card = n := by
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem] at hcard
        omega
      have hih := ih d' hcard' hd'sq
      have hdiv_eq : d.divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
        rw [hd_eq]
        ext r
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq,
          mul_eq_zero, hp.ne_zero, hd'sq.ne_zero, or_self, not_false_eq_true, and_true]
        constructor
        · intro hr
          by_cases hpr : p ∣ r
          · right
            obtain ⟨s, rfl⟩ := hpr
            refine ⟨s, ?_, rfl⟩
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hr
          · left
            have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
            exact hcop_pr.symm.dvd_of_dvd_mul_left hr
        · rintro (hr | ⟨s, hs, rfl⟩)
          · exact dvd_mul_of_dvd_right hr p
          · exact mul_dvd_mul_left p hs
      have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rw [Finset.mem_image] at hr2
        obtain ⟨s, _, rfl⟩ := hr2
        have : p ∣ d' := dvd_trans (dvd_mul_right p s) (Nat.dvd_of_mem_divisors hr1)
        exact hnotdvd this
      rw [hdiv_eq, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
      have hsum2 : ∑ r ∈ d'.divisors, (1 : ℝ) / (((p * r).totient : ℕ) : ℝ) =
          (1 : ℝ) / ((p - 1 : ℕ) : ℝ) * ∑ r ∈ d'.divisors, (1 : ℝ) / (r.totient : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hcop_pr : Nat.Coprime p r :=
          hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hr)
        rw [Nat.totient_mul hcop_pr, Nat.totient_prime hp, Nat.cast_mul]
        ring
      rw [hsum2, ← one_add_mul, ← hih]
      rw [hd_eq, Nat.totient_mul hcop, Nat.totient_prime hp]
      push_cast
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      rw [hp_sub]
      field_simp [hp_sub_ne]
      ring
  exact hmain d.primeFactors.card d rfl hd

private lemma moebius_sq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases hd : Squarefree d
  · have h := moebius_sq_of_squarefree hd
    nlinarith [sq_abs (ArithmeticFunction.moebius d : ℝ), abs_nonneg (ArithmeticFunction.moebius d : ℝ)]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
    simp

private lemma sum_inv_of_rad_eq_le {e z : ℕ} (he : Squarefree e) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = e), (1 : ℝ) / (k : ℝ) ≤
      (1 : ℝ) / (e.totient : ℝ) := by
  set S := (Finset.Icc 1 z).filter (fun k => rad k = e)
  set P := e.primeFactors
  set F := P.pi (fun _ => Finset.Icc 1 z)
  have hmap : ∀ k ∈ S, ∀ p (hp : p ∈ P), k.factorization p ∈ Finset.Icc 1 z := by
    intro k hk p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    have hpf : k.primeFactors = P := by
      rw [← primeFactors_rad k, hk.2]
    have hp_k : p ∈ k.primeFactors := hpf.symm ▸ hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_k
    have hpos : 1 ≤ k.factorization p := by
      have : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp_k)
      omega
    have hle : k.factorization p ≤ z := by
      have h1 : k.factorization p ≤ p ^ (k.factorization p) :=
        Nat.le_of_lt (Nat.lt_pow_self hprime.one_lt)
      have h2 : p ^ (k.factorization p) ≤ k :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
      omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  let φ : ℕ → ∀ p ∈ P, ℕ := fun k p _ => k.factorization p
  have hinj : Set.InjOn φ S := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hpf1 : k₁.primeFactors = P := by rw [← primeFactors_rad k₁, hk₁.2]
    have hpf2 : k₂.primeFactors = P := by rw [← primeFactors_rad k₂, hk₂.2]
    have hprod1 : ∏ p ∈ P, p ^ (k₁.factorization p) = k₁ := by
      rw [← hpf1, ← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (by omega)
    have hprod2 : ∏ p ∈ P, p ^ (k₂.factorization p) = k₂ := by
      rw [← hpf2, ← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (by omega)
    rw [← hprod1, ← hprod2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := congr_fun (congr_fun hfeq p) hp
    dsimp [φ] at this
    rw [this]
  have hsub : S.image φ ⊆ F := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨k, hk, rfl⟩ := hf
    exact Finset.mem_pi.mpr (hmap k hk)
  have hstep1 : ∑ k ∈ S, (1 : ℝ) / (k : ℝ) ≤
      ∑ f ∈ F, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) := by
    have hrew : ∑ k ∈ S, (1 : ℝ) / (k : ℝ) =
        ∑ f ∈ S.image φ, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      have hpf : k.primeFactors = P := by rw [← primeFactors_rad k, hk.2]
      have hprod : ∏ p ∈ P, p ^ (k.factorization p) = k := by
        rw [← hpf, ← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self (by omega)
      have hprod_attach : (∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (φ k p.1 p.2))) =
          (1 : ℝ) / ((∏ p ∈ P, p ^ (k.factorization p) : ℕ) : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
        congr 1
        rw [Nat.cast_prod]
        simpa [φ] using (Finset.prod_attach P (fun p => (p : ℝ) ^ (k.factorization p)))
      rw [hprod_attach, hprod]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => ?_
    exact Finset.prod_nonneg fun p _ => by positivity
  have hstep2 : ∑ f ∈ F, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) =
      ∏ p ∈ P, ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ a) := by
    symm
    exact Finset.prod_sum P (fun _ => Finset.Icc 1 z) (fun p a => (1 : ℝ) / ((p : ℝ) ^ a))
  have hstep3 : ∏ p ∈ P, ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ a) ≤
      ∏ p ∈ P, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun a _ => by positivity) fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hr_ne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
      intro h
      have hppos : (p : ℝ) ≠ 0 := by linarith
      field_simp [hppos] at h
      linarith
    have hsum_eq : ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ a) =
        ((1 : ℝ) / (p : ℝ)) * ∑ i ∈ Finset.range z, ((1 : ℝ) / (p : ℝ)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        simp only [Finset.mem_range]
        omega
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
        dsimp only at h
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha.1
        have hsub : 1 + k - 1 = k := by omega
        rw [hsub, pow_add, pow_one, one_div_pow]
        ring
    rw [hsum_eq, geom_sum_eq hr_ne]
    have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ z := by positivity
    have hsub_pos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    have hle : ((1 : ℝ) / (p : ℝ)) * (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) ≤
        ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) := by
      have hrew : ((1 : ℝ) / (p : ℝ)) * (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          ((1 : ℝ) / (p : ℝ)) * (1 - ((1 : ℝ) / (p : ℝ)) ^ z) / (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [show ((1 : ℝ) / (p : ℝ)) ^ z - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ z) by ring,
          show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, mul_neg, neg_div_neg_eq]
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hsub_pos.le
      nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) by positivity]
    have hsimp : ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) = (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
    calc
      ((1 : ℝ) / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1))
          = ((1 : ℝ) / (p : ℝ)) * (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) := by ring
      _ ≤ ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) := hle
      _ = (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := hsimp
  have hstep4 : ∏ p ∈ P, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) = (1 : ℝ) / (e.totient : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, totient_of_squarefree he, Nat.cast_prod]
  exact hstep1.trans (hstep2 ▸ hstep3.trans_eq hstep4)

end ArithmeticLemmas

section HarmonicAndZBounds

private lemma log_le_sum_inv_range {B : ℕ} (hB : 1 ≤ B) :
    Real.log (B : ℝ) ≤ ∑ j ∈ Finset.range B, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  have htele : ∑ j ∈ Finset.range B, (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) =
      Real.log ((B + 1 : ℕ) : ℝ) := by
    have := Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) B
    simp only [Nat.cast_add, Nat.cast_one, zero_add, Real.log_one, sub_zero] at this
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using this
  have hle1 : Real.log (B : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast hB) ?_
    exact_mod_cast Nat.le_succ B
  have hle2 : ∑ j ∈ Finset.range B, (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range B, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hj2.ne' hj1.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj2 hj1)
    have hdiff : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hj1.ne']
      ring
    linarith
  linarith

private lemma sum_inv_coprime_ge {m z : ℕ} (hm : 3 ≤ m) (hzm : m ≤ z) :
    ((m.totient : ℝ) / (m : ℝ)) * Real.log ((z / m : ℕ) : ℝ) ≤
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k m), (1 : ℝ) / (k : ℝ) := by
  set B := z / m
  have hB : 1 ≤ B := Nat.div_pos hzm (by omega)
  have hBm : B * m ≤ z := Nat.div_mul_le_self z m
  have hsub : (Finset.range B).biUnion (fun j => (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)) ⊆
      (Finset.Icc 1 z).filter (fun k => Nat.Coprime k m) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    obtain ⟨j, hj, hk⟩ := hk
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, hk.2⟩
    have hj1 : j + 1 ≤ B := hj
    calc
      k ≤ (j + 1) * m := hk.1.2
      _ ≤ B * m := Nat.mul_le_mul_right m hj1
      _ ≤ z := hBm
  have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ)
      (fun j => (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hki hkj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right m hlt
      omega
    · have : (j + 1) * m ≤ i * m := Nat.mul_le_mul_right m hgt
      omega
  have h1 : ∑ j ∈ Finset.range B, ∑ k ∈ (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m),
        (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k m), (1 : ℝ) / (k : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  have h2 : ∑ j ∈ Finset.range B, ((m.totient : ℝ) / (m : ℝ)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range B, ∑ k ∈ (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m),
        (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hcard : m.totient ≤ ((Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)).card := by
      rw [Nat.totient]
      have himg : ((Finset.range m).filter m.Coprime).image (fun r => j * m + r) ⊆
          (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨r, hr, rfl⟩ := hk
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hrpos : 0 < r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0] at hr
          have : m = 1 := by simpa using hr.2
          omega
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        rw [add_comm, mul_comm j m, Nat.coprime_add_mul_left_left]
        exact hr.2.symm
      calc
        ((Finset.range m).filter m.Coprime).card
            = (((Finset.range m).filter m.Coprime).image (fun r => j * m + r)).card := by
              rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
        _ ≤ ((Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)).card :=
              Finset.card_le_card himg
    have hblock : (((Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)).card : ℝ) *
          ((1 : ℝ) / (((j + 1) * m : ℕ) : ℝ)) ≤
        ∑ k ∈ (Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m), (1 : ℝ) / (k : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        have : 0 < k := by omega
        exact_mod_cast this
      exact one_div_le_one_div_of_le hkpos (by exact_mod_cast hk.1.2)
    have hcoeff : ((m.totient : ℝ) / (m : ℝ)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        (m.totient : ℝ) * ((1 : ℝ) / (((j + 1) * m : ℕ) : ℝ)) := by
      rw [Nat.cast_mul]
      ring
    rw [hcoeff]
    have hle_c : (m.totient : ℝ) * ((1 : ℝ) / (((j + 1) * m : ℕ) : ℝ)) ≤
        (((Finset.Ioc (j * m) ((j + 1) * m)).filter (fun k => Nat.Coprime k m)).card : ℝ) *
          ((1 : ℝ) / (((j + 1) * m : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    exact hle_c.trans hblock
  have h3 : ((m.totient : ℝ) / (m : ℝ)) * Real.log (B : ℝ) ≤
      ∑ j ∈ Finset.range B, ((m.totient : ℝ) / (m : ℝ)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (log_le_sum_inv_range hB) (by positivity)
  exact h3.trans (h2.trans h1)

private lemma z_bounds {m x : ℕ} (hm : 3 ≤ m) (hx : max (m ^ 12) 1000 ≤ x) :
    let z := Nat.sqrt (Nat.sqrt x)
    m ^ 3 ≤ z ∧ z < x ∧ z ^ 4 ≤ x ∧ Real.log (x : ℝ) ≤ 4 * (z : ℝ) ∧
      Real.log (x : ℝ) ≤ 10 * Real.log ((z / m : ℕ) : ℝ) := by
  intro z
  have hxm12 : m ^ 12 ≤ x := le_trans (le_max_left _ _) hx
  have hx1000 : 1000 ≤ x := le_trans (le_max_right _ _) hx
  have hsqrt1 : m ^ 6 ≤ Nat.sqrt x := by
    rw [Nat.le_sqrt]
    calc
      m ^ 6 * m ^ 6 = m ^ 12 := by ring
      _ ≤ x := hxm12
  have hm3z : m ^ 3 ≤ z := by
    rw [Nat.le_sqrt]
    calc
      m ^ 3 * m ^ 3 = m ^ 6 := by ring
      _ ≤ Nat.sqrt x := hsqrt1
  have hz27 : 27 ≤ z := by
    calc
      27 = 3 ^ 3 := by norm_num
      _ ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
      _ ≤ z := hm3z
  have hz4 : z ^ 4 ≤ x := by
    have h1 : z * z ≤ Nat.sqrt x := Nat.sqrt_le (Nat.sqrt x)
    have h2 : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul h1 h1
      _ ≤ x := h2
  have hzlt : z < x := by
    have : z < z ^ 4 := by
      calc
        z < z * z := by nlinarith
        _ = z ^ 2 := by ring
        _ ≤ z ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact lt_of_lt_of_le this hz4
  have hx_lt_succ4 : x < (z + 1) ^ 4 := by
    have h1 : Nat.sqrt x < (z + 1) * (z + 1) := Nat.lt_succ_sqrt (Nat.sqrt x)
    have h2 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
    have h3 : Nat.sqrt x + 1 ≤ (z + 1) * (z + 1) := h1
    calc
      x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := h2
      _ ≤ ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) := Nat.mul_le_mul h3 h3
      _ = (z + 1) ^ 4 := by ring
  have hlog_le_4z : Real.log (x : ℝ) ≤ 4 * (z : ℝ) := by
    have h1 : Real.log (x : ℝ) ≤ Real.log (((z + 1 : ℕ) ^ 4 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx_lt_succ4.le)
    rw [Nat.cast_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log ((z : ℝ) + 1) ≤ (z : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (z : ℝ) + 1)
      linarith
    linarith
  set k := z / m
  have hk9 : 9 ≤ k := by
    have hm2 : m ^ 2 ≤ k := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc
        m ^ 2 * m = m ^ 3 := by ring
        _ ≤ z := hm3z
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      _ ≤ k := hm2
  have hz_le_2mk : z ≤ 2 * m * k := by
    have hlt : z < m * (k + 1) := by
      have := Nat.lt_mul_div_succ z (by omega : 0 < m)
      simpa [k, mul_comm] using this
    have hk1 : k + 1 ≤ 2 * k := by omega
    calc
      z ≤ m * (k + 1) := hlt.le
      _ ≤ m * (2 * k) := Nat.mul_le_mul_left m hk1
      _ = 2 * m * k := by ring
  have hz2_le : z ^ 2 ≤ 8 * k ^ 3 := by
    have hcube : z ^ 3 ≤ 8 * z * k ^ 3 := by
      calc
        z ^ 3 ≤ (2 * m * k) ^ 3 := Nat.pow_le_pow_left hz_le_2mk 3
        _ = 8 * m ^ 3 * k ^ 3 := by ring
        _ ≤ 8 * z * k ^ 3 := by
          have := Nat.mul_le_mul_left 8 hm3z
          exact Nat.mul_le_mul_right (k ^ 3) this
    have hmul : z * z ^ 2 ≤ z * (8 * k ^ 3) := by
      calc
        z * z ^ 2 = z ^ 3 := by ring
        _ ≤ 8 * z * k ^ 3 := hcube
        _ = z * (8 * k ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hx_le_k10 : x ≤ k ^ 10 := by
    have hz4_le : z ^ 4 ≤ 64 * k ^ 6 := by
      calc
        z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ ≤ (8 * k ^ 3) ^ 2 := Nat.pow_le_pow_left hz2_le 2
        _ = 64 * k ^ 6 := by ring
    have h1024 : 1024 ≤ k ^ 4 := by
      calc
        1024 ≤ 9 ^ 4 := by norm_num
        _ ≤ k ^ 4 := Nat.pow_le_pow_left hk9 4
    have hz1 : z + 1 ≤ 2 * z := by omega
    calc
      x ≤ (z + 1) ^ 4 := hx_lt_succ4.le
      _ ≤ (2 * z) ^ 4 := Nat.pow_le_pow_left hz1 4
      _ = 16 * z ^ 4 := by ring
      _ ≤ 16 * (64 * k ^ 6) := Nat.mul_le_mul_left 16 hz4_le
      _ = 1024 * k ^ 6 := by ring
      _ ≤ k ^ 4 * k ^ 6 := Nat.mul_le_mul_right (k ^ 6) h1024
      _ = k ^ 10 := by ring
  have hlog_le_10 : Real.log (x : ℝ) ≤ 10 * Real.log (k : ℝ) := by
    have h1 : Real.log (x : ℝ) ≤ Real.log ((k ^ 10 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx_le_k10)
    rw [Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  exact ⟨hm3z, hzlt, hz4, hlog_le_4z, hlog_le_10⟩

end HarmonicAndZBounds

section CongruenceCounting

private lemma card_Ioc_modEq_le_one {a R M r : ℕ} (hR : R ≤ M) :
    ((Finset.Ioc a (a + R)).filter (fun n => n ≡ r [MOD M])).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro n₁ hn₁ n₂ hn₂
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
  have hmod : n₁ ≡ n₂ [MOD M] := hn₁.2.trans hn₂.2.symm
  rcases le_total n₁ n₂ with hle | hle
  · have hdvd : M ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hlt : n₂ - n₁ < M := by omega
    have h0 : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : M ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hlt : n₁ - n₂ < M := by omega
    have h0 : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

private lemma card_Ioc_modEq_exact {a M r : ℕ} (hM : 0 < M) :
    ((Finset.Ioc a (a + M)).filter (fun n => n ≡ r [MOD M])).card = 1 := by
  apply le_antisymm (card_Ioc_modEq_le_one le_rfl)
  rw [Finset.one_le_card]
  let t := (r % M + M - (a + 1) % M) % M
  refine ⟨a + 1 + t, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioc]
  have ht : t < M := Nat.mod_lt _ hM
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  change (a + 1 + t) % M = r % M
  have ha1 : (a + 1) % M < M := Nat.mod_lt _ hM
  have hr : r % M < M := Nat.mod_lt _ hM
  have h1 : (a + 1 + t) % M = ((a + 1) % M + (r % M + M - (a + 1) % M)) % M := by
    dsimp only [t]
    rw [Nat.add_mod, Nat.mod_mod]
    symm
    rw [Nat.add_mod, Nat.mod_mod]
  have hsum : (a + 1) % M + (r % M + M - (a + 1) % M) = r % M + M := by omega
  rw [h1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma card_Ioc_mul_modEq {a M r : ℕ} (hM : 0 < M) (K : ℕ) :
    ((Finset.Ioc a (a + M * K)).filter (fun n => n ≡ r [MOD M])).card = K := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hsplit : Finset.Ioc a (a + M * (K + 1)) =
        Finset.Ioc a (a + M * K) ∪ Finset.Ioc (a + M * K) (a + M * K + M) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_union]
      have : a + M * (K + 1) = a + M * K + M := by ring
      omega
    have hdisj : Disjoint (Finset.Ioc a (a + M * K)) (Finset.Ioc (a + M * K) (a + M * K + M)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Ioc] at h1 h2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [ih, card_Ioc_modEq_exact hM]

private lemma abs_card_Ioc_modEq_sub_div_le_one {x M r : ℕ} (hM : 0 < M) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card : ℝ) - (x : ℝ) / (M : ℝ)| ≤ 1 := by
  set K := x / M
  set R := x % M
  have hdiv : M * K + R = x := Nat.div_add_mod x M
  have hR : R < M := Nat.mod_lt x hM
  have hsplit : Finset.Ioc x (2 * x) =
      Finset.Ioc x (x + M * K) ∪ Finset.Ioc (x + M * K) (x + M * K + R) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc x (x + M * K)) (Finset.Ioc (x + M * K) (x + M * K + R)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  have hcard_eq : ((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card =
      K + ((Finset.Ioc (x + M * K) (x + M * K + R)).filter (fun n => n ≡ r [MOD M])).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [card_Ioc_mul_modEq hM K]
  have hrem_le : ((Finset.Ioc (x + M * K) (x + M * K + R)).filter (fun n => n ≡ r [MOD M])).card ≤ 1 :=
    card_Ioc_modEq_le_one hR.le
  have hcard_lo : (K : ℝ) ≤ (((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card : ℝ) := by
    rw [hcard_eq]
    push_cast
    linarith
  have hcard_hi : (((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card : ℝ) ≤ (K : ℝ) + 1 := by
    rw [hcard_eq]
    push_cast
    have : (((Finset.Ioc (x + M * K) (x + M * K + R)).filter (fun n => n ≡ r [MOD M])).card : ℝ) ≤ 1 := by
      exact_mod_cast hrem_le
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_real : (M : ℝ) * (K : ℝ) + (R : ℝ) = (x : ℝ) := by exact_mod_cast hdiv
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hR_lt : (R : ℝ) < (M : ℝ) := by exact_mod_cast hR
  have hfrac_lo : (K : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    linarith
  have hfrac_hi : (x : ℝ) / (M : ℝ) ≤ (K : ℝ) + 1 := by
    rw [div_le_iff₀ hMpos]
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma abs_card_Ioc_ap_dvd_sub_le_one {x m a L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hcop : Nat.Coprime L m) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ a [MOD m] ∧ L ∣ n)).card : ℝ) -
      (x : ℝ) / ((m : ℝ) * (L : ℝ))| ≤ 1 := by
  let c := Nat.chineseRemainder hcop.symm a 0
  have hc_m : c.1 ≡ a [MOD m] := c.2.1
  have hc_L : c.1 ≡ 0 [MOD L] := c.2.2
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ a [MOD m] ∧ L ∣ n) =
      (Finset.Ioc x (2 * x)).filter (fun n => n ≡ c.1 [MOD m * L]) := by
    refine Finset.filter_congr fun n _ => ?_
    rw [← Nat.modEq_zero_iff_dvd]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop.symm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hc_m.symm, h2.trans hc_L.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h1.trans hc_m, h2.trans hc_L⟩⟩
  rw [hfilt]
  simpa [Nat.cast_mul] using
    (abs_card_Ioc_modEq_sub_div_le_one (x := x) (M := m * L) (r := c.1) (Nat.mul_pos hm hL))

end CongruenceCounting

section SelbergSieve

private def selbergD (z m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d m)

private noncomputable def selbergG (z m : ℕ) : ℝ :=
  ∑ e ∈ selbergD z m, (1 : ℝ) / (e.totient : ℝ)

private noncomputable def selbergLam (z m d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (selbergG z m * (d.totient : ℝ)) *
    ∑ e ∈ (selbergD z m).filter (fun e => d * e ≤ z ∧ Nat.Coprime e d), (1 : ℝ) / (e.totient : ℝ)

private lemma one_mem_selbergD {z m : ℕ} (hz : 1 ≤ z) : 1 ∈ selbergD z m := by
  simp [selbergD, hz]

private lemma selbergG_pos {z m : ℕ} (hz : 1 ≤ z) : 0 < selbergG z m := by
  have h1 : (1 : ℝ) ≤ selbergG z m := by
    calc
      (1 : ℝ) = (1 : ℝ) / ((1 : ℕ).totient : ℝ) := by simp
      _ ≤ ∑ e ∈ selbergD z m, (1 : ℝ) / (e.totient : ℝ) :=
        Finset.single_le_sum (f := fun e : ℕ => (1 : ℝ) / (e.totient : ℝ))
          (fun e _ => by positivity) (one_mem_selbergD hz)
  linarith

private lemma dvd_mem_selbergD {z m d r : ℕ} (hd : d ∈ selbergD z m) (hr : r ∣ d) :
    r ∈ selbergD z m := by
  simp only [selbergD, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr (by omega)
  have hrle : r ≤ d := Nat.le_of_dvd (by omega) hr
  exact ⟨⟨hrpos, hrle.trans hd.1.2⟩, hd.2.1.squarefree_of_dvd hr, hd.2.2.coprime_dvd_left hr⟩

private lemma mul_mem_selbergD {z m d e : ℕ} (hd : d ∈ selbergD z m) (he : e ∈ selbergD z m)
    (hle : d * e ≤ z) (hcop : Nat.Coprime d e) : d * e ∈ selbergD z m := by
  simp only [selbergD, Finset.mem_filter, Finset.mem_Icc] at hd he ⊢
  refine ⟨⟨Nat.mul_pos hd.1.1 he.1.1, hle⟩, ?_, hd.2.2.mul_left he.2.2⟩
  rw [Nat.squarefree_mul hcop]
  exact ⟨hd.2.1, he.2.1⟩

private lemma selbergLam_one {z m : ℕ} (hz : 1 ≤ z) : selbergLam z m 1 = 1 := by
  unfold selbergLam
  have hfilt : (selbergD z m).filter (fun e => 1 * e ≤ z ∧ Nat.Coprime e 1) = selbergD z m := by
    refine Finset.filter_true_of_mem fun e he => ?_
    simp only [selbergD, Finset.mem_filter, Finset.mem_Icc] at he
    exact ⟨by omega, Nat.coprime_one_right e⟩
  rw [hfilt]
  rw [show (∑ e ∈ selbergD z m, (1 : ℝ) / (e.totient : ℝ)) = selbergG z m from rfl]
  have hG : selbergG z m ≠ 0 := (selbergG_pos hz).ne'
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, Nat.totient_one,
    mul_one]
  field_simp [hG]

private lemma abs_selbergLam_le_one {z m d : ℕ} (hz : 1 ≤ z) (hd : d ∈ selbergD z m) :
    |selbergLam z m d| ≤ 1 := by
  have hd' := hd
  simp only [selbergD, Finset.mem_filter, Finset.mem_Icc] at hd'
  set E := (selbergD z m).filter (fun e => d * e ≤ z ∧ Nat.Coprime e d)
  have hGpos : 0 < selbergG z m := selbergG_pos hz
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd'.1.1
  have hsum_nonneg : 0 ≤ ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ) :=
    Finset.sum_nonneg fun e _ => by positivity
  have habs : |selbergLam z m d| =
      |(ArithmeticFunction.moebius d : ℝ)| *
        (((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m) := by
    unfold selbergLam
    have hrew : (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (selbergG z m * (d.totient : ℝ)) *
        ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ) =
        (ArithmeticFunction.moebius d : ℝ) *
          (((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m) := by
      ring
    have hnonneg : 0 ≤ ((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m :=
      div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg d) htot_pos.le) hsum_nonneg) hGpos.le
    rw [hrew, abs_mul, abs_of_nonneg hnonneg]
  have hbound : (d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ) ≤ selbergG z m := by
    rw [div_totient_eq_sum_inv_totient hd'.2.1]
    rw [Finset.sum_mul]
    have hprod_sum : ∑ r ∈ d.divisors, (1 : ℝ) / (r.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ) =
        ∑ p ∈ d.divisors ×ˢ E, (1 : ℝ) / (((p.1 * p.2).totient : ℕ) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [E, Finset.mem_filter] at he
      have hcop : Nat.Coprime r e :=
        he.2.2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hr)
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    rw [hprod_sum]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ E : Finset (ℕ × ℕ)) := by
      rintro ⟨r₁, e₁⟩ h₁ ⟨r₂, e₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, E, Finset.mem_filter] at h₁ h₂
      have hcop12 : Nat.Coprime r₁ e₂ := h₂.2.2.2.symm.coprime_dvd_left h₁.1.1
      have hcop21 : Nat.Coprime r₂ e₁ := h₁.2.2.2.symm.coprime_dvd_left h₂.1.1
      dsimp only at heq
      have hdvd12 : r₁ ∣ r₂ := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right r₁ e₁)
      have hdvd21 : r₂ ∣ r₁ := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right r₂ e₂)
      have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hdvd12 hdvd21
      have hr1_ne : r₁ ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at h₁
        exact h₁.1.2 h₁.1.1
      have he_eq : e₁ = e₂ := mul_left_cancel₀ hr1_ne (by simpa [hr_eq] using heq)
      exact Prod.ext hr_eq he_eq
    have hsub' : (d.divisors ×ˢ E).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ selbergD z m := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨⟨r, e⟩, hre, rfl⟩ := hk
      simp only [Finset.mem_product, Nat.mem_divisors, E, Finset.mem_filter] at hre
      have hrD : r ∈ selbergD z m := dvd_mem_selbergD hd hre.1.1
      have hrle : r ≤ d := Nat.le_of_dvd hd'.1.1 hre.1.1
      have hle : r * e ≤ z := (Nat.mul_le_mul_right e hrle).trans hre.2.2.1
      have hcop : Nat.Coprime r e := hre.2.2.2.symm.coprime_dvd_left hre.1.1
      exact mul_mem_selbergD hrD hre.2.1 hle hcop
    calc
      ∑ p ∈ d.divisors ×ˢ E, (1 : ℝ) / (((p.1 * p.2).totient : ℕ) : ℝ)
          = ∑ k ∈ (d.divisors ×ˢ E).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (k.totient : ℝ) := by
            rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ k ∈ selbergD z m, (1 : ℝ) / (k.totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub' fun k _ _ => by positivity
  rw [habs]
  have hquot_le : ((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m ≤ 1 := by
    rw [div_le_one hGpos]
    exact hbound
  have hquot_nonneg : 0 ≤ ((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m := by
    positivity
  calc
    |(ArithmeticFunction.moebius d : ℝ)| *
        (((d : ℝ) / (d.totient : ℝ) * ∑ e ∈ E, (1 : ℝ) / (e.totient : ℝ)) / selbergG z m)
        ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one d) hquot_le hquot_nonneg zero_le_one
    _ = 1 := one_mul 1

private lemma sum_moebius_divisors_dvd_of_squarefree {k r : ℕ} (hk : Squarefree k) (hr : r ∣ k) :
    ∑ d ∈ k.divisors.filter (r ∣ ·), (ArithmeticFunction.moebius d : ℝ) =
      if k = r then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have hk0 : k ≠ 0 := hk.ne_zero
  obtain ⟨t, hkt⟩ := hr
  have ht0 : t ≠ 0 := fun h => hk0 (by simp [hkt, h])
  have hr0 : r ≠ 0 := fun h => hk0 (by simp [hkt, h])
  have hcop : Nat.Coprime r t := by
    rw [hkt, Nat.squarefree_mul_iff] at hk
    exact hk.1
  have hbij : ∑ d ∈ k.divisors.filter (r ∣ ·), (ArithmeticFunction.moebius d : ℝ) =
      ∑ s ∈ t.divisors, (ArithmeticFunction.moebius (r * s) : ℝ) := by
    symm
    refine Finset.sum_nbij (r * ·) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Nat.mem_divisors] at hs
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hkt ▸ mul_dvd_mul_left r hs.1, hk0⟩, dvd_mul_right r s⟩
    · intro s₁ _ s₂ _ h
      exact mul_left_cancel₀ hr0 h
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨s, rfl⟩ := hd.2
      refine ⟨s, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, ht0⟩), rfl⟩
      rw [hkt] at hd
      exact (mul_dvd_mul_iff_left hr0).mp hd.1.1
    · intro s _
      rfl
  rw [hbij]
  have hmul : ∑ s ∈ t.divisors, (ArithmeticFunction.moebius (r * s) : ℝ) =
      (ArithmeticFunction.moebius r : ℝ) * ∑ s ∈ t.divisors, (ArithmeticFunction.moebius s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hcop_rs : Nat.Coprime r s := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hs)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rs]
    push_cast
    rfl
  rw [hmul]
  have hmob : ∑ s ∈ t.divisors, (ArithmeticFunction.moebius s : ℝ) = if t = 1 then 1 else 0 := by
    have hZ : ∑ s ∈ t.divisors, ArithmeticFunction.moebius s = if t = 1 then 1 else 0 := by
      have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f t) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      rw [← h1]
      rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs0 : t / s ≠ 0 := by
        have hsdvd : s ∣ t := Nat.dvd_of_mem_divisors hs
        have hle : s ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hsdvd
        exact Nat.ne_of_gt (Nat.div_pos hle (Nat.pos_of_dvd_of_pos hsdvd (Nat.pos_of_ne_zero ht0)))
      simp [ArithmeticFunction.zeta_apply, hs0]
    have hR : (∑ s ∈ t.divisors, (ArithmeticFunction.moebius s : ℝ)) =
        ((∑ s ∈ t.divisors, ArithmeticFunction.moebius s : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hR, hZ]
    split_ifs <;> simp
  rw [hmob]
  have hiff : t = 1 ↔ k = r := by
    constructor
    · intro h
      rw [hkt, h, mul_one]
    · intro h
      have : r * t = r * 1 := by rw [← hkt, h, mul_one]
      exact mul_left_cancel₀ hr0 this
  by_cases hkr : k = r
  · rw [if_pos hkr, if_pos (hiff.mpr hkr), mul_one]
  · rw [if_neg hkr, if_neg (fun ht => hkr (hiff.mp ht)), mul_zero]

private lemma sum_selbergLam_div_dvd {z m r : ℕ} (hz : 1 ≤ z) (hr : r ∈ selbergD z m) :
    ∑ d ∈ (selbergD z m).filter (r ∣ ·), selbergLam z m d / (d : ℝ) =
      (ArithmeticFunction.moebius r : ℝ) / (selbergG z m * (r.totient : ℝ)) := by
  have hGpos : 0 < selbergG z m := selbergG_pos hz
  have hlhs : ∑ d ∈ (selbergD z m).filter (r ∣ ·), selbergLam z m d / (d : ℝ) =
      (1 / selbergG z m) * ∑ d ∈ (selbergD z m).filter (r ∣ ·),
        ∑ e ∈ (selbergD z m).filter (fun e => d * e ≤ z ∧ Nat.Coprime e d),
          (ArithmeticFunction.moebius d : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, selbergD, Finset.mem_Icc] at hd
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    unfold selbergLam
    rw [mul_div_right_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp [hd_ne]
  rw [hlhs]
  set A := ((selbergD z m).filter (r ∣ ·)).sigma
    (fun d => (selbergD z m).filter (fun e => d * e ≤ z ∧ Nat.Coprime e d))
  set B := ((selbergD z m).filter (r ∣ ·)).sigma
    (fun k => k.divisors.filter (r ∣ ·))
  have hsigmaA : ∑ d ∈ (selbergD z m).filter (r ∣ ·),
      ∑ e ∈ (selbergD z m).filter (fun e => d * e ≤ z ∧ Nat.Coprime e d),
        (ArithmeticFunction.moebius d : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)) =
      ∑ p ∈ A, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1.totient : ℝ) * (p.2.totient : ℝ)) := by
    rw [Finset.sum_sigma]
  have hsigmaB : ∑ p ∈ B, (ArithmeticFunction.moebius p.2 : ℝ) / (p.1.totient : ℝ) =
      ∑ k ∈ (selbergD z m).filter (r ∣ ·),
        (1 / (k.totient : ℝ)) * ∑ d ∈ k.divisors.filter (r ∣ ·), (ArithmeticFunction.moebius d : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hbij : ∑ p ∈ A, (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1.totient : ℝ) * (p.2.totient : ℝ)) =
      ∑ q ∈ B, (ArithmeticFunction.moebius q.2 : ℝ) / (q.1.totient : ℝ) := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, e⟩ hde
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hde
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      have hdeD : d * e ∈ selbergD z m := mul_mem_selbergD hde.1.1 hde.2.1 hde.2.2.1 hde.2.2.2.symm
      have hde0 : d * e ≠ 0 := by
        simp only [selbergD, Finset.mem_filter, Finset.mem_Icc] at hdeD
        omega
      exact ⟨⟨hdeD, dvd_mul_of_dvd_left hde.1.2 e⟩, ⟨⟨dvd_mul_right d e, hde0⟩, hde.1.2⟩⟩
    · rintro ⟨k, d⟩ hkd
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hkd
      simp only [A, Finset.mem_sigma, Finset.mem_filter]
      have hdD : d ∈ selbergD z m := dvd_mem_selbergD hkd.1.1 hkd.2.1.1
      have hqD : k / d ∈ selbergD z m := dvd_mem_selbergD hkd.1.1 (Nat.div_dvd_of_dvd hkd.2.1.1)
      have hmul_eq : d * (k / d) = k := Nat.mul_div_cancel' hkd.2.1.1
      have hk_sq : Squarefree k := (Finset.mem_filter.mp hkd.1.1).2.1
      have hk_le : k ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkd.1.1).1).2
      have hcop : Nat.Coprime (k / d) d := by
        rw [← hmul_eq, Nat.squarefree_mul_iff] at hk_sq
        exact hk_sq.1.symm
      exact ⟨⟨hdD, hkd.2.2⟩, ⟨hqD, hmul_eq.le.trans hk_le, hcop⟩⟩
    · rintro ⟨d, e⟩ hde
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hde
      have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hde.1.1).1).1
      simp only [Nat.mul_div_cancel_left e hdpos]
    · rintro ⟨k, d⟩ hkd
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hkd
      simp only [Nat.mul_div_cancel' hkd.2.1.1]
    · rintro ⟨d, e⟩ hde
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hde
      dsimp only
      rw [Nat.totient_mul hde.2.2.2.symm, Nat.cast_mul]
  rw [hsigmaA, hbij, hsigmaB]
  have hcollapse : ∑ k ∈ (selbergD z m).filter (r ∣ ·),
      (1 / (k.totient : ℝ)) * ∑ d ∈ k.divisors.filter (r ∣ ·), (ArithmeticFunction.moebius d : ℝ) =
      (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) := by
    have hcongr : ∑ k ∈ (selbergD z m).filter (r ∣ ·),
        (1 / (k.totient : ℝ)) * ∑ d ∈ k.divisors.filter (r ∣ ·), (ArithmeticFunction.moebius d : ℝ) =
        ∑ k ∈ (selbergD z m).filter (r ∣ ·),
          if k = r then (ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter] at hk
      have hk_sq : Squarefree k := (Finset.mem_filter.mp hk.1).2.1
      rw [sum_moebius_divisors_dvd_of_squarefree hk_sq hk.2]
      split_ifs with hkr
      · subst hkr
        ring
      · ring
    rw [hcongr, Finset.sum_ite_eq']
    have hr_mem : r ∈ (selbergD z m).filter (r ∣ ·) := Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
    rw [if_pos hr_mem]
  rw [hcollapse]
  ring

private lemma selberg_main_term {z m : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m,
      selbergLam z m d₁ * selbergLam z m d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      1 / selbergG z m := by
  have hstep1 : ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m,
      selbergLam z m d₁ * selbergLam z m d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m, ∑ r ∈ selbergD z m,
        if r ∣ d₁ ∧ r ∣ d₂ then
          (r.totient : ℝ) * (selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd1_pos hd2_pos
    have hg_mul : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hinv_lcm : (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
      have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
      have hl_ne : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
      rw [div_eq_div_iff hl_ne (mul_ne_zero hd1_ne hd2_ne), one_mul]
      linarith
    have htot_sum : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ r ∈ (selbergD z m).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), (r.totient : ℝ) := by
      have hdiv_eq : (Nat.gcd d₁ d₂).divisors =
          (selbergD z m).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
        ext r
        simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨dvd_mem_selbergD hd₁ h1, h1, h2⟩,
          fun ⟨_, h1, h2⟩ => ⟨⟨h1, h2⟩, hg_pos.ne'⟩⟩
      rw [← hdiv_eq]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
    rw [← Finset.sum_filter]
    have hcoeff : selbergLam z m d₁ * selbergLam z m d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        (Nat.gcd d₁ d₂ : ℝ) * ((selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))) := by
      calc
        selbergLam z m d₁ * selbergLam z m d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
            = (selbergLam z m d₁ * selbergLam z m d₂) * ((1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by ring
        _ = (selbergLam z m d₁ * selbergLam z m d₂) * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
              rw [hinv_lcm]
        _ = (Nat.gcd d₁ d₂ : ℝ) * ((selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))) := by ring
    rw [hcoeff, htot_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hstep1]
  have hswap : ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m, ∑ r ∈ selbergD z m,
      (if r ∣ d₁ ∧ r ∣ d₂ then
        (r.totient : ℝ) * (selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))
      else 0) =
      ∑ r ∈ selbergD z m, (r.totient : ℝ) *
        (∑ d ∈ (selbergD z m).filter (r ∣ ·), selbergLam z m d / (d : ℝ)) ^ 2 := by
    calc
      ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m, ∑ r ∈ selbergD z m,
          (if r ∣ d₁ ∧ r ∣ d₂ then
            (r.totient : ℝ) * (selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))
          else 0)
          = ∑ d₁ ∈ selbergD z m, ∑ r ∈ selbergD z m, ∑ d₂ ∈ selbergD z m,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))
              else 0) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ r ∈ selbergD z m, ∑ d₁ ∈ selbergD z m, ∑ d₂ ∈ selbergD z m,
            (if r ∣ d₁ ∧ r ∣ d₂ then
              (r.totient : ℝ) * (selbergLam z m d₁ / (d₁ : ℝ)) * (selbergLam z m d₂ / (d₂ : ℝ))
            else 0) := Finset.sum_comm
      _ = ∑ r ∈ selbergD z m, (r.totient : ℝ) *
            (∑ d ∈ (selbergD z m).filter (r ∣ ·), selbergLam z m d / (d : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : r ∣ d₁
            · rw [if_pos h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : r ∣ d₂
              · simp [h1, h2, mul_assoc]
              · simp [h1, h2]
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hswap]
  have hGne : selbergG z m ≠ 0 := (selbergG_pos hz).ne'
  have heval : ∑ r ∈ selbergD z m, (r.totient : ℝ) *
      (∑ d ∈ (selbergD z m).filter (r ∣ ·), selbergLam z m d / (d : ℝ)) ^ 2 =
      (1 / selbergG z m ^ 2) * ∑ r ∈ selbergD z m, (1 : ℝ) / (r.totient : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [sum_selbergLam_div_dvd hz hr]
    have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.1
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have htot_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    rw [div_pow, moebius_sq_of_squarefree hr_sq]
    field_simp [hGne, htot_ne]
  rw [heval]
  change (1 / selbergG z m ^ 2) * selbergG z m = 1 / selbergG z m
  field_simp [hGne]

private lemma selbergG_ge {m z : ℕ} (hm : 3 ≤ m) (hzm : m ≤ z) :
    ((m.totient : ℝ) / (m : ℝ)) * Real.log ((z / m : ℕ) : ℝ) ≤ selbergG z m := by
  have h1 := sum_inv_coprime_ge hm hzm
  set K := (Finset.Icc 1 z).filter (fun k => Nat.Coprime k m)
  have hmaps : ∀ k ∈ K, rad k ∈ selbergD z m := by
    intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [selbergD, Finset.mem_filter, Finset.mem_Icc]
    have hle : rad k ≤ k := Nat.le_of_dvd hk.1.1 (rad_dvd k)
    exact ⟨⟨rad_pos k, hle.trans hk.1.2⟩, squarefree_rad k, hk.2.coprime_dvd_left (rad_dvd k)⟩
  have h2 : ∑ k ∈ K, (1 : ℝ) / (k : ℝ) ≤ selbergG z m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun e he => ?_
    have he_sq : Squarefree e := (Finset.mem_filter.mp he).2.1
    have hsub : K.filter (fun k => rad k = e) ⊆ (Finset.Icc 1 z).filter (fun k => rad k = e) := by
      intro k hk
      simp only [K, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_of_rad_eq_le he_sq)
  exact h1.trans h2

end SelbergSieve

section MainTheorems

theorem dyadic_primes_ap_le :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ (m a x : ℕ), 3 ≤ m → Nat.Coprime a m →
      max (m ^ 12) 1000 ≤ x →
      (((Finset.Ioc x (2 * x)).filter (fun q => q.Prime ∧ q ≡ a [MOD m])).card : ℝ) ≤
        C_s * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) := by
  refine ⟨14, by norm_num, ?_⟩
  intro m a x hm _ha hx
  set z := Nat.sqrt (Nat.sqrt x)
  obtain ⟨hm3z, hzlt, hz4, hlog_le_4z, hlog_le_10⟩ := z_bounds hm hx
  have hzm : m ≤ z := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ z := hm3z
  have hz1 : 1 ≤ z := by omega
  have hx1000 : 1000 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  set D := selbergD z m
  set G := selbergG z m
  set lam := selbergLam z m
  set S := (Finset.Ioc x (2 * x)).filter (fun n => n ≡ a [MOD m])
  set P := (Finset.Ioc x (2 * x)).filter (fun q => q.Prime ∧ q ≡ a [MOD m])
  have hP_le_S : (P.card : ℝ) ≤ ∑ n ∈ S, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 := by
    have hP_sub : P ⊆ S := by
      intro q hq
      simp only [P, S, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.2⟩
    have hP_one : (P.card : ℝ) = ∑ q ∈ P, (∑ d ∈ D.filter (· ∣ q), lam d) ^ 2 := by
      rw [← mul_one (P.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hfilt : D.filter (· ∣ q) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdvd⟩
          rcases hq.2.1.eq_one_or_self_of_dvd d hdvd with rfl | hdq
          · rfl
          · have hle : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).2
            omega
        · rintro rfl
          exact ⟨one_mem_selbergD hz1, one_dvd q⟩
      rw [hfilt, Finset.sum_singleton]
      dsimp only [lam]
      rw [selbergLam_one hz1]
      norm_num
    rw [hP_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun n _ _ => sq_nonneg _
  have hexpand : ∑ n ∈ S, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    calc
      ∑ n ∈ S, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2
          = ∑ n ∈ S, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : d₁ ∣ n
            · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : d₂ ∣ n
              · simp [h1, h2]
              · simp [h1, h2]
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ d₁ ∈ D, ∑ n ∈ S, ∑ d₂ ∈ D,
            if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ n ∈ S,
            if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            have hcongr : ∑ n ∈ S, (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) =
                ∑ n ∈ S.filter (fun n => Nat.lcm d₁ d₂ ∣ n), lam d₁ * lam d₂ := by
              symm
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_
              simp [Nat.lcm_dvd_iff]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
      (x : ℝ) / ((m : ℝ) * G) + (z : ℝ) ^ 2 := by
    have hdecomp : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
        ((x : ℝ) / (m : ℝ)) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    rw [hdecomp, selberg_main_term hz1]
    have hmain_eq : (x : ℝ) / (m : ℝ) * (1 / G) = (x : ℝ) / ((m : ℝ) * G) := by ring
    rw [hmain_eq]
    have herr : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
          (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) ≤ (z : ℝ) ^ 2 := by
      have hle_ones : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) ≤
          ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
        have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
        have hcop1 : Nat.Coprime d₁ m := (Finset.mem_filter.mp hd₁).2.2
        have hcop2 : Nat.Coprime d₂ m := (Finset.mem_filter.mp hd₂).2.2
        have hcopL : Nat.Coprime (Nat.lcm d₁ d₂) m :=
          (hcop1.mul_left hcop2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        have hfilt_eq : S.filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
            (Finset.Ioc x (2 * x)).filter (fun n => n ≡ a [MOD m] ∧ Nat.lcm d₁ d₂ ∣ n) := by
          ext n
          simp [S, and_assoc]
        have habs_cnt : |((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| ≤ 1 := by
          rw [hfilt_eq]
          exact abs_card_Ioc_ap_dvd_sub_le_one (by omega) (Nat.lcm_pos hd1_pos hd2_pos) hcopL
        have hlam1 : |lam d₁| ≤ 1 := abs_selbergLam_le_one hz1 hd₁
        have hlam2 : |lam d₂| ≤ 1 := abs_selbergLam_le_one hz1 hd₂
        calc
          lam d₁ * lam d₂ * (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)))
              ≤ |lam d₁ * lam d₂ * (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                  (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)))| := le_abs_self _
          _ = |lam d₁| * |lam d₂| * |((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| := by
                rw [abs_mul, abs_mul]
          _ ≤ 1 * 1 * 1 := by
                refine mul_le_mul (mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one)
                  habs_cnt (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hcardD : D.card ≤ z := by
        calc
          D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = z := by simp
      calc
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            (((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (x : ℝ) / ((m : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)))
            ≤ ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (1 : ℝ) := hle_ones
        _ = (D.card : ℝ) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, sq]
        _ ≤ (z : ℝ) ^ 2 := by
              have : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcardD
              nlinarith
    linarith
  have hG_lb : ((m.totient : ℝ) * Real.log (x : ℝ)) / (10 * (m : ℝ)) ≤ G := by
    have h1 := selbergG_ge hm hzm
    calc
      ((m.totient : ℝ) * Real.log (x : ℝ)) / (10 * (m : ℝ))
          = ((m.totient : ℝ) / (m : ℝ)) * (Real.log (x : ℝ) / 10) := by ring
      _ ≤ ((m.totient : ℝ) / (m : ℝ)) * Real.log ((z / m : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
      _ ≤ G := h1
  have hmain_bound : (x : ℝ) / ((m : ℝ) * G) ≤
      10 * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) := by
    have hGpos : 0 < G := selbergG_pos hz1
    have hden_pos : 0 < (m.totient : ℝ) * Real.log (x : ℝ) := mul_pos htot_pos hlogx_pos
    rw [div_le_div_iff₀ (mul_pos hm_pos hGpos) hden_pos]
    have hmG : ((m.totient : ℝ) * Real.log (x : ℝ)) / 10 ≤ (m : ℝ) * G := by
      have := mul_le_mul_of_nonneg_left hG_lb hm_pos.le
      have hsimp : (m : ℝ) * (((m.totient : ℝ) * Real.log (x : ℝ)) / (10 * (m : ℝ))) =
          ((m.totient : ℝ) * Real.log (x : ℝ)) / 10 := by
        field_simp [hm_pos.ne']
      linarith
    have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith
  have herr_bound : (z : ℝ) ^ 2 ≤ 4 * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) := by
    have hden_pos : 0 < (m.totient : ℝ) * Real.log (x : ℝ) := mul_pos htot_pos hlogx_pos
    rw [le_div_iff₀ hden_pos]
    have htot_le_m : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have hm_le_z : (m : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzm
    have hz4_real : (z : ℝ) ^ 4 ≤ (x : ℝ) := by exact_mod_cast hz4
    have hz_nonneg : (0 : ℝ) ≤ (z : ℝ) := by positivity
    calc
      (z : ℝ) ^ 2 * ((m.totient : ℝ) * Real.log (x : ℝ))
          ≤ (z : ℝ) ^ 2 * ((z : ℝ) * (4 * (z : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul (htot_le_m.trans hm_le_z) hlog_le_4z hlogx_pos.le hz_nonneg
      _ = 4 * (z : ℝ) ^ 4 := by ring
      _ ≤ 4 * (x : ℝ) := by linarith
  calc
    (P.card : ℝ) ≤ ∑ n ∈ S, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 := hP_le_S
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := hexpand
    _ ≤ (x : ℝ) / ((m : ℝ) * G) + (z : ℝ) ^ 2 := hsplit
    _ ≤ 10 * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) +
          4 * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) := add_le_add hmain_bound herr_bound
    _ = 14 * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ)) := by ring

private lemma Ioc_subset_dyadic_biUnion (Y₁ : ℕ) (N : ℕ) :
    Finset.Ioc Y₁ (2 ^ N * Y₁) ⊆
      (Finset.range N).biUnion (fun j => Finset.Ioc (2 ^ j * Y₁) (2 ^ (j + 1) * Y₁)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    intro q hq
    simp only [Finset.mem_Ioc] at hq
    by_cases hle : q ≤ 2 ^ N * Y₁
    · have hmem := ih (Finset.mem_Ioc.mpr ⟨hq.1, hle⟩)
      rw [Finset.mem_biUnion] at hmem ⊢
      obtain ⟨j, hj, hqj⟩ := hmem
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hqj⟩
    · rw [Finset.mem_biUnion]
      refine ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), ?_⟩
      exact Finset.mem_Ioc.mpr ⟨by omega, hq.2⟩

theorem sum_inv_prime_ap_le :
    ∃ C_ap : ℝ, 0 < C_ap ∧ ∀ (m a Y₁ Y₂ : ℕ), 3 ≤ m → Nat.Coprime a m →
      max (m ^ 12) 1000 ≤ Y₁ → Y₁ ≤ Y₂ →
      ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        C_ap * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1) / (m.totient : ℝ) := by
  obtain ⟨C_s, hCs_pos, hCs⟩ := dyadic_primes_ap_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨C_s / Real.log 2, div_pos hCs_pos hlog2_pos, ?_⟩
  intro m a Y₁ Y₂ hm ha hY₁ hY₁₂
  have hY1_1000 : 1000 ≤ Y₁ := le_trans (le_max_right _ _) hY₁
  have hY1_pos : 0 < Y₁ := by omega
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  set J := Nat.log 2 (Y₂ / Y₁)
  have hq_pos : 1 ≤ Y₂ / Y₁ := Nat.div_pos hY₁₂ hY1_pos
  have h2J_le : 2 ^ J * Y₁ ≤ Y₂ := by
    have h1 : 2 ^ J ≤ Y₂ / Y₁ := Nat.pow_log_le_self 2 (by omega)
    calc
      2 ^ J * Y₁ ≤ (Y₂ / Y₁) * Y₁ := Nat.mul_le_mul_right Y₁ h1
      _ ≤ Y₂ := Nat.div_mul_le_self Y₂ Y₁
  have hY2_le : Y₂ ≤ 2 ^ (J + 1) * Y₁ := by
    have h1 : Y₂ / Y₁ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Y₂ / Y₁)
    have h2 : Y₂ < Y₁ * (Y₂ / Y₁ + 1) := Nat.lt_mul_div_succ Y₂ hY1_pos
    have h3 : Y₂ / Y₁ + 1 ≤ 2 ^ (J + 1) := h1
    calc
      Y₂ ≤ Y₁ * (Y₂ / Y₁ + 1) := h2.le
      _ ≤ Y₁ * 2 ^ (J + 1) := Nat.mul_le_mul_left Y₁ h3
      _ = 2 ^ (J + 1) * Y₁ := mul_comm _ _
  have hcover : (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]) ⊆
      (Finset.range (J + 1)).biUnion
        (fun j => (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m])) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hq_mem : q ∈ Finset.Ioc Y₁ (2 ^ (J + 1) * Y₁) := by
      rw [Finset.mem_Ioc] at hq ⊢
      exact ⟨hq.1.1, hq.1.2.trans hY2_le⟩
    have hmem := Ioc_subset_dyadic_biUnion Y₁ (J + 1) hq_mem
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨j, hj, hqj⟩ := hmem
    refine ⟨j, hj, Finset.mem_filter.mpr ⟨?_, hq.2⟩⟩
    have hpow : 2 ^ (j + 1) * Y₁ = 2 * (2 ^ j * Y₁) := by ring
    rwa [hpow] at hqj
  have hdisj : Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ)
      (fun j => (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m])) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hqi hqj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 * (2 ^ i * Y₁) ≤ 2 ^ j * Y₁ := by
        calc
          2 * (2 ^ i * Y₁) = 2 ^ (i + 1) * Y₁ := by ring
          _ ≤ 2 ^ j * Y₁ := Nat.mul_le_mul_right Y₁ (Nat.pow_le_pow_right (by norm_num) hlt)
      omega
    · have hpow : 2 * (2 ^ j * Y₁) ≤ 2 ^ i * Y₁ := by
        calc
          2 * (2 ^ j * Y₁) = 2 ^ (j + 1) * Y₁ := by ring
          _ ≤ 2 ^ i * Y₁ := Nat.mul_le_mul_right Y₁ (Nat.pow_le_pow_right (by norm_num) hgt)
      omega
  have hsum_le_biUnion : ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ) ≤
      ∑ j ∈ Finset.range (J + 1),
        ∑ q ∈ (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m]),
          (1 : ℝ) / (q : ℝ) := by
    calc
      ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (Finset.range (J + 1)).biUnion
              (fun j => (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m])),
              (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ = ∑ j ∈ Finset.range (J + 1),
            ∑ q ∈ (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m]),
              (1 : ℝ) / (q : ℝ) :=
            Finset.sum_biUnion hdisj
  have hblock : ∀ j ∈ Finset.range (J + 1),
      ∑ q ∈ (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m]),
        (1 : ℝ) / (q : ℝ) ≤
      (C_s / (m.totient : ℝ)) * (1 / (Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2)) := by
    intro j _
    set x := 2 ^ j * Y₁
    have hx_ge : max (m ^ 12) 1000 ≤ x := by
      have h1 : Y₁ ≤ x := Nat.le_mul_of_pos_left Y₁ (Nat.pow_pos (by norm_num))
      exact hY₁.trans h1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : 0 < x := Nat.mul_pos (Nat.pow_pos (by norm_num)) hY1_pos
      exact_mod_cast this
    have hlogx_eq : Real.log (x : ℝ) = Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2 := by
      have h2j : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
      have hY1_ne : (Y₁ : ℝ) ≠ 0 := by exact_mod_cast hY1_pos.ne'
      simp only [x, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_mul (by positivity) hY1_ne, Real.log_pow]
      ring
    have hlogx_pos : 0 < Real.log (x : ℝ) := by
      have : 1000 ≤ x := le_trans (le_max_right _ _) hx_ge
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have h1 : ∑ q ∈ (Finset.Ioc x (2 * x)).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        (((Finset.Ioc x (2 * x)).filter (fun q => q.Prime ∧ q ≡ a [MOD m])).card : ℝ) / (x : ℝ) := by
      rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      exact one_div_le_one_div_of_le hx_pos (by exact_mod_cast hq.1.1.le)
    have h2 : (((Finset.Ioc x (2 * x)).filter (fun q => q.Prime ∧ q ≡ a [MOD m])).card : ℝ) / (x : ℝ) ≤
        (C_s * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ))) / (x : ℝ) :=
      div_le_div_of_nonneg_right (hCs m a x hm ha hx_ge) hx_pos.le
    have h3 : (C_s * (x : ℝ) / ((m.totient : ℝ) * Real.log (x : ℝ))) / (x : ℝ) =
        (C_s / (m.totient : ℝ)) * (1 / (Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2)) := by
      rw [← hlogx_eq]
      field_simp [hx_pos.ne', htot_pos.ne', hlogx_pos.ne']
    exact (h1.trans h2).trans_eq h3
  have hlogY1_ge_one : 1 ≤ Real.log (Y₁ : ℝ) := by
    have h1 : Real.exp 1 ≤ (Y₁ : ℝ) := by
      have hexp : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      have hY1_3 : (3 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast (by omega : 3 ≤ Y₁)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hsum_j : ∑ j ∈ Finset.range (J + 1), (1 : ℝ) / (Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2) ≤
      (1 / Real.log 2) * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1) := by
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (Real.log (Y₁ : ℝ) + ((0 : ℕ) : ℝ) * Real.log 2) ≤ 1 := by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (div_le_one (by linarith)).mpr hlogY1_ge_one
    have htail : ∑ k ∈ Finset.range J,
        (1 : ℝ) / (Real.log (Y₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
        (1 / Real.log 2) * (Real.log (Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2) -
          Real.log (Real.log (Y₁ : ℝ))) := by
      have htele : ∑ k ∈ Finset.range J,
          (Real.log (Real.log (Y₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) -
            Real.log (Real.log (Y₁ : ℝ) + (k : ℝ) * Real.log 2)) =
          Real.log (Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2) -
            Real.log (Real.log (Y₁ : ℝ)) := by
        have := Finset.sum_range_sub (fun k => Real.log (Real.log (Y₁ : ℝ) + (k : ℝ) * Real.log 2)) J
        simpa using this
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set u := Real.log (Y₁ : ℝ) + (k : ℝ) * Real.log 2
      set v := Real.log (Y₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2
      have hu_pos : 0 < u := by
        have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2_pos.le
        linarith
      have hv_eq : v = u + Real.log 2 := by
        dsimp [u, v]
        push_cast
        ring
      have hv_pos : 0 < v := by linarith
      have hlog_uv : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      rw [Real.log_div hu_pos.ne' hv_pos.ne'] at hlog_uv
      have hdiff : 1 - u / v = Real.log 2 / v := by
        rw [hv_eq]
        field_simp [hv_pos.ne']
        ring
      have hbound : Real.log 2 / v ≤ Real.log v - Real.log u := by linarith
      have hfinal : 1 / v ≤ (1 / Real.log 2) * (Real.log v - Real.log u) := by
        have := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)
        have hsimp : (1 / Real.log 2) * (Real.log 2 / v) = 1 / v := by
          field_simp [hlog2_pos.ne']
        linarith
      exact hfinal
    have hlog_J_le : Real.log (Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2) ≤
        Real.log (Real.log (Y₂ : ℝ)) := by
      have hinner : Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2 ≤ Real.log (Y₂ : ℝ) := by
        have h1 : Real.log ((2 ^ J * Y₁ : ℕ) : ℝ) ≤ Real.log (Y₂ : ℝ) := by
          refine Real.log_le_log ?_ (by exact_mod_cast h2J_le)
          have : 0 < 2 ^ J * Y₁ := Nat.mul_pos (Nat.pow_pos (by norm_num)) hY1_pos
          exact_mod_cast this
        have h2 : Real.log ((2 ^ J * Y₁ : ℕ) : ℝ) = Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2 := by
          have hY1_ne : (Y₁ : ℝ) ≠ 0 := by exact_mod_cast hY1_pos.ne'
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [Real.log_mul (by positivity) hY1_ne, Real.log_pow]
          ring
        linarith
      refine Real.log_le_log ?_ hinner
      have : 0 ≤ (J : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg J) hlog2_pos.le
      linarith
    have hone_le : 1 ≤ 1 / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      linarith
    have hstep : ∑ k ∈ Finset.range J,
        (1 : ℝ) / (Real.log (Y₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) +
        (1 : ℝ) / (Real.log (Y₁ : ℝ) + ((0 : ℕ) : ℝ) * Real.log 2) ≤
        (1 / Real.log 2) * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ))) + 1 := by
      have h1 : (1 / Real.log 2) * (Real.log (Real.log (Y₁ : ℝ) + (J : ℝ) * Real.log 2) -
          Real.log (Real.log (Y₁ : ℝ))) ≤
          (1 / Real.log 2) * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  calc
    ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ)
        ≤ ∑ j ∈ Finset.range (J + 1),
            ∑ q ∈ (Finset.Ioc (2 ^ j * Y₁) (2 * (2 ^ j * Y₁))).filter (fun q => q.Prime ∧ q ≡ a [MOD m]),
              (1 : ℝ) / (q : ℝ) := hsum_le_biUnion
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (C_s / (m.totient : ℝ)) * (1 / (Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2)) :=
          Finset.sum_le_sum hblock
    _ = (C_s / (m.totient : ℝ)) *
          ∑ j ∈ Finset.range (J + 1), (1 : ℝ) / (Real.log (Y₁ : ℝ) + (j : ℝ) * Real.log 2) := by
          rw [← Finset.mul_sum]
    _ ≤ (C_s / (m.totient : ℝ)) *
          ((1 / Real.log 2) * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = (C_s / Real.log 2) *
          (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1) / (m.totient : ℝ) := by
          ring

end MainTheorems

end Erdos697Sieve

/-
# Erdős Problem 697 (part ii): CRT, Parseval, and asymptotic assembly
-/

namespace Erdos697Main

open Filter Set Real Finset
open scoped Topology BigOperators

/- ## Section 1: Periodic natural density comparison -/

private lemma hasDensity_periodic {Q : ℕ} (hQ : 0 < Q) (R : ℕ → Prop) [DecidablePred R]
    (hper : ∀ n, R (n + Q) ↔ R n) :
    HasDensity {n : ℕ | R n} ((((Finset.range Q).filter R).card : ℝ) / (Q : ℝ)) := by
  let count := Nat.count R
  have hstep : ∀ n, count (n + Q) = count n + count Q := fun n => by
    simp [count, Nat.count_add', hper]
  have hblocks : ∀ q r, count (q * Q + r) = q * count Q + count r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, hstep, ih, Nat.succ_mul]
      ac_rfl
  have hdecomp : ∀ n, count n = n / Q * count Q + count (n % Q) := fun n => by
    simpa [Nat.div_add_mod, mul_comm] using hblocks (n / Q) (n % Q)
  have hfull := (tendsto_nat_floor_mul_div_atTop (a := (Q : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] at hfull
  have hrest := squeeze_zero (f := fun n => (count (n % Q) : ℝ) / n)
    (fun _ => by positivity) (fun n => by gcongr; exact Nat.count_le R)
    (tendsto_mod_div_atTop_nhds_zero_nat hQ)
  have hcard : ∀ n, ({k | R k} ∩ Iio n).ncard = count n := fun n => by
    unfold count
    rw [Nat.count_eq_card_filter_range, ← ncard_coe_finset]
    congr 1
    ext k
    simp [and_comm]
  have hcountQ : count Q = ((Finset.range Q).filter R).card := by
    simp [count, Nat.count_eq_card_filter_range]
  have hlim := (hfull.mul_const (count Q : ℝ)).add hrest
  rw [add_zero] at hlim
  have hlim' : HasDensity {k | R k} ((Q : ℝ)⁻¹ * (count Q : ℝ)) := by
    refine hlim.congr fun n => ?_
    simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat, hcard]
    rw [hdecomp n]
    push_cast
    ring
  rw [hcountQ, inv_mul_eq_div] at hlim'
  exact hlim'

private theorem my_density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n} δ := by
  classical
  let B := Real.exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let p (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B ∧ d ∣ n
  have hp : ∀ n, p (n + period) ↔ p n := fun n =>
    exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd =>
      (Nat.dvd_add_iff_left (Nat.dvd_factorial
        (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le)).symm
  exact ⟨_, hasDensity_periodic (Nat.factorial_pos _) p hp⟩

noncomputable def my_density (m : ℕ) (α : ℝ) : ℝ := (my_density_exists m α).choose

lemma delta_le_one (m : ℕ) (α : ℝ) : my_density m α ≤ 1 := by
  have hδ : HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧
      (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n} (my_density m α) :=
    (my_density_exists m α).choose_spec
  refine le_of_tendsto hδ ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat]
  rw [div_le_one (by exact_mod_cast hn)]
  have hsub : ({k : ℕ | ∃ d, d ≡ 1 [MOD m] ∧
      (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ k} ∩ Set.Iio n) ⊆ Set.Iio n :=
    Set.inter_subset_right
  have hle := Set.ncard_le_ncard hsub (Set.finite_Iio n)
  rw [ncard_Iio_nat] at hle
  exact_mod_cast hle

lemma density_ge_of_periodic_subset {m : ℕ} {α : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (R : ℕ → Prop) [DecidablePred R]
    (hper : ∀ n, R (n + Q) ↔ R n)
    (himp : ∀ n, R n → ∃ d, d ≡ 1 [MOD m] ∧
      (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n) :
    (((Finset.range Q).filter R).card : ℝ) / (Q : ℝ) ≤ my_density m α := by
  have hR := hasDensity_periodic hQ R hper
  have hδ : HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧
      (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n} (my_density m α) :=
    (my_density_exists m α).choose_spec
  refine le_of_tendsto_of_tendsto hR hδ ?_
  filter_upwards with n
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ fun k hk => himp k hk)
    ((Set.finite_Iio n).subset Set.inter_subset_right)

/- ## Section 2: Finite CRT product measure on prime subsets -/

noncomputable def primeWeight (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ P \ S, (1 - (1 : ℝ) / (p : ℝ)))

lemma primeWeight_nonneg {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ primeWeight P S := by
  unfold primeWeight
  refine mul_nonneg (Finset.prod_nonneg fun p _ => by positivity) ?_
  refine Finset.prod_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (Finset.mem_sdiff.mp hp).1).one_le
  rw [sub_nonneg, div_le_one (by linarith)]
  exact hp1

lemma primeWeight_empty : primeWeight ∅ ∅ = 1 := by
  simp [primeWeight]

lemma primeWeight_insert_mem {P S : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hS : S ⊆ P) :
    primeWeight (insert p P) (insert p S) = (1 / (p : ℝ)) * primeWeight P S := by
  have hpS : p ∉ S := fun h => hp (hS h)
  have hsdiff : insert p P \ insert p S = P \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxP, hnx⟩
      · exact absurd (Or.inl rfl) hnx
      · exact ⟨hxP, fun hxS => hnx (Or.inr hxS)⟩
    · rintro ⟨hxP, hnxS⟩
      refine ⟨Or.inr hxP, ?_⟩
      rintro (rfl | hxS)
      · exact hp hxP
      · exact hnxS hxS
  unfold primeWeight
  rw [Finset.prod_insert hpS, hsdiff]
  ring

lemma primeWeight_insert_not_mem {P S : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hS : S ⊆ P) :
    primeWeight (insert p P) S = (1 - 1 / (p : ℝ)) * primeWeight P S := by
  have hpS : p ∉ S := fun h => hp (hS h)
  have hsdiff : insert p P \ S = insert p (P \ S) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxP, hnx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxP, hnx⟩
    · rintro (rfl | ⟨hxP, hnx⟩)
      · exact ⟨Or.inl rfl, hpS⟩
      · exact ⟨Or.inr hxP, hnx⟩
  have hpPS : p ∉ P \ S := fun h => hp (Finset.mem_sdiff.mp h).1
  unfold primeWeight
  rw [hsdiff, Finset.prod_insert hpPS]
  ring

lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ t ∈ (insert a s).powerset, f t =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert a t) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro x hx y hy hxy
    have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
    have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
    have := congrArg (fun u => u.erase a) hxy
    simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_image] at ht2
    obtain ⟨u, _, rfl⟩ := ht2
    exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

lemma sum_primeWeight (P : Finset ℕ) :
    ∑ S ∈ P.powerset, primeWeight P S = 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [primeWeight]
  | insert p P hp ih =>
    rw [sum_powerset_insert hp]
    have h1 : ∑ S ∈ P.powerset, primeWeight (insert p P) S =
        (1 - 1 / (p : ℝ)) * ∑ S ∈ P.powerset, primeWeight P S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      exact primeWeight_insert_not_mem hp (Finset.mem_powerset.mp hS)
    have h2 : ∑ S ∈ P.powerset, primeWeight (insert p P) (insert p S) =
        (1 / (p : ℝ)) * ∑ S ∈ P.powerset, primeWeight P S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      exact primeWeight_insert_mem hp (Finset.mem_powerset.mp hS)
    rw [h1, h2, ih]
    ring

lemma expect_prod_real (P : Finset ℕ) (g : ℕ → ℝ) :
    ∑ S ∈ P.powerset, primeWeight P S * (∏ p ∈ S, g p) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ) + g p / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [primeWeight]
  | insert p P hp ih =>
    rw [sum_powerset_insert hp, Finset.prod_insert hp]
    have h1 : ∑ S ∈ P.powerset, primeWeight (insert p P) S * (∏ q ∈ S, g q) =
        (1 - 1 / (p : ℝ)) * ∑ S ∈ P.powerset, primeWeight P S * (∏ q ∈ S, g q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [primeWeight_insert_not_mem hp (Finset.mem_powerset.mp hS)]
      ring
    have h2 : ∑ S ∈ P.powerset, primeWeight (insert p P) (insert p S) * (∏ q ∈ insert p S, g q) =
        (g p / (p : ℝ)) * ∑ S ∈ P.powerset, primeWeight P S * (∏ q ∈ S, g q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hp (Finset.mem_powerset.mp hS h)
      rw [primeWeight_insert_mem hp (Finset.mem_powerset.mp hS), Finset.prod_insert hpS]
      ring
    rw [h1, h2, ih]
    ring

lemma expect_sum_real (P : Finset ℕ) (a : ℕ → ℝ) :
    ∑ S ∈ P.powerset, primeWeight P S * (∑ p ∈ S, a p) =
      ∑ p ∈ P, a p / (p : ℝ) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [primeWeight]
  | insert p P hp ih =>
    rw [sum_powerset_insert hp, Finset.sum_insert hp]
    have h1 : ∑ S ∈ P.powerset, primeWeight (insert p P) S * (∑ q ∈ S, a q) =
        (1 - 1 / (p : ℝ)) * ∑ S ∈ P.powerset, primeWeight P S * (∑ q ∈ S, a q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [primeWeight_insert_not_mem hp (Finset.mem_powerset.mp hS)]
      ring
    have h2 : ∑ S ∈ P.powerset, primeWeight (insert p P) (insert p S) * (∑ q ∈ insert p S, a q) =
        (1 / (p : ℝ)) * ((a p * ∑ S ∈ P.powerset, primeWeight P S) +
          ∑ S ∈ P.powerset, primeWeight P S * (∑ q ∈ S, a q)) := by
      rw [Finset.mul_sum (s := P.powerset) (a := a p), ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hp (Finset.mem_powerset.mp hS h)
      rw [primeWeight_insert_mem hp (Finset.mem_powerset.mp hS), Finset.sum_insert hpS]
      ring
    rw [h1, h2, ih, sum_primeWeight]
    ring

lemma expect_card_sub_sq (P : Finset ℕ) :
    ∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 2 =
      ∑ p ∈ P, (1 : ℝ) / (p : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [primeWeight]
  | insert p P hp ih =>
    set μ := ∑ q ∈ P, (1 : ℝ) / (q : ℝ)
    set r := (1 : ℝ) / (p : ℝ)
    rw [sum_powerset_insert hp, Finset.sum_insert hp, Finset.sum_insert hp]
    have hzero : ∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ) = 0 := by
      have hsub : ∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ) =
          (∑ S ∈ P.powerset, primeWeight P S * (∑ _q ∈ S, (1 : ℝ))) -
          μ * (∑ S ∈ P.powerset, primeWeight P S) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        ring
      rw [hsub, expect_sum_real, sum_primeWeight]
      simp [μ]
    have h1 : ∑ S ∈ P.powerset, primeWeight (insert p P) S * ((S.card : ℝ) - (r + μ)) ^ 2 =
        (1 - r) * (∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ) ^ 2 +
          r ^ 2 * ∑ S ∈ P.powerset, primeWeight P S -
          2 * r * ∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [primeWeight_insert_not_mem hp (Finset.mem_powerset.mp hS)]
      ring
    have h2 : ∑ S ∈ P.powerset, primeWeight (insert p P) (insert p S) *
          (((insert p S).card : ℝ) - (r + μ)) ^ 2 =
        r * (∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ) ^ 2 +
          (1 - r) ^ 2 * ∑ S ∈ P.powerset, primeWeight P S +
          2 * (1 - r) * ∑ S ∈ P.powerset, primeWeight P S * ((S.card : ℝ) - μ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hp (Finset.mem_powerset.mp hS h)
      rw [primeWeight_insert_mem hp (Finset.mem_powerset.mp hS), Finset.card_insert_of_notMem hpS]
      push_cast
      ring
    rw [h1, h2, hzero, sum_primeWeight, ih]
    ring

lemma expect_union_disjoint {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂) (F : Finset ℕ → ℝ) :
    ∑ S ∈ (P₁ ∪ P₂).powerset, primeWeight (P₁ ∪ P₂) S * F S =
      ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
        (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F (S₁ ∪ S₂)) := by
  classical
  induction P₂ using Finset.induction_on generalizing F with
  | empty => simp [primeWeight]
  | insert p P₂ hp ih =>
    have hp1 : p ∉ P₁ := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self p P₂)
    have hdisj' : Disjoint P₁ P₂ :=
      hdisj.mono_right (Finset.subset_insert p P₂)
    have hpu : p ∉ P₁ ∪ P₂ := by simp [hp1, hp]
    rw [show P₁ ∪ insert p P₂ = insert p (P₁ ∪ P₂) by ext x; simp]
    rw [sum_powerset_insert hpu]
    have hL1 : ∑ S ∈ (P₁ ∪ P₂).powerset, primeWeight (insert p (P₁ ∪ P₂)) S * F S =
        (1 - 1 / (p : ℝ)) * ∑ S ∈ (P₁ ∪ P₂).powerset, primeWeight (P₁ ∪ P₂) S * F S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [primeWeight_insert_not_mem hpu (Finset.mem_powerset.mp hS)]
      ring
    have hL2 : ∑ S ∈ (P₁ ∪ P₂).powerset,
          primeWeight (insert p (P₁ ∪ P₂)) (insert p S) * F (insert p S) =
        (1 / (p : ℝ)) * ∑ S ∈ (P₁ ∪ P₂).powerset, primeWeight (P₁ ∪ P₂) S * F (insert p S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [primeWeight_insert_mem hpu (Finset.mem_powerset.mp hS)]
      ring
    rw [hL1, hL2, ih hdisj' F, ih hdisj' (fun S => F (insert p S))]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [sum_powerset_insert hp]
    have hR1 : ∑ S₂ ∈ P₂.powerset, primeWeight (insert p P₂) S₂ * F (S₁ ∪ S₂) =
        (1 - 1 / (p : ℝ)) * ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F (S₁ ∪ S₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
      rw [primeWeight_insert_not_mem hp (Finset.mem_powerset.mp hS₂)]
      ring
    have hR2 : ∑ S₂ ∈ P₂.powerset,
          primeWeight (insert p P₂) (insert p S₂) * F (S₁ ∪ insert p S₂) =
        (1 / (p : ℝ)) * ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F (insert p (S₁ ∪ S₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
      rw [primeWeight_insert_mem hp (Finset.mem_powerset.mp hS₂),
        show S₁ ∪ insert p S₂ = insert p (S₁ ∪ S₂) by ext x; simp]
      ring
    rw [hR1, hR2]
    ring

lemma expect_disjoint_from {P A : Finset ℕ} (hAP : A ⊆ P) :
    ∑ S ∈ P.powerset.filter (fun S => Disjoint S A), primeWeight P S =
      ∏ q ∈ A, (1 - 1 / (q : ℝ)) := by
  classical
  have hrew : ∑ S ∈ P.powerset.filter (fun S => Disjoint S A), primeWeight P S =
      ∑ S ∈ P.powerset, primeWeight P S * (∏ q ∈ S, if q ∈ A then (0 : ℝ) else 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : Disjoint S A
    · rw [if_pos h]
      have hprod : (∏ q ∈ S, if q ∈ A then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun q hq => if_neg (Finset.disjoint_left.mp h hq)
      rw [hprod, mul_one]
    · rw [if_neg h]
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨q, hqS, hqA⟩ := h
      have hprod : (∏ r ∈ S, if r ∈ A then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero hqS (if_pos hqA)
      rw [hprod, mul_zero]
  rw [hrew, expect_prod_real]
  rw [← Finset.prod_sdiff hAP]
  have h1 : ∏ q ∈ P \ A, (1 - 1 / (q : ℝ) + (if q ∈ A then (0 : ℝ) else 1) / (q : ℝ)) = 1 :=
    Finset.prod_eq_one fun q hq => by
      rw [if_neg (Finset.mem_sdiff.mp hq).2]
      ring
  have h2 : ∏ q ∈ A, (1 - 1 / (q : ℝ) + (if q ∈ A then (0 : ℝ) else 1) / (q : ℝ)) =
      ∏ q ∈ A, (1 - 1 / (q : ℝ)) :=
    Finset.prod_congr rfl fun q hq => by
      rw [if_pos hq]
      ring
  rw [h1, one_mul, h2]

/-- Exact CRT fiber count: for a finite set of primes `P` with product `Q = ∏ p ∈ P, p`,
the number of residues `n ∈ range Q` whose divisible subset `P.filter (· ∣ n)` equals `S`
is `Q * primeWeight P S`. -/
lemma crt_fiber_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ S ∈ P.powerset,
      (((Finset.range (∏ p ∈ P, p)).filter (fun n => P.filter (· ∣ n) = S)).card : ℝ) =
        ((∏ p ∈ P, p : ℕ) : ℝ) * primeWeight P S := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.powerset_empty, Finset.mem_singleton] at hS
    subst hS
    simp [primeWeight]
  | insert p P hp ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set Q := ∏ q ∈ P, q
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => (hP_prime q hq).pos
    have hp_pos : 0 < p := hp_prime.pos
    have hcop : Nat.Coprime p Q := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hP_prime q hq
      exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
    have : NeZero p := ⟨hp_pos.ne'⟩
    have : NeZero Q := ⟨hQ_pos.ne'⟩
    have : NeZero (p * Q) := ⟨(mul_pos hp_pos hQ_pos).ne'⟩
    have hprod_eq : ∏ q ∈ insert p P, q = p * Q := Finset.prod_insert hp
    -- Bijection between range (p * Q) and range p × range Q via ZMod.chineseRemainder
    let e : ZMod (p * Q) ≃ ZMod p × ZMod Q := (ZMod.chineseRemainder hcop).toEquiv
    have hdiv_iff : ∀ (n : ℕ) (hn : n < p * Q),
        (p ∣ n ↔ (e (n : ZMod (p * Q))).1 = 0) ∧
        (∀ q ∈ P, q ∣ n ↔ q ∣ (e (n : ZMod (p * Q))).2.val) := by
      intro n _
      have he1 : (e (n : ZMod (p * Q))).1 = (n : ZMod p) := by
        simp [e, ZMod.chineseRemainder]
      have he2 : (e (n : ZMod (p * Q))).2 = (n : ZMod Q) := by
        simp [e, ZMod.chineseRemainder]
      refine ⟨?_, ?_⟩
      · rw [he1, ZMod.natCast_eq_zero_iff]
      · intro q hq
        rw [he2]
        have hqQ : q ∣ Q := Finset.dvd_prod_of_mem id hq
        have hmod : (n : ZMod Q).val = n % Q := ZMod.val_natCast Q n
        rw [hmod]
        exact (Nat.dvd_mod_iff hqQ).symm
    intro T hT
    rw [hprod_eq]
    have hTsub : T ⊆ insert p P := Finset.mem_powerset.mp hT
    let S := T.erase p
    have hSsub : S ⊆ P := by
      intro q hq
      have ⟨hqne, hqT⟩ := Finset.mem_erase.mp hq
      rcases Finset.mem_insert.mp (hTsub hqT) with rfl | hqP
      · exact absurd rfl hqne
      · exact hqP
    have hSmem : S ∈ P.powerset := Finset.mem_powerset.mpr hSsub
    -- Count via bijection to ZMod p × ZMod Q
    let A : Finset (ZMod p) := if p ∈ T then {0} else Finset.univ.erase 0
    let B : Finset (ZMod Q) := Finset.univ.filter (fun y : ZMod Q => P.filter (· ∣ y.val) = S)
    have hcard_eq : ((Finset.range (p * Q)).filter
        (fun n => (insert p P).filter (· ∣ n) = T)).card = A.card * B.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun n _ => e (n : ZMod (p * Q))) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_lt, hfil⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_range] at hn_lt
        obtain ⟨hp_iff, hq_iff⟩ := hdiv_iff n hn_lt
        rw [Finset.mem_product]
        constructor
        · dsimp only [A]
          by_cases hpT : p ∈ T
          · rw [if_pos hpT, Finset.mem_singleton, ← hp_iff]
            rw [← hfil] at hpT
            exact (Finset.mem_filter.mp hpT).2
          · rw [if_neg hpT, Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro h0
            have hpn : p ∣ n := hp_iff.mpr h0
            apply hpT
            rw [← hfil]
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self p P, hpn⟩
        · dsimp only [B]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext q
          simp only [Finset.mem_filter, S, Finset.mem_erase]
          constructor
          · rintro ⟨hqP, hqy⟩
            refine ⟨fun h => hp (h ▸ hqP), ?_⟩
            rw [← hfil, Finset.mem_filter]
            exact ⟨Finset.mem_insert_of_mem hqP, (hq_iff q hqP).mpr hqy⟩
          · rintro ⟨hqne, hqT⟩
            rw [← hfil, Finset.mem_filter] at hqT
            have hqP : q ∈ P := by
              rcases Finset.mem_insert.mp hqT.1 with rfl | hqP
              · exact absurd rfl hqne
              · exact hqP
            exact ⟨hqP, (hq_iff q hqP).mp hqT.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1
        have hcast : (n₁ : ZMod (p * Q)) = (n₂ : ZMod (p * Q)) := e.injective heq
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        exact hv
      · intro ab hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        let x : ZMod (p * Q) := e.symm ab
        refine ⟨x.val, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨ZMod.val_lt x, ?_⟩
          have hxcast : ((x.val : ℕ) : ZMod (p * Q)) = x := ZMod.natCast_zmod_val x
          obtain ⟨hp_iff, hq_iff⟩ := hdiv_iff x.val (ZMod.val_lt x)
          rw [hxcast, Equiv.apply_symm_apply] at hp_iff hq_iff
          have hB := (Finset.mem_filter.mp hb).2
          ext q
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hqp : q = p
          · subst q
            simp only [true_or, true_and, hp_iff]
            dsimp only [A] at ha
            by_cases hpT : p ∈ T
            · rw [if_pos hpT, Finset.mem_singleton] at ha
              simp [ha, hpT]
            · rw [if_neg hpT, Finset.mem_erase] at ha
              simp [ha.1, hpT]
          · simp only [hqp, false_or]
            constructor
            · rintro ⟨hqP, hqx⟩
              have hqS : q ∈ S := by
                rw [← hB, Finset.mem_filter]
                exact ⟨hqP, (hq_iff q hqP).mp hqx⟩
              exact (Finset.mem_erase.mp hqS).2
            · intro hqT
              have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hqp, hqT⟩
              rw [← hB, Finset.mem_filter] at hqS
              exact ⟨hqS.1, (hq_iff q hqS.1).mpr hqS.2⟩
        · simp [x]
    have hB_card : B.card = ((Finset.range Q).filter (fun n => P.filter (· ∣ n) = S)).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ZMod.val_lt y, (Finset.mem_filter.mp hy).2⟩
      · intro y₁ _ y₂ _ hval
        exact ZMod.val_injective Q hval
      · intro n hn
        obtain ⟨hn_lt, hfil⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_range] at hn_lt
        refine ⟨(n : ZMod Q), ?_, ZMod.val_natCast_of_lt hn_lt⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [ZMod.val_natCast_of_lt hn_lt]⟩
    rw [hcard_eq, hB_card]
    push_cast
    rw [ih hP_prime S hSmem]
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    by_cases hpT : p ∈ T
    · have hA_card : A.card = 1 := by simp [A, hpT]
      have hT_eq : T = insert p S := (Finset.insert_erase hpT).symm
      rw [hA_card, hT_eq, primeWeight_insert_mem hp hSsub]
      push_cast
      field_simp
    · have hA_card : A.card = p - 1 := by
        simp [A, hpT, ZMod.card]
      have hT_eq : T = S := (Finset.erase_eq_of_notMem hpT).symm
      rw [hA_card, hT_eq, primeWeight_insert_not_mem hp hSsub]
      have hp1 : 1 ≤ p := hp_prime.one_le
      rw [Nat.cast_sub hp1]
      push_cast
      field_simp

/-- Expectation identity relating CRT density mod `∏ p ∈ P, p` to `primeWeight P`. -/
lemma crt_event_density {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : Finset ℕ → Prop) [DecidablePred E] :
    (((Finset.range (∏ p ∈ P, p)).filter (fun n => E (P.filter (· ∣ n)))).card : ℝ) /
      ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∑ S ∈ P.powerset.filter E, primeWeight P S := by
  classical
  set Q := ∏ p ∈ P, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP p hp).pos
  have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
  have hcard : (((Finset.range Q).filter (fun n => E (P.filter (· ∣ n)))).card : ℝ) =
      ∑ S ∈ P.powerset.filter E,
        (((Finset.range Q).filter (fun n => P.filter (· ∣ n) = S)).card : ℝ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
      constructor
      · rintro ⟨hn, hE⟩
        exact ⟨P.filter (· ∣ n), ⟨Finset.filter_subset _ _, hE⟩, hn, rfl⟩
      · rintro ⟨S, ⟨_, hE⟩, hn, rfl⟩
        exact ⟨hn, hE⟩
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  rw [hcard]
  have hsum : ∑ S ∈ P.powerset.filter E,
        (((Finset.range Q).filter (fun n => P.filter (· ∣ n) = S)).card : ℝ) =
      (Q : ℝ) * ∑ S ∈ P.powerset.filter E, primeWeight P S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    exact crt_fiber_card P hP S (Finset.mem_filter.mp hS).1
  rw [hsum, mul_div_cancel_left₀ _ hQ_ne]

/- ## Section 3: Miraculous `2^{-|S₁|}` Parseval identity on `(ZMod m)ˣ` -/

noncomputable def subsetProdCount (m : ℕ) (S : Finset ℕ) (a : (ZMod m)ˣ) : ℕ :=
  (S.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ZMod m) = (a : ZMod m))).card

lemma norm_sq_one_add_unit (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(1 : ℂ) + z‖ ^ 2 = 2 * (1 + z.re) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    have := congrArg (· ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    exact this
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  linarith

lemma char_orthogonality_units {m : ℕ} [NeZero m]
    (χ₁ χ₂ : DirichletCharacter ℂ m) :
    ∑ a : (ZMod m)ˣ, χ₁ (a⁻¹ : (ZMod m)ˣ) * starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) =
      if χ₁ = χ₂ then (m.totient : ℂ) else 0 := by
  have hconj : ∀ a : (ZMod m)ˣ,
      starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) = χ₂ (a : (ZMod m)ˣ) := by
    intro a
    have hnorm : ‖χ₂ (a⁻¹ : (ZMod m)ˣ)‖ = 1 := χ₂.unit_norm_eq_one a⁻¹
    have hmul : χ₂ (a⁻¹ : (ZMod m)ˣ) * starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hmul2 : χ₂ (a⁻¹ : (ZMod m)ˣ) * χ₂ (a : (ZMod m)ˣ) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hne : χ₂ (a⁻¹ : (ZMod m)ˣ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)
  simp_rw [hconj]
  by_cases h : χ₁ = χ₂
  · subst h
    rw [if_pos rfl]
    have h1 : ∀ a : (ZMod m)ˣ, χ₁ (a⁻¹ : (ZMod m)ˣ) * χ₁ (a : (ZMod m)ˣ) = 1 := fun a => by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    simp_rw [h1]
    simp [ZMod.card_units_eq_totient]
  · rw [if_neg h]
    have hne : χ₁⁻¹ * χ₂ ≠ 1 := by
      intro heq
      apply h
      have := congrArg (χ₁ * ·) heq
      simpa [mul_assoc] using this.symm
    have hterm : ∀ a : (ZMod m)ˣ,
        χ₁ (a⁻¹ : (ZMod m)ˣ) * χ₂ (a : (ZMod m)ˣ) = (χ₁⁻¹ * χ₂) (a : ZMod m) := fun a => by
      rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
      congr 1
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    simp_rw [hterm]
    -- Sum over units equals sum over all ZMod m since non-units map to 0
    have hsum_all : ∑ a : (ZMod m)ˣ, (χ₁⁻¹ * χ₂) (a : ZMod m) =
        ∑ x : ZMod m, (χ₁⁻¹ * χ₂) x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod m)ˣ → ZMod m)))]
      · rw [Finset.sum_image]
        intro a _ b _ hab
        exact Units.ext hab
      · intro x _ hx
        apply MulChar.map_nonunit
        intro hux
        exact hx (Finset.mem_image.mpr ⟨hux.unit, Finset.mem_univ _, rfl⟩)
    rw [hsum_all]
    exact MulChar.sum_eq_zero_of_ne_one hne

lemma subsetProdCount_fourier {m : ℕ} [NeZero m] {S : Finset ℕ}
    (hcop : ∀ p ∈ S, Nat.Coprime p m) (a : (ZMod m)ˣ) :
    (subsetProdCount m S a : ℂ) - ((2 : ℂ) ^ S.card) / (m.totient : ℂ) =
      (1 / (m.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
          χ (a⁻¹ : (ZMod m)ˣ) * ∏ p ∈ S, (1 + χ (p : ZMod m)) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have htot_ne : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
  have hprod_expand : ∀ χ : DirichletCharacter ℂ m,
      ∏ p ∈ S, (1 + χ (p : ZMod m)) =
        ∑ T ∈ S.powerset, χ ((∏ p ∈ T, p : ℕ) : ZMod m) := fun χ => by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Nat.cast_prod, map_prod]
  have hfull : ∑ χ : DirichletCharacter ℂ m,
        χ (a⁻¹ : (ZMod m)ˣ) * ∏ p ∈ S, (1 + χ (p : ZMod m)) =
      (m.totient : ℂ) * (subsetProdCount m S a : ℂ) := by
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ T ∈ S.powerset,
        ∑ χ : DirichletCharacter ℂ m, χ (a⁻¹ : (ZMod m)ˣ) * χ ((∏ p ∈ T, p : ℕ) : ZMod m) =
          if ((∏ p ∈ T, p : ℕ) : ZMod m) = (a : ZMod m) then (m.totient : ℂ) else 0 := by
      intro T _
      have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit ((∏ p ∈ T, p : ℕ) : ZMod m)
      simpa [Units.val_inv_eq_inv_val, eq_comm] using this
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hone : (1 : DirichletCharacter ℂ m) (a⁻¹ : (ZMod m)ˣ) *
      ∏ p ∈ S, (1 + (1 : DirichletCharacter ℂ m) (p : ZMod m)) = (2 : ℂ) ^ S.card := by
    have h1a : (1 : DirichletCharacter ℂ m) (a⁻¹ : (ZMod m)ˣ) = 1 :=
      MulChar.one_apply a⁻¹.isUnit
    rw [h1a, one_mul]
    have h1p : ∀ p ∈ S, (1 : ℂ) + (1 : DirichletCharacter ℂ m) (p : ZMod m) = 2 := by
      intro p hp
      have hu : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr (hcop p hp)
      rw [MulChar.one_apply hu]
      norm_num
    rw [Finset.prod_congr rfl h1p, Finset.prod_const]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ m)), hone] at hfull
  have hsub : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
        χ (a⁻¹ : (ZMod m)ˣ) * ∏ p ∈ S, (1 + χ (p : ZMod m)) =
      (m.totient : ℂ) * (subsetProdCount m S a : ℂ) - (2 : ℂ) ^ S.card := by
    linear_combination hfull
  rw [hsub]
  field_simp

lemma parseval_subsetProdCount {m : ℕ} [NeZero m] {S : Finset ℕ}
    (hcop : ∀ p ∈ S, Nat.Coprime p m) :
    ∑ a : (ZMod m)ˣ, ((subsetProdCount m S a : ℝ) - (2 : ℝ) ^ S.card / (m.totient : ℝ)) ^ 2 =
      (1 / (m.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
          ‖∏ p ∈ S, (1 + χ (p : ZMod m))‖ ^ 2 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have htot_ne : (m.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  set E := Finset.univ.erase (1 : DirichletCharacter ℂ m)
  let c (χ : DirichletCharacter ℂ m) : ℂ := ∏ p ∈ S, (1 + χ (p : ZMod m))
  -- Lift to ℂ and expand using char_orthogonality_units
  have hC : ((∑ a : (ZMod m)ˣ,
      ((subsetProdCount m S a : ℝ) - (2 : ℝ) ^ S.card / (m.totient : ℝ)) ^ 2 : ℝ) : ℂ) =
      (((1 / (m.totient : ℝ)) * ∑ χ ∈ E, ‖c χ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ a : (ZMod m)ˣ,
        ((subsetProdCount m S a : ℂ) - (2 : ℂ) ^ S.card / (m.totient : ℂ)) ^ 2 =
          (1 / ((m.totient : ℂ) ^ 2)) *
            ∑ χ₁ ∈ E, ∑ χ₂ ∈ E,
              (c χ₁ * starRingEnd ℂ (c χ₂)) *
                (χ₁ (a⁻¹ : (ZMod m)ˣ) * starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ))) := by
      intro a
      set z : ℂ := (subsetProdCount m S a : ℂ) - (2 : ℂ) ^ S.card / (m.totient : ℂ)
      have hz_eq : z = (1 / (m.totient : ℂ)) * ∑ χ ∈ E, χ (a⁻¹ : (ZMod m)ˣ) * c χ := by
        simpa [z, E, c] using subsetProdCount_fourier hcop a
      have hz_real : starRingEnd ℂ z = z := by
        simp [z, map_ofNat]
      calc
        z ^ 2 = z * starRingEnd ℂ z := by rw [hz_real, sq]
        _ = ((1 / (m.totient : ℂ)) * ∑ χ₁ ∈ E, χ₁ (a⁻¹ : (ZMod m)ˣ) * c χ₁) *
            ((1 / (m.totient : ℂ)) * ∑ χ₂ ∈ E, starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) * starRingEnd ℂ (c χ₂)) := by
          rw [hz_eq, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun χ₂ _ => map_mul _ _ _
        _ = (1 / ((m.totient : ℂ) ^ 2)) *
            ∑ χ₁ ∈ E, ∑ χ₂ ∈ E,
              (c χ₁ * starRingEnd ℂ (c χ₂)) *
                (χ₁ (a⁻¹ : (ZMod m)ˣ) * starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ))) := by
          have hl : ((1 / (m.totient : ℂ)) * ∑ χ₁ ∈ E, χ₁ (a⁻¹ : (ZMod m)ˣ) * c χ₁) *
              ((1 / (m.totient : ℂ)) *
                ∑ χ₂ ∈ E, starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) * starRingEnd ℂ (c χ₂)) =
              (1 / ((m.totient : ℂ) ^ 2)) *
                ((∑ χ₁ ∈ E, χ₁ (a⁻¹ : (ZMod m)ˣ) * c χ₁) *
                 (∑ χ₂ ∈ E, starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ)) * starRingEnd ℂ (c χ₂))) := by
            ring
          rw [hl]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ₂ _ => by ring
    push_cast
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ χ₁ ∈ E, ∑ a : (ZMod m)ˣ, ∑ χ₂ ∈ E,
          (c χ₁ * starRingEnd ℂ (c χ₂)) *
            (χ₁ (a⁻¹ : (ZMod m)ˣ) * starRingEnd ℂ (χ₂ (a⁻¹ : (ZMod m)ˣ))) =
        ∑ χ₁ ∈ E, ∑ χ₂ ∈ E, (c χ₁ * starRingEnd ℂ (c χ₂)) *
          (if χ₁ = χ₂ then (m.totient : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun χ₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ₂ _ => ?_
      rw [← Finset.mul_sum, char_orthogonality_units]
    rw [hswap]
    have hdiag : ∀ χ₁ ∈ E, ∑ χ₂ ∈ E, (c χ₁ * starRingEnd ℂ (c χ₂)) *
          (if χ₁ = χ₂ then (m.totient : ℂ) else 0) =
        (m.totient : ℂ) * ((‖c χ₁‖ ^ 2 : ℝ) : ℂ) := by
      intro χ₁ hχ₁
      rw [Finset.sum_eq_single χ₁]
      · rw [if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      · intro χ₂ _ hne
        rw [if_neg (Ne.symm hne), mul_zero]
      · intro hnot
        exact absurd hχ₁ hnot
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    simp only [Complex.ofReal_pow]
    field_simp
  exact Complex.ofReal_injective hC

/-- The miraculous `2^{-|S₁|}` weighted expectation of the Parseval L² variance over `(ZMod m)ˣ`. -/
lemma expect_parseval_weighted {m : ℕ} [NeZero m] {P₁ : Finset ℕ}
    (hcop : ∀ p ∈ P₁, Nat.Coprime p m) :
    ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
      ((1 / (2 : ℝ) ^ S₁.card) *
        ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2) =
      (1 / (m.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
          ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) := by
  set E := Finset.univ.erase (1 : DirichletCharacter ℂ m)
  have h1 : ∀ S₁ ∈ P₁.powerset,
      (1 / (2 : ℝ) ^ S₁.card) *
        ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 =
      (1 / (m.totient : ℝ)) *
        ∑ χ ∈ E, ∏ p ∈ S₁, (1 + (χ (p : ZMod m)).re) := by
    intro S₁ hS₁
    have hcopS : ∀ p ∈ S₁, Nat.Coprime p m := fun p hp => hcop p (Finset.mem_powerset.mp hS₁ hp)
    rw [parseval_subsetProdCount hcopS]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [norm_prod, ← Finset.prod_pow]
    have hprod2 : (2 : ℝ) ^ S₁.card = ∏ _p ∈ S₁, (2 : ℝ) := by simp
    rw [one_div, hprod2, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hu : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr (hcopS p hp)
    have hnorm : ‖χ (p : ZMod m)‖ = 1 := by
      simpa [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
    rw [norm_sq_one_add_unit _ hnorm]
    ring
  calc
    ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
        ((1 / (2 : ℝ) ^ S₁.card) *
          ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2)
      = ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
          ((1 / (m.totient : ℝ)) * ∑ χ ∈ E, ∏ p ∈ S₁, (1 + (χ (p : ZMod m)).re)) :=
        Finset.sum_congr rfl fun S₁ hS₁ => by rw [h1 S₁ hS₁]
    _ = (1 / (m.totient : ℝ)) *
          ∑ χ ∈ E, ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ * (∏ p ∈ S₁, (1 + (χ (p : ZMod m)).re)) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        refine Finset.sum_congr rfl fun χ _ => by ring
    _ = (1 / (m.totient : ℝ)) *
          ∑ χ ∈ E, ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [expect_prod_real]
        refine Finset.prod_congr rfl fun p _ => by ring

/- ## Section 4: Asymptotic assembly proving `Erdos697.erdos_697.parts.ii` -/

/-- Upper bound on the number of missing residue classes from the weighted Parseval L² quantity. -/
lemma empty_classes_card_le {m : ℕ} [NeZero m] (S₁ : Finset ℕ) :
    ((Finset.univ.filter (fun a : (ZMod m)ˣ => subsetProdCount m S₁ a = 0)).card : ℝ) *
      ((2 : ℝ) ^ S₁.card / ((m.totient : ℝ) ^ 2)) ≤
    (1 / (2 : ℝ) ^ S₁.card) *
      ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ S₁.card := by positivity
  set Z := Finset.univ.filter (fun a : (ZMod m)ˣ => subsetProdCount m S₁ a = 0)
  have hsum_ge : (Z.card : ℝ) * ((2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 ≤
      ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 := by
    calc
      (Z.card : ℝ) * ((2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2
        = ∑ _a ∈ Z, ((2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 := by simp
      _ = ∑ a ∈ Z, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h0 : subsetProdCount m S₁ a = 0 := (Finset.mem_filter.mp ha).2
        simp [h0]
      _ ≤ ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ S₁.card by positivity)
  refine le_trans ?_ hmul
  have hne : (2 : ℝ) ^ S₁.card ≠ 0 := h2_pos.ne'
  have htot_ne : (m.totient : ℝ) ≠ 0 := htot_pos.ne'
  apply le_of_eq
  field_simp

/-- Markov's inequality for finite `primeWeight` expectations. -/
lemma markov_primeWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {f : Finset ℕ → ℝ} (hf : ∀ S ∈ P.powerset, 0 ≤ f S)
    {t : ℝ} (ht : 0 < t) :
    ∑ S ∈ P.powerset.filter (fun S => t ≤ f S), primeWeight P S ≤
      (∑ S ∈ P.powerset, primeWeight P S * f S) / t := by
  classical
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc
    ∑ S ∈ P.powerset.filter (fun S => t ≤ f S), primeWeight P S * t
      ≤ ∑ S ∈ P.powerset.filter (fun S => t ≤ f S), primeWeight P S * f S := by
        refine Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 (primeWeight_nonneg hP)
    _ ≤ ∑ S ∈ P.powerset, primeWeight P S * f S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ =>
          mul_nonneg (primeWeight_nonneg hP) (hf S hS)

/-- Product of distinct primes dividing `n` divides `n`. -/
lemma prod_primes_dvd {T : Finset ℕ} {n : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ∣ n) :
    (∏ p ∈ T, p) ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hT q (Finset.mem_insert_of_mem hq))).mpr
        (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p T))
      (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- Helper: `log(m)^k / m^c → 0` as `m : ℕ → ∞` for `c > 0`. -/
lemma tendsto_log_pow_div_rpow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ k / (m : ℝ) ^ c) atTop (𝓝 0) := by
  have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < c / (k + 1 : ℕ) by positivity)
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (c / (k + 1 : ℕ))) atTop (𝓝 0) :=
    h1.tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => (Real.log x / x ^ (c / (k + 1 : ℕ))) ^ k) atTop (𝓝 (0 ^ k)) :=
    h2.pow k
  have h4 : Tendsto (fun m : ℕ => (Real.log (m : ℝ) / (m : ℝ) ^ (c / (k + 1 : ℕ))) ^ k)
      atTop (𝓝 (0 ^ k)) := h3.comp tendsto_natCast_atTop_atTop
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero]
    have hinv : Tendsto (fun m : ℕ => ((m : ℝ) ^ c)⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop hc).inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using hinv
  · rw [zero_pow hk] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
      positivity
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hm0 : (0 : ℝ) < m := by linarith
      have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
      rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (c / (k + 1 : ℕ))) k, ← Real.rpow_mul hm0.le]
      apply div_le_div_of_nonneg_left (pow_nonneg hlog k) (Real.rpow_pos_of_pos hm0 _)
      refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
      have : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
      nlinarith

/-- Helper lemma collecting the eventually-true asymptotic inequalities for large `m`. -/
private lemma eventually_params {α C₁ C₂ C₄ C_ap ε δ₀ β₁ β₂ γ ε₀ : ℝ}
    (hCap_pos : 0 < C_ap)
    (hε : 0 < ε) (hδ₀_pos : 0 < δ₀) (hβ₁_gt_one : 1 < β₁)
    (hβ₁_lt_β₂ : β₁ < β₂) (hβ₂_lt_α : β₂ < α) (hγ_pos : 0 < γ)
    (hε₀_pos : 0 < ε₀) (hε₀_lt_one : ε₀ < 1) :
    ∀ᶠ m : ℕ in atTop,
      10 ≤ m ∧
      ((max (m ^ 12) 1000 : ℕ) : ℝ) + 1 ≤ Real.exp ((m : ℝ) ^ β₁) ∧
      Real.exp ((m : ℝ) ^ β₁) + 2 ≤ Real.exp ((m : ℝ) ^ β₂) ∧
      Real.log (Real.log (m : ℝ)) + C₂ + 2 ≤ (β₁ / 2) * Real.log (m : ℝ) ∧
      Real.exp ((1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2) ≤
        (m : ℝ) ^ (γ / 2) ∧
      C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m : ℝ) ^ (γ / 2) ≤ (δ₀ / 4) * Real.log (m : ℝ) ∧
      C₂ + 2 ≤ (δ₀ / 4) * Real.log (m : ℝ) ∧
      C₁ * (m : ℝ) ^ (β₂ - α) < ε / 4 ∧
      1 / (ε₀ ^ 2 * ((β₁ / 2) * Real.log (m : ℝ))) < ε / 4 ∧
      Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (γ / 2) < ε / 4 ∧
      (m : ℝ) ^ (-(δ₀ / 2)) < ε / 4 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlim_size : Tendsto (fun m : ℕ => C₁ * (m : ℝ) ^ (β₂ - α)) atTop (𝓝 0) := by
    have := tendsto_log_pow_div_rpow 0 (show 0 < α - β₂ by linarith)
    have hmul := this.const_mul C₁
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    simp only [pow_zero, one_div]
    rw [← Real.rpow_neg hm0.le, show -(α - β₂) = β₂ - α by ring]
  have hlim_cheb : Tendsto (fun m : ℕ => 1 / (ε₀ ^ 2 * ((β₁ / 2) * Real.log (m : ℝ)))) atTop (𝓝 0) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun m : ℕ => ε₀ ^ 2 * ((β₁ / 2) * Real.log (m : ℝ))) atTop atTop := by
      have h := hlog.const_mul_atTop (show 0 < ε₀ ^ 2 * (β₁ / 2) by positivity)
      exact h.congr fun m => by simp only [Function.comp_def]; ring
    exact hmul.inv_tendsto_atTop.congr fun m => by simp only [Pi.inv_apply, one_div]
  have hlim_parseval : Tendsto (fun m : ℕ =>
      Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (γ / 2)) atTop (𝓝 0) := by
    have := (tendsto_log_pow_div_rpow 2 (show 0 < γ / 2 by positivity)).const_mul (Real.exp C₄)
    simpa [mul_div_assoc] using this
  have hlim_miss : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(δ₀ / 2))) atTop (𝓝 0) := by
    have := tendsto_log_pow_div_rpow 0 (show 0 < δ₀ / 2 by positivity)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    simp only [pow_zero, one_div]
    rw [← Real.rpow_neg hm0.le]
  have h1 : ∀ᶠ m : ℕ in atTop, 10 ≤ m := eventually_ge_atTop 10
  have h2 : ∀ᶠ m : ℕ in atTop, ((max (m ^ 12) 1000 : ℕ) : ℝ) + 1 ≤ Real.exp ((m : ℝ) ^ β₁) := by
    have hexp : Tendsto (fun m : ℕ => ((m : ℝ) ^ (12 : ℕ)) / Real.exp ((m : ℝ) ^ β₁)) atTop (𝓝 0) := by
      have hmb : Tendsto (fun m : ℕ => (m : ℝ) ^ β₁) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      have h12 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12).comp hmb
      refine squeeze_zero' ?_ ?_ h12
      · filter_upwards [eventually_ge_atTop 1] with m hm
        positivity
      · filter_upwards [eventually_ge_atTop 2] with m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have hle : (m : ℝ) ≤ (m : ℝ) ^ β₁ := by
          calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (m : ℝ) ^ β₁ := Real.rpow_le_rpow_of_exponent_le hm1 hβ₁_gt_one.le
        simp only [Function.comp_def, div_eq_mul_inv, ← Real.exp_neg]
        gcongr
    filter_upwards [(tendsto_order.mp hexp).2 (1 / 2) (by norm_num),
      eventually_ge_atTop 100] with m hm hm100
    have hexp_pos : 0 < Real.exp ((m : ℝ) ^ β₁) := Real.exp_pos _
    have hdiv : (m : ℝ) ^ (12 : ℕ) < (1 / 2) * Real.exp ((m : ℝ) ^ β₁) := by
      rwa [div_lt_iff₀ hexp_pos] at hm
    have h1000 : 1000 ≤ m ^ 12 := by
      have : 100 ^ 12 ≤ m ^ 12 := Nat.pow_le_pow_left hm100 12
      omega
    have hm12 : (1000 : ℝ) ≤ (m : ℝ) ^ (12 : ℕ) := by exact_mod_cast h1000
    rw [Nat.max_eq_left h1000, Nat.cast_pow]
    linarith
  have h3 : ∀ᶠ m : ℕ in atTop, Real.exp ((m : ℝ) ^ β₁) + 2 ≤ Real.exp ((m : ℝ) ^ β₂) := by
    have hdiff : Tendsto (fun m : ℕ => (m : ℝ) ^ β₂ - (m : ℝ) ^ β₁) atTop atTop := by
      have hrat : Tendsto (fun m : ℕ => (m : ℝ) ^ (β₂ - β₁)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      have hmb1 : Tendsto (fun m : ℕ => (m : ℝ) ^ β₁) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      refine Filter.tendsto_atTop_mono' atTop ?_ hmb1
      filter_upwards [(tendsto_atTop.mp hrat) 2, eventually_ge_atTop 2] with m hmr hm2
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hmul : (m : ℝ) ^ β₂ = (m : ℝ) ^ β₁ * (m : ℝ) ^ (β₂ - β₁) := by
        rw [← Real.rpow_add hm0]; ring_nf
      rw [hmul]
      nlinarith [Real.rpow_pos_of_pos hm0 β₁]
    filter_upwards [(tendsto_atTop.mp hdiff) 2, eventually_ge_atTop 2] with m hmd hm2
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hb1 : (1 : ℝ) ≤ (m : ℝ) ^ β₁ := Real.one_le_rpow hm1 (by linarith)
    have he1 : 2 ≤ Real.exp ((m : ℝ) ^ β₁) := by
      have := Real.add_one_le_exp ((m : ℝ) ^ β₁); linarith
    have he2 : 2 ≤ Real.exp ((m : ℝ) ^ β₂ - (m : ℝ) ^ β₁) := by
      have := Real.add_one_le_exp ((m : ℝ) ^ β₂ - (m : ℝ) ^ β₁); linarith
    have hmul : Real.exp ((m : ℝ) ^ β₂) =
        Real.exp ((m : ℝ) ^ β₁) * Real.exp ((m : ℝ) ^ β₂ - (m : ℝ) ^ β₁) := by
      rw [← Real.exp_add]; ring_nf
    rw [hmul]
    nlinarith
  have h4 : ∀ᶠ m : ℕ in atTop,
      Real.log (Real.log (m : ℝ)) + C₂ + 2 ≤ (β₁ / 2) * Real.log (m : ℝ) := by
    have hll := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have hlim := (hll.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.mp hlim).2 (β₁ / 4) (by positivity),
      (tendsto_atTop.mp hlog) (max 2 ((C₂ + 2) / (β₁ / 4)))] with m hm1 hm2
    simp only [Function.comp_def, Real.rpow_one] at hm1 hm2
    have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hm2)
    have hlt1 : Real.log (Real.log (m : ℝ)) < (β₁ / 4) * Real.log (m : ℝ) :=
      (div_lt_iff₀ hlm_pos).mp hm1
    have hle2 : C₂ + 2 ≤ (β₁ / 4) * Real.log (m : ℝ) := by
      have := le_trans (le_max_right _ _) hm2
      rwa [div_le_iff₀ (by positivity : 0 < β₁ / 4), mul_comm] at this
    linarith
  have h5 : ∀ᶠ m : ℕ in atTop,
      Real.exp ((1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2) ≤
        (m : ℝ) ^ (γ / 2) := by
    have hll := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have hlim := (hll.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    set c_fac : ℝ := (1 - ε₀) * Real.log 2
    have hc_pos : 0 < c_fac := mul_pos (by linarith) hlog2_pos
    filter_upwards [(tendsto_order.mp hlim).2 (γ / (4 * c_fac)) (by positivity),
      (tendsto_atTop.mp hlog) (max 2 ((C₂ + 2) / (γ / (4 * c_fac)))),
      eventually_ge_atTop 2] with m hm1 hm2 hm_ge
    simp only [Function.comp_def, Real.rpow_one] at hm1 hm2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hm2)
    have hlt1 : Real.log (Real.log (m : ℝ)) < (γ / (4 * c_fac)) * Real.log (m : ℝ) :=
      (div_lt_iff₀ hlm_pos).mp hm1
    have hle2 : C₂ + 2 ≤ (γ / (4 * c_fac)) * Real.log (m : ℝ) := by
      have := le_trans (le_max_right _ _) hm2
      rwa [div_le_iff₀ (by positivity : 0 < γ / (4 * c_fac)), mul_comm] at this
    have hexp_le : (1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2 ≤
        (γ / 2) * Real.log (m : ℝ) := by
      have hhalf : γ / (4 * c_fac) + γ / (4 * c_fac) = γ / (2 * c_fac) := by
        field_simp [hc_pos.ne']; ring
      have hsum : Real.log (Real.log (m : ℝ)) + C₂ + 2 ≤
          (γ / (2 * c_fac)) * Real.log (m : ℝ) := by
        rw [← hhalf, add_mul]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hc_pos.le
      have hEq : c_fac * ((γ / (2 * c_fac)) * Real.log (m : ℝ)) = (γ / 2) * Real.log (m : ℝ) := by
        field_simp [hc_pos.ne']
      have hL : (1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2 =
          c_fac * (Real.log (Real.log (m : ℝ)) + C₂ + 2) := by dsimp only [c_fac]; ring
      linarith
    rw [Real.rpow_def_of_pos hm0, mul_comm (Real.log (m : ℝ)) (γ / 2)]
    exact Real.exp_le_exp.mpr hexp_le
  have h6 : ∀ᶠ m : ℕ in atTop,
      C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m : ℝ) ^ (γ / 2) ≤ (δ₀ / 4) * Real.log (m : ℝ) := by
    have hlim := tendsto_log_pow_div_rpow 1 (show 0 < γ / 2 by positivity)
    have hlim0 := tendsto_log_pow_div_rpow 0 (show 0 < γ / 2 by positivity)
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.mp hlim).2 (δ₀ / (8 * C_ap * δ₀ + 1)) (by positivity),
      (tendsto_order.mp hlim0).2 (δ₀ / (24 * C_ap + 1)) (by positivity),
      (tendsto_atTop.mp hlog) 1] with m hm1 hm0 hlm
    simp only [Function.comp_def, pow_one, pow_zero, one_div] at hm1 hm0 hlm
    have hsplit : C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m : ℝ) ^ (γ / 2) =
        C_ap * δ₀ * (Real.log (m : ℝ) / (m : ℝ) ^ (γ / 2)) +
        3 * C_ap * ((m : ℝ) ^ (γ / 2))⁻¹ := by ring
    rw [hsplit]
    have hA : C_ap * δ₀ * (Real.log (m : ℝ) / (m : ℝ) ^ (γ / 2)) ≤ (δ₀ / 8) * Real.log (m : ℝ) := by
      have h1 : C_ap * δ₀ * (Real.log (m : ℝ) / (m : ℝ) ^ (γ / 2)) ≤
          C_ap * δ₀ * (δ₀ / (8 * C_ap * δ₀ + 1)) :=
        mul_le_mul_of_nonneg_left hm1.le (by positivity)
      have h2 : C_ap * δ₀ * (δ₀ / (8 * C_ap * δ₀ + 1)) ≤ δ₀ / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hB : 3 * C_ap * ((m : ℝ) ^ (γ / 2))⁻¹ ≤ (δ₀ / 8) * Real.log (m : ℝ) := by
      have h1 : 3 * C_ap * ((m : ℝ) ^ (γ / 2))⁻¹ ≤ 3 * C_ap * (δ₀ / (24 * C_ap + 1)) :=
        mul_le_mul_of_nonneg_left hm0.le (by positivity)
      have h2 : 3 * C_ap * (δ₀ / (24 * C_ap + 1)) ≤ δ₀ / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    linarith
  have h7 : ∀ᶠ m : ℕ in atTop, C₂ + 2 ≤ (δ₀ / 4) * Real.log (m : ℝ) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_atTop.mp hlog) ((C₂ + 2) / (δ₀ / 4))] with m hm
    simp only [Function.comp_def] at hm
    rwa [div_le_iff₀ (by positivity : 0 < δ₀ / 4), mul_comm] at hm
  filter_upwards [h1, h2, h3, h4, h5, h6, h7,
    (tendsto_order.mp hlim_size).2 (ε / 4) (by positivity),
    (tendsto_order.mp hlim_cheb).2 (ε / 4) (by positivity),
    (tendsto_order.mp hlim_parseval).2 (ε / 4) (by positivity),
    (tendsto_order.mp hlim_miss).2 (ε / 4) (by positivity)] with m
    hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11
  exact ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩

private noncomputable def parsevalVar (m : ℕ) [NeZero m] (S₁ : Finset ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ S₁.card) *
    ∑ a : (ZMod m)ˣ, ((subsetProdCount m S₁ a : ℝ) - (2 : ℝ) ^ S₁.card / (m.totient : ℝ)) ^ 2

private lemma bad2_bound {P₁ : Finset ℕ} (hP₁_prime : ∀ p ∈ P₁, p.Prime)
    {ε₀ β₁ m_log ε : ℝ} (hε₀_pos : 0 < ε₀) (hβ₁_pos : 0 < β₁) (hlogm_pos : 0 < m_log)
    (hμ₁_ge : (β₁ / 2) * m_log ≤ ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ))
    (hbad2_lt : 1 / (ε₀ ^ 2 * ((β₁ / 2) * m_log)) < ε / 4) :
    ∑ S₁ ∈ P₁.powerset.filter (fun S₁ => (S₁.card : ℝ) < (1 - ε₀) * ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)),
      primeWeight P₁ S₁ < ε / 4 := by
  classical
  set μ₁ : ℝ := ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le (mul_pos (by positivity) hlogm_pos) hμ₁_ge
  have hmark := markov_primeWeight hP₁_prime
    (f := fun S₁ => ((S₁.card : ℝ) - μ₁) ^ 2)
    (fun _ _ => sq_nonneg _)
    (show 0 < (ε₀ * μ₁) ^ 2 by positivity)
  rw [expect_card_sub_sq] at hmark
  have hsub : P₁.powerset.filter (fun S₁ => (S₁.card : ℝ) < (1 - ε₀) * μ₁) ⊆
      P₁.powerset.filter (fun S₁ => (ε₀ * μ₁) ^ 2 ≤ ((S₁.card : ℝ) - μ₁) ^ 2) := by
    intro S₁ hS₁
    obtain ⟨hpow, hlt⟩ := Finset.mem_filter.mp hS₁
    rw [Finset.mem_filter]
    refine ⟨hpow, ?_⟩
    have h1 : ε₀ * μ₁ ≤ μ₁ - (S₁.card : ℝ) := by linarith
    have h2 : (ε₀ * μ₁) ^ 2 ≤ (μ₁ - (S₁.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith [show (μ₁ - (S₁.card : ℝ)) ^ 2 = ((S₁.card : ℝ) - μ₁) ^ 2 by ring]
  have hvar_le : ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) ≤ μ₁ := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hP₁_prime p hp).pos
    have hr : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := div_pos one_pos hp_pos
    nlinarith only [hr]
  calc ∑ S₁ ∈ P₁.powerset.filter (fun S₁ => (S₁.card : ℝ) < (1 - ε₀) * μ₁), primeWeight P₁ S₁
    ≤ ∑ S₁ ∈ P₁.powerset.filter (fun S₁ => (ε₀ * μ₁) ^ 2 ≤ ((S₁.card : ℝ) - μ₁) ^ 2),
        primeWeight P₁ S₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => primeWeight_nonneg hP₁_prime
    _ ≤ (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) * (1 - (1 : ℝ) / (p : ℝ))) / (ε₀ * μ₁) ^ 2 := hmark
    _ ≤ μ₁ / (ε₀ * μ₁) ^ 2 := div_le_div_of_nonneg_right hvar_le (by positivity)
    _ = 1 / (ε₀ ^ 2 * μ₁) := by field_simp
    _ ≤ 1 / (ε₀ ^ 2 * ((β₁ / 2) * m_log)) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hμ₁_ge (sq_nonneg _)
    _ < ε / 4 := hbad2_lt

private lemma bad3_bound {m Y₁ : ℕ} [NeZero m] (hm3 : 3 ≤ m)
    {C₄ γ ε : ℝ}
    (hC₄ : ∀ (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∑ p ∈ (Finset.Ioc m Y₁).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ≤
        2 * Real.log (Real.log (m : ℝ)) + C₄)
    (hbad3_lt : Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (γ / 2) < ε / 4) :
    let P₁ := (Finset.Ioc m Y₁).filter Nat.Prime
    ∑ S₁ ∈ P₁.powerset.filter (fun S₁ => (m : ℝ) ^ (γ / 2) ≤ parsevalVar m S₁),
      primeWeight P₁ S₁ < ε / 4 := by
  classical
  set P₁ : Finset ℕ := (Finset.Ioc m Y₁).filter Nat.Prime
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hP₁_prime : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₁_cop : ∀ p ∈ P₁, Nat.Coprime p m := fun p hp => by
    have hprime := hP₁_prime p hp
    have hgt : m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (hprime.coprime_iff_not_dvd).mpr fun hdvd =>
      Nat.not_le_of_gt hgt (Nat.le_of_dvd (by omega) hdvd)
  have hV_nonneg : ∀ S₁ ∈ P₁.powerset, 0 ≤ parsevalVar m S₁ := fun S₁ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmark := markov_primeWeight hP₁_prime hV_nonneg (Real.rpow_pos_of_pos hm_pos (γ / 2))
  have hEV_le : ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ * parsevalVar m S₁ ≤
      Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 := by
    unfold parsevalVar
    rw [expect_parseval_weighted hP₁_cop]
    set E := Finset.univ.erase (1 : DirichletCharacter ℂ m)
    have hterm_le : ∀ χ ∈ E, ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) ≤
        Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 := by
      intro χ hχ
      have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      have hprod_exp : ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) ≤
          Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod ?_ ?_
        · intro p hp
          have hnorm : ‖χ (p : ZMod m)‖ ≤ 1 := χ.norm_le_one _
          have hre_ge : -1 ≤ (χ (p : ZMod m)).re := by
            have := neg_abs_le (χ (p : ZMod m)).re
            have habs := Complex.abs_re_le_norm (χ (p : ZMod m))
            linarith
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP₁_prime p hp).two_le
          have hdiv : -(1 / (p : ℝ)) ≤ (χ (p : ZMod m)).re / (p : ℝ) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right hre_ge (by positivity)
          have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith only [hp2]
          linarith only [hdiv, h1p]
        · intro p _
          rw [add_comm]
          exact Real.add_one_le_exp _
      have hre_le := hC₄ χ hχ_ne
      calc ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ))
        ≤ Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := hprod_exp
        _ ≤ Real.exp (2 * Real.log (Real.log (m : ℝ)) + C₄) := Real.exp_le_exp.mpr hre_le
        _ = Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 := by
          rw [Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hlogm_pos,
            Real.rpow_two, mul_comm]
    have hsum_E : ∑ χ ∈ E, ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) ≤
        (m.totient : ℝ) * (Real.exp C₄ * (Real.log (m : ℝ)) ^ 2) := by
      calc ∑ χ ∈ E, ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ))
        ≤ ∑ _χ ∈ E, (Real.exp C₄ * (Real.log (m : ℝ)) ^ 2) := Finset.sum_le_sum hterm_le
        _ = (E.card : ℝ) * (Real.exp C₄ * (Real.log (m : ℝ)) ^ 2) := by simp
        _ ≤ (m.totient : ℝ) * (Real.exp C₄ * (Real.log (m : ℝ)) ^ 2) := by
          gcongr
          have hcardE : E.card ≤ Fintype.card (DirichletCharacter ℂ m) := Finset.card_le_univ E
          have hcardD : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
            rw [← Nat.card_eq_fintype_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
          exact_mod_cast hcardD ▸ hcardE
    have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc (1 / (m.totient : ℝ)) * ∑ χ ∈ E, ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ))
      ≤ (1 / (m.totient : ℝ)) * ((m.totient : ℝ) * (Real.exp C₄ * (Real.log (m : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_E (by positivity)
      _ = Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 := by field_simp
  calc ∑ S₁ ∈ P₁.powerset.filter (fun S₁ => (m : ℝ) ^ (γ / 2) ≤ parsevalVar m S₁),
        primeWeight P₁ S₁
    ≤ (∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ * parsevalVar m S₁) / (m : ℝ) ^ (γ / 2) := hmark
    _ ≤ Real.exp C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (γ / 2) :=
      div_le_div_of_nonneg_right hEV_le (Real.rpow_pos_of_pos hm_pos (γ / 2)).le
    _ < ε / 4 := hbad3_lt

private lemma miss_cond_bound {m Y₁ Y₂ : ℕ} [NeZero m] (hm3 : 3 ≤ m)
    (hY1_gt_m : m < Y₁) (hY1_le_Y2 : Y₁ ≤ Y₂)
    {C₂ C_ap δ₀ β₁ β₂ γ ε₀ : ℝ}
    (hCap_pos : 0 < C_ap) (hδ₀_pos : 0 < δ₀) (hε₀_lt_one : ε₀ < 1)
    (hβ_diff : β₂ - β₁ = δ₀)
    (hexp_margin : (1 - ε₀) * (β₁ * Real.log 2) = 1 + 3 / 2 * γ)
    (hloglogY1_ge : β₁ * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (Y₁ : ℝ)))
    (hloglogY1_le : Real.log (Real.log (Y₁ : ℝ)) ≤ β₁ * Real.log (m : ℝ))
    (hloglogY2_ge : β₂ * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (Y₂ : ℝ)))
    (hloglogY2_le : Real.log (Real.log (Y₂ : ℝ)) ≤ β₂ * Real.log (m : ℝ))
    (hexp_m : Real.exp ((1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2) ≤
      (m : ℝ) ^ (γ / 2))
    (hB_small : C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m : ℝ) ^ (γ / 2) ≤
      (δ₀ / 4) * Real.log (m : ℝ))
    (hμ2_lo : C₂ + 2 ≤ (δ₀ / 4) * Real.log (m : ℝ))
    (hC₂ : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - C₂ ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hCap : ∀ (a : ℕ), Nat.Coprime a m →
      ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        C_ap * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1) / (m.totient : ℝ))
    (S₁ : Finset ℕ)
    (hcard_ge : (1 - ε₀) * (∑ p ∈ (Finset.Ioc m Y₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (S₁.card : ℝ))
    (hV_lt : parsevalVar m S₁ < (m : ℝ) ^ (γ / 2)) :
    let P₂ := (Finset.Ioc Y₁ Y₂).filter Nat.Prime
    ∑ S₂ ∈ P₂.powerset.filter (fun S₂ =>
        ∀ T₁ ⊆ S₁, ∀ q ∈ S₂, ¬ (((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m])),
      primeWeight P₂ S₂ ≤ (m : ℝ) ^ (-(δ₀ / 2)) := by
  classical
  set P₁ : Finset ℕ := (Finset.Ioc m Y₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc Y₁ Y₂).filter Nat.Prime
  set μ₁ : ℝ := ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_le_m : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hP₂_prime : ∀ p ∈ P₂, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂_cop : ∀ p ∈ P₂, Nat.Coprime p m := fun p hp => by
    have hprime := hP₂_prime p hp
    have hgt : Y₁ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (hprime.coprime_iff_not_dvd).mpr fun hdvd =>
      Nat.not_le_of_gt (lt_trans hY1_gt_m hgt) (Nat.le_of_dvd (by omega) hdvd)
  have hμ₁_ge_raw : β₁ * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - C₂ - 1 ≤ μ₁ := by
    have hlo := hC₂ m Y₁ (by omega) hY1_gt_m.le
    linarith only [hlo, hloglogY1_ge]
  have h2_ge : (m : ℝ) ^ (1 + γ) ≤ (2 : ℝ) ^ S₁.card := by
    have hlog_lhs : (1 + γ) * Real.log (m : ℝ) ≤ (S₁.card : ℝ) * Real.log 2 := by
      have hstep1 : (1 - ε₀) * (β₁ * Real.log (m : ℝ) - (Real.log (Real.log (m : ℝ)) + C₂ + 2)) *
          Real.log 2 ≤ (S₁.card : ℝ) * Real.log 2 := by
        have h1 : β₁ * Real.log (m : ℝ) - (Real.log (Real.log (m : ℝ)) + C₂ + 2) ≤ μ₁ := by
          linarith only [hμ₁_ge_raw]
        have h2 : (1 - ε₀) * (β₁ * Real.log (m : ℝ) - (Real.log (Real.log (m : ℝ)) + C₂ + 2)) ≤
            (S₁.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left h1 (by linarith only [hε₀_lt_one])) hcard_ge
        exact mul_le_mul_of_nonneg_right h2 hlog2_pos.le
      have hstep2 : (1 - ε₀) * (Real.log (Real.log (m : ℝ)) + C₂ + 2) * Real.log 2 ≤
          (γ / 2) * Real.log (m : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hexp_m
        rw [Real.log_exp, Real.log_rpow hm_pos] at h
        exact h
      have hstep3 : (1 - ε₀) * (β₁ * Real.log (m : ℝ)) * Real.log 2 =
          (1 + 3 / 2 * γ) * Real.log (m : ℝ) := by
        calc (1 - ε₀) * (β₁ * Real.log (m : ℝ)) * Real.log 2
          = ((1 - ε₀) * (β₁ * Real.log 2)) * Real.log (m : ℝ) := by ring
          _ = (1 + 3 / 2 * γ) * Real.log (m : ℝ) := by rw [hexp_margin]
      linarith only [hstep1, hstep2, hstep3]
    calc (m : ℝ) ^ (1 + γ) = Real.exp ((1 + γ) * Real.log (m : ℝ)) := by
          rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ Real.exp ((S₁.card : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_lhs
      _ = (2 : ℝ) ^ S₁.card := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  set Z := Finset.univ.filter (fun a : (ZMod m)ˣ => subsetProdCount m S₁ a = 0)
  have hZ_frac : (Z.card : ℝ) / (m.totient : ℝ) ≤ 1 / (m : ℝ) ^ (γ / 2) := by
    have hEC := empty_classes_card_le (m := m) S₁
    have hEC' : (Z.card : ℝ) * ((2 : ℝ) ^ S₁.card / ((m.totient : ℝ) ^ 2)) ≤ (m : ℝ) ^ (γ / 2) :=
      hEC.trans hV_lt.le
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ S₁.card := by positivity
    have hZ_le : (Z.card : ℝ) / (m.totient : ℝ) ≤
        (m.totient : ℝ) * (m : ℝ) ^ (γ / 2) / (2 : ℝ) ^ S₁.card := by
      rw [div_le_div_iff₀ htot_pos h2_pos]
      have hmul := mul_le_mul_of_nonneg_right hEC' (sq_nonneg (m.totient : ℝ))
      have hEq : (Z.card : ℝ) * ((2 : ℝ) ^ S₁.card / (m.totient : ℝ) ^ 2) * (m.totient : ℝ) ^ 2 =
          (Z.card : ℝ) * (2 : ℝ) ^ S₁.card := by field_simp
      linarith only [hmul, hEq]
    calc (Z.card : ℝ) / (m.totient : ℝ)
      ≤ (m.totient : ℝ) * (m : ℝ) ^ (γ / 2) / (2 : ℝ) ^ S₁.card := hZ_le
      _ ≤ (m : ℝ) * (m : ℝ) ^ (γ / 2) / (m : ℝ) ^ (1 + γ) := by gcongr
      _ = 1 / (m : ℝ) ^ (γ / 2) := by
        have h1 : (m : ℝ) * (m : ℝ) ^ (γ / 2) = (m : ℝ) ^ (1 + γ / 2) := by
          rw [Real.rpow_add hm_pos, Real.rpow_one]
        have h2 : (m : ℝ) ^ (1 + γ) = (m : ℝ) ^ (1 + γ / 2) * (m : ℝ) ^ (γ / 2) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
        rw [h1, h2]
        have hp1 : (m : ℝ) ^ (1 + γ / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        have hp2 : (m : ℝ) ^ (γ / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp
  let A : Finset ℕ := P₂.filter (fun q => ∃ T₁ ⊆ S₁, ((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m])
  have hAP₂ : A ⊆ P₂ := Finset.filter_subset _ _
  have hmiss_sub : P₂.powerset.filter (fun S₂ =>
        ∀ T₁ ⊆ S₁, ∀ q ∈ S₂, ¬ (((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m])) ⊆
      P₂.powerset.filter (fun S₂ => Disjoint S₂ A) := by
    intro S₂ hS₂
    obtain ⟨hpow, hmiss⟩ := Finset.mem_filter.mp hS₂
    rw [Finset.mem_filter]
    refine ⟨hpow, ?_⟩
    rw [Finset.disjoint_left]
    intro q hqS₂ hqA
    obtain ⟨_, T₁, hT₁, hmod⟩ := Finset.mem_filter.mp hqA
    exact hmiss T₁ hT₁ q hqS₂ hmod
  have hbad_primes : ∑ q ∈ P₂ \ A, (1 : ℝ) / (q : ℝ) ≤
      ∑ a ∈ Z, ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m]),
        (1 : ℝ) / (q : ℝ) := by
    have hsub_biU : P₂ \ A ⊆ Z.biUnion (fun a =>
        (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m])) := by
      intro q hq
      obtain ⟨hqP₂, hqnotA⟩ := Finset.mem_sdiff.mp hq
      have hqIoc : q ∈ Finset.Ioc Y₁ Y₂ := (Finset.mem_filter.mp hqP₂).1
      have hqPrime : q.Prime := hP₂_prime q hqP₂
      have huq : IsUnit (q : ZMod m) := (ZMod.isUnit_iff_coprime q m).mpr (hP₂_cop q hqP₂)
      let uq : (ZMod m)ˣ := huq.unit
      let a : (ZMod m)ˣ := uq⁻¹
      have haZ : a ∈ Z := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne0
        have hpos : 0 < subsetProdCount m S₁ a := Nat.pos_of_ne_zero hne0
        unfold subsetProdCount at hpos
        obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp hpos
        obtain ⟨hT₁_sub, hT₁_eq⟩ := Finset.mem_filter.mp hT₁
        apply hqnotA
        rw [Finset.mem_filter]
        refine ⟨hqP₂, T₁, Finset.mem_powerset.mp hT₁_sub, ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hT₁_eq, Nat.cast_one]
        have hcastq : (q : ZMod m) = (uq : ZMod m) := huq.unit_spec.symm
        rw [hcastq]
        dsimp only [a]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Finset.mem_biUnion]
      refine ⟨a, haZ, Finset.mem_filter.mpr ⟨hqIoc, hqPrime, ?_⟩⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      have ha_inv : a⁻¹ = uq := inv_inv uq
      rw [ha_inv, ZMod.natCast_zmod_val, huq.unit_spec]
    calc ∑ q ∈ P₂ \ A, (1 : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ Z.biUnion (fun a =>
          (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m])),
          (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_biU fun _ _ _ => by positivity
      _ ≤ ∑ a ∈ Z, ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m]),
          (1 : ℝ) / (q : ℝ) := by
        refine Finset.induction_on Z (by simp) ?_
        intro a s ha ih
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hui := Finset.sum_union_inter
          (s₁ := (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m]))
          (s₂ := s.biUnion (fun b =>
            (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ b⁻¹.val.val [MOD m])))
          (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
        have hnn : 0 ≤ ∑ q ∈ ((Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m])) ∩
            s.biUnion (fun b =>
              (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ b⁻¹.val.val [MOD m])),
            (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith only [hui, hnn, ih]
  have hbad_sum_le : ∑ q ∈ P₂ \ A, (1 : ℝ) / (q : ℝ) ≤ (δ₀ / 4) * Real.log (m : ℝ) := by
    have hterm : ∀ a ∈ Z,
        ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m]),
          (1 : ℝ) / (q : ℝ) ≤
        C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m.totient : ℝ) := by
      intro a _
      have hcop_a : Nat.Coprime a⁻¹.val.val m := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact a⁻¹.isUnit
      have h1 := hCap a⁻¹.val.val hcop_a
      refine h1.trans ?_
      apply div_le_div_of_nonneg_right _ htot_pos.le
      apply mul_le_mul_of_nonneg_left _ hCap_pos.le
      have hsub : (β₂ - β₁) * Real.log (m : ℝ) = δ₀ * Real.log (m : ℝ) := by rw [hβ_diff]
      linarith only [hloglogY2_le, hloglogY1_ge, hsub]
    calc ∑ q ∈ P₂ \ A, (1 : ℝ) / (q : ℝ)
      ≤ ∑ a ∈ Z, ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a⁻¹.val.val [MOD m]),
          (1 : ℝ) / (q : ℝ) := hbad_primes
      _ ≤ ∑ _a ∈ Z, C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m.totient : ℝ) :=
        Finset.sum_le_sum hterm
      _ = ((Z.card : ℝ) / (m.totient : ℝ)) * (C_ap * (δ₀ * Real.log (m : ℝ) + 3)) := by
        simp; ring
      _ ≤ (1 / (m : ℝ) ^ (γ / 2)) * (C_ap * (δ₀ * Real.log (m : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right hZ_frac (by positivity)
      _ = C_ap * (δ₀ * Real.log (m : ℝ) + 3) / (m : ℝ) ^ (γ / 2) := by ring
      _ ≤ (δ₀ / 4) * Real.log (m : ℝ) := hB_small
  have hP₂_sum_ge : (3 / 4) * δ₀ * Real.log (m : ℝ) ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := by
    have hlo := hC₂ Y₁ Y₂ (by omega) hY1_le_Y2
    have hsub : (β₂ - β₁) * Real.log (m : ℝ) = δ₀ * Real.log (m : ℝ) := by rw [hβ_diff]
    linarith only [hlo, hloglogY2_ge, hloglogY1_le, hμ2_lo, hsub]
  have hA_sum_ge : (δ₀ / 2) * Real.log (m : ℝ) ≤ ∑ q ∈ A, (1 : ℝ) / (q : ℝ) := by
    have hsplit : ∑ q ∈ P₂ \ A, (1 : ℝ) / (q : ℝ) + ∑ q ∈ A, (1 : ℝ) / (q : ℝ) =
        ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := Finset.sum_sdiff hAP₂
    linarith only [hsplit, hP₂_sum_ge, hbad_sum_le]
  calc ∑ S₂ ∈ P₂.powerset.filter (fun S₂ =>
          ∀ T₁ ⊆ S₁, ∀ q ∈ S₂, ¬ (((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m])),
        primeWeight P₂ S₂
    ≤ ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => Disjoint S₂ A), primeWeight P₂ S₂ :=
      Finset.sum_le_sum_of_subset_of_nonneg hmiss_sub fun _ _ _ => primeWeight_nonneg hP₂_prime
    _ = ∏ q ∈ A, (1 - 1 / (q : ℝ)) := expect_disjoint_from hAP₂
    _ ≤ ∏ q ∈ A, Real.exp (-(1 / (q : ℝ))) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro q hq
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hP₂_prime q (hAP₂ hq)).one_le
        rw [sub_nonneg, div_le_one (by linarith only [hq1])]
        exact hq1
      · intro q _
        have hexp1 := Real.add_one_le_exp (-(1 / (q : ℝ)))
        linarith only [hexp1]
    _ = Real.exp (-∑ q ∈ A, (1 : ℝ) / (q : ℝ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ Real.exp (-(δ₀ / 2) * Real.log (m : ℝ)) := by
      apply Real.exp_le_exp.mpr; linarith only [hA_sum_ge]
    _ = (m : ℝ) ^ (-(δ₀ / 2)) := by
      rw [Real.rpow_def_of_pos hm_pos, mul_comm]

/-- Main assembly theorem: combines the analytic bounds to prove `Erdos697.erdos_697.parts.ii`. -/
theorem erdos_697_parts_ii_of_bounds
    (h_log_div : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Y : ℕ, 2 ≤ Y →
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ C₁ * Real.log (Y : ℝ))
    (h_inv_lo : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - C₂ ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (h_re_chi : ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (m : ℕ) [NeZero m], 3 ≤ m →
      ∀ (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∀ Y : ℕ, m ≤ Y →
        ∑ p ∈ (Finset.Ioc m Y).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ≤
          2 * Real.log (Real.log (m : ℝ)) + C₄)
    (h_ap : ∃ C_ap : ℝ, 0 < C_ap ∧ ∀ (m a Y₁ Y₂ : ℕ), 3 ≤ m → Nat.Coprime a m →
      max (m ^ 12) 1000 ≤ Y₁ → Y₁ ≤ Y₂ →
      ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ q ≡ a [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        C_ap * (Real.log (Real.log (Y₂ : ℝ)) - Real.log (Real.log (Y₁ : ℝ)) + 1) / (m.totient : ℝ)) :
    ∀ {α : ℝ}, 1 / Real.log (2 : ℝ) < α → Tendsto (my_density · α) atTop (𝓝 1) := by
  classical
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h_log_div
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := h_inv_lo
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := h_re_chi
  obtain ⟨C_ap, hCap_pos, hCap⟩ := h_ap
  intro α hα
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  set δ₀ : ℝ := (α - 1 / Real.log 2) / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  set β₁ : ℝ := 1 / Real.log 2 + 2 * δ₀
  set β₂ : ℝ := 1 / Real.log 2 + 3 * δ₀
  have hβ₁_gt_one : 1 < β₁ := by
    have hlog2_lt_one : Real.log (2 : ℝ) < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hinv_gt_one : 1 < 1 / Real.log (2 : ℝ) := (one_lt_div hlog2_pos).mpr hlog2_lt_one
    dsimp only [β₁]; linarith
  have hβ₁_lt_β₂ : β₁ < β₂ := by dsimp only [β₁, β₂]; linarith
  have hβ₂_lt_α : β₂ < α := by dsimp only [β₂, δ₀]; linarith
  have hβ₁_log2 : β₁ * Real.log 2 = 1 + 2 * δ₀ * Real.log 2 := by
    dsimp only [β₁]; field_simp
  set γ : ℝ := δ₀ * Real.log 2
  have hγ_pos : 0 < γ := mul_pos hδ₀_pos hlog2_pos
  set ε₀ : ℝ := (γ / 2) / (β₁ * Real.log 2)
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    have : 0 < β₁ * Real.log 2 := by linarith
    positivity
  have hε₀_lt_one : ε₀ < 1 := by
    dsimp only [ε₀]
    rw [div_lt_one (by linarith)]
    linarith
  have hexp_margin : (1 - ε₀) * (β₁ * Real.log 2) = 1 + 3 / 2 * γ := by
    have hpos : β₁ * Real.log 2 ≠ 0 := by linarith
    dsimp only [ε₀]
    field_simp
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_m_big := eventually_params (C₁ := C₁) (C₂ := C₂) (C₄ := C₄) hCap_pos hε hδ₀_pos
    hβ₁_gt_one hβ₁_lt_β₂ hβ₂_lt_α hγ_pos hε₀_pos hε₀_lt_one
  rw [Filter.eventually_atTop] at hev_m_big
  obtain ⟨M₀, hM₀⟩ := hev_m_big
  refine ⟨M₀, fun m hm => ?_⟩
  obtain ⟨hm10, hY1_big, hY1_lt_Y2, hμ1_lo, hexp_m, hB_small, hμ2_lo,
    hbad1_lt, hbad2_lt, hbad3_lt, hbad4_lt⟩ := hM₀ m hm
  have hm3 : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  -- Define Y₁, Y₂, P₁, P₂, P = P₁ ∪ P₂
  set Y₁ : ℕ := ⌊Real.exp ((m : ℝ) ^ β₁)⌋₊
  set Y₂ : ℕ := ⌊Real.exp ((m : ℝ) ^ β₂)⌋₊
  have hY1_ge : max (m ^ 12) 1000 ≤ Y₁ := by
    refine Nat.le_floor ?_
    have : ((max (m ^ 12) 1000 : ℕ) : ℝ) ≤ ((max (m ^ 12) 1000 : ℕ) : ℝ) + 1 := by linarith
    exact this.trans hY1_big
  have hY1_gt_m : m < Y₁ := by
    have h1 : m < m ^ 12 := by
      calc m = m ^ 1 := (pow_one m).symm
        _ < m ^ 12 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (le_max_left _ _)) hY1_ge
  have hY1_le_Y2 : Y₁ ≤ Y₂ := Nat.floor_mono (by linarith)
  have hY2_ge_2 : 2 ≤ Y₂ := by omega
  have hY1_pos : (0 : ℝ) < Y₁ := by exact_mod_cast (show 0 < Y₁ by omega)
  have hY2_pos : (0 : ℝ) < Y₂ := by exact_mod_cast (show 0 < Y₂ by omega)
  have hY1_le_exp : (Y₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ β₁) := Nat.floor_le (Real.exp_pos _).le
  have hY2_le_exp : (Y₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ β₂) := Nat.floor_le (Real.exp_pos _).le
  have hexp_le_Y1 : Real.exp ((m : ℝ) ^ β₁) / 2 ≤ (Y₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ β₁))
    have hbig : 2 ≤ Real.exp ((m : ℝ) ^ β₁) := by
      have h1000 : (1000 : ℝ) ≤ ((max (m ^ 12) 1000 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right (m ^ 12) 1000
      linarith only [h1000, hY1_big]
    linarith only [hlt, hbig]
  have hexp_le_Y2 : Real.exp ((m : ℝ) ^ β₂) / 2 ≤ (Y₂ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ β₂))
    have hbig : 2 ≤ Real.exp ((m : ℝ) ^ β₂) := by
      have h1000 : (1000 : ℝ) ≤ ((max (m ^ 12) 1000 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right (m ^ 12) 1000
      linarith only [h1000, hY1_big, hY1_lt_Y2]
    linarith only [hlt, hbig]
  -- Log bounds for Y₁ and Y₂
  have hlogY1_le : Real.log (Y₁ : ℝ) ≤ (m : ℝ) ^ β₁ := by
    calc Real.log (Y₁ : ℝ) ≤ Real.log (Real.exp ((m : ℝ) ^ β₁)) := Real.log_le_log hY1_pos hY1_le_exp
      _ = (m : ℝ) ^ β₁ := Real.log_exp _
  have hlogY2_le : Real.log (Y₂ : ℝ) ≤ (m : ℝ) ^ β₂ := by
    calc Real.log (Y₂ : ℝ) ≤ Real.log (Real.exp ((m : ℝ) ^ β₂)) := Real.log_le_log hY2_pos hY2_le_exp
      _ = (m : ℝ) ^ β₂ := Real.log_exp _
  have hlogY1_ge : (m : ℝ) ^ β₁ / 2 ≤ Real.log (Y₁ : ℝ) := by
    have hge : Real.log (Real.exp ((m : ℝ) ^ β₁) / 2) ≤ Real.log (Y₁ : ℝ) :=
      Real.log_le_log (by positivity) hexp_le_Y1
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hge
    have hmβ1 : 2 ≤ (m : ℝ) ^ β₁ := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hm2 (by norm_num)
        _ ≤ (m : ℝ) ^ β₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ₁_gt_one.le
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have hlogY2_ge : (m : ℝ) ^ β₂ / 2 ≤ Real.log (Y₂ : ℝ) := by
    have hge : Real.log (Real.exp ((m : ℝ) ^ β₂) / 2) ≤ Real.log (Y₂ : ℝ) :=
      Real.log_le_log (by positivity) hexp_le_Y2
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hge
    have hmβ2 : 2 ≤ (m : ℝ) ^ β₂ := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hm2 (by norm_num)
        _ ≤ (m : ℝ) ^ β₂ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have hloglogY1_ge : β₁ * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (Y₁ : ℝ)) := by
    have h1 : Real.log ((m : ℝ) ^ β₁ / 2) ≤ Real.log (Real.log (Y₁ : ℝ)) :=
      Real.log_le_log (by positivity) hlogY1_ge
    rw [Real.log_div (Real.rpow_pos_of_pos hm_pos β₁).ne' (by norm_num),
      Real.log_rpow hm_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have hloglogY1_le : Real.log (Real.log (Y₁ : ℝ)) ≤ β₁ * Real.log (m : ℝ) := by
    have h1 : Real.log (Real.log (Y₁ : ℝ)) ≤ Real.log ((m : ℝ) ^ β₁) :=
      Real.log_le_log (by linarith [Real.rpow_pos_of_pos hm_pos β₁]) hlogY1_le
    rwa [Real.log_rpow hm_pos] at h1
  have hloglogY2_ge : β₂ * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (Y₂ : ℝ)) := by
    have h1 : Real.log ((m : ℝ) ^ β₂ / 2) ≤ Real.log (Real.log (Y₂ : ℝ)) :=
      Real.log_le_log (by positivity) hlogY2_ge
    rw [Real.log_div (Real.rpow_pos_of_pos hm_pos β₂).ne' (by norm_num),
      Real.log_rpow hm_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have hloglogY2_le : Real.log (Real.log (Y₂ : ℝ)) ≤ β₂ * Real.log (m : ℝ) := by
    have h1 : Real.log (Real.log (Y₂ : ℝ)) ≤ Real.log ((m : ℝ) ^ β₂) :=
      Real.log_le_log (by linarith [Real.rpow_pos_of_pos hm_pos β₂]) hlogY2_le
    rwa [Real.log_rpow hm_pos] at h1
  -- Define prime sets P₁, P₂, P = P₁ ∪ P₂
  set P₁ : Finset ℕ := (Finset.Ioc m Y₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc Y₁ Y₂).filter Nat.Prime
  set P : Finset ℕ := P₁ ∪ P₂
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hP₁_prime : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂_prime : ∀ p ∈ P₂, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim (hP₁_prime p) (hP₂_prime p)
  have hP₁_cop : ∀ p ∈ P₁, Nat.Coprime p m := fun p hp => by
    have hprime := hP₁_prime p hp
    have hgt : m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (hprime.coprime_iff_not_dvd).mpr fun hdvd =>
      Nat.not_le_of_gt hgt (Nat.le_of_dvd (by omega) hdvd)
  have hP₂_cop : ∀ p ∈ P₂, Nat.Coprime p m := fun p hp => by
    have hprime := hP₂_prime p hp
    have hgt : Y₁ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (hprime.coprime_iff_not_dvd).mpr fun hdvd =>
      Nat.not_le_of_gt (lt_trans hY1_gt_m hgt) (Nat.le_of_dvd (by omega) hdvd)
  have hP_sub : P ⊆ (Finset.Icc 1 Y₂).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp1
      rw [Finset.mem_Ioc] at hI
      exact ⟨⟨by omega, le_trans hI.2 hY1_le_Y2⟩, hpr⟩
    · obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp2
      rw [Finset.mem_Ioc] at hI
      exact ⟨⟨by omega, hI.2⟩, hpr⟩
  -- Define good event on S ⊆ P
  let Good (S : Finset ℕ) : Prop :=
    (∑ p ∈ S, Real.log (p : ℝ)) < (m : ℝ) ^ α ∧
    ∃ T₁ ⊆ S ∩ P₁, ∃ q ∈ S ∩ P₂,
      ((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m]
  -- Show Good (P.filter (· ∣ n)) implies the Erdos697 divisibility predicate and is Q-periodic
  set Q : ℕ := ∏ p ∈ P, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP_prime p hp).pos
  have hper : ∀ n, Good (P.filter (· ∣ (n + Q))) ↔ Good (P.filter (· ∣ n)) := by
    intro n
    have hfil : P.filter (· ∣ (n + Q)) = P.filter (· ∣ n) := by
      ext p
      simp only [Finset.mem_filter]
      refine and_congr_right fun hp => ?_
      exact Nat.dvd_add_left (Finset.dvd_prod_of_mem id hp)
    rw [hfil]
  have himp : ∀ n, Good (P.filter (· ∣ n)) →
      ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n := by
    intro n ⟨hsum_lt, T₁, hT₁, q, hq, hmod⟩
    set S := P.filter (· ∣ n)
    have hqS : q ∈ S := (Finset.mem_inter.mp hq).1
    have hqP₂ : q ∈ P₂ := (Finset.mem_inter.mp hq).2
    have hq_not_T₁ : q ∉ T₁ := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp (hT₁ h)).2 hqP₂
    set T := insert q T₁
    have hT_sub_S : T ⊆ S := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · exact hqS
      · exact (Finset.mem_inter.mp (hT₁ hp1)).1
    set d : ℕ := (∏ p ∈ T₁, p) * q
    have hd_eq : d = ∏ p ∈ T, p := by
      dsimp only [d, T]
      rw [Finset.prod_insert hq_not_T₁, mul_comm]
    refine ⟨d, hmod, ⟨?_, ?_⟩, ?_⟩
    · -- 1 < (d : ℝ)
      have hq_gt_1 : 1 < q := (hP₂_prime q hqP₂).one_lt
      have hprod_pos : 0 < ∏ p ∈ T₁, p :=
        Finset.prod_pos fun p hp => (hP₁_prime p (Finset.mem_inter.mp (hT₁ hp)).2).pos
      have hd_gt_1 : 1 < d := by
        dsimp only [d]
        exact lt_of_lt_of_le hq_gt_1 (Nat.le_mul_of_pos_left q hprod_pos)
      exact_mod_cast hd_gt_1
    · -- (d : ℝ) < Real.exp (m ^ α)
      have hd_pos : (0 : ℝ) < d := by
        rw [hd_eq]
        exact_mod_cast Finset.prod_pos fun p hp =>
          (hP_prime p (Finset.mem_filter.mp (hT_sub_S hp)).1).pos
      rw [← Real.log_lt_iff_lt_exp hd_pos]
      have hlog_d : Real.log (d : ℝ) = ∑ p ∈ T, Real.log (p : ℝ) := by
        rw [hd_eq, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (hP_prime p (Finset.mem_filter.mp (hT_sub_S hp)).1).ne_zero
      rw [hlog_d]
      refine lt_of_le_of_lt ?_ hsum_lt
      exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub_S fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (hP_prime p (Finset.mem_filter.mp hp).1).one_le)
    · -- d ∣ n
      rw [hd_eq]
      exact prod_primes_dvd
        (fun p hp => hP_prime p (Finset.mem_filter.mp (hT_sub_S hp)).1)
        (fun p hp => (Finset.mem_filter.mp (hT_sub_S hp)).2)
  -- Lower bound my_density m α by CRT density of Good
  have hδ_ge : ∑ S ∈ P.powerset.filter Good, primeWeight P S ≤ my_density m α := by
    rw [← crt_event_density hP_prime Good]
    exact density_ge_of_periodic_subset hQ_pos (fun n => Good (P.filter (· ∣ n))) hper himp
  have hδ_le : my_density m α ≤ 1 := delta_le_one m α
  -- Bound 1 - ∑ Good = ∑ ¬Good by sum of 4 bad events
  have hcomp : 1 - ∑ S ∈ P.powerset.filter Good, primeWeight P S =
      ∑ S ∈ P.powerset.filter (fun S => ¬ Good S), primeWeight P S := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset Good (fun S => primeWeight P S)
    rw [sum_primeWeight] at hsplit
    linarith
  -- Define the 4 bad predicates
  set μ₁ : ℝ := ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)
  have hμ₁_ge_raw : β₁ * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - C₂ - 1 ≤ μ₁ := by
    have hlo := hC₂ m Y₁ (by omega) hY1_gt_m.le
    linarith
  have hμ₁_ge_half : (β₁ / 2) * Real.log (m : ℝ) ≤ μ₁ := by linarith
  have hμ₁_pos : 0 < μ₁ := by linarith [mul_pos (show 0 < β₁ / 2 by positivity) hlogm_pos]
  let Bad1 (S : Finset ℕ) : Prop := (m : ℝ) ^ α ≤ ∑ p ∈ S, Real.log (p : ℝ)
  let Bad2 (S₁ : Finset ℕ) : Prop := (S₁.card : ℝ) < (1 - ε₀) * μ₁
  let Bad3 (S₁ : Finset ℕ) : Prop := (m : ℝ) ^ (γ / 2) ≤ parsevalVar m S₁
  let Miss (S₁ S₂ : Finset ℕ) : Prop :=
    ∀ T₁ ⊆ S₁, ∀ q ∈ S₂, ¬ (((∏ p ∈ T₁, p : ℕ) * q : ℕ) ≡ 1 [MOD m])
  -- Bound Bad1 probability
  have hBad1 : ∑ S ∈ P.powerset.filter Bad1, primeWeight P S < ε / 4 := by
    have hmark := markov_primeWeight hP_prime
      (f := fun S => ∑ p ∈ S, Real.log (p : ℝ))
      (fun S hS => Finset.sum_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (hP_prime p (Finset.mem_powerset.mp hS hp)).one_le))
      (Real.rpow_pos_of_pos hm_pos α)
    rw [expect_sum_real] at hmark
    have hsum_le : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ C₁ * (m : ℝ) ^ β₂ := by
      calc ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 Y₂).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
              (Nat.cast_nonneg p)
        _ ≤ C₁ * Real.log (Y₂ : ℝ) := hC₁ Y₂ hY2_ge_2
        _ ≤ C₁ * (m : ℝ) ^ β₂ := mul_le_mul_of_nonneg_left hlogY2_le hC₁_pos.le
    have hdiv_eq : C₁ * (m : ℝ) ^ β₂ / (m : ℝ) ^ α = C₁ * (m : ℝ) ^ (β₂ - α) := by
      rw [mul_div_assoc, ← Real.rpow_sub hm_pos]
    calc ∑ S ∈ P.powerset.filter Bad1, primeWeight P S
      ≤ (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) / (m : ℝ) ^ α := hmark
      _ ≤ (C₁ * (m : ℝ) ^ β₂) / (m : ℝ) ^ α :=
        div_le_div_of_nonneg_right hsum_le (Real.rpow_pos_of_pos hm_pos α).le
      _ = C₁ * (m : ℝ) ^ (β₂ - α) := hdiv_eq
      _ < ε / 4 := hbad1_lt
  have hBad2 : ∑ S₁ ∈ P₁.powerset.filter Bad2, primeWeight P₁ S₁ < ε / 4 :=
    bad2_bound hP₁_prime hε₀_pos (by linarith only [hβ₁_gt_one]) hlogm_pos hμ₁_ge_half hbad2_lt
  have hBad3 : ∑ S₁ ∈ P₁.powerset.filter Bad3, primeWeight P₁ S₁ < ε / 4 :=
    bad3_bound hm3 (fun χ hχ => hC₄ m hm3 χ hχ Y₁ hY1_gt_m.le) hbad3_lt
  have hMiss_cond : ∀ S₁ ∈ P₁.powerset, ¬ Bad2 S₁ → ¬ Bad3 S₁ →
      ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => Miss S₁ S₂), primeWeight P₂ S₂ ≤
        (m : ℝ) ^ (-(δ₀ / 2)) := fun S₁ _ hnb2 hnb3 =>
    miss_cond_bound hm3 hY1_gt_m hY1_le_Y2 hCap_pos hδ₀_pos hε₀_lt_one
      (by dsimp only [β₁, β₂]; ring) hexp_margin hloglogY1_ge hloglogY1_le hloglogY2_ge
      hloglogY2_le hexp_m hB_small hμ2_lo hC₂
      (fun a ha => hCap m a Y₁ Y₂ hm3 ha hY1_ge hY1_le_Y2) S₁ (not_lt.mp hnb2) (not_le.mp hnb3)
  -- Combine all 4 bad events via union bound on P = P₁ ∪ P₂
  have hnotGood_le : ∑ S ∈ P.powerset.filter (fun S => ¬ Good S), primeWeight P S < ε := by
    -- Split ¬Good S into Bad1 S ∨ (Bad2 (S∩P₁) ∨ Bad3 (S∩P₁) ∨ (¬Bad2 ∧ ¬Bad3 ∧ Miss))
    let F_rest (S : Finset ℕ) : ℝ :=
      if Bad2 (S ∩ P₁) then 1 else 0
    let F_bad3 (S : Finset ℕ) : ℝ :=
      if Bad3 (S ∩ P₁) then 1 else 0
    let F_miss (S : Finset ℕ) : ℝ :=
      if ¬ Bad2 (S ∩ P₁) ∧ ¬ Bad3 (S ∩ P₁) ∧ Miss (S ∩ P₁) (S ∩ P₂) then 1 else 0
    let F_bad1 (S : Finset ℕ) : ℝ :=
      if Bad1 S then 1 else 0
    have hpt : ∀ S ∈ P.powerset,
        (if ¬ Good S then (1 : ℝ) else 0) ≤ F_bad1 S + F_rest S + F_bad3 S + F_miss S := by
      intro S _
      by_cases hG : Good S
      · rw [if_neg (not_not.mpr hG)]
        dsimp only [F_bad1, F_rest, F_bad3, F_miss]
        split_ifs <;> norm_num
      · rw [if_pos hG]
        dsimp only [F_bad1, F_rest, F_bad3, F_miss]
        by_cases h1 : Bad1 S
        · rw [if_pos h1]; split_ifs <;> norm_num
        · by_cases h2 : Bad2 (S ∩ P₁)
          · rw [if_neg h1, if_pos h2]; split_ifs <;> norm_num
          · by_cases h3 : Bad3 (S ∩ P₁)
            · rw [if_neg h1, if_neg h2, if_pos h3]; split_ifs <;> norm_num
            · have hm : Miss (S ∩ P₁) (S ∩ P₂) := by
                intro T₁ hT₁ q hq hmod
                apply hG
                exact ⟨not_le.mp h1, T₁, hT₁, q, hq, hmod⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos ⟨h2, h3, hm⟩]
              norm_num
    have hsum_le : ∑ S ∈ P.powerset.filter (fun S => ¬ Good S), primeWeight P S ≤
        (∑ S ∈ P.powerset, primeWeight P S * F_bad1 S) +
        (∑ S ∈ P.powerset, primeWeight P S * F_rest S) +
        (∑ S ∈ P.powerset, primeWeight P S * F_bad3 S) +
        (∑ S ∈ P.powerset, primeWeight P S * F_miss S) := by
      have hL : ∑ S ∈ P.powerset.filter (fun S => ¬ Good S), primeWeight P S =
          ∑ S ∈ P.powerset, primeWeight P S * (if ¬ Good S then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S hS => ?_
      have hmul := mul_le_mul_of_nonneg_left (hpt S hS) (primeWeight_nonneg (S := S) hP_prime)
      linarith only [hmul]
    have hE1 : ∑ S ∈ P.powerset, primeWeight P S * F_bad1 S < ε / 4 := by
      have heq : ∑ S ∈ P.powerset, primeWeight P S * F_bad1 S =
          ∑ S ∈ P.powerset.filter Bad1, primeWeight P S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by dsimp only [F_bad1]; split_ifs <;> ring
      rw [heq]; exact hBad1
    have hinter1 : ∀ S₁ ∈ P₁.powerset, ∀ S₂ ∈ P₂.powerset, (S₁ ∪ S₂) ∩ P₁ = S₁ := by
      intro S₁ hS₁ S₂ hS₂
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxP₁⟩
        · exact hx1
        · exact absurd (Finset.mem_powerset.mp hS₂ hx2) (Finset.disjoint_left.mp hdisj hxP₁)
      · intro hx1
        exact ⟨Or.inl hx1, Finset.mem_powerset.mp hS₁ hx1⟩
    have hinter2 : ∀ S₁ ∈ P₁.powerset, ∀ S₂ ∈ P₂.powerset, (S₁ ∪ S₂) ∩ P₂ = S₂ := by
      intro S₁ hS₁ S₂ hS₂
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxP₂⟩
        · exact absurd hxP₂ (Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hS₁ hx1))
        · exact hx2
      · intro hx2
        exact ⟨Or.inr hx2, Finset.mem_powerset.mp hS₂ hx2⟩
    have hE2 : ∑ S ∈ P.powerset, primeWeight P S * F_rest S < ε / 4 := by
      rw [expect_union_disjoint hdisj F_rest]
      have hinner : ∀ S₁ ∈ P₁.powerset,
          ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_rest (S₁ ∪ S₂) =
            if Bad2 S₁ then 1 else 0 := by
        intro S₁ hS₁
        calc ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_rest (S₁ ∪ S₂)
          = ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * (if Bad2 S₁ then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun S₂ hS₂ => by dsimp only [F_rest]; rw [hinter1 S₁ hS₁ S₂ hS₂]
          _ = (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂) * (if Bad2 S₁ then (1 : ℝ) else 0) := by
            rw [Finset.sum_mul]
          _ = if Bad2 S₁ then 1 else 0 := by rw [sum_primeWeight, one_mul]
      have heq : ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
            (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_rest (S₁ ∪ S₂)) =
          ∑ S₁ ∈ P₁.powerset.filter Bad2, primeWeight P₁ S₁ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
        rw [hinner S₁ hS₁]
        split_ifs <;> ring
      rw [heq]; exact hBad2
    have hE3 : ∑ S ∈ P.powerset, primeWeight P S * F_bad3 S < ε / 4 := by
      rw [expect_union_disjoint hdisj F_bad3]
      have hinner : ∀ S₁ ∈ P₁.powerset,
          ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_bad3 (S₁ ∪ S₂) =
            if Bad3 S₁ then 1 else 0 := by
        intro S₁ hS₁
        calc ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_bad3 (S₁ ∪ S₂)
          = ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * (if Bad3 S₁ then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun S₂ hS₂ => by dsimp only [F_bad3]; rw [hinter1 S₁ hS₁ S₂ hS₂]
          _ = (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂) * (if Bad3 S₁ then (1 : ℝ) else 0) := by
            rw [Finset.sum_mul]
          _ = if Bad3 S₁ then 1 else 0 := by rw [sum_primeWeight, one_mul]
      have heq : ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
            (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_bad3 (S₁ ∪ S₂)) =
          ∑ S₁ ∈ P₁.powerset.filter Bad3, primeWeight P₁ S₁ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
        rw [hinner S₁ hS₁]
        split_ifs <;> ring
      rw [heq]; exact hBad3
    have hE4 : ∑ S ∈ P.powerset, primeWeight P S * F_miss S < ε / 4 := by
      rw [expect_union_disjoint hdisj F_miss]
      have hinner_le : ∀ S₁ ∈ P₁.powerset,
          ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_miss (S₁ ∪ S₂) ≤
            (m : ℝ) ^ (-(δ₀ / 2)) := by
        intro S₁ hS₁
        by_cases hok : ¬ Bad2 S₁ ∧ ¬ Bad3 S₁
        · have heq : ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_miss (S₁ ∪ S₂) =
              ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => Miss S₁ S₂), primeWeight P₂ S₂ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
            dsimp only [F_miss]
            rw [hinter1 S₁ hS₁ S₂ hS₂, hinter2 S₁ hS₁ S₂ hS₂]
            by_cases hm : Miss S₁ S₂
            · rw [if_pos ⟨hok.1, hok.2, hm⟩, if_pos hm, mul_one]
            · rw [if_neg (fun h => hm h.2.2), if_neg hm, mul_zero]
          rw [heq]
          exact hMiss_cond S₁ hS₁ hok.1 hok.2
        · have h0 : ∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_miss (S₁ ∪ S₂) = 0 := by
            refine Finset.sum_eq_zero fun S₂ hS₂ => ?_
            dsimp only [F_miss]
            rw [hinter1 S₁ hS₁ S₂ hS₂, if_neg (fun h => hok ⟨h.1, h.2.1⟩), mul_zero]
          rw [h0]
          exact (Real.rpow_pos_of_pos hm_pos _).le
      calc ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ *
            (∑ S₂ ∈ P₂.powerset, primeWeight P₂ S₂ * F_miss (S₁ ∪ S₂))
        ≤ ∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁ * (m : ℝ) ^ (-(δ₀ / 2)) :=
          Finset.sum_le_sum fun S₁ hS₁ =>
            mul_le_mul_of_nonneg_left (hinner_le S₁ hS₁) (primeWeight_nonneg hP₁_prime)
        _ = (∑ S₁ ∈ P₁.powerset, primeWeight P₁ S₁) * (m : ℝ) ^ (-(δ₀ / 2)) := by
          rw [← Finset.sum_mul]
        _ = (m : ℝ) ^ (-(δ₀ / 2)) := by rw [sum_primeWeight, one_mul]
        _ < ε / 4 := hbad4_lt
    linarith only [hsum_le, hE1, hE2, hE3, hE4]
  rw [Real.dist_eq, abs_of_nonpos (by linarith only [hδ_le])]
  linarith only [hδ_ge, hcomp, hnotGood_le]

end Erdos697Main

-- The upstream `Erdos697.δ` chooses from `Erdos697.density_exists`, which is left as `sorry`
-- upstream in formal-conjectures. We proved `Erdos697Main.my_density_exists` above without
-- `sorry`; by proof irrelevance, `Erdos697Main.my_density` is definitionally equal to
-- `_root_.Erdos697.δ`. We check definitional equality against `_root_.Erdos697.erdos_697.parts.ii`
-- below (and `oma_guard` checks exact kernel equality against `_root_.Erdos697.erdos_697.parts.ii`).
namespace OMA.Erdos697

theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / Real.log 2 < α) :
    Filter.Tendsto (Erdos697Main.my_density · α) Filter.atTop (nhds 1) :=
  Erdos697Main.erdos_697_parts_ii_of_bounds
    Erdos697LChi.sum_log_div_prime_le
    Erdos697LChi.sum_inv_prime_lower
    Erdos697LChi.sum_re_char_div_prime_le
    Erdos697Sieve.sum_inv_prime_ap_le
    hα

end OMA.Erdos697

theorem OMA.solution : type_of% @Erdos697.erdos_697.parts.ii := by
  change type_of% @_root_.Erdos697.erdos_697.parts.ii
  exact @OMA.Erdos697.erdos_697.parts.ii
