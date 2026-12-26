import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1
import Mathlib

/-!
# Finite Range of Robin's Inequality (Step R1.H1.R1.H1): Euler-Product Closure, `ω(n) ≥ 3`, and Parity Split

Reduces `OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1.H1` (the finite Robin verification
`∀ n, 5040 < n → log n ≤ exp 30 → σ(n) < e^γ n log(log n)`) by proving unconditionally:

1. **Lower bound `1/2 < γ` (`half_lt_eulerMascheroniConstant`)**: From
   `eulerMascheroniSeq 7 = H_7 - log 8 = 363/140 - 3 log 2 < γ` and `Real.log_two_lt_d9`.
2. **Lower bound `3 < e^γ log(log n)` for all `n > 5040` (`three_lt_exp_gamma_mul_log_log`)**:
   Using `e < 2.7182818286`, `e^8 < 5040 < n`, `e^2 < 8 < log n`, and `3/2 < e^(1/2) < e^γ`.
3. **Exact Euler-product upper bound (`sigma_div_le_euler_prod`)**: For every `n > 0`,
   `(σ 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1)`.
4. **Unconditional closure of `∏_{p ∣ n} p/(p-1) ≤ 3` (`robin_of_euler_prod_le_three`)**:
   Closes all primes, prime powers, integers with `≤ 2` distinct prime factors, odd integers with
   `≤ 4` distinct prime factors, etc.
5. **Forced `3 ≤ n.primeFactors.card` (`three_le_primeFactors_card_of_euler_prod_gt_three`)**:
   Proves that `3 < ∏ p ∈ n.primeFactors, p / (p - 1)` automatically implies `3 ≤ n.primeFactors.card`
   (since `∏` over 0, 1, or 2 distinct primes is at most `1`, `2`, or `2 * (3/2) = 3`).
6. **Parity split**: Splits the remaining `3 < ∏_{p ∣ n} p/(p-1)` (with `3 ≤ n.primeFactors.card`)
   integers in `5040 < n ∧ log n ≤ exp 30` into:
   - `H1`: Even integers (`2 ∣ n`).
   - `H2`: Odd integers (`¬ 2 ∣ n`).
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

private lemma half_lt_eulerMascheroniConstant : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := by
  have h7 : Real.eulerMascheroniSeq 7 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 7
  have hH7 : (harmonic 7 : ℝ) = 363 / 140 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog8 : Real.log ((7 : ℕ) + 1 : ℝ) = 3 * Real.log 2 := by
    have h8 : ((7 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hseq : Real.eulerMascheroniSeq 7 = (harmonic 7 : ℝ) - Real.log ((7 : ℕ) + 1 : ℝ) := by
    simp [Real.eulerMascheroniSeq]
  rw [hseq, hH7, hlog8] at h7
  linarith

private lemma three_lt_exp_gamma_mul_log_log {n : ℕ} (hn : 5040 < n) :
    (3 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he8 : Real.exp 8 < (n : ℝ) := by
    have h1 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ (8 : ℕ) < (2.7182818286 : ℝ) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ (8 : ℕ) < (5040 : ℝ) := by norm_num
    have h4 : (5040 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn : (8 : ℝ) < Real.log (n : ℝ) := by
    rwa [Real.lt_log_iff_exp_lt hn_pos]
  have he2 : Real.exp 2 < Real.log (n : ℝ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ (2 : ℕ) < (2.7182818286 : ℝ) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ (2 : ℕ) < 8 := by norm_num
    linarith
  have hloglogn : (2 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    rwa [Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < Real.log (n : ℝ))]
  have hexp_gamma : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
    have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have hsq := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    exact lt_trans h1 (Real.exp_lt_exp.mpr half_lt_eulerMascheroniConstant)
  nlinarith

private lemma sigma_prime_pow_div_le {p k : ℕ} (hp : p.Prime) :
    ((σ 1 (p ^ k) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by linarith) k
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rw [div_le_div_iff₀ hpk hpm1]
  have hgeom : (∑ i ∈ Finset.range (k + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℝ) (k + 1)
  rw [hgeom, pow_succ]
  linarith

private lemma sigma_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    σ 1 (∏ i ∈ s, f i) = ∏ i ∈ s, σ 1 (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).1
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi) (by rintro rfl; exact has hi)
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).2 ha_cop,
      ih (hcop.mono (by intro x hx; exact Finset.mem_cons_of_mem hx))]

private lemma sigma_div_le_euler_prod {n : ℕ} (hn : n ≠ 0) :
    ((σ 1 n : ℕ) : ℝ) / (n : ℝ) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ (n.factorization p)) (q ^ (n.factorization q))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hsig : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) := by
    calc σ 1 n = σ 1 (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) := by rw [hfac]
      _ = ∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) :=
        sigma_prod_of_pairwise_coprime n.primeFactors _ hcop
  have hdiv : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) =
      ∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
        ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    calc ((σ 1 n : ℕ) : ℝ) / (n : ℝ)
        = ((∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
            ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) := by
          rw [hsig, hfac]
      _ = (∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ)) /
            (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) := by
          push_cast; rfl
      _ = ∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
            ((p ^ (n.factorization p) : ℕ) : ℝ) := by
          rw [Finset.prod_div_distrib]
  rw [hdiv]
  refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
  exact sigma_prime_pow_div_le (Nat.prime_of_mem_primeFactors hp)

private lemma robin_of_euler_prod_le_three {n : ℕ} (hn : 5040 < n)
    (heuler : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 3) :
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) ≤ 3 :=
    (sigma_div_le_euler_prod (by omega)).trans heuler
  have h2 : (3 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
    three_lt_exp_gamma_mul_log_log hn
  have h3 : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
    lt_of_le_of_lt h1 h2
  rw [div_lt_iff₀ hn_pos] at h3
  linarith

private lemma prime_ratio_le_two {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma prime_ratio_le_three_halves {p : ℕ} (hp : 3 ≤ p) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Any integer with Euler product `∏_{p ∣ n} p / (p - 1) > 3` has at least `3` distinct prime
factors. -/
private lemma three_le_primeFactors_card_of_euler_prod_gt_three {n : ℕ}
    (heuler : (3 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) :
    3 ≤ n.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have hle : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 3 := by
    interval_cases hc : n.primeFactors.card
    · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty]; norm_num
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
      rw [hp, Finset.prod_singleton]
      exact (prime_ratio_le_two hp_prime.two_le).trans (by norm_num)
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpq_eq]; simp)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpq_eq]; simp)
      rw [hpq_eq, Finset.prod_pair hpq]
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
        exact div_nonneg (by linarith) (by linarith)
      rcases lt_or_gt_of_ne hpq with hlt_pq | hgt_pq
      · have hq3 : 3 ≤ q := by have := hp_prime.two_le; omega
        have h1 := prime_ratio_le_two hp_prime.two_le
        have h2 := prime_ratio_le_three_halves hq3
        nlinarith
      · have hp3 : 3 ≤ p := by have := hq_prime.two_le; omega
        have h1 := prime_ratio_le_three_halves hp3
        have h2 := prime_ratio_le_two hq_prime.two_le
        nlinarith
  linarith

/-- Finite Robin range (`5040 < n`, `log n ≤ exp 30`) for even integers (`2 ∣ n`) with large
Euler product (`3 < ∏_{p ∣ n} p / (p - 1)`) and at least `3` distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → Real.log (n : ℝ) ≤ Real.exp 30 →
    (3 : ℝ) < (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) →
    3 ≤ n.primeFactors.card → 2 ∣ n →
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Finite Robin range (`5040 < n`, `log n ≤ exp 30`) for odd integers (`¬ 2 ∣ n`) with large
Euler product (`3 < ∏_{p ∣ n} p / (p - 1)`) and at least `3` distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 5040 < n → Real.log (n : ℝ) ≤ Real.exp 30 →
    (3 : ℝ) < (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) →
    3 ≤ n.primeFactors.card → ¬ (2 ∣ n) →
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1.H1 := by
  intro heven hodd n hn hlog
  by_cases heuler : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 3
  · exact robin_of_euler_prod_le_three hn heuler
  · push Not at heuler
    have hcard : 3 ≤ n.primeFactors.card :=
      three_le_primeFactors_card_of_euler_prod_gt_three heuler
    by_cases h2 : 2 ∣ n
    · exact heven n hn hlog heuler hcard h2
    · exact hodd n hn hlog heuler hcard h2

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H1_R1
