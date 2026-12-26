import OMAReductions.R_oeis_a376478_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction oeis-a376478.R1.H2.R1.H1.R1 of step oeis-a376478.R1.H2.R1.H1
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a376478_R1_H2_R1_H1_R1

open scoped ArithmeticFunction.sigma

/-- 1a. From `2 * σ 1 m + 1 = 3 * m`, we immediately have `¬ 3 ∣ σ 1 m`. -/
private theorem not_three_dvd_sigma {m : ℕ} (h : 2 * σ 1 m + 1 = 3 * m) :
    ¬ 3 ∣ σ 1 m := by
  intro hd
  omega

/-- Helper: `σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i`. -/
private lemma sigma_one_prime_pow {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Function.Embedding.coeFn_mk]

/-- Helper: if `p % 3 = 2` and `Odd e`, then `3 ∣ ∑ i ∈ Finset.range (e + 1), p ^ i`. -/
private lemma three_dvd_geom_sum_of_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ ∑ i ∈ Finset.range (e + 1), p ^ i := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : 3 ∣ p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) := by
      have : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) =
          p ^ (2 * k + 1 + 1) * (1 + p) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (by omega : 3 ∣ 1 + p) _
    have hsum : (∑ i ∈ Finset.range (2 * k + 1 + 1), p ^ i) +
        p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) =
        (∑ i ∈ Finset.range (2 * k + 1 + 1), p ^ i) +
        (p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1)) := by ring
    rw [hsum]
    exact dvd_add ih hpair

/-- Helper: multiplicative function over a finset of pairwise coprime values. -/
private lemma map_prod_pairwise_coprime {f : ArithmeticFunction ℕ}
    (hf : f.IsMultiplicative) (s : Finset ℕ) (g : ℕ → ℕ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (g x) (g y)) :
    f (∏ x ∈ s, g x) = ∏ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ x ∈ s, g x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (by simp) x (by simp [hx]) (fun h => ha (h ▸ hx))
    rw [hf.2 hcop_a, ih fun x hx y hy hne =>
      hcop x (by simp [hx]) y (by simp [hy]) hne]

/-- Helper: `σ 1` factorization over `m.primeFactors`. -/
private lemma sigma_one_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
  have hm_eq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hm_eq]
  apply map_prod_pairwise_coprime ArithmeticFunction.isMultiplicative_sigma
  intro p hp q hq hne
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _

/-- 1b. Every prime `p ∣ m` with `p % 3 = 2` has even exponent in `m`
whenever `2 * σ 1 m + 1 = 3 * m`. -/
private theorem even_factorization_of_mod_three_eq_two {m p : ℕ}
    (hm : m ≠ 0) (hp : p ∈ m.primeFactors) (hp3 : p % 3 = 2)
    (heq : 2 * σ 1 m + 1 = 3 * m) :
    Even (m.factorization p) := by
  by_contra hnot_even
  have hodd : Odd (m.factorization p) := Nat.not_even_iff_odd.mp hnot_even
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h3_pp : 3 ∣ σ 1 (p ^ m.factorization p) := by
    rw [sigma_one_prime_pow hpp]
    exact three_dvd_geom_sum_of_odd hp3 hodd
  have hdvd_sigma : σ 1 (p ^ m.factorization p) ∣ σ 1 m := by
    rw [sigma_one_eq_prod_primeFactors hm]
    exact Finset.dvd_prod_of_mem _ hp
  exact not_three_dvd_sigma heq (dvd_trans h3_pp hdvd_sigma)

/-- 2a. Sharp prime-power bound: `(p - 1) * σ 1 (p ^ e) < p * p ^ e`. -/
private lemma pred_mul_sigma_prime_pow_lt {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) < p * p ^ e := by
  rw [sigma_one_prime_pow hp]
  have hgeom : (p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
      have h2 : (p - 1) * p ^ (e + 1) = p ^ (e + 1 + 1) - p ^ (e + 1) := by
        rw [Nat.sub_mul, one_mul]
        ring_nf
      rw [h2]
      have h3 : p ^ (e + 1) ≤ p ^ (e + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  rw [hgeom, ← pow_succ']
  have hpos : 0 < p ^ (e + 1) := pow_pos hp.pos _
  omega

/-- 2b. Global product bound: `(∏ p ∈ m.primeFactors, (p - 1)) * σ 1 m < (∏ p ∈ m.primeFactors, p) * m`. -/
private theorem prod_pred_mul_sigma_lt {m : ℕ} (hm : 1 < m) :
    (∏ p ∈ m.primeFactors, (p - 1)) * σ 1 m < (∏ p ∈ m.primeFactors, p) * m := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  rw [sigma_one_eq_prod_primeFactors hm0, ← Finset.prod_mul_distrib]
  have hrhs : (∏ p ∈ m.primeFactors, p) * m = ∏ p ∈ m.primeFactors, (p * p ^ m.factorization p) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hm0).symm
  rw [hrhs]
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm1 : 0 < p - 1 := by
      have := hpp.two_le
      omega
    exact Nat.mul_pos hpm1 (by
      rw [sigma_one_prime_pow hpp]
      exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) ⟨0, by simp⟩)
  · intro p hp
    exact pred_mul_sigma_prime_pow_lt (Nat.prime_of_mem_primeFactors hp)

/-- Helper: any odd prime `p` with `p ≠ 3` satisfies `p ≥ 5`. -/
private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hne3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  by_contra h
  interval_cases p
  · contradiction
  · contradiction
  · exact absurd hp (by decide)

/-- Helper: for any prime `p` with `5 < p`, `7 ≤ p`. -/
private lemma prime_ge_seven {p : ℕ} (hp : p.Prime) (hgt5 : 5 < p) : 7 ≤ p := by
  by_contra h
  interval_cases p
  exact absurd hp (by decide)

/-- Helper: for any prime `q` with `7 < q`, `11 ≤ q`. -/
private lemma prime_ge_eleven {q : ℕ} (hq : q.Prime) (hgt7 : 7 < q) : 11 ≤ q := by
  by_contra h
  interval_cases q <;> exact absurd hq (by decide)

/-- Helper: for any prime `r` with `11 < r`, `13 ≤ r`. -/
private lemma prime_ge_thirteen {r : ℕ} (hr : r.Prime) (hgt11 : 11 < r) : 13 ≤ r := by
  by_contra h
  interval_cases r
  exact absurd hr (by decide)

/-- Helper: for any prime `r` with `31 < r`, `37 ≤ r`. -/
private lemma prime_ge_thirty_seven {r : ℕ} (hr : r.Prime) (hgt31 : 31 < r) : 37 ≤ r := by
  by_contra h
  interval_cases r <;> exact absurd hr (by decide)

/-- Cross-multiplication monotonicity for `x / (x - 1)`: if `a ≤ b`, then `b * (a - 1) ≤ a * (b - 1)`. -/
private lemma ratio_anti {a b : ℕ} (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have : b * a - b ≤ a * b - a := by
    rw [mul_comm b a]
    omega
  simpa [Nat.mul_sub_left_distrib, mul_one] using this

/-- 2c. Exact `ω(m) = 3` sharp structure:
if `m > 1`, `Odd m`, `¬ 3 ∣ m`, `m.primeFactors.card = 3`, and `2 * σ 1 m + 1 = 3 * m`,
then `5 ∈ m.primeFactors`, `7 ∈ m.primeFactors`, and every `r ∈ m.primeFactors` satisfies `r ≤ 31`. -/
private theorem omega_three_structure {m : ℕ} (hm : 1 < m) (hodd : Odd m) (h3 : ¬ 3 ∣ m)
    (hcard : m.primeFactors.card = 3) (heq : 2 * σ 1 m + 1 = 3 * m) :
    5 ∈ m.primeFactors ∧ 7 ∈ m.primeFactors ∧ ∀ r ∈ m.primeFactors, r ≤ 31 := by
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ := Finset.card_eq_three.mp hcard
  -- Sort the three distinct primes as p < q < r
  obtain ⟨p, q, r, hpq, hqr, hset⟩ :
      ∃ p q r, p < q ∧ q < r ∧ m.primeFactors = {p, q, r} := by
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact ⟨a, b, c, h1, h2, hfac⟩
      · rcases lt_or_gt_of_ne hac with h3' | h3'
        · exact ⟨a, c, b, h3', h2, by rw [hfac]; ext; simp; tauto⟩
        · exact ⟨c, a, b, h3', h1, by rw [hfac]; ext; simp; tauto⟩
    · rcases lt_or_gt_of_ne hac with h3' | h3'
      · exact ⟨b, a, c, h1, h3', by rw [hfac]; ext; simp; tauto⟩
      · rcases lt_or_gt_of_ne hbc with h2 | h2
        · exact ⟨b, c, a, h2, h3', by rw [hfac]; ext; simp; tauto⟩
        · exact ⟨c, b, a, h2, h1, by rw [hfac]; ext; simp; tauto⟩
  have hmem_p : p ∈ m.primeFactors := by rw [hset]; simp
  have hmem_q : q ∈ m.primeFactors := by rw [hset]; simp
  have hmem_r : r ∈ m.primeFactors := by rw [hset]; simp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hmem_q
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hmem_r
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors hmem_p
    obtain ⟨t, ht⟩ := hodd
    omega
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    exact h3 (Nat.dvd_of_mem_primeFactors hmem_p)
  have hp5 : 5 ≤ p := prime_ge_five hp_prime hp_ne2 hp_ne3
  -- Global inequality: 3 * (p-1)*(q-1)*(r-1) ≤ 2 * p * q * r
  have hprod_lt := prod_pred_mul_sigma_lt hm
  rw [hset] at hprod_lt
  have hprod1 : ∏ x ∈ ({p, q, r} : Finset ℕ), (x - 1) = (p - 1) * (q - 1) * (r - 1) := by
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  have hprod2 : ∏ x ∈ ({p, q, r} : Finset ℕ), x = p * q * r := by
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  rw [hprod1, hprod2] at hprod_lt
  have hm_ge : p * q * r ≤ m := by
    have h1 : ∏ x ∈ m.primeFactors, x ∣ m := by
      have hm_eq : ∏ x ∈ m.primeFactors, x ^ m.factorization x = m := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      conv_rhs => rw [← hm_eq]
      refine Finset.prod_dvd_prod_of_dvd (fun x : ℕ => x) (fun x : ℕ => x ^ m.factorization x) fun x hx => ?_
      have hpos : 0 < m.factorization x :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hx)
          (by omega) (Nat.dvd_of_mem_primeFactors hx)
      exact dvd_pow_self x (by omega)
    rw [hset, hprod2] at h1
    exact Nat.le_of_dvd (by omega) h1
  have hineq : 3 * ((p - 1) * (q - 1) * (r - 1)) ≤ 2 * (p * q * r) := by
    have hmul : (p - 1) * (q - 1) * (r - 1) * (3 * m) ≤ 2 * (p * q * r) * m + (p - 1) * (q - 1) * (r - 1) := by
      have h2 := Nat.mul_le_mul_left 2 (Nat.le_of_lt hprod_lt)
      have h3m : (p - 1) * (q - 1) * (r - 1) * (3 * m) =
          2 * ((p - 1) * (q - 1) * (r - 1) * σ 1 m) + (p - 1) * (q - 1) * (r - 1) := by
        rw [← heq]
        ring
      linarith
    have hlt_pqr : (p - 1) * (q - 1) * (r - 1) < p * q * r := by
      have h1 : p - 1 < p := by omega
      have h2 : q - 1 ≤ q := by omega
      have h3' : r - 1 ≤ r := by omega
      have hpos_qr : 0 < q * r := by
        have : 0 < q := by omega
        have : 0 < r := by omega
        positivity
      calc (p - 1) * (q - 1) * (r - 1)
          ≤ (p - 1) * q * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3'
        _ = (p - 1) * (q * r) := by ring
        _ < p * (q * r) := Nat.mul_lt_mul_of_pos_right h1 hpos_qr
        _ = p * q * r := by ring
    have hlt_m : (p - 1) * (q - 1) * (r - 1) < m := lt_of_lt_of_le hlt_pqr hm_ge
    nlinarith
  -- Step 1: force p = 5
  have hp_eq5 : p = 5 := by
    by_contra hp_ne5
    have hp7 : 7 ≤ p := prime_ge_seven hp_prime (by omega)
    have hq11 : 11 ≤ q := prime_ge_eleven hq_prime (by omega)
    have hr13 : 13 ≤ r := prime_ge_thirteen hr_prime (by omega)
    have r1 : p * 6 ≤ 7 * (p - 1) := ratio_anti hp7
    have r2 : q * 10 ≤ 11 * (q - 1) := ratio_anti hq11
    have r3 : r * 12 ≤ 13 * (r - 1) := ratio_anti hr13
    have hmul : (p * q * r) * (6 * 10 * 12) ≤ (7 * 11 * 13) * ((p - 1) * (q - 1) * (r - 1)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3
      linarith
    have hpos_pqr : 0 < p * q * r := by positivity
    nlinarith
  subst hp_eq5
  -- Step 2: force q = 7
  have hq7_le : 7 ≤ q := prime_ge_seven hq_prime hpq
  have hq_eq7 : q = 7 := by
    by_contra hq_ne7
    have hq11 : 11 ≤ q := prime_ge_eleven hq_prime (by omega)
    have hr13 : 13 ≤ r := prime_ge_thirteen hr_prime (by omega)
    have r2 : q * 10 ≤ 11 * (q - 1) := ratio_anti hq11
    have r3 : r * 12 ≤ 13 * (r - 1) := ratio_anti hr13
    have hmul : (q * r) * (10 * 12) ≤ (11 * 13) * ((q - 1) * (r - 1)) := by
      have := Nat.mul_le_mul r2 r3
      linarith
    have hpos_qr : 0 < q * r := by positivity
    nlinarith
  subst hq_eq7
  -- Step 3: force r ≤ 31
  have hr_le31 : r ≤ 31 := by
    by_contra hr_gt31
    have hr37 : 37 ≤ r := prime_ge_thirty_seven hr_prime (by omega)
    have r3 : r * 36 ≤ 37 * (r - 1) := ratio_anti hr37
    have hpos_r : 0 < r := by omega
    nlinarith
  refine ⟨hmem_p, hmem_q, ?_⟩
  intro x hx
  rw [hset] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  omega

/-- Residual subgoal A: `ω(m) = 3` with forced structure `5 ∣ m`, `7 ∣ m`, all primes `≤ 31`,
and even exponents at primes `≡ 2 (mod 3)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬ 3 ∣ m → m.primeFactors.card = 3 →
    5 ∈ m.primeFactors → 7 ∈ m.primeFactors → (∀ r ∈ m.primeFactors, r ≤ 31) →
    (∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)) →
    2 * σ 1 m + 1 ≠ 3 * m

/-- Residual subgoal B: `4 ≤ ω(m)` with even exponents at primes `≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬ 3 ∣ m → 4 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)) →
    2 * σ 1 m + 1 ≠ 3 * m

/-- 3. Verified reduction splitting `H1` into `ω(m) = 3` (sharply constrained) vs `4 ≤ ω(m)`. -/
theorem main : H1 → H2 → OMA.R_oeis_a376478_R1_H2_R1.H1 := by
  intro h3_case h4_case m hm hodd h3 hcard heq
  have heven : ∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p) :=
    fun p hp hp3 => even_factorization_of_mod_three_eq_two (by omega) hp hp3 heq
  by_cases hcard3 : m.primeFactors.card = 3
  · obtain ⟨h5, h7, hle31⟩ := omega_three_structure hm hodd h3 hcard3 heq
    exact h3_case m hm hodd h3 hcard3 h5 h7 hle31 heven heq
  · have hcard4 : 4 ≤ m.primeFactors.card := by omega
    exact h4_case m hm hodd h3 hcard4 heven heq

end OMA.R_oeis_a376478_R1_H2_R1_H1_R1
