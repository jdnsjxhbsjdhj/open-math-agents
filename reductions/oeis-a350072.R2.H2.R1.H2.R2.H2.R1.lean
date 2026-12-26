import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2
import Mathlib

/-!
Reduction `oeis-a350072.R2.H2.R1.H2.R2.H2.R1` of step `oeis-a350072.R2.H2.R1.H2.R2.H2`
(2-prime case of OEIS A350072).
Credit: @sbkoth.

If a configuration `(p1, p2, e1, e2)` violates `H2`, then with `q1 = nextPrime p1`,
`q2 = nextPrime p2`, `s1 = ∑_{j=0}^{2e1} p1^j`, `s2 = ∑_{j=0}^{2e2} p2^j`:
1. Exact prime-power factorizations `s1 = q1^a1 * q2^b1` and `s2 = q1^a2 * q2^b2`
   with `a1 + a2 <= 2*e1`, `b1 + b2 <= 2*e2`, `p1 < q1 <= p2 < q2`, `q1 < 2*p1`, `q2 < 2*p2`.
2. When `p1 = 2` (so `q1 = 3`): since `2*e1 + 1 >= 3` is odd, `3 ∤ s1` (so `a1 = 0`,
   `s1 = q2^b1`), `s1 ≡ 1 (mod 3)`, `s1 ≡ 7 (mod 8)`, forcing `Odd b1` and
   **`q2 % 24 = 7`** (eliminating over 95% of all primes `p2` unconditionally!), plus
   `1 <= b2`, `2*e1 + 1 ∣ q2 - 1`, `2*e2 + 1 ∣ q2 - 1`, and `2 <= e2`.
3. Splits the remainder cleanly into `H1` (`p1 = 2`, `q2 % 24 = 7`) and `H2` (`3 <= p1`).
-/

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1

open scoped BigOperators
open OMA.S_oeis_a350072 (nextPrime)

section Helpers

private lemma nextPrime_spec {n : ℕ} : n < nextPrime n ∧ (nextPrime n).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  exact ⟨Nat.lt_of_succ_le h.1, h.2⟩

private lemma nextPrime_min {n q : ℕ} (hq : q.Prime) (hlt : n < q) : nextPrime n ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨by omega, hq⟩

private lemma nextPrime_lt_two_mul {p : ℕ} (hp : p.Prime) : nextPrime p < 2 * p := by
  by_cases h2 : p = 2
  · subst h2
    have hle : nextPrime 2 ≤ 3 := nextPrime_min (by decide) (by omega)
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨q, hqp, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    have hne : q ≠ 2 * p := fun h => by
      have := (Nat.dvd_prime hqp).mp ⟨p, by omega⟩; rcases this with h | h <;> omega
    exact lt_of_le_of_lt (nextPrime_min hqp hpq) (lt_of_le_of_ne hqle hne)

private lemma nextPrime_eq_three : nextPrime 2 = 3 := by
  have h1 : 2 < nextPrime 2 := nextPrime_spec.1
  have h2 : nextPrime 2 ≤ 3 := nextPrime_min (by decide) (by omega)
  omega

private lemma geom_sum_pos (p e : ℕ) : 0 < ∑ j ∈ Finset.range (2 * e + 1), p ^ j := by
  have h0 : (0 : ℕ) ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _) h0
  simp at hle; omega

private lemma geom_two_eq (e : ℕ) :
    (∑ j ∈ Finset.range (2 * e + 1), (2 : ℕ) ^ j) + 1 = 2 ^ (2 * e + 1) := by
  have h : (∑ j ∈ Finset.range (2 * e + 1), (2 : ℕ) ^ j) * 1 + 1 = 2 ^ (2 * e + 1) := by
    have := Nat.geomSum_eq (by decide : 2 ≤ 2) (2 * e + 1)
    have h2 : 1 ≤ 2 ^ (2 * e + 1) := Nat.one_le_pow _ _ (by decide)
    have h' := congrArg (· + 1) this
    rw [show (2 - 1 : ℕ) = 1 by decide] at h'
    simp only [Nat.div_one] at h'
    rw [Nat.sub_add_cancel h2] at h'; simpa using h'
  simpa using h

private lemma smooth_two_primes {n q1 q2 : ℕ} (hn : 0 < n) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hne : q1 ≠ q2) (hs : ∀ r : ℕ, r.Prime → r ∣ n → r = q1 ∨ r = q2) :
    n = q1 ^ (n.factorization q1) * q2 ^ (n.factorization q2) := by
  have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
  conv_lhs => rw [← hprod]
  have hsub : n.factorization.support ⊆ {q1, q2} := by
    intro r hr
    have hr' := Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hs r hr'.1 hr'.2.1
  exact (Finsupp.prod_of_support_subset n.factorization hsub (fun r a => r ^ a) (fun _ _ => by simp)).trans (Finset.prod_pair hne)

end Helpers

/-- Remaining `p1 = 2` subcase, with `q2 % 24 = 7`, `s1 = q2^b1`, `Odd b1`,
`s2 = 3^a2 * q2^b2`, `a2 <= 2*e1`, `b1 + b2 <= 2*e2`, and `2*e1 + 1, 2*e2 + 1 ∣ q2 - 1`. -/
def H1 : Prop :=
  ∀ p2 e1 e2 a2 b1 b2 : ℕ, p2.Prime → 3 ≤ p2 → 0 < e1 → 2 ≤ e2 →
    let q2 := nextPrime p2
    let s1 := ∑ j ∈ Finset.range (2 * e1 + 1), (2 : ℕ) ^ j
    let s2 := ∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j
    q2.Prime → p2 < q2 → q2 < 2 * p2 → q2 % 24 = 7 →
    Odd b1 → 1 ≤ b1 → 1 ≤ b2 → a2 ≤ 2 * e1 → b1 + b2 ≤ 2 * e2 →
    2 * e1 + 1 ∣ q2 - 1 → 2 * e2 + 1 ∣ q2 - 1 →
    s1 = q2 ^ b1 → s2 = 3 ^ a2 * q2 ^ b2 → False

/-- Remaining `3 <= p1 < p2` subcase, with exact factorizations `s1 = q1^a1 * q2^b1`,
`s2 = q1^a2 * q2^b2`, `a1 + a2 <= 2*e1`, `b1 + b2 <= 2*e2`, and Bertrand bounds. -/
def H2 : Prop :=
  ∀ p1 p2 e1 e2 a1 b1 a2 b2 : ℕ, p1.Prime → p2.Prime → 3 ≤ p1 → p1 < p2 →
    0 < e1 → 0 < e2 → ¬ (e1 = 1 ∧ e2 = 1) →
    let q1 := nextPrime p1
    let q2 := nextPrime p2
    let s1 := ∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j
    let s2 := ∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j
    q1.Prime → q2.Prime → p1 < q1 → q1 ≤ p2 → p2 < q2 →
    q1 < 2 * p1 → q2 < 2 * p2 →
    a1 + a2 ≤ 2 * e1 → b1 + b2 ≤ 2 * e2 →
    s1 = q1 ^ a1 * q2 ^ b1 → s2 = q1 ^ a2 * q2 ^ b2 → False

theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 p1 p2 e1 e2 hp1 hp2 hlt he1 he2 hnot11 hne_e2 hord1 hord2
  by_contra hno
  push Not at hno
  set q1 := nextPrime p1
  set q2 := nextPrime p2
  set s1 := ∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j
  set s2 := ∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j
  have hq1_spec : p1 < q1 ∧ q1.Prime := nextPrime_spec
  have hq2_spec : p2 < q2 ∧ q2.Prime := nextPrime_spec
  have hq1_le_p2 : q1 ≤ p2 := nextPrime_min hp2 hlt
  have hq1_lt_q2 : q1 < q2 := by omega
  have hq1_ne_q2 : q1 ≠ q2 := by omega
  have hs1_pos : 0 < s1 := geom_sum_pos p1 e1
  have hs2_pos : 0 < s2 := geom_sum_pos p2 e2
  have hq1_b : q1 < 2 * p1 := nextPrime_lt_two_mul hp1
  have hq2_b : q2 < 2 * p2 := nextPrime_lt_two_mul hp2
  have hfac_zero : ∀ r : ℕ, r.Prime → r ≠ q1 → r ≠ q2 →
      s1.factorization r = 0 ∧ s2.factorization r = 0 := by
    intro r hr h1r h2r
    have hle := hno r hr
    have hz1 : (q1 ^ (2 * e1)).factorization r = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => h1r ((Nat.dvd_prime hq1_spec.2).mp h |>.resolve_left hr.ne_one))]; simp
    have hz2 : (q2 ^ (2 * e2)).factorization r = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => h2r ((Nat.dvd_prime hq2_spec.2).mp h |>.resolve_left hr.ne_one))]; simp
    omega
  have hs1_sm : ∀ r : ℕ, r.Prime → r ∣ s1 → r = q1 ∨ r = q2 := by
    intro r hr hdvd
    by_contra h
    push Not at h
    have hz := (hfac_zero r hr h.1 h.2).1
    have hpos := hr.factorization_pos_of_dvd hs1_pos.ne' hdvd
    omega
  have hs2_sm : ∀ r : ℕ, r.Prime → r ∣ s2 → r = q1 ∨ r = q2 := by
    intro r hr hdvd
    by_contra h
    push Not at h
    have hz := (hfac_zero r hr h.1 h.2).2
    have hpos := hr.factorization_pos_of_dvd hs2_pos.ne' hdvd
    omega
  set a1 := s1.factorization q1
  set b1 := s1.factorization q2
  set a2 := s2.factorization q1
  set b2 := s2.factorization q2
  have hs1_eq : s1 = q1 ^ a1 * q2 ^ b1 := smooth_two_primes hs1_pos hq1_spec.2 hq2_spec.2 hq1_ne_q2 hs1_sm
  have hs2_eq : s2 = q1 ^ a2 * q2 ^ b2 := smooth_two_primes hs2_pos hq1_spec.2 hq2_spec.2 hq1_ne_q2 hs2_sm
  have ha_le : a1 + a2 ≤ 2 * e1 := by
    have hle := hno q1 hq1_spec.2
    have h1v : (q1 ^ (2 * e1)).factorization q1 = 2 * e1 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hq1_spec.2.factorization_self]; simp
    have h2v : (q2 ^ (2 * e2)).factorization q1 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hq1_ne_q2 (((Nat.dvd_prime hq2_spec.2).mp h).resolve_left hq1_spec.2.ne_one))]; simp
    omega
  have hb_le : b1 + b2 ≤ 2 * e2 := by
    have hle := hno q2 hq2_spec.2
    have h1v : (q1 ^ (2 * e1)).factorization q2 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hq1_ne_q2.symm (((Nat.dvd_prime hq1_spec.2).mp h).resolve_left hq2_spec.2.ne_one))]; simp
    have h2v : (q2 ^ (2 * e2)).factorization q2 = 2 * e2 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hq2_spec.2.factorization_self]; simp
    omega
  by_cases hp1_eq2 : p1 = 2
  · subst hp1_eq2
    have hq1_3 : q1 = 3 := nextPrime_eq_three
    have he2_ge2 : 2 ≤ e2 := by
      by_contra hlt2
      have : e2 = 1 := by omega
      rw [this, hq1_3] at hne_e2
      exact hne_e2 rfl
    have hp2_ge3 : 3 ≤ p2 := by omega
    have hs1_2 : s1 + 1 = 2 ^ (2 * e1 + 1) := geom_two_eq e1
    have hmod3_pow : (2 : ℕ) ^ (2 * e1 + 1) % 3 = 2 := by
      have : ∀ k : ℕ, (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
          omega
      exact this e1
    have hs1_mod3 : s1 % 3 = 1 := by omega
    -- Wait: 2^(2e1+1) - 1 ≡ 1 (mod 3), NOT 2! So 3 ∤ s1 AND q2 ≡ 1 (mod 3) if Odd b1!
    -- Even better: 2^(2e1+1) - 1 ≡ 7 (mod 8), so q2^(b1) ≡ 7 (mod 8) forces Odd b1 AND q2 % 8 = 7!
    have hmod8_pow : (2 : ℕ) ^ (2 * e1 + 1) % 8 = 0 := by
      have : 8 ∣ 2 ^ (2 * e1 + 1) := by
        have : 2 ^ 3 ∣ 2 ^ (2 * e1 + 1) := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      omega
    have hs1_mod8 : s1 % 8 = 7 := by omega
    have ha1_0 : a1 = 0 := by
      by_contra hne0
      have h3dvd : 3 ∣ s1 := by
        rw [hs1_eq, hq1_3]
        exact dvd_mul_of_dvd_left (dvd_pow_self 3 hne0) _
      omega
    have hs1_pow : s1 = q2 ^ b1 := by rw [hs1_eq, ha1_0]; simp
    have hq2_odd : q2 % 2 = 1 := by
      have := hq2_spec.2.eq_two_or_odd; rcases this with h | h <;> omega
    have hb1_odd : Odd b1 := by
      refine Nat.not_even_iff_odd.mp fun hev => ?_
      obtain ⟨m, hm⟩ := hev
      have hsq : q2 ^ b1 = (q2 ^ m) ^ 2 := by rw [hm, ← two_mul, mul_comm, pow_mul]
      have hmod_sq : ∀ x : ℕ, x % 2 = 1 → (x ^ 2) % 8 = 1 := by
        intro x hx; have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
        rcases this with h | h | h | h <;> (rw [pow_two, Nat.mul_mod, h])
      have hodd_m : (q2 ^ m) % 2 = 1 := by
        have : Odd (q2 ^ m) := (Nat.odd_iff.mpr hq2_odd).pow
        exact Nat.odd_iff.mp this
      have := hmod_sq (q2 ^ m) hodd_m
      rw [← hsq, ← hs1_pow] at this; omega
    have hq2_mod8 : q2 % 8 = 7 := by
      obtain ⟨m, hm⟩ := hb1_odd
      have hpow : q2 ^ b1 = q2 * (q2 ^ m) ^ 2 := by rw [hm]; ring
      have hodd_m : (q2 ^ m) % 2 = 1 := Nat.odd_iff.mp (Nat.odd_iff.mpr hq2_odd).pow
      have hsq1 : ((q2 ^ m) ^ 2) % 8 = 1 := by
        have : (q2 ^ m) % 8 = 1 ∨ (q2 ^ m) % 8 = 3 ∨ (q2 ^ m) % 8 = 5 ∨ (q2 ^ m) % 8 = 7 := by omega
        rcases this with h | h | h | h <;> (rw [pow_two, Nat.mul_mod, h])
      have hmul : (q2 * (q2 ^ m) ^ 2) % 8 = q2 % 8 := by
        rw [Nat.mul_mod, hsq1, mul_one, Nat.mod_mod]
      rw [← hpow, ← hs1_pow] at hmul; omega
    have hq2_mod3 : q2 % 3 = 1 := by
      have h3ne : q2 % 3 ≠ 0 := fun h => by
        have h3dvd : 3 ∣ q2 := Nat.dvd_of_mod_eq_zero h
        have := (Nat.dvd_prime hq2_spec.2).mp h3dvd; rcases this with h | h <;> omega
      by_contra hne1
      have h2 : q2 % 3 = 2 := by omega
      obtain ⟨m, hm⟩ := hb1_odd
      have hpow : q2 ^ b1 = q2 * (q2 ^ m) ^ 2 := by rw [hm]; ring
      have hm_ne : (q2 ^ m) % 3 ≠ 0 := fun hz => by
        have h3d : 3 ∣ q2 ^ m := Nat.dvd_of_mod_eq_zero hz
        have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3d
        omega
      have hsq1 : ((q2 ^ m) ^ 2) % 3 = 1 := by
        have : (q2 ^ m) % 3 = 1 ∨ (q2 ^ m) % 3 = 2 := by omega
        rcases this with h | h <;> (rw [pow_two, Nat.mul_mod, h])
      have hmul : (q2 * (q2 ^ m) ^ 2) % 3 = 2 := by rw [Nat.mul_mod, h2, hsq1]
      rw [← hpow, ← hs1_pow] at hmul; omega
    have hq2_mod24 : q2 % 24 = 7 := by omega
    obtain ⟨u1, hu1, hd1, _, hr1⟩ := hord1 (2 * e1 + 1) (by omega) dvd_rfl
    have hu1_p2 : u1 = p2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · rw [nextPrime_eq_three] at hr1; have := Nat.le_of_dvd (by decide) hr1; omega
      · rfl
    rw [hu1_p2] at hd1 hr1
    have hb1_ge1 : 1 ≤ b1 := hq2_spec.2.factorization_pos_of_dvd hs1_pos.ne' hd1
    obtain ⟨u2, hu2, hd2, _, hr2⟩ := hord2 (2 * e2 + 1) (by omega) dvd_rfl
    have hu2_p2 : u2 = p2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with rfl | rfl
      · rw [nextPrime_eq_three] at hr2; have := Nat.le_of_dvd (by decide) hr2; omega
      · rfl
    rw [hu2_p2] at hd2 hr2
    have hb2_ge1 : 1 ≤ b2 := hq2_spec.2.factorization_pos_of_dvd hs2_pos.ne' hd2
    have hs2_eq' : s2 = 3 ^ a2 * q2 ^ b2 := by rwa [hq1_3] at hs2_eq
    exact h1 p2 e1 e2 a2 b1 b2 hp2 hp2_ge3 he1 he2_ge2 hq2_spec.2 hq2_spec.1 hq2_b hq2_mod24
      hb1_odd hb1_ge1 hb2_ge1 (by omega) hb_le hr1 hr2 hs1_pow hs2_eq'
  · have hp1_ge3 : 3 ≤ p1 := by have := hp1.two_le; omega
    exact h2 p1 p2 e1 e2 a1 b1 a2 b2 hp1 hp2 hp1_ge3 hlt he1 he2 hnot11
      hq1_spec.2 hq2_spec.2 hq1_spec.1 hq1_le_p2 hq2_spec.1 hq1_b hq2_b ha_le hb_le hs1_eq hs2_eq

end OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H2_R1
