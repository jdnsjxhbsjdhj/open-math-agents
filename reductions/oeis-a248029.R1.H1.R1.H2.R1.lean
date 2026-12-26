import OMAReductions.R_oeis_a248029_R1_H1_R1
import Mathlib

-- Reduction oeis-a248029.R1.H1.R1.H2.R1
-- Credit: @sbkoth
--
-- Sharpens the even-divisor-sum odd residual case (oeis-a248029.R1.H1.R1.H2) in three ways:
--   1. From (B) at (0, n) we get 2 * n < σ(n); from (C) at (0, n, σ(n)/2) either
--      σ(n) = 2 * (n + 1) (closed immediately by the witness m = 1!) or 4 * n < σ(n).
--   2. From (Q) at (k, t) = (2, 0), whenever 4 ∣ σ(n) we get 64 < 2 * ω(n) + 1,
--      hence 32 ≤ n.primeFactors.card (sharpening 8 ≤ ω(n) by a factor of 4).
--   3. Splits the live branch 4 * n < σ(n) by v_2(σ(n)):
--        H1: 4 ∣ σ(n) (with 32 ≤ n.primeFactors.card)
--        H2: ¬ 4 ∣ σ(n) (so v_2(σ(n)) = 1).

namespace OMA.R_oeis_a248029_R1_H1_R1_H2_R1

private lemma odd_prime_ge_three {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := ho
    obtain ⟨j, hj⟩ := hdvd
    omega
  have hge2 : 2 ≤ p := hpr.two_le
  omega

/-- Case `4 * n < σ(n)` and `4 ∣ σ(n)`, which forces `32 ≤ n.primeFactors.card`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
    4 * n < ∑ d ∈ n.divisors, d →
    4 ∣ (∑ d ∈ n.divisors, d) → 32 ≤ n.primeFactors.card →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

/-- Case `4 * n < σ(n)` and `¬ 4 ∣ σ(n)` (i.e. `v_2(σ(n)) = 1`). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n →
    Even (∑ d ∈ n.divisors, d) → 4 * n < ∑ d ∈ n.divisors, d →
    ¬ 4 ∣ (∑ d ∈ n.divisors, d) → 8 ≤ n.primeFactors.card →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1_H1_R1.H2 := by
  intro h1 h2 n hn ho hev hω hQ hprev
  have ⟨_, hB, hC, _⟩ := hprev
  have h2n : 2 * n < ∑ d ∈ n.divisors, d := hB 0 n (by simp) ho
  obtain ⟨s, hs⟩ := hev
  have hs_eq : ∑ d ∈ n.divisors, d = 2 * s := by omega
  have hs_dvd : s ∣ ∑ d ∈ n.divisors, d := ⟨2, by omega⟩
  have hns : n + 1 ≤ s := by omega
  by_cases hsn1 : s = n + 1
  · refine ⟨1, by omega, by omega, ?_⟩
    rw [Nat.totient_one, one_mul, hs_eq, hsn1]
    exact ⟨2, by ring⟩
  · have hlt : n + 1 < s := lt_of_le_of_ne hns (Ne.symm hsn1)
    have h2ns : 2 * n < s := hC 0 n s (by simp) ho hs_dvd hlt
    have h4n : 4 * n < ∑ d ∈ n.divisors, d := by omega
    by_cases h4 : 4 ∣ ∑ d ∈ n.divisors, d
    · have h32 : 32 ≤ n.primeFactors.card := by
        have hq := hQ 2 0 (by simpa using h4) (fun p hp => by simpa using odd_prime_ge_three ho hp)
        norm_num at hq
        omega
      exact h1 n hn ho h4n h4 h32 hQ hprev
    · exact h2 n hn ho ⟨s, hs⟩ h4n h4 hω hQ hprev

end OMA.R_oeis_a248029_R1_H1_R1_H2_R1
