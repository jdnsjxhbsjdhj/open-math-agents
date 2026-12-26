import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p e k : ℕ, p ≤ 300 → p.Prime → p % 4 = 1 → p ≠ 5 → e % 4 = 1 → Odd k → ¬ p ∣ 3 * k → ¬ 5 ∣ k →
    Nat.Perfect (p ^ e * (3 * k) ^ 2) →
    ¬ (if p % 5 = 1 then 5 ∣ e + 1 else orderOf (p : ZMod 5) ∣ e + 1) →
    (∀ q : ℕ, q ∈ (p ^ e * (3 * k) ^ 2).primeFactors → q ≠ 5 ∧
      ¬ (if q % 5 = 1 then 5 ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1
        else orderOf (q : ZMod 5) ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1)) → False

def H2 : Prop :=
  ∀ p e k : ℕ, 300 < p → p.Prime → p % 4 = 1 → p ≠ 5 → e % 4 = 1 → Odd k → ¬ p ∣ 3 * k → ¬ 5 ∣ k →
    Nat.Perfect (p ^ e * (3 * k) ^ 2) →
    ¬ (if p % 5 = 1 then 5 ∣ e + 1 else orderOf (p : ZMod 5) ∣ e + 1) →
    (∀ q : ℕ, q ∈ (p ^ e * (3 * k) ^ 2).primeFactors → q ≠ 5 ∧
      ¬ (if q % 5 = 1 then 5 ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1
        else orderOf (q : ZMod 5) ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1)) → False

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 p e k
  by_cases h : p ≤ 300
  · exact h1 p e k h
  · exact h2 p e k (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1_H2_R1
