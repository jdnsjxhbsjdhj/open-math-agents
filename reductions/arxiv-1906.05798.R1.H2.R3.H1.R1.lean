import OMAReductions.R_arxiv_1906_05798_R1_H2_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_1906_05798_R1_H2_R3_H1_R1

open ArithmeticFunction OMA.S_arxiv_1906_05798

def H1 : Prop :=
  ∀ n a : ℕ, n ≤ 300 → Odd n → 2 ≤ a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - 1 / (a : ℝ) < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    sigma 1 n ≠ a * n

def H2 : Prop :=
  ∀ n a : ℕ, 300 < n → Odd n → 2 ≤ a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - 1 / (a : ℝ) < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    sigma 1 n ≠ a * n

theorem main : H1 → H2 → OMA.R_arxiv_1906_05798_R1_H2_R3.H1 := by
  intro h1 h2 n a
  by_cases hle : n ≤ 300
  · exact h1 n a hle
  · exact h2 n a (by omega)

end OMA.R_arxiv_1906_05798_R1_H2_R3_H1_R1
