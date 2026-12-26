import OMAReductions.R_OeisA1157_conjecture_R2_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H2_R2_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
    sigma 1 n * m = sigma 1 m * n →
    ∀ r ∈ (((n.primeFactors ∪ m.primeFactors).filter
      (fun p => n.factorization p ≠ m.factorization p)).gcd (fun p => p * (p - 1))).primeFactors,
      sigma r n * m ^ r ≠ sigma r m * n ^ r

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
    sigma 1 n * m = sigma 1 m * n →
    ∀ r ∈ (((n.primeFactors ∪ m.primeFactors).filter
      (fun p => n.factorization p ≠ m.factorization p)).gcd (fun p => p * (p - 1))).primeFactors,
      sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_OeisA1157_conjecture_R2_H2_R2_H2_R1
