import OMAReductions.R_mo_152946_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_152946_R1_H1_R1_H1_R1

open OMA.S_mo_152946 PrimeTransfer Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ d : ℕ, ∃ t ≥ d, ∃ p : ℕ, p.Prime ∧ ∃ q ∈ (f^[t] n).primeFactors,
      d < q ∧ q < p ∧ (∀ s ≤ t, (f^[s] n).factorization p < q) ∧
      (∀ s ≤ t, ∀ u ≥ t+1,
        (f^[s] n).factorization p + d < (f^[u] n).factorization p) ∧
      (∀ u ≥ t, p^d ≤ (f^[u] n).factorization q) ∧
      d < ((f^[t] n).factorization q).factorization p) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → OMA.R_mo_152946_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_152946_R1_H1_R1_H1_R1
