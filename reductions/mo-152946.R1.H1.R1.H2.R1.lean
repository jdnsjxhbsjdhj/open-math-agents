import OMAReductions.R_mo_152946_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_152946_R1_H1_R1_H2_R1

open OMA.S_mo_152946 PrimeTransfer Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∀ B : ℕ, ∃ t p q : ℕ, q ∈ (f^[t] n).primeFactors ∧
      B < ((f^[t] n).factorization q).factorization p) →
    (∀ d : ℕ, ∃ A > d, ∃ Y ≥ A, ∀ y ≥ Y,
      ∃ t ≥ d, ∃ p > y+3, p.Prime ∧
      (∀ s ≤ t, ∀ r > y+3, (f^[s] n).factorization r < A) ∧
      (∀ s ≥ t+1, A+d ≤ (f^[s] n).factorization p) ∧
      ∃ S : Finset ℕ, d < S.card ∧ ∀ q ∈ S, q.Prime ∧ A < q ∧ q < y ∧
        p ∣ (f^[t] n).factorization q ∧ 0 < (f^[t] n).factorization q ∧
        (f^[t] n).factorization q ≤ (f^[t+1] n).factorization q ∧
        (∀ s ≥ t, p ≤ (f^[s] n).factorization q + 3)) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ B : ℕ, ∃ t p q : ℕ, q ∈ (f^[t] n).primeFactors ∧
      B < ((f^[t] n).factorization q).factorization p) →
    (∀ d : ℕ, ∃ A > d, ∃ Y ≥ A, ∀ y ≥ Y,
      ∃ t ≥ d, ∃ p > y+3, p.Prime ∧
      (∀ s ≤ t, ∀ r > y+3, (f^[s] n).factorization r < A) ∧
      (∀ s ≥ t+1, A+d ≤ (f^[s] n).factorization p) ∧
      ∃ S : Finset ℕ, d < S.card ∧ ∀ q ∈ S, q.Prime ∧ A < q ∧ q < y ∧
        p ∣ (f^[t] n).factorization q ∧ 0 < (f^[t] n).factorization q ∧
        (f^[t] n).factorization q ≤ (f^[t+1] n).factorization q ∧
        (∀ s ≥ t, p ≤ (f^[s] n).factorization q + 3)) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → OMA.R_mo_152946_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_152946_R1_H1_R1_H2_R1
