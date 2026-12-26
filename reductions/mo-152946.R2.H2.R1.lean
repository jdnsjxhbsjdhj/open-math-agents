import OMAReductions.R_mo_152946_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_152946_R2_H2_R1

open OMA.S_mo_152946 (f)
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

theorem main : H1 → H2 → OMA.R_mo_152946_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_152946_R2_H2_R1
