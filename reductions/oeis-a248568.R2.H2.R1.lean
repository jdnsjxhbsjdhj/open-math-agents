import OMAReductions.R_oeis_a248568_R2

/-!
Split tail 1 < m at m = 301.
-/

namespace OMA.R_oeis_a248568_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 301 → Odd m → ¬ Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s.primeFactors ⊆ S ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

/-- Removing repeated prime factors gives an exact criterion. The scale s
divides the input, the witness and its totient. The size bound becomes
a bound on the product of the DISTINCT primes. -/

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → Odd m → ¬ Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s.primeFactors ⊆ S ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

/-- Removing repeated prime factors gives an exact criterion. The scale s
divides the input, the witness and its totient. The size bound becomes
a bound on the product of the DISTINCT primes. -/

theorem main : H1 → H2 → OMA.R_oeis_a248568_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a248568_R2_H2_R1
