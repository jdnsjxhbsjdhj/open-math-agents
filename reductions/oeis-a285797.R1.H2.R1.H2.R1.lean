import OMAReductions.R_oeis_a285797_R1_H2_R1

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a285797_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a285797_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285797_R1_H2_R1_H2_R1
