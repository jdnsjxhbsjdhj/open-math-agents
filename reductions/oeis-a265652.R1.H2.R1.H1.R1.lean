import OMAReductions.R_oeis_a265652_R1_H2_R1

/-!
Split H1 interval 4246 < m at m = 5246.
-/

namespace OMA.R_oeis_a265652_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 4246 < m → m ≤ 5246 → m % 2 = 1 →
    (¬ ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = m + 1) →
    (¬ ∃ d t n k : ℕ, 1 < d ∧ 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      d.Coprime n ∧ d.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = t + 1 ∧
      (∑ a ∈ d.divisors, a) * t = m) →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 1 < n.gcd k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) =
        m + ∑ a ∈ (n.gcd k).divisors, a

def H2 : Prop :=
  ∀ m : ℕ, 5246 < m → m % 2 = 1 →
    (¬ ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = m + 1) →
    (¬ ∃ d t n k : ℕ, 1 < d ∧ 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      d.Coprime n ∧ d.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = t + 1 ∧
      (∑ a ∈ d.divisors, a) * t = m) →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 1 < n.gcd k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) =
        m + ∑ a ∈ (n.gcd k).divisors, a

theorem main : H1 → H2 → OMA.R_oeis_a265652_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 5246
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a265652_R1_H2_R1_H1_R1
