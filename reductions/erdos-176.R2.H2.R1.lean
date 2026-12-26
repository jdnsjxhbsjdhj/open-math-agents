import OMAReductions.R_erdos_176_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_erdos_176_R2_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          ((m : ℤ) + 1) * k ≤ ((m : ℤ) + 2) * |(∑ i ∈ Finset.range k, f (a + i * d) : ℤ)|

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          ((m : ℤ) + 1) * k ≤ ((m : ℤ) + 2) * |(∑ i ∈ Finset.range k, f (a + i * d) : ℤ)|

theorem main : H1 → H2 → OMA.R_erdos_176_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_erdos_176_R2_H2_R1
