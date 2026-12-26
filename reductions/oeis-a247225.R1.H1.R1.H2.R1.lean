import OMAReductions.R_oeis_a247225_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a247225_R1_H1_R1_H2_R1

open OMA.S_oeis_a247225 (a)

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ m ∧ q ∣ m ∧ r ∣ m) →
    (∀ i, 1 ≤ i → a i ≠ m) →
    ∀ N, ∃ i ≥ N, Nat.Coprime m (a i) ∧ Nat.Coprime m (a (i + 1))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ m ∧ q ∣ m ∧ r ∣ m) →
    (∀ i, 1 ≤ i → a i ≠ m) →
    ∀ N, ∃ i ≥ N, Nat.Coprime m (a i) ∧ Nat.Coprime m (a (i + 1))

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H1_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a247225_R1_H1_R1_H2_R1
