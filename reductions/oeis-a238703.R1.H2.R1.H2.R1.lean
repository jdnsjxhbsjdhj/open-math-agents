import OMAReductions.R_oeis_a238703_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a238703_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    11 < n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    11 < n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

theorem main : H1 → H2 → OMA.R_oeis_a238703_R1_H2_R1.H2 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_oeis_a238703_R1_H2_R1_H2_R1
