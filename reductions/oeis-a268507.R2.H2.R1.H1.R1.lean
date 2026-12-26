import OMAReductions.R_oeis_a268507_R2_H2_R1

/-!
Split H1 interval 815 < n at n = 1115.
-/

namespace OMA.R_oeis_a268507_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 815 < n → n ≤ 1115 → Squarefree n → n % 24 = 7 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

def H2 : Prop :=
  ∀ n : ℕ, 1115 < n → Squarefree n → n % 24 = 7 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

theorem main : H1 → H2 → OMA.R_oeis_a268507_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1115
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a268507_R2_H2_R1_H1_R1
