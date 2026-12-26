import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1

/-!
Split H1 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∃ K : ℕ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ P : ℕ, Nat.Prime P → Q₀ ≤ P →
      ∀ A : Finset (ZMod P),
        (∀ d : ZMod P, d ≠ 0 → ∃ a : ZMod P, ∀ j : ℕ, j < K → a + j • d ∈ A) →
        P ^ (m - 1) ≤ A.card ^ m

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∃ K : ℕ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ P : ℕ, Nat.Prime P → Q₀ ≤ P →
      ∀ A : Finset (ZMod P),
        (∀ d : ZMod P, d ≠ 0 → ∃ a : ZMod P, ∀ j : ℕ, j < K → a + j • d ∈ A) →
        P ^ (m - 1) ≤ A.card ^ m

theorem main : H1 → H2 → OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1
