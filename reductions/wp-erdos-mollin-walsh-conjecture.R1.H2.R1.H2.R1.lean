import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2 * j + 1)).x →
        ∀ d₁ d₂ r s : ℕ, d₁ * d₂ = d → Nat.Coprime d₁ d₂ →
          d₁ % 4 = 3 → d₂ % 4 = 1 → 5 ≤ d₂ → 0 < r → 0 < s →
          (a ^ (2 * j + 1)).x.toNat - 1 = d₁ ^ 3 * r ^ 2 →
          (a ^ (2 * j + 1)).x.toNat + 1 = d₂ ^ 3 * s ^ 2 →
          d₁ ^ 3 * r ^ 2 + 2 = d₂ ^ 3 * s ^ 2 → ¬ Powerful (a ^ (2 * j + 1)).x.toNat

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2 * j + 1)).x →
        ∀ d₁ d₂ r s : ℕ, d₁ * d₂ = d → Nat.Coprime d₁ d₂ →
          d₁ % 4 = 3 → d₂ % 4 = 1 → 5 ≤ d₂ → 0 < r → 0 < s →
          (a ^ (2 * j + 1)).x.toNat - 1 = d₁ ^ 3 * r ^ 2 →
          (a ^ (2 * j + 1)).x.toNat + 1 = d₂ ^ 3 * s ^ 2 →
          d₁ ^ 3 * r ^ 2 + 2 = d₂ ^ 3 * s ^ 2 → ¬ Powerful (a ^ (2 * j + 1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R1_H2_R1
