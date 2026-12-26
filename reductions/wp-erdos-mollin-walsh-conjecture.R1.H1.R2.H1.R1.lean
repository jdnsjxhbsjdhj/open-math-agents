import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2

/-!
Split H1 at d = 300.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1

open OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ s z : ℕ, s^2 ∈ X.divisors ∪ Y.divisors → d*z ∈ Y.divisors →
        4 ∣ s^2 → s^4 ≠ 1+d^3*z^2

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ s z : ℕ, s^2 ∈ X.divisors ∪ Y.divisors → d*z ∈ Y.divisors →
        4 ∣ s^2 → s^4 ≠ 1+d^3*z^2

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1
