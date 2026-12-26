import OMAReductions.R_mo_336352_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_mo_336352_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 3 ∣ n →
    (∀ b p : ℕ, 0 < b → p.Prime → p ∣ n^2+b → ¬ (4*b-1) ∣ p+b) →
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ n^2+b ∧ (4*b-1) ∣ d+b

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 3 ∣ n →
    (∀ b p : ℕ, 0 < b → p.Prime → p ∣ n^2+b → ¬ (4*b-1) ∣ p+b) →
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ n^2+b ∧ (4*b-1) ∣ d+b

theorem main : H1 → H2 → OMA.R_mo_336352_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_336352_R2_H1_R1
