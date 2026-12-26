import OMAReductions.R_mo_417511_R2_H2_R1

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_mo_417511_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n → ¬ n.Prime → (∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Odd n → ¬ n.Prime → (∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

theorem main : H1 → H2 → OMA.R_mo_417511_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_417511_R2_H2_R1_H1_R1
