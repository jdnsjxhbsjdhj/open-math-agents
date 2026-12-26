import OMAReductions.R_mse_2045783_R2_H2_R1

/-!
Split H1 interval 1 < n at n = 301.
-/

namespace OMA.R_mse_2045783_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → 3 ∣ n → n % 9 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → 3 ∣ n → n % 9 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

theorem main : H1 → H2 → OMA.R_mse_2045783_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_2045783_R2_H2_R1_H1_R1
