import OMAReductions.R_mo_183108_R1

/-!
Split H1 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_mo_183108_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → (n % 5 = 0 ∨ n % 5 = 1) → (2 * n * (n - 1) + 1).Prime →
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → (n % 5 = 0 ∨ n % 5 = 1) → (2 * n * (n - 1) + 1).Prime →
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

theorem main : H1 → H2 → OMA.R_mo_183108_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_183108_R1_H1_R1
