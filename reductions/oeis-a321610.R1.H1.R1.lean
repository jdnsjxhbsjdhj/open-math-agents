import OMAReductions.R_oeis_a321610_R1

/-!
Split H1 interval 9 ≤ n at n = 309.
-/

namespace OMA.R_oeis_a321610_R1_H1_R1

open OMA.S_oeis_a321610

def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 309 → ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 309 < n → ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 309
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a321610_R1_H1_R1
