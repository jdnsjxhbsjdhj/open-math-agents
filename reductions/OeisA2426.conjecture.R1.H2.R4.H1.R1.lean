import OMAReductions.R_OeisA2426_conjecture_R1_H2_R4

/-!
Split H1 interval 3 < n at n = 303.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1

open Polynomial Finset OeisA2426

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1) →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1) →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R4.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1
