import OMAReductions.R_oeis_a220949_R1_H2_R1

/-!
Split H1 interval 100 < n at n = 400.
-/

namespace OMA.R_oeis_a220949_R1_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a220949 OMA.R_oeis_a220949_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 →
    Irreducible (P n) →
    Irreducible ((P n).map (Int.castRingHom ℚ)) →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 →
    Irreducible (P n) →
    Irreducible ((P n).map (Int.castRingHom ℚ)) →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

theorem main : H1 → H2 → OMA.R_oeis_a220949_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a220949_R1_H2_R1_H1_R1
