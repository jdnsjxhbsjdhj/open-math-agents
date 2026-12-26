import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H1_R1

open OMA.S_oeis_a338790 (rad)
open OMA.R_oeis_a338790_R1 (sigma_prod rad_sq sig_one sig_ge fact_pos)
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 → y ∣ x + 1 →
    rad n ^ 2 ≠ sigma 1 n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 → y ∣ x + 1 →
    rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H1_R1
