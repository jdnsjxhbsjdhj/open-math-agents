import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2

/-!
Split H4 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H4_R1

open OMA.S_oeis_a338790 (rad)
open OMA.R_oeis_a338790_R1 (sigma_prod rad_sq sig_one sig_ge fact_pos)
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → 9 ∣ n →
    ∀ a b c d : ℕ, a ∈ n.primeFactors → b ∈ n.primeFactors →
    c ∈ n.primeFactors → d ∈ n.primeFactors →
    n.factorization a = 2 → n.factorization b = 2 →
    n.factorization c = 2 → n.factorization d = 2 → [d,c,b,a].Nodup →
    a ∣ x + 1 → b ∣ a^2 + a + 1 → c ∣ b^2 + b + 1 →
    d ∣ c^2 + c + 1 → y ∣ d^2 + d + 1 →
    ((d = 3 ∧ y = 13) ∨ (c = 3 ∧ d = 13 ∧ y = 61)) →
    rad n ^ 2 ≠ sigma 1 n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → 9 ∣ n →
    ∀ a b c d : ℕ, a ∈ n.primeFactors → b ∈ n.primeFactors →
    c ∈ n.primeFactors → d ∈ n.primeFactors →
    n.factorization a = 2 → n.factorization b = 2 →
    n.factorization c = 2 → n.factorization d = 2 → [d,c,b,a].Nodup →
    a ∣ x + 1 → b ∣ a^2 + a + 1 → c ∣ b^2 + b + 1 →
    d ∣ c^2 + c + 1 → y ∣ d^2 + d + 1 →
    ((d = 3 ∧ y = 13) ∨ (c = 3 ∧ d = 13 ∧ y = 61)) →
    rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R2_H2_R2.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H4_R1
