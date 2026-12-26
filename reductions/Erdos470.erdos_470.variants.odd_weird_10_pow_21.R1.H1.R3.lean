import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the multiples-of-three case by the next small prime factors.
- H1: 5 does not divide n (then n has many prime factors, all at least 7 except 3).
- H2: 5 divides n and 7 does not divide n.
- H3: 105 divides n and 9 does not divide n.
- H4: 315 divides n.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    ¬ 5 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 15 ∣ n →
    ¬ 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 105 ∣ n →
    ¬ 9 ∣ n → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 315 ∣ n →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.H1 := by
  intro h1 h2 h3 h4 n hn odd ab prim d3
  by_cases d5 : 5 ∣ n
  · by_cases d7 : 7 ∣ n
    · by_cases d9 : 9 ∣ n
      · exact h4 n hn odd ab prim (by omega)
      · exact h3 n hn odd ab prim (by omega) d9
    · exact h2 n hn odd ab prim (by omega) d7
  · exact h1 n hn odd ab prim d3 d5

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3
