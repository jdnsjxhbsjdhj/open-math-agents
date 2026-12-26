import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite split of the band step `mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3` of the `3 ∣ b` square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step says that every index `3 ^ 17 + 4 * 3 ^ 15 ≤ n < 3 ^ 18` fails the local Lucas
square test at some prime. This reduction cuts that range in four parts. A Python sieve finds a
witness prime `p ≤ 163` for every index of each part.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1

open OMA.S_mo_491563

/-- Every index of part 1 fails the local Lucas square test. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 17 + 4 * 3 ^ 15 ≤ n → n < 3 ^ 17 + 6 * 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 2 fails the local Lucas square test. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 17 + 6 * 3 ^ 15 ≤ n → n < 3 ^ 17 + 8 * 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 3 fails the local Lucas square test. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 17 + 8 * 3 ^ 15 ≤ n → n < 3 ^ 17 + 10 * 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 4 fails the local Lucas square test. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ^ 17 + 10 * 3 ^ 15 ≤ n → n < 3 ^ 18 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi
  have e17 : (3 : ℕ) ^ 17 = 129140163 := by norm_num
  have e15 : (3 : ℕ) ^ 15 = 14348907 := by norm_num
  have e18 : (3 : ℕ) ^ 18 = 387420489 := by norm_num
  by_cases hlt1 : n < 3 ^ 17 + 6 * 3 ^ 15
  · exact h1 n (by omega) hlt1
  · by_cases hlt2 : n < 3 ^ 17 + 8 * 3 ^ 15
    · exact h2 n (by omega) hlt2
    · by_cases hlt3 : n < 3 ^ 17 + 10 * 3 ^ 15
      · exact h3 n (by omega) hlt3
      · exact h4 n (by omega) (by omega)

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
