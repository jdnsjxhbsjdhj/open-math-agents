import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the `3 ∣ b` square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step `H4` is the tail `3 ^ 18 ≤ n` of the `3 ∣ b` square case. This reduction drops
the indices of the band `3 ^ 18 ≤ n < 3 ^ 19` by the local Lucas square test alone, in three
parts:
- `H1`: `3 ^ 18 ≤ n < 3 ^ 18 + 2 * 3 ^ 15`,
- `H2`: `3 ^ 18 + 2 * 3 ^ 15 ≤ n < 3 ^ 18 + 4 * 3 ^ 15`,
- `H3`: `3 ^ 18 + 4 * 3 ^ 15 ≤ n < 3 ^ 19`.
A Python sieve finds a witness prime `p ≤ 163` for every index of the band.
- `H4`: the open tail `3 ^ 19 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1

open OMA.S_mo_491563

/-- Every index of the first part of the band fails the local Lucas square test. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 18 ≤ n → n < 3 ^ 18 + 2 * 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of the second part of the band fails the local Lucas square test. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 18 + 2 * 3 ^ 15 ≤ n → n < 3 ^ 18 + 4 * 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of the rest of the band fails the local Lucas square test. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 18 + 4 * 3 ^ 15 ≤ n → n < 3 ^ 19 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 19 ≤ n` of the `3 ∣ b` square case. -/
def H4 : Prop :=
  ∀ n b : ℕ, 3 ^ 19 ≤ n → 3 ∣ b →
    2 ∈ Nat.digits 3 n →
    (2 ≤ (Nat.digits 3 n).count 2 ∨
      (n % 3 ≠ 2 ∧ (2, 1) ∈ (Nat.digits 3 n).zip (Nat.digits 3 n).tail)) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n b hn hb3 h2n hdisj hc01 hc11 hloc hsq
  have e18 : (3 : ℕ) ^ 18 = 387420489 := by norm_num
  have e15 : (3 : ℕ) ^ 15 = 14348907 := by norm_num
  have e19 : (3 : ℕ) ^ 19 = 1162261467 := by norm_num
  by_cases hlt1 : n < 3 ^ 18 + 2 * 3 ^ 15
  · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt1
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  · by_cases hlt2 : n < 3 ^ 18 + 4 * 3 ^ 15
    · obtain ⟨p, hp, hpn, hnox⟩ := h2 n (by omega) hlt2
      obtain ⟨x, hx⟩ := hloc p hp hpn
      exact hnox x hx
    · by_cases hlt3 : n < 3 ^ 19
      · obtain ⟨p, hp, hpn, hnox⟩ := h3 n (by omega) hlt3
        obtain ⟨x, hx⟩ := hloc p hp hpn
        exact hnox x hx
      · exact h4 n b (by omega) hb3 h2n hdisj hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
