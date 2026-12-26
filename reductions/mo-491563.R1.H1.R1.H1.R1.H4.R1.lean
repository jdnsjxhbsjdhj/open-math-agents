import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the `3 ∣ b` square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step `H4` asks: for `20000 < n` with a ternary digit `2`, `3 ∣ b`, even binary pair
counts, the 3-adic valuation-one sieve passed, and every local Lucas square test passing at every
prime `p ≤ n`, `T n ≠ b ^ 2`.

This reduction drops every index below `3 ^ 16` by the local Lucas square test alone:
- `H1`: every `n` with `20000 < n < 3 ^ 15` fails the local Lucas square test at some prime
  `p ≤ n`. A Python sieve finds a witness prime `p ≤ 113` for every such `n`.
- `H2`: the same for `3 ^ 15 ≤ n < 3 ^ 16`. The 28 primes `5 ≤ p ≤ 113` miss only
  `n = 40893219`; the primes `131`, `137`, `139` together kill every index of the band.
- `H3`: the open tail `3 ^ 16 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1

open OMA.S_mo_491563

/-- Every index `20000 < n < 3 ^ 15` fails the local Lucas square test at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n < 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 15 ≤ n < 3 ^ 16` fails the local Lucas square test at some prime `p ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 15 ≤ n → n < 3 ^ 16 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 16 ≤ n` of the `3 ∣ b` square case. -/
def H3 : Prop :=
  ∀ n b : ℕ, 3 ^ 16 ≤ n → 3 ∣ b →
    2 ∈ Nat.digits 3 n →
    (2 ≤ (Nat.digits 3 n).count 2 ∨
      (n % 3 ≠ 2 ∧ (2, 1) ∈ (Nat.digits 3 n).zip (Nat.digits 3 n).tail)) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_491563_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 n b hn hb3 h2n hdisj hc01 hc11 hloc hsq
  by_cases hlt : n < 3 ^ 15
  · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  · by_cases hlt2 : n < 3 ^ 16
    · obtain ⟨p, hp, hpn, hnox⟩ := h2 n (by omega) hlt2
      obtain ⟨x, hx⟩ := hloc p hp hpn
      exact hnox x hx
    · exact h3 n b (by omega) hb3 h2n hdisj hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1
