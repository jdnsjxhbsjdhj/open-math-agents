import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the binary-ternary square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step asks: for `3 ^ 15 ≤ n` with no ternary digit `2`, `3 ∤ b`, even binary pair
counts, and every local Lucas square test passing at every prime `p ≤ n`, `T n ≠ b ^ 2`.

This reduction splits the range at `3 ^ 16`, `3 ^ 17` and `3 ^ 18`:
- `H1`, `H2`, `H3`: every `n` in `[3 ^ 15, 3 ^ 16)`, `[3 ^ 16, 3 ^ 17)` and `[3 ^ 17, 3 ^ 18)`
  without a ternary digit `2` fails the local Lucas square test at some prime `p ≤ n`. These are
  finite statements about `2 ^ 15`, `2 ^ 16` and `2 ^ 17` indices. A Python check finds a witness
  prime `p ≤ 79` for each of them.
- `H4`: the open tail `3 ^ 18 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 15 ≤ n < 3 ^ 16` without a ternary digit `2` fails the local Lucas square
test at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 15 ≤ n → n < 3 ^ 16 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 16 ≤ n < 3 ^ 17` without a ternary digit `2` fails the local Lucas square
test at some prime `p ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 16 ≤ n → n < 3 ^ 17 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 17 ≤ n < 3 ^ 18` without a ternary digit `2` fails the local Lucas square
test at some prime `p ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 17 ≤ n → n < 3 ^ 18 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 18 ≤ n` of the binary-ternary square case. -/
def H4 : Prop :=
  ∀ n b : ℕ, 3 ^ 18 ≤ n → ¬ 3 ∣ b →
    2 ∉ Nat.digits 3 n →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n b hn hb3 h2n hc01 hc11 hloc hsq
  by_cases hlt16 : n < 3 ^ 16
  · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt16 h2n
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  by_cases hlt17 : n < 3 ^ 17
  · obtain ⟨p, hp, hpn, hnox⟩ := h2 n (by omega) hlt17 h2n
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  by_cases hlt18 : n < 3 ^ 18
  · obtain ⟨p, hp, hpn, hnox⟩ := h3 n (by omega) hlt18 h2n
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  exact h4 n b (by omega) hb3 h2n hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1
