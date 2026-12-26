import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the binary-ternary square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step asks: for `3 ^ 19 ≤ n` with no ternary digit `2`, `3 ∤ b`, even binary pair
counts, and every local Lucas square test passing at every prime `p ≤ n`, `T n ≠ b ^ 2`.

This reduction covers the band `[3 ^ 19, 3 ^ 20)` and splits it by `n % 9`, that is, by the
last two ternary digits:
- `H1`: every `n` in the band with no ternary digit `2` and `n % 9 = 0` fails the local Lucas
  square test at some prime `p ≤ n`. This is a finite statement about `2 ^ 17` indices.
- `H2`: the same for `n % 9 = 1`, again `2 ^ 17` indices.
- `H3`: the same for the other residues (`n % 9` is `3` or `4`), `2 ^ 18` indices.
  A Python check finds a witness prime `p ≤ 101` for each of the `2 ^ 19` indices; only six
  of them need a prime above `83`.
- `H4`: the open tail `3 ^ 20 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 19 ≤ n < 3 ^ 20` with `n % 9 = 0` and no ternary digit `2` fails the local
Lucas square test at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 19 ≤ n → n < 3 ^ 20 → n % 9 = 0 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 19 ≤ n < 3 ^ 20` with `n % 9 = 1` and no ternary digit `2` fails the local
Lucas square test at some prime `p ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 19 ≤ n → n < 3 ^ 20 → n % 9 = 1 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 19 ≤ n < 3 ^ 20` with `n % 9` not `0` or `1` and no ternary digit `2`
fails the local Lucas square test at some prime `p ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 19 ≤ n → n < 3 ^ 20 → n % 9 ≠ 0 → n % 9 ≠ 1 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 20 ≤ n` of the binary-ternary square case. -/
def H4 : Prop :=
  ∀ n b : ℕ, 3 ^ 20 ≤ n → ¬ 3 ∣ b →
    2 ∉ Nat.digits 3 n →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n b hn hb3 h2n hc01 hc11 hloc hsq
  by_cases hlt : n < 3 ^ 20
  · by_cases hr0 : n % 9 = 0
    · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt hr0 h2n
      obtain ⟨x, hx⟩ := hloc p hp hpn
      exact hnox x hx
    · by_cases hr1 : n % 9 = 1
      · obtain ⟨p, hp, hpn, hnox⟩ := h2 n hn hlt hr1 h2n
        obtain ⟨x, hx⟩ := hloc p hp hpn
        exact hnox x hx
      · obtain ⟨p, hp, hpn, hnox⟩ := h3 n hn hlt hr0 hr1 h2n
        obtain ⟨x, hx⟩ := hloc p hp hpn
        exact hnox x hx
  · exact h4 n b (by omega) hb3 h2n hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
