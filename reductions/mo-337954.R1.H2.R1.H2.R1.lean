import OMAReductions.R_mo_337954_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Booker-Sutherland 3-adic Hensel-CRT and cubic-root square-quotient reduction for
`mo-337954.R1.H2.R1.H2`.

Starting from the conductor-9 Eisenstein norm equation
`d * (a ^ 2 + a * b + 61 * b ^ 2) = 8 * m ^ 3 - 3` with trace `2 * a + b = d`,
`Squarefree d`, and `1 < d < 2 * m`, multiplying by `4` yields
`243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`. Modulo `9`, this forces `d % 6 = 1`
(since `d` is odd and `d ≡ 1 (mod 3)`). Modulo `243`, for every `d ≡ 1 (mod 3)` the
congruence `32 * m ^ 3 ≡ d ^ 3 + 12 (mod 243)` determines `m` uniquely modulo `81`
via the quadratic Hensel lift `m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81`. Combined with
the cubic-root condition `d ∣ 8 * m ^ 3 - 3`, this reduces the 4-variable norm equation
to a 2-variable `(d, m)` square-quotient search.

* `H1`: exact 3-adic Hensel lift and Chinese Remainder Theorem divisibility
  `243 * d ∣ 32 * m ^ 3 - (d ^ 3 + 12)`.
* `H2`: 2-adic parity descent (`Odd b`) and reconstruction of the conductor-9
  Eisenstein integer trace `a = (d - b) / 2`.
* `H3` (open core): existence of `(d, m)` with `Squarefree d`, `1 < d < 2 * m`,
  `d % 6 = 1`, `d ∣ 8 * m ^ 3 - 3`, `m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81`,
  and `IsSquare ((32 * m ^ 3 - (d ^ 3 + 12)) / (243 * d))`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1

/-- Exact 3-adic Hensel lift and CRT divisibility: for `d % 6 = 1`, `d < 2 * m`,
cubic-root divisibility `d ∣ 8 * m ^ 3 - 3`, and the unique mod-81 Hensel residue
`m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81`, the numerator `32 * m ^ 3 - (d ^ 3 + 12)`
is nonnegative and divisible by `243 * d`. -/
def H1 : Prop :=
  ∀ d m : ℕ, d % 6 = 1 → d < 2 * m →
    d ∣ 8 * m ^ 3 - 3 →
    m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81 →
    d ^ 3 + 12 ≤ 32 * m ^ 3 ∧ 243 * d ∣ 32 * m ^ 3 - (d ^ 3 + 12)

/-- 2-adic parity descent and conductor-9 Eisenstein norm reconstruction from
`243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`. -/
def H2 : Prop :=
  ∀ d m b : ℕ, d % 6 = 1 → d < 2 * m →
    243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 →
    ∃ a : ℤ, 2 * a + (b : ℤ) = (d : ℤ) ∧
      (d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2) = 8 * (m : ℤ) ^ 3 - 3

/-- Existence of a Booker-Sutherland cubic-root pair `(d, m)` with `Squarefree d`,
`1 < d < 2 * m`, `d % 6 = 1`, `d ∣ 8 * m ^ 3 - 3`, `m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81`,
whose scaled quotient `(32 * m ^ 3 - (d ^ 3 + 12)) / (243 * d)` is a perfect square. -/
def H3 : Prop :=
  ∃ d m : ℕ, Squarefree d ∧ 1 < d ∧ d % 6 = 1 ∧ d < 2 * m ∧
    d ∣ 8 * m ^ 3 - 3 ∧
    m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81 ∧
    IsSquare ((32 * m ^ 3 - (d ^ 3 + 12)) / (243 * d))

theorem main : H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rcases h3 with ⟨d, m, hsq, hd1, hd6, hdm, hdiv, hm81, b, hb⟩
  obtain ⟨hle, h243⟩ := h1 d m hd6 hdm hdiv hm81
  have hmul : 243 * d * b ^ 2 = 32 * m ^ 3 - (d ^ 3 + 12) := by
    calc
      243 * d * b ^ 2 = 243 * d * (b * b) := by ring
      _ = 243 * d * ((32 * m ^ 3 - (d ^ 3 + 12)) / (243 * d)) := by rw [← hb]
      _ = 32 * m ^ 3 - (d ^ 3 + 12) := Nat.mul_div_cancel' h243
  have heq : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 := by omega
  obtain ⟨a, htr, hnorm⟩ := h2 d m b hd6 hdm heq
  exact ⟨a, b, d, m, hsq, hd1, hdm, htr, hnorm⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1
