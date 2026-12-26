import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Pure cubic norm-form factorization in `Z[cbrt(3)]` and 3-adic Hensel uniqueness for
`mo-337954.R1.H2.R1.H2.R1.H3`.

The ring of integers of `Q(cbrt(3))` is `Z[cbrt(3)]`, which has class number `1` and norm
`N(u + v * cbrt(3) + w * cbrt(3)^2) = u^3 + 3 * v^3 + 9 * w^3 - 9 * u * v * w`.
Since `8 * m^3 - 3 = N(2 * m - cbrt(3))`, any factorization `2 * m - cbrt(3) = alpha * beta`
in `Z[cbrt(3)]` with `N(alpha) = d` satisfies `d * N(beta) = 8 * m^3 - 3`. Pairing this with
the conductor-9 norm equation `4 * N(beta) = d^2 + 243 * b^2` eliminates natural-number
division, divisibility, and the mod-81 Hensel congruence from the open core.

* `H1`: multiplicative norm identity and exact natural divisibility `d ∣ 8 * m ^ 3 - 3`
  from a factorization `2 * m - cbrt(3) = alpha * beta` in `Z[cbrt(3)]`.
* `H2`: 3-adic uniqueness of the mod-81 Hensel root and exact square quotient from
  `243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`.
* `H3` (open core): existence of a norm-form factorization `2 * m - cbrt(3) = alpha * beta`
  in `Z[cbrt(3)]` with squarefree `d = N(alpha)`, `1 < d < 2 * m`, `d % 6 = 1`, and
  `4 * N(beta) = d ^ 2 + 243 * b ^ 2`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1

/-- Multiplicative norm identity in `Z[cbrt(3)]` and exact natural divisibility
`d ∣ 8 * m ^ 3 - 3` from `alpha * beta = 2 * m - cbrt(3)` with `N(alpha) = d`. -/
def H1 : Prop :=
  ∀ (u v w r s t : ℤ) (d m : ℕ),
    1 < d → d < 2 * m →
    (d : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w →
    u * r + 3 * v * t + 3 * w * s = 2 * (m : ℤ) →
    u * s + v * r + 3 * w * t = -1 →
    u * t + v * s + w * r = 0 →
    (d : ℤ) * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) = 8 * (m : ℤ) ^ 3 - 3 ∧
      d ∣ 8 * m ^ 3 - 3

/-- 3-adic Hensel uniqueness mod 81 and exact square quotient from
`243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`. -/
def H2 : Prop :=
  ∀ d m b : ℕ, 1 < d → d % 6 = 1 → d < 2 * m →
    243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 →
    m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81 ∧
      IsSquare ((32 * m ^ 3 - (d ^ 3 + 12)) / (243 * d))

/-- Existence of a factorization `2 * m - cbrt(3) = alpha * beta` in `Z[cbrt(3)]`
with squarefree `d = N(alpha)`, `1 < d < 2 * m`, `d % 6 = 1`, and
`4 * N(beta) = d ^ 2 + 243 * b ^ 2`. -/
def H3 : Prop :=
  ∃ (u v w r s t : ℤ) (d m b : ℕ),
    Squarefree d ∧ 1 < d ∧ d % 6 = 1 ∧ d < 2 * m ∧
    (d : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w ∧
    u * r + 3 * v * t + 3 * w * s = 2 * (m : ℤ) ∧
    u * s + v * r + 3 * w * t = -1 ∧
    u * t + v * s + w * r = 0 ∧
    4 * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) = (d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨u, v, w, r, s, t, d, m, b, hsq, hd1, hd6, hdm, hnu, hc0, hc1, hc2, h4nb⟩
  obtain ⟨hnorm, hdiv⟩ := h1 u v w r s t d m hd1 hdm hnu hc0 hc1 hc2
  have hbooker_int :
      (243 * d * b ^ 2 + d ^ 3 + 12 : ℤ) = (32 * m ^ 3 : ℤ) := by
    have hmul :
        (d : ℤ) * (4 * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t)) =
          (d : ℤ) * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2) :=
      congrArg (fun x => (d : ℤ) * x) h4nb
    linarith
  have hbooker : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 := by
    exact_mod_cast hbooker_int
  obtain ⟨hm81, hsqq⟩ := h2 d m b hd1 hd6 hdm hbooker
  exact ⟨d, m, hsq, hd1, hd6, hdm, hdiv, hm81, hsqq⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1
