import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Adjugate cofactor elimination and 2-adic cube descent in `Z[cbrt(3)]` for
`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3`.

For an element `alpha = u + v * cbrt(3) + w * cbrt(3)^2` of norm `d`, its adjugate
`adj(alpha) = A + B * cbrt(3) + C * cbrt(3)^2` has integer cofactors
`A = u^2 - 3 * v * w`, `B = 3 * w^2 - u * v`, `C = v^2 - u * w` satisfying
`A^3 - 3 * B^3 = d * (u^3 - 9 * w^3)`. Multiplying `alpha * beta = 2 * m - cbrt(3)`
by `adj(alpha)` gives `d * r = 2 * m * A - 3 * C`, `d * s = 2 * m * B - A`, and
`d * t = 2 * m * C - B`. Because `d` is squarefree and `d % 6 = 1`, `B` is coprime to `d`
and nonzero, so `2 * m * B = A + d * s` alone forces integrality of `r` and `t`, while
substituting `2 * m * B = A + d * s` into `32 * m^3 = d^3 + 243 * d * b^2 + 12` and
canceling `d` collapses the 9-variable 5-equation system into a single cubic-quadratic
equation in `(u, v, w, s, d, b)`.

* `H1`: cofactor coprimality `B != 0` and simultaneous adjugate reconstruction of `(r, t)`
  from the single linear congruence `2 * m * B - A = d * s`.
* `H2`: cube-ratio integrality (`B | X`), 2-adic parity descent (`2 | X / B`), and
  equivalence of `d < 9 * b` with `d < 2 * m` for `4 * X^3 = B^3 * (d^3 + 243 * d * b^2 + 12)`.
* `H3` (open core): existence of `(u, v, w, s, d, b)` with squarefree `d = N(alpha)`,
  `1 < d`, `d % 6 = 1`, `d < 9 * b`, solving the single adjugate cubic-quadratic equation.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- Cofactor nonvanishing and simultaneous adjugate reconstruction in `Z[cbrt(3)]`:
for squarefree norm `d = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w` with `1 < d`
and `d % 6 = 1`, the cofactor `B = 3 * w ^ 2 - u * v` is nonzero and any solution of
`2 * m * B - A = d * s` lifts to `(r, t)` satisfying `alpha * beta = 2 * m - cbrt(3)`
and `d * N(beta) = 8 * m ^ 3 - 3`. -/
def H1 : Prop :=
  ∀ (u v w : ℤ) (d : ℕ),
    Squarefree d → 1 < d → d % 6 = 1 →
    (d : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w →
    3 * w ^ 2 - u * v ≠ 0 ∧
      ∀ (s : ℤ) (m : ℕ),
        2 * (m : ℤ) * (3 * w ^ 2 - u * v) - (u ^ 2 - 3 * v * w) = (d : ℤ) * s →
        ∃ r t : ℤ,
          u * r + 3 * v * t + 3 * w * s = 2 * (m : ℤ) ∧
          u * s + v * r + 3 * w * t = -1 ∧
          u * t + v * s + w * r = 0 ∧
          (d : ℤ) * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) = 8 * (m : ℤ) ^ 3 - 3

/-- Cube-ratio integrality, 2-adic parity descent, and positivity for
`4 * X ^ 3 = B ^ 3 * (d ^ 3 + 243 * d * b ^ 2 + 12)` with odd `d > 1`, `d < 9 * b`,
and `B != 0`. -/
def H2 : Prop :=
  ∀ (X B : ℤ) (d b : ℕ),
    1 < d → Odd d → d < 9 * b → B ≠ 0 →
    4 * X ^ 3 = B ^ 3 * ((d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) →
    ∃ m : ℕ, d < 2 * m ∧ X = 2 * (m : ℤ) * B ∧
      4 * (8 * (m : ℤ) ^ 3 - 3) = (d : ℤ) * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2)

/-- Existence of a squarefree `Z[cbrt(3)]` norm `d = N(u, v, w)` with `1 < d`, `d % 6 = 1`,
`d < 9 * b`, and integer `(s, b)` solving the single adjugate cubic-quadratic equation
eliminating `(r, t, m)`. -/
def H3 : Prop :=
  ∃ (u v w s : ℤ) (d b : ℕ),
    Squarefree d ∧ 1 < d ∧ d % 6 = 1 ∧ d < 9 * b ∧
    (d : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w ∧
    4 * (u ^ 3 - 9 * w ^ 3) +
      12 * (u ^ 2 - 3 * v * w) ^ 2 * s +
      12 * (u ^ 2 - 3 * v * w) * (d : ℤ) * s ^ 2 +
      4 * (d : ℤ) ^ 2 * s ^ 3 =
      (3 * w ^ 2 - u * v) ^ 3 * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨u, v, w, s, d, b, hsq, hd1, hd6, hdb, hnu, heq⟩
  obtain ⟨hBne, hlift⟩ := h1 u v w d hsq hd1 hd6 hnu
  have hcube :
      4 * ((u ^ 2 - 3 * v * w) + (d : ℤ) * s) ^ 3 =
        (3 * w ^ 2 - u * v) ^ 3 * ((d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) := by
    have hpoly :
        4 * ((u ^ 2 - 3 * v * w) + (d : ℤ) * s) ^ 3 - 12 * (3 * w ^ 2 - u * v) ^ 3 =
          (d : ℤ) *
            (4 * (u ^ 3 - 9 * w ^ 3) +
              12 * (u ^ 2 - 3 * v * w) ^ 2 * s +
              12 * (u ^ 2 - 3 * v * w) * (d : ℤ) * s ^ 2 +
              4 * (d : ℤ) ^ 2 * s ^ 3) := by
      rw [hnu]
      ring
    have hmul := congrArg (fun x => (d : ℤ) * x) heq
    calc
      4 * ((u ^ 2 - 3 * v * w) + (d : ℤ) * s) ^ 3
          = (d : ℤ) *
              (4 * (u ^ 3 - 9 * w ^ 3) +
                12 * (u ^ 2 - 3 * v * w) ^ 2 * s +
                12 * (u ^ 2 - 3 * v * w) * (d : ℤ) * s ^ 2 +
                4 * (d : ℤ) ^ 2 * s ^ 3) +
            12 * (3 * w ^ 2 - u * v) ^ 3 := by linarith
      _ = (d : ℤ) * ((3 * w ^ 2 - u * v) ^ 3 * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2)) +
            12 * (3 * w ^ 2 - u * v) ^ 3 := by rw [hmul]
      _ = (3 * w ^ 2 - u * v) ^ 3 * ((d : ℤ) ^ 3 + 243 * (d : ℤ) * (b : ℤ) ^ 2 + 12) := by ring
  have hodd : Odd d := ⟨d / 2, by omega⟩
  obtain ⟨m, hdm, hXeq, h4m⟩ :=
    h2 ((u ^ 2 - 3 * v * w) + (d : ℤ) * s) (3 * w ^ 2 - u * v) d b hd1 hodd hdb hBne hcube
  have hs_lin :
      2 * (m : ℤ) * (3 * w ^ 2 - u * v) - (u ^ 2 - 3 * v * w) = (d : ℤ) * s := by
    linarith
  obtain ⟨r, t, hc0, hc1, hc2, hnorm⟩ := hlift s m hs_lin
  have h4nb :
      4 * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) =
        (d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2 := by
    have hd0 : (d : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hd0
    calc
      (d : ℤ) * (4 * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t))
          = 4 * ((d : ℤ) * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t)) := by ring
      _ = 4 * (8 * (m : ℤ) ^ 3 - 3) := by rw [hnorm]
      _ = (d : ℤ) * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2) := h4m
  exact ⟨u, v, w, r, s, t, d, m, b, hsq, hd1, hd6, hdm, hnu, hc0, hc1, hc2, h4nb⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1
