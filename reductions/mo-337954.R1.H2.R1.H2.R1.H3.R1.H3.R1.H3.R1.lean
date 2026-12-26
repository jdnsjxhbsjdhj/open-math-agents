import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Maximal 2-adic and 3-adic (`6 ^ 5 = 7776`) Hensel-triangular content cancellation for
`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3`.

For any `Z[cbrt(3)]` norm `d = 6 * q + 1 = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w`
with cofactors `A = u ^ 2 - 3 * v * w` and `B = 3 * w ^ 2 - u * v`, the explicit mod-162
Hensel basepoint
`s0 = 4 * (54 * q ^ 2 + 9 * q + 1) * B - (1 - 6 * q + 36 * q ^ 2 - 216 * q ^ 3) * A`
satisfies `A + d * s0 = 4 * R0` where `R0 = d * (54 * q ^ 2 + 9 * q + 1) * B + 324 * q ^ 4 * A`.
Writing `s = s0 + 162 * k` and `b = 2 * c + 1` with triangular numbers `T_c = c * (c + 1) / 2`
and `T_q = q * (q + 1) / 2` exposes an exact common factor `7776 = 2 ^ 5 * 3 ^ 5 = 6 ^ 5`
across the entire adjugate cubic-quadratic equation whenever `T_c ≡ T_q + 2 * q (mod 4)`.

* `H1`: exact `7776`-divisibility of the basepoint defect for every `Z[cbrt(3)]` element of
  norm `d = 6 * q + 1`.
* `H2`: lifting a solution `(u, v, w, k, q, c)` of the `7776`-divided cubic-triangular
  equation back to the adjugate cubic-quadratic equation via `s = s0 + 162 * k` and
  `b = 2 * c + 1`.
* `H3` (open core): existence of `(u, v, w, k, q, c)` with `Squarefree (6 * q + 1)`, `0 < q`,
  `q ≤ 3 * c + 1`, `T_c % 4 = (T_q + 2 * q) % 4`, norm `6 * q + 1 = N(u, v, w)`, solving the
  `7776`-reduced cubic-triangular equation.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-- Exact `6 ^ 5 = 7776` divisibility of the mod-162 Hensel basepoint defect for every
`Z[cbrt(3)]` element `(u, v, w)` of norm `d = 6 * q + 1`. -/
def H1 : Prop :=
  ∀ (u v w : ℤ) (q : ℕ),
    ((6 * q + 1 : ℕ) : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w →
    let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 3 * v * w
    let B : ℤ := 3 * w ^ 2 - u * v
    let s0 : ℤ :=
      4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
        (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
    let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
    (7776 : ℤ) ∣
      (4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
        B ^ 3 * (d ^ 2 + 243 + 1944 * tq))

/-- Mod-162 Hensel shift and 2-adic triangular-number reconstruction: lifting the
`7776`-divided cubic-triangular equation to the adjugate cubic-quadratic equation at
`s = s0 + 162 * k` and `b = 2 * c + 1`. -/
def H2 : Prop :=
  ∀ (u v w k : ℤ) (q c : ℕ),
    let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 3 * v * w
    let B : ℤ := 3 * w ^ 2 - u * v
    let s0 : ℤ :=
      4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
        (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
    let R0 : ℤ := d * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B + 324 * (q : ℤ) ^ 4 * A
    let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
    let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
    let defect : ℤ :=
      4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
        B ^ 3 * (d ^ 2 + 243 + 1944 * tq)
    (7776 : ℤ) ∣ defect →
    (c * (c + 1) / 2) % 4 = (q * (q + 1) / 2 + 2 * q) % 4 →
    defect / 7776 + 4 * R0 ^ 2 * k + 162 * R0 * d * k ^ 2 + 2187 * d ^ 2 * k ^ 3 =
      B ^ 3 * ((tc - tq) / 4) →
    4 * (u ^ 3 - 9 * w ^ 3) +
      12 * A ^ 2 * (s0 + 162 * k) +
      12 * A * d * (s0 + 162 * k) ^ 2 +
      4 * d ^ 2 * (s0 + 162 * k) ^ 3 =
      B ^ 3 * (d ^ 2 + 243 * ((2 * c + 1 : ℕ) : ℤ) ^ 2)

/-- Existence of a `7776`-reduced cubic-triangular witness `(u, v, w, k, q, c)` with squarefree
`Z[cbrt(3)]` norm `6 * q + 1`, `0 < q ≤ 3 * c + 1`, and 2-adic triangular congruence
`T_c % 4 = (T_q + 2 * q) % 4`. -/
def H3 : Prop :=
  ∃ (u v w k : ℤ) (q c : ℕ),
    Squarefree (6 * q + 1) ∧ 0 < q ∧ q ≤ 3 * c + 1 ∧
    (c * (c + 1) / 2) % 4 = (q * (q + 1) / 2 + 2 * q) % 4 ∧
    ((6 * q + 1 : ℕ) : ℤ) = u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w ∧
    let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 3 * v * w
    let B : ℤ := 3 * w ^ 2 - u * v
    let s0 : ℤ :=
      4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
        (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
    let R0 : ℤ := d * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B + 324 * (q : ℤ) ^ 4 * A
    let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
    let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
    let defect : ℤ :=
      4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
        B ^ 3 * (d ^ 2 + 243 + 1944 * tq)
    defect / 7776 + 4 * R0 ^ 2 * k + 162 * R0 * d * k ^ 2 + 2187 * d ^ 2 * k ^ 3 =
      B ^ 3 * ((tc - tq) / 4)

theorem main : H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨u, v, w, k, q, c, hsq, hq0, hqc, hmod4, hnu, heq⟩
  have hdiv := h1 u v w q hnu
  have heq_orig := h2 u v w k q c hdiv hmod4 heq
  let A : ℤ := u ^ 2 - 3 * v * w
  let B : ℤ := 3 * w ^ 2 - u * v
  let s0 : ℤ :=
    4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
      (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
  exact ⟨u, v, w, s0 + 162 * k, 6 * q + 1, 2 * c + 1, hsq, by omega, by omega, by omega, hnu, heq_orig⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
