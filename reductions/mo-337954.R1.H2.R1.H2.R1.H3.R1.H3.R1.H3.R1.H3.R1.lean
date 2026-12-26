import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sharp `6 ^ 8 = 1679616` Hensel-triangular descent and pure-cube collapse on the
`d = 36 * r + 1` norm slice for `mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3`.

Restricting `q = 6 * r` (`d = 36 * r + 1`) forces `3 ∣ v` (`v = 3 * v'`) and `3 ∣ B`
(`B = 3 * Bp` with `Bp = w ^ 2 - u * v'`), exposing an extra factor of `27 = 3 ^ 3` across
the defect and adjugate cofactors. Simultaneously, taking the even-`m` branch (`k = 6 * j`)
tightens the 2-adic triangular congruence from `T_c ≡ T_q + 2 * q (mod 4)` to
`T_c ≡ 18 * r ^ 2 + 15 * r (mod 32)`, exposing an extra factor of `8 = 2 ^ 3` (total content
`216 * 7776 = 1679616 = 6 ^ 8`). Cancelling `1679616` and using the exact identity
`243 * d * (defect / 1679616) = R0p ^ 3 - Bp ^ 3 * C256` eliminates `s0` and `defect`
completely into a single pure-cube equation.

* `H1`: exact `6 ^ 8 = 1679616` divisibility of `defect` and the cubic-defect collapse
  `243 * d * (defect / 1679616) = R0p ^ 3 - Bp ^ 3 * C256` on the `d = 36 * r + 1` slice.
* `H2`: mod-32 triangular-number descent and lifting from the pure-cube equation at
  `k = 6 * j` back to the `7776`-reduced cubic-triangular equation.
* `H3` (open core): existence of `(u, v', w, j, r, c)` with `Squarefree (36 * r + 1)`,
  `0 < r`, `2 * r ≤ c`, `T_c % 32 = (18 * r ^ 2 + 15 * r) % 32`, norm
  `36 * r + 1 = u ^ 3 + 81 * v' ^ 3 + 9 * w ^ 3 - 27 * u * v' * w`, solving the pure-cube
  equation `(R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32))`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Exact `6 ^ 8 = 1679616` divisibility and cubic-defect collapse on the `d = 36 * r + 1`
slice of `Z[cbrt(3)]` norms `36 * r + 1 = u ^ 3 + 81 * v' ^ 3 + 9 * w ^ 3 - 27 * u * v' * w`. -/
def H1 : Prop :=
  ∀ (u v' w : ℤ) (r : ℕ),
    ((36 * r + 1 : ℕ) : ℤ) = u ^ 3 + 81 * v' ^ 3 + 9 * w ^ 3 - 27 * u * v' * w →
    let q : ℕ := 6 * r
    let v : ℤ := 3 * v'
    let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 3 * v * w
    let B : ℤ := 3 * w ^ 2 - u * v
    let Bp : ℤ := w ^ 2 - u * v'
    let s0 : ℤ :=
      4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
        (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
    let R0p : ℤ :=
      d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A
    let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
    let C256 : ℤ :=
      ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
    let defect : ℤ :=
      4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
        B ^ 3 * (d ^ 2 + 243 + 1944 * tq)
    (1679616 : ℤ) ∣ defect ∧
      243 * d * (defect / 1679616) = R0p ^ 3 - Bp ^ 3 * C256

/-- Mod-32 triangular-number descent and `6 ^ 8`-to-`6 ^ 5` lifting: from the pure-cube
equation `(R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32))` back to
the `7776`-reduced cubic-triangular equation at `q = 6 * r`, `v = 3 * v'`, and `k = 6 * j`. -/
def H2 : Prop :=
  ∀ (u v' w j : ℤ) (r c : ℕ),
    let q : ℕ := 6 * r
    let v : ℤ := 3 * v'
    let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 3 * v * w
    let B : ℤ := 3 * w ^ 2 - u * v
    let Bp : ℤ := w ^ 2 - u * v'
    let s0 : ℤ :=
      4 * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B -
        (1 - 6 * (q : ℤ) + 36 * (q : ℤ) ^ 2 - 216 * (q : ℤ) ^ 3) * A
    let R0 : ℤ := d * (54 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 1) * B + 324 * (q : ℤ) ^ 4 * A
    let R0p : ℤ :=
      d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A
    let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
    let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
    let C256 : ℤ :=
      ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
    let defect : ℤ :=
      4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
        B ^ 3 * (d ^ 2 + 243 + 1944 * tq)
    (1679616 : ℤ) ∣ defect →
    243 * d * (defect / 1679616) = R0p ^ 3 - Bp ^ 3 * C256 →
    (c * (c + 1) / 2) % 32 = (18 * r ^ 2 + 15 * r) % 32 →
    (R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32)) →
    defect / 7776 + 4 * R0 ^ 2 * (6 * j) + 162 * R0 * d * (6 * j) ^ 2 +
      2187 * d ^ 2 * (6 * j) ^ 3 = B ^ 3 * ((tc - tq) / 4)

/-- Existence of a `6 ^ 8`-reduced pure-cube witness `(u, v', w, j, r, c)` on the
`d = 36 * r + 1` norm slice with `Squarefree (36 * r + 1)`, `0 < r`, `2 * r ≤ c`, and
mod-32 triangular congruence `T_c % 32 = (18 * r ^ 2 + 15 * r) % 32`. -/
def H3 : Prop :=
  ∃ (u v' w j : ℤ) (r c : ℕ),
    Squarefree (36 * r + 1) ∧ 0 < r ∧ 2 * r ≤ c ∧
    (c * (c + 1) / 2) % 32 = (18 * r ^ 2 + 15 * r) % 32 ∧
    ((36 * r + 1 : ℕ) : ℤ) = u ^ 3 + 81 * v' ^ 3 + 9 * w ^ 3 - 27 * u * v' * w ∧
    let d : ℤ := ((36 * r + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 9 * v' * w
    let Bp : ℤ := w ^ 2 - u * v'
    let R0p : ℤ :=
      d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A
    let tq : ℤ := ((18 * r ^ 2 + 15 * r : ℕ) : ℤ)
    let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
    let C256 : ℤ :=
      ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
    (R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32))

theorem main :
    H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨u, v', w, j, r, c, hsq, hr0, hrc, hmod32, hnu, hcube⟩
  obtain ⟨hdiv, hcol⟩ := h1 u v' w r hnu
  have hd_nat : 6 * (6 * r) + 1 = 36 * r + 1 := by ring
  have htq_nat : (6 * r) * (6 * r + 1) / 2 + 2 * (6 * r) = 18 * r ^ 2 + 15 * r := by
    have hmul : (6 * r) * (6 * r + 1) = 2 * (3 * r * (6 * r + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
    ring
  have hcube' :
      let q : ℕ := 6 * r
      let v : ℤ := 3 * v'
      let d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
      let A : ℤ := u ^ 2 - 3 * v * w
      let Bp : ℤ := w ^ 2 - u * v'
      let R0p : ℤ :=
        d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A
      let tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
      let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
      let C256 : ℤ :=
        ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
      (R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32)) := by
    dsimp only
    have hA : u ^ 2 - 3 * (3 * v') * w = u ^ 2 - 9 * v' * w := by ring
    rw [hd_nat, htq_nat, hA]
    exact hcube
  have heq := h2 u v' w j r c hdiv hcol hmod32 hcube'
  refine ⟨u, 3 * v', w, 6 * j, 6 * r, c, ?_, by omega, by omega, ?_, ?_, heq⟩
  · simpa [hd_nat] using hsq
  · rw [htq_nat]
    omega
  · rw [hd_nat, hnu]
    ring

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
