import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Exact cofactor decoupling and division-free `243 * 4 = 972` cancellation for
`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`.

In the `d = 36 * r + 1` pure-cube equation
`(R0p + 81 * d * j) ^ 3 = Bp ^ 3 * (C256 + 243 * d * ((tc - tq) / 32))`,
factoring out `Bp` via `M = 9 * r + 1 + 81 * t` (with `t : ℕ` forced positive by `0 < r` and
`2 * r ≤ c`) and shifting `c = 2 * r + s` (`s : ℕ`) decouples the coupled degree-3 equation
into two independent conditions:
1. A linear cofactor divisibility `d ∣ 9 * Bp * (108 * t + 1) - A`, which lifts via an explicit
   polynomial formula to `R0p + 81 * d * j = Bp * (9 * r + 1 + 81 * t)`.
2. A division-free, subtraction-free natural-number polynomial equation
   `64 * t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) =
     4 * r * (4 * r + 1) + (36 * r + 1) * s * (4 * r + s + 1)`,
   which automatically forces the mod-32 triangular congruence `T_c % 32 = T_q % 32` and
   reconstructs `M ^ 3 = C256 + 243 * d * ((tc - tq) / 32)`.

* `H1`: explicit polynomial lift of the linear cofactor divisibility
  `d ∣ 9 * Bp * (108 * t + 1) - A` to an integer Hensel shift `j` satisfying
  `R0p + 81 * d * j = Bp * (9 * r + 1 + 81 * t)`.
* `H2`: automatic mod-32 triangular congruence and exact `972`-cancelled pure-cube
  reconstruction from the division-free natural-number equation at `c = 2 * r + s`.
* `H3` (open core): existence of `(u, v', w : ℤ)` and `(r, s, t : ℕ)` with
  `Squarefree (36 * r + 1)`, `0 < r`, norm `36 * r + 1 = N(u, 3 * v', w)`, linear cofactor
  divisibility `d ∣ 9 * Bp * (108 * t + 1) - A`, and the division-free natural-number equation.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Explicit polynomial Hensel-shift lift: whenever `d = 36 * r + 1` divides
`9 * Bp * (108 * t + 1) - A`, there exists `j : ℤ` such that
`R0p + 81 * d * j = Bp * (9 * r + 1 + 81 * t)`. -/
def H1 : Prop :=
  ∀ (u v' w : ℤ) (r t : ℕ),
    let d : ℤ := ((36 * r + 1 : ℕ) : ℤ)
    let A : ℤ := u ^ 2 - 9 * v' * w
    let Bp : ℤ := w ^ 2 - u * v'
    let R0p : ℤ :=
      d * (1944 * (r : ℤ) ^ 2 + 54 * (r : ℤ) + 1) * Bp + 139968 * (r : ℤ) ^ 4 * A
    d ∣ 9 * Bp * (108 * (t : ℤ) + 1) - A →
    ∃ j : ℤ, R0p + 81 * d * j = Bp * (9 * (r : ℤ) + 1 + 81 * (t : ℤ))

/-- Automatic mod-32 triangular congruence and exact `972`-cancelled pure-cube reconstruction
from the division-free natural-number equation at `c = 2 * r + s`. -/
def H2 : Prop :=
  ∀ r s t : ℕ,
    64 * t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) =
      4 * r * (4 * r + 1) + (36 * r + 1) * s * (4 * r + s + 1) →
    let c : ℕ := 2 * r + s
    let d : ℤ := ((36 * r + 1 : ℕ) : ℤ)
    let tq : ℤ := ((18 * r ^ 2 + 15 * r : ℕ) : ℤ)
    let tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
    let C256 : ℤ :=
      ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
    (c * (c + 1) / 2) % 32 = (18 * r ^ 2 + 15 * r) % 32 ∧
      (9 * (r : ℤ) + 1 + 81 * (t : ℤ)) ^ 3 = C256 + 243 * d * ((tc - tq) / 32)

/-- Existence of a decoupled cubic-quadratic witness `(u, v', w, r, s, t)` on the
`d = 36 * r + 1` norm slice with `Squarefree (36 * r + 1)`, `0 < r`, linear cofactor
divisibility, and the division-free natural-number cubic-quadratic equation. -/
def H3 : Prop :=
  ∃ (u v' w : ℤ) (r s t : ℕ),
    Squarefree (36 * r + 1) ∧ 0 < r ∧
    ((36 * r + 1 : ℕ) : ℤ) = u ^ 3 + 81 * v' ^ 3 + 9 * w ^ 3 - 27 * u * v' * w ∧
    ((36 * r + 1 : ℕ) : ℤ) ∣
      9 * (w ^ 2 - u * v') * (108 * (t : ℤ) + 1) - (u ^ 2 - 9 * v' * w) ∧
    64 * t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) =
      4 * r * (4 * r + 1) + (36 * r + 1) * s * (4 * r + s + 1)

theorem main :
    H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨u, v', w, r, s, t, hsq, hr0, hnu, hdiv, heq⟩
  obtain ⟨j, hj⟩ := h1 u v' w r t hdiv
  obtain ⟨hmod32, hcube⟩ := h2 r s t heq
  refine ⟨u, v', w, j, r, 2 * r + s, hsq, hr0, by omega, hmod32, hnu, ?_⟩
  dsimp only
  rw [hj, mul_pow, hcube]

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
