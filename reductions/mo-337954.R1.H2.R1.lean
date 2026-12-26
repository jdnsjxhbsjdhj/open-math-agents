import OMAReductions.R_mo_337954_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Booker-Sutherland-Cassels conductor-9 Eisenstein norm reduction for `mo-337954.R1.H2`.

By Cassels (1985), every integer solution of `x ^ 3 + y ^ 3 = z ^ 3 + 3` satisfies
`x ≡ y ≡ -z (mod 9)`, so `s = z + y` is divisible by `9` (`s = 9 * b`). Together with
the parity constraint `2 ∣ x` (`x = 2 * m`), Booker's equation
`3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3` becomes `243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`.
Writing `d = 2 * a + b` turns this into the conductor-9 Eisenstein norm factorization
`d * (a ^ 2 + a * b + 61 * b ^ 2) = 8 * m ^ 3 - 3`, where `a ^ 2 + a * b + 61 * b ^ 2`
is the norm form of the order `Z[(1 + 9 * sqrt(-3)) / 2]`.

* `H1`: automatic parity (`Odd d`), mod-9 cubic-residue exclusion (`¬ 3 ∣ d`), and
  lifting to `243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3`.
* `H2` (open core): existence of a squarefree trace `d = 2 * a + b` with `1 < d < 2 * m`
  solving `d * (a ^ 2 + a * b + 61 * b ^ 2) = 8 * m ^ 3 - 3`.
-/

namespace OMA.R_mo_337954_R1_H2_R1

/-- Automatic parity, mod-9 exclusion, and norm-form lifting for the conductor-9
Eisenstein equation `d * (a ^ 2 + a * b + 61 * b ^ 2) = 8 * m ^ 3 - 3` with
trace `d = 2 * a + b`. -/
def H1 : Prop :=
  ∀ (a : ℤ) (b d m : ℕ),
    2 * a + (b : ℤ) = (d : ℤ) →
    (d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2) = 8 * (m : ℤ) ^ 3 - 3 →
    Odd d ∧ ¬ 3 ∣ d ∧ 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3

/-- Existence of a conductor-9 Eisenstein norm factorization
`d * (a ^ 2 + a * b + 61 * b ^ 2) = 8 * m ^ 3 - 3` with squarefree trace
`d = 2 * a + b` satisfying `1 < d < 2 * m`. -/
def H2 : Prop :=
  ∃ (a : ℤ) (b d m : ℕ),
    Squarefree d ∧ 1 < d ∧ d < 2 * m ∧
    2 * a + (b : ℤ) = (d : ℤ) ∧
    (d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2) = 8 * (m : ℤ) ^ 3 - 3

theorem main : H1 → H2 → OMA.R_mo_337954_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨a, b, d, m, hsq, hd1, hdm, htr, hnorm⟩
  obtain ⟨hodd, hnd3, hbooker⟩ := h1 a b d m htr hnorm
  refine ⟨d, 24 * d * m, 324 * d ^ 2 * b, hsq, hd1, hodd, hnd3, ?_, ?_, ?_⟩
  · exact ⟨4 * m, by ring⟩
  · nlinarith
  · calc
      (324 * d ^ 2 * b) ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12)
          = 432 * d ^ 3 * (243 * d * b ^ 2 + d ^ 3 + 12) := by ring
      _ = 432 * d ^ 3 * (32 * m ^ 3) := by rw [hbooker]
      _ = (24 * d * m) ^ 3 := by ring

end OMA.R_mo_337954_R1_H2_R1
