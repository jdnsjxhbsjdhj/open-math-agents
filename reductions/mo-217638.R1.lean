import OMAStatements.S_mo_217638
import Mathlib

/-!
Ultraproduct / compactness reduction for MathOverflow mo-217638.

- `H1`: General compactness transfer for `C_r` fields: for any `r : ℝ` and `1 ≤ d0 < n0`, if for
  every degree cutoff `D` there exists a field satisfying `C_r` for forms of degree `1 ≤ d ≤ D`
  and admitting an anisotropic form of degree `d0` in `n0` variables, then there exists a field
  that is `C_r` and not `C_1`.
- `H2`: Finite-degree approximation for `r = 3 / 2`: there exist `1 ≤ d0 < n0` such that for every
  degree cutoff `D`, there exists a field satisfying `C_{3/2}` up to degree `D` and admitting an
  anisotropic form of degree `d0` in `n0` variables.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_217638_R1
open OMA.S_mo_217638

/-- Compactness transfer for `C_r` fields via ultraproducts. -/
def H1 : Prop :=
  ∀ (r : ℝ) (d0 n0 : ℕ), 1 ≤ d0 → d0 < n0 →
    (∀ D : ℕ, ∃ (K : Type) (_ : Field K),
      (∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ r) →
        ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
          ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) ∧
      (∃ F : MvPolynomial (Fin n0) K, F.IsHomogeneous d0 ∧
        ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0)) →
    ∃ (K : Type) (_ : Field K), IsC r K ∧ ¬ IsC (1 : ℝ) K

/-- Finite-degree `C_{3/2}` approximation with a fixed non-`C_1` anisotropic pair `(d0, n0)`. -/
def H2 : Prop :=
  ∃ d0 n0 : ℕ, 1 ≤ d0 ∧ d0 < n0 ∧
    ∀ D : ℕ, ∃ (K : Type) (_ : Field K),
      (∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ (3 / 2 : ℝ)) →
        ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
          ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) ∧
      (∃ F : MvPolynomial (Fin n0) K, F.IsHomogeneous d0 ∧
        ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_217638.main := by
  intro h1 h2
  rcases h2 with ⟨d0, n0, hd0, hlt, hfam⟩
  exact h1 (3 / 2 : ℝ) d0 n0 hd0 hlt hfam

end OMA.R_mo_217638_R1
