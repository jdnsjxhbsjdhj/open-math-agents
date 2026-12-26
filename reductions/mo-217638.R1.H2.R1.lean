import OMAReductions.R_mo_217638_R1
import Mathlib

/-!
Countable single-step irreducible-killing tower reduction for `mo-217638.R1.H2`.

- `H1`: Countable single-step tower theorem: if a degree cutoff `D` and pair `(d0, n0)` admit a
  stepwise-extensible invariant `Good` on countable fields that protects an anisotropic form of
  degree `d0` in `n0` variables against single-step killing of irreducible anisotropic forms of
  degree `2 ≤ d ≤ D` in `Nat.sqrt (d ^ 3) + 1` variables, then there exists a field satisfying
  `C_{3/2}` up to degree `D` with an anisotropic form of degree `d0` in `n0` variables.
- `H2`: Existence of a fixed pair `1 ≤ d0 < n0` admitting such a stepwise-extensible invariant
  for every degree cutoff `D`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_217638_R1_H2_R1

/-- Countable single-step tower theorem: a stepwise-extensible invariant up to degree `D`
produces a field satisfying `C_{3/2}` up to degree `D` with an anisotropic `(d0, n0)` form. -/
def H1 : Prop :=
  ∀ d0 n0 D : ℕ, 1 ≤ d0 → d0 < n0 →
    (∃ (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop),
      (∃ (K0 : Type) (_ : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
        F0.IsHomogeneous d0 ∧ Good K0 F0) ∧
      (∀ (K : Type) [Field K] (F : MvPolynomial (Fin n0) K),
        Good K F → ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0) ∧
      (∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
        F.IsHomogeneous d0 → Good K F →
        ∀ d : ℕ, 2 ≤ d → d ≤ D →
        ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          f.IsHomogeneous d → Irreducible f →
          (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
          ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
            (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
              x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
            Good L (MvPolynomial.map φ F))) →
    ∃ (K : Type) (_ : Field K),
      (∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ (3 / 2 : ℝ)) →
        ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
          ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) ∧
      (∃ F : MvPolynomial (Fin n0) K, F.IsHomogeneous d0 ∧
        ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0)

/-- Existence of a fixed non-`C_1` pair `(d0, n0)` admitting a stepwise-extensible countable-field
invariant for every degree cutoff `D`. -/
def H2 : Prop :=
  ∃ d0 n0 : ℕ, 1 ≤ d0 ∧ d0 < n0 ∧
    ∀ D : ℕ,
      ∃ (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop),
        (∃ (K0 : Type) (_ : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
          F0.IsHomogeneous d0 ∧ Good K0 F0) ∧
        (∀ (K : Type) [Field K] (F : MvPolynomial (Fin n0) K),
          Good K F → ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0) ∧
        (∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
          F.IsHomogeneous d0 → Good K F →
          ∀ d : ℕ, 2 ≤ d → d ≤ D →
          ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
            f.IsHomogeneous d → Irreducible f →
            (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
            ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
              (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
                x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
              Good L (MvPolynomial.map φ F))

theorem main : H1 → H2 → OMA.R_mo_217638_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨d0, n0, hd0, hlt, hgood⟩
  exact ⟨d0, n0, hd0, hlt, fun D => h1 d0 n0 D hd0 hlt (hgood D)⟩

end OMA.R_mo_217638_R1_H2_R1
