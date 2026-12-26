import Mathlib

/-!
# Coherent sheaves on log smooth schemes can have infinite homological dimension

Source: https://mathoverflow.net/questions/381274

The toric surface Spec k[s^2, st, t^2] with its toric log structure is log smooth of dimension 2.
Its underlying coordinate ring is k[x,y][z]/(z^2 - x y). The statement exhibits a finitely
generated module of infinite projective dimension over it, and also over k[u]/(u^r), r >= 2,
the ungraded coordinate algebra of the r-th root of the standard log point.
-/

namespace OMA.S_mo_381274

open MvPolynomial CategoryTheory

/-- k[x,y][z]/(z^2 - x y). -/
abbrev Cone (k : Type) [Field k] : Type :=
  QuadraticAlgebra (MvPolynomial (Fin 2) k) (X 0 * X 1) 0

/-- k[u]/(u^r). -/
abbrev Fat (k : Type) [Field k] (r : ℕ) : Type := AdjoinRoot (Polynomial.X ^ r : Polynomial k)

theorem main :
    (∀ (k : Type) [Field k],
      (∃ f : Cone k →+* MvPolynomial (Fin 2) k, Function.Injective f ∧
        ∀ p : MvPolynomial (Fin 2) k,
          p ∈ Set.range f ↔ ∀ m ∈ p.support, Even (m 0 + m 1)) ∧
      (∃ M : Submodule (Cone k) (Fin 2 → Cone k), M.FG ∧
        ∀ n : ℕ, ¬ HasProjectiveDimensionLT (ModuleCat.of (Cone k) M) n)) ∧
    (∀ (k : Type) [Field k] (r : ℕ), 2 ≤ r →
      ∃ I : Ideal (Fat k r), I.FG ∧
        ∀ n : ℕ, ¬ HasProjectiveDimensionLT (ModuleCat.of (Fat k r) I) n) := by
  sorry

end OMA.S_mo_381274
