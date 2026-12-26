import Mathlib

/- Filtered algebras as duals of towers of bundles: when each filtration step is a finitely generated algebra, every algebra map and every derivation is automatically compatible with the filtrations in the pro sense, while no uniform degree shift exists. Scope: algebraic model; the smooth function algebras of positive dimensional manifolds are not finitely generated, so this covers the polynomial or algebraic setting. -/
namespace OMA.S_mo_96739

abbrev P := MvPolynomial ℕ ℝ

/-- Functions depending only on the first k coordinates. -/
noncomputable def level (k : ℕ) : Subalgebra ℝ P := MvPolynomial.supported ℝ (Set.Iio k)

theorem main : (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
      (F : ℕ → Subalgebra ℝ A) (G : ℕ → Subalgebra ℝ B), Monotone G → (∀ y, ∃ l, y ∈ G l) →
      ∀ (k : ℕ), (F k).FG → ∀ f : A →ₐ[ℝ] B, ∃ l, (F k).map f ≤ G l) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (F : ℕ → Subalgebra ℝ A), Monotone F →
      (∀ y, ∃ l, y ∈ F l) → ∀ k, (F k).FG → ∀ D : Derivation ℝ A A, ∃ l, ∀ x ∈ F k, D x ∈ F l) ∧
    Monotone level ∧ (∀ x : P, ∃ l, x ∈ level l) ∧ (∀ k, (level k).FG) ∧
    (∀ s : ℕ → ℕ, ∃ f : P →ₐ[ℝ] P, ∀ k l, f (MvPolynomial.X k) ∈ level l ↔ s k < l) ∧
    (∀ u : ℕ → P, ∃! D : Derivation ℝ P P, ∀ k, D (MvPolynomial.X k) = u k) := by
  sorry

end OMA.S_mo_96739
