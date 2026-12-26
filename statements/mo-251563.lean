import Mathlib

/-!
# Smooth quotients and separation of orbits

Source: https://mathoverflow.net/questions/251563

Let a unipotent algebraic group over `ℂ` act polynomially on `ℂ^n`.
Suppose the orbit space with the quotient topology is a complex manifold
and its quotient map is holomorphic. Do invariant polynomials separate
every pair of distinct orbits?

We present a unipotent algebraic group by a faithful realization as a
Zariski-closed subgroup of the upper unitriangular matrices. We express
complex charts and the holomorphic projection using complex
differentiability on open coordinate domains.
-/

namespace OMA.S_mo_251563

abbrev Space (n : ℕ) := Fin n → ℂ

abbrev MatrixVars (m : ℕ) := Fin m × Fin m

def entries {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) ℂ) : MatrixVars m → ℂ :=
  fun ij => (A : Matrix (Fin m) (Fin m) ℂ) ij.1 ij.2

structure UnipotentPresentation (G : Type) [Group G] (m : ℕ) where
  rep : G →* Matrix.GeneralLinearGroup (Fin m) ℂ
  faithful : Function.Injective rep
  diagonal : ∀ (g : G) (i : Fin m), entries (rep g) (i, i) = 1
  triangular : ∀ (g : G) (i j : Fin m), j < i → entries (rep g) (i, j) = 0
  equations : Set (MvPolynomial (MatrixVars m) ℂ)
  range_eq : ∀ A : Matrix.GeneralLinearGroup (Fin m) ℂ,
    A ∈ Set.range rep ↔ ∀ p ∈ equations, MvPolynomial.eval (entries A) p = 0

def IsPolynomialAction {G : Type} [Group G] {m n : ℕ}
    (P : UnipotentPresentation G m) [MulAction G (Space n)] : Prop :=
  ∀ i : Fin n, ∃ p : MvPolynomial (MatrixVars m ⊕ Fin n) ℂ,
    ∀ (g : G) (x : Space n),
      (g • x) i = MvPolynomial.eval (Sum.elim (entries (P.rep g)) x) p

def HasAnalyticQuotient {G : Type} [Group G] {n : ℕ} [MulAction G (Space n)] : Prop :=
  ∃ (d : ℕ) (Y : Type) (top : TopologicalSpace Y),
    letI := top
    Nonempty (T2Space Y) ∧ Nonempty (SecondCountableTopology Y) ∧
    ∃ (q : Space n → Y) (charts : Set (OpenPartialHomeomorph Y (Space d))),
      Topology.IsQuotientMap q ∧
      (∀ x y, q x = q y ↔ ∃ g : G, g • x = y) ∧
      (∀ y : Y, ∃ c ∈ charts, y ∈ c.source) ∧
      (∀ c ∈ charts, ∀ e ∈ charts, DifferentiableOn ℂ (e ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' e.source)) ∧
      (∀ c ∈ charts, DifferentiableOn ℂ (c ∘ q) (q ⁻¹' c.source))

theorem main :
    ∀ (m n : ℕ) (G : Type) [Group G] (P : UnipotentPresentation G m)
      [MulAction G (Space n)],
      IsPolynomialAction (n := n) P → HasAnalyticQuotient (G := G) (n := n) →
      ∀ x y : Space n, (¬ ∃ g : G, g • x = y) →
        ∃ f : MvPolynomial (Fin n) ℂ,
          (∀ (g : G) (z : Space n), MvPolynomial.eval (g • z) f = MvPolynomial.eval z f) ∧
          MvPolynomial.eval x f ≠ MvPolynomial.eval y f := by
  sorry

end OMA.S_mo_251563
