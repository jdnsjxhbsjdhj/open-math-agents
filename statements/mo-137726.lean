import Mathlib

/- Arithmetic and polyhedral core of Mumford's construction for a totally degenerating abelian
variety A_K = T_K / Y_K over a valued field. Given a symmetric integral bilinear pairing
b : (Fin r -> Z) -> (Fin r -> Z) -> Z whose quadratic form is positive definite on Z^r (such as
the valuation pairing v(q(y, y')) of a polarization), the Delaunay/Voronoi potential
F_l(y) = b(y, y) + 2 l(y) satisfies the exact lattice translation identity
F_{l + b(y_0, .)}(y) = F_l(y + y_0) - F_l(y_0), giving Y-invariance of the minimizer cells,
and achieves a global minimum on Z^r for every linear functional l. This does not formalize the
scheme-theoretic toroidal compactification or semiabelian group scheme actions over R/(pi)^{n+1}. -/
namespace OMA.S_mo_137726

/-- The Delaunay/Mumford quadratic potential `Q(y) + 2 l(y)` on a rank-`r` lattice. -/
def potential {r : ℕ}
    (b : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ)
    (l : (Fin r → ℤ) →ₗ[ℤ] ℤ)
    (y : Fin r → ℤ) : ℤ :=
  b y y + 2 * l y

theorem main :
    ∀ (r : ℕ) (b : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ),
      (∀ x y, b x y = b y x) →
      (∀ y, ∑ i : Fin r, (y i) ^ 2 ≤ b y y) →
      (∀ (l : (Fin r → ℤ) →ₗ[ℤ] ℤ) (y₀ y : Fin r → ℤ),
        potential b (l + b y₀) y = potential b l (y + y₀) - potential b l y₀) ∧
      (∀ (l : (Fin r → ℤ) →ₗ[ℤ] ℤ),
        ∃ m : Fin r → ℤ, ∀ y : Fin r → ℤ, potential b l m ≤ potential b l y) := by
  sorry

end OMA.S_mo_137726
