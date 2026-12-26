import Mathlib

/-!
# Rescaling equivariance and obstruction for the 1/r-modified Siegel-Jacobi action

Source: https://mathoverflow.net/questions/342805
Credit: @Kay0k1

In the construction of the Siegel-like form Phi_r(tau, z, sigma), the transformations on
(tau, z, sigma) in C^3 involve a factor of 1/r in the sigma-coordinate:
  SL_2 action: (tau, z, sigma) |-> ((a*tau + b)/(c*tau + d), z/(c*tau + d),
                                    sigma - c*z^2 / (r*(c*tau + d)))
  Heisenberg action: (tau, z, sigma) |-> (tau, z + lam*tau + mu,
                                          sigma + (lam^2*tau + 2*lam*z + lam*mu) / r)

We prove:
1. Exact intertwining (equivariance): for every nonzero r : C, the rescaling map
   Psi_r(tau, z, sigma) = (tau, z, r * sigma) intertwines both the 1/r-modified SL_2(C) action
   and the 1/r-modified Heisenberg action with the standard (r = 1) Siegel-Jacobi action on H_2.
2. Exact SL_2 composition law: for every nonzero r : C and matrices M_1, M_2 in SL_2(C),
   the 1/r-modified transformation respects matrix multiplication whenever the denominators
   are nonzero.
3. Exact integrality of the central phase shift: if lam is a multiple of r and mu is an integer,
   then (lam * mu) / r is an integer (explaining why the subgroup r*Z x Z drops the central
   phase factor lam*mu inside exp(2*pi*i*sigma)).
4. Obstruction for the unrescaled coordinate: whenever r != 0, r != 1, c != 0, z != 0, and
   c*tau + d != 0, the 1/r-modified SL_2 transformation differs from the standard (r = 1)
   action on the unrescaled sigma-coordinate.

Scope: exact algebraic equivariance, group action law, central phase integrality, and
unrescaled obstruction for the transformations in the post. Does not construct the
meromorphic Siegel modular form F or the Fourier-Jacobi series convergence of Phi_r.
-/

namespace OMA.S_mo_342805

noncomputable def actSL (r a b c d : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((a * p.1 + b) / (c * p.1 + d),
   p.2.1 / (c * p.1 + d),
   p.2.2 - c * p.2.1 ^ 2 / (r * (c * p.1 + d)))

noncomputable def actHeis (r lam mu : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1,
   p.2.1 + lam * p.1 + mu,
   p.2.2 + (lam ^ 2 * p.1 + 2 * lam * p.2.1 + lam * mu) / r)

def rescale (r : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2.1, r * p.2.2)

theorem main :
    -- (1) Equivariance under rescaling sigma |-> r * sigma
    (∀ (r a b c d : ℂ) (p : ℂ × ℂ × ℂ), r ≠ 0 →
      rescale r (actSL r a b c d p) = actSL 1 a b c d (rescale r p)) ∧
    (∀ (r lam mu : ℂ) (p : ℂ × ℂ × ℂ), r ≠ 0 →
      rescale r (actHeis r lam mu p) = actHeis 1 lam mu (rescale r p)) ∧
    -- (2) SL_2(C) composition law for the 1/r-modified action
    (∀ (r a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) (p : ℂ × ℂ × ℂ),
      r ≠ 0 →
      a₁ * d₁ - b₁ * c₁ = 1 →
      a₂ * d₂ - b₂ * c₂ = 1 →
      c₂ * p.1 + d₂ ≠ 0 →
      (c₁ * a₂ + d₁ * c₂) * p.1 + (c₁ * b₂ + d₁ * d₂) ≠ 0 →
      actSL r a₁ b₁ c₁ d₁ (actSL r a₂ b₂ c₂ d₂ p) =
        actSL r (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
                (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) p) ∧
    -- (3) Integrality of the dropped central phase lam * mu / r on r*Z x Z
    (∀ (r : ℕ) (k mu : ℤ), r ≠ 0 →
      ∃ n : ℤ, ((r : ℂ) * k) * (mu : ℂ) / (r : ℂ) = (n : ℂ)) ∧
    -- (4) Unrescaled obstruction when r != 1
    (∀ (r a b c d : ℂ) (p : ℂ × ℂ × ℂ),
      r ≠ 0 → r ≠ 1 → c ≠ 0 → p.2.1 ≠ 0 → c * p.1 + d ≠ 0 →
      actSL r a b c d p ≠ actSL 1 a b c d p) := by
  sorry

end OMA.S_mo_342805
