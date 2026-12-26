import Mathlib

namespace OMA.S_mo_236019

/-!
# Plancherel identity on finite groups, Haar unimodularity, and self-adjoint Laplacian positivity

Source: https://mathoverflow.net/q/236019 (question body recalls the Plancherel decomposition of
L^2(G, mu_H) for a unimodular locally compact semisimple Lie group G and asks for a densely
defined self-adjoint operator A such as the Laplacian whose spectrum matches the support of the
Plancherel measure).

Formalized here are the exact finite-group Haar/Plancherel and Hilbert-space spectral identities:
(1) exact unimodularity of counting/Haar sum on any finite group G: for any f : G -> R and h in G,
    sum_g f(h * g) = sum_g f(g), sum_g f(g * h) = sum_g f(g), and sum_g f(g^{-1}) = sum_g f(g);
(2) exact finite-group Plancherel/Parseval identity at the identity element e: defining the
    involution f*(g) = conj(f(g^{-1})) and convolution (f * k)(x) = sum_g f(g) * k(g^{-1} * x),
    we have (f* * f)(1) = sum_g ||f(g)||^2 (and real, nonnegative, zero iff f = 0);
(3) exact real spectrum and orthogonality of eigenvectors for any symmetric (self-adjoint) linear
    operator A on a complex inner-product space E (inner (A u) v = inner u (A v)): every
    eigenvalue lam has lam.im = 0, and eigenvectors for distinct eigenvalues are orthogonal;
(4) exact nonnegativity of a sum-of-squares Laplacian L = sum_k X_k* o X_k on a complex
    inner-product space E: inner (L u) u = sum_k ||X_k u||^2 >= 0, so every eigenvalue lam of L
    satisfies lam.im = 0 and 0 <= lam.re.

Not formalized: the nuclear spectral theorem (Gelfand-Vilenkin / Gould) or Harish-Chandra's
Plancherel formula for non-compact semisimple Lie groups.

Credit: @yhay81
-/

universe u v

def gConv {G : Type u} [Group G] [Fintype G] (f k : G → ℂ) (x : G) : ℂ :=
  ∑ g : G, f g * k (g⁻¹ * x)

def gStar {G : Type u} [Group G] (f : G → ℂ) (g : G) : ℂ :=
  starRingEnd ℂ (f g⁻¹)

theorem main : (∀ (G : Type u) [Group G] [Fintype G] (R : Type v) [AddCommMonoid R] (f : G → R) (h : G), (∑ g : G, f (h * g)) = ∑ g : G, f g ∧ (∑ g : G, f (g * h)) = ∑ g : G, f g ∧ (∑ g : G, f g⁻¹) = ∑ g : G, f g) ∧ (∀ (G : Type u) [Group G] [Fintype G] (f : G → ℂ), gConv (gStar f) f 1 = ((∑ g : G, ‖f g‖ ^ 2 : ℝ) : ℂ) ∧ (gConv (gStar f) f 1 = 0 ↔ ∀ g : G, f g = 0)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E), (∀ u v : E, inner ℂ (A u) v = inner ℂ u (A v)) → (∀ (lam : ℂ) (v : E), v ≠ 0 → A v = lam • v → lam.im = 0) ∧ (∀ (lam₁ lam₂ : ℂ) (u v : E), A u = lam₁ • u → A v = lam₂ • v → lam₁ ≠ lam₂ → inner ℂ u v = 0)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : ℕ) (X Xs : Fin m → (E →ₗ[ℂ] E)), (∀ k u v, inner ℂ (X k u) v = inner ℂ u (Xs k v)) → ∀ (u : E), (inner ℂ (∑ k : Fin m, Xs k (X k u)) u).re = ∑ k : Fin m, ‖X k u‖ ^ 2 ∧ (∀ (lam : ℂ), u ≠ 0 → (∑ k : Fin m, Xs k (X k u)) = lam • u → lam.im = 0 ∧ 0 ≤ lam.re)) := by sorry

end OMA.S_mo_236019
