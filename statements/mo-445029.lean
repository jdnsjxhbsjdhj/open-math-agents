import Mathlib

/-!
Source: https://mathoverflow.net/questions/445029
Credit: @Kay0k1

Convention bookkeeping for the Poisson and Fourier transforms attached to a
unitary representation pi of a group G and a vector v, in the finite-group model.

Mathlib convention: the inner product is conjugate-linear in the FIRST slot.
Poisson transform: (P_v w)(x) = <pi(x) v, w>.
Fourier transform: F_v f = sum over x of f(x) pi(x) v.

Proved scope:
- (1) P_v intertwines pi with the LEFT regular action: (P_v (pi(g) w))(x) = (P_v w)(g^{-1} x).
- (2) If v is fixed by a subgroup H then P_v w is right H-invariant, so it is a
  function on the left coset space G/H.
- (3) F_v intertwines the left regular action with pi: F_v (f(g^{-1} . )) = pi(g) F_v f.
- (4) F_v and P_v are adjoint: <F_v f, w> = sum over x of conj(f(x)) (P_v w)(x).

Caveat: G is finite and v is an honest vector. Distribution vectors, the Gelfand
triple, reductive symmetric spaces of Harish-Chandra class and the Plancherel
measure are outside this statement.
-/

namespace OMA.S_mo_445029

open scoped BigOperators ComplexConjugate

theorem main :
  ∀ (G : Type) [Group G] [Fintype G] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : G →* (E ≃ₗᵢ[ℂ] E)) (v : E),
    (∀ (g x : G) (w : E),
      inner ℂ (π x v) (π g w) = inner ℂ (π (g⁻¹ * x) v) w) ∧
    (∀ (H : Subgroup G), (∀ h ∈ H, π h v = v) →
      ∀ (x h : G), h ∈ H → ∀ w : E,
        inner ℂ (π (x * h) v) w = inner ℂ (π x v) w) ∧
    (∀ (f : G → ℂ) (g : G),
      ∑ x, f (g⁻¹ * x) • π x v = π g (∑ x, f x • π x v)) ∧
    (∀ (f : G → ℂ) (w : E),
      inner ℂ (∑ x, f x • π x v) w = ∑ x, conj (f x) * inner ℂ (π x v) w) := by
  sorry

end OMA.S_mo_445029
