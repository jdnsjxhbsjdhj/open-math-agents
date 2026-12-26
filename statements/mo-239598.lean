/-
Quintic 3-fold virtual fundamental class: dim M_{0,0}(P^4, d) = rk E_{0,d} = 5d + 1

Source: https://mathoverflow.net/questions/239598
The question embeds the genus-0 degree-d stable map space M̄_{0,0}(X, [d]) of
a quintic Calabi-Yau threefold X ⊂ P^4 into the smooth orbifold M̄_{0,0}(P^4, [d])
with defining equation F ∈ H^0(O_{P^4}(5)), defines the obstruction bundle E_{0,d}
with section s_F(u) = u^* F, and notes that its Euler class N_{0,d} is a number.
(Note the minor typo in the question body writing H^0(u^* TX) instead of
H^0(u^* O_{P^4}(5)) for the fiber of the obstruction bundle E_{0,d}!)

We formalize the exact Riemann-Roch, virtual-dimension, and pullback-section
theorems behind the quintic CY3 obstruction bundle:
1. Smooth hypersurface X_k ⊂ P^m obstruction-bundle dimension formula:
   - Ambient space: dim M̄_{0,n}(P^m, d) = m + (m + 1) * d + n - 3.
   - Obstruction bundle E_{0,d} = π_* ev^* O_{P^m}(k) on genus-0 curves:
     by Riemann-Roch on P^1 (H^1(P^1, O(kd)) = 0 for kd >= 0),
     rk E_{0,d} = h^0(P^1, O(kd)) = k * d + 1.
   - For a Calabi-Yau hypersurface (adjunction K_X = 0 ↔ k = m + 1):
     virDim M̄_{0,0}(X_{m+1}, d) = dim M̄_{0,0}(P^m, d) - rk E_{0,d} = m - 4,
     independent of degree d!
   - Thus virDim = 0 (so the Euler class N_{0,d} is a pure number!) if and only
     if m = 4, i.e. dim X = m - 1 = 3 (Calabi-Yau THREEFOLDS — the quintic in P^4!).
2. Quintic 3-fold exact cancellation (m = 4, k = 5):
   - dim M̄_{0,0}(P^4, d) = 5 * d + 1 = rk E_{0,d} for ALL d : ℕ, so virDim = 0!
   - For d = 1 (lines on the quintic): M̄_{0,0}(P^4, 1) = Gr(2, 5) has
     dim = 2 * (5 - 2) = 6 = rk Sym^5(S^∨) = C(5 + 1, 1) = 6!
3. Exact pullback section s_F(u) = u^* F homogeneity:
   For any homogeneous degree-k polynomial F ∈ MvPolynomial (Fin (m+1)) R and
   any tuple of polynomials u : Fin (m+1) -> R[s, t] homogeneous of degree d,
   the composite F(u_0, ..., u_m) is homogeneous of degree k * d!
   (In particular, for the Fermat quintic F = ∑_{i=0}^4 X_i^5 and a line u(s, t)
   in P^4, s_F(u) is a degree-5 binary form, i.e., a section of O_{P^1}(5) in
   a 6-dimensional vector space!)

Not formalized: constructing the Kuranishi / Behrend-Fantechi virtual
fundamental class or computing N_{0,1} = 2875 via Schubert calculus on Gr(2, 5).

Conventions: Explicit universe u; multivariate homogeneity via
MvPolynomial.IsHomogeneous; dimensions over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_239598

universe u

/-- Expected dimension of M̄_{0,n}(P^m, d). -/
def dimM0 (m n d : ℤ) : ℤ := m + (m + 1) * d + n - 3

/-- Rank of the obstruction bundle E_{0,d} = π_* ev^* O_{P^m}(k) over genus-0 curves. -/
def rkObs (k d : ℤ) : ℤ := k * d + 1

/-- Virtual dimension of M̄_{0,0}(X_k, d) for a smooth degree-k hypersurface X_k ⊂ P^m. -/
def virDimHyp (m k d : ℤ) : ℤ := dimM0 m 0 d - rkObs k d

/-- Fermat quintic polynomial ∑_{i=0}^4 X_i^5 in R[X_0, ..., X_4]. -/
noncomputable def fermatQuintic (R : Type u) [CommRing R] : MvPolynomial (Fin 5) R :=
  ∑ i : Fin 5, MvPolynomial.X i ^ 5

theorem main : (∀ (m d : ℤ), virDimHyp m (m + 1) d = m - 4 ∧ (virDimHyp m (m + 1) d = 0 ↔ m = 4)) ∧ (∀ d : ℕ, dimM0 4 0 (d : ℤ) = 5 * (d : ℤ) + 1 ∧ rkObs 5 (d : ℤ) = 5 * (d : ℤ) + 1 ∧ virDimHyp 4 5 (d : ℤ) = 0) ∧ (2 * (5 - 2) = 6 ∧ (5 + 1).choose 1 = 6 ∧ dimM0 4 0 1 = 6 ∧ rkObs 5 1 = 6) ∧ (∀ (R : Type u) [CommRing R] (k d m : ℕ) (F : MvPolynomial (Fin m) R), F.IsHomogeneous k → ∀ (u : Fin m → MvPolynomial (Fin 2) R), (∀ i, (u i).IsHomogeneous d) → (MvPolynomial.aeval u F).IsHomogeneous (k * d)) ∧ (∀ (R : Type u) [CommRing R], (fermatQuintic R).IsHomogeneous 5 ∧ ∀ (u : Fin 5 → MvPolynomial (Fin 2) R) (d : ℕ), (∀ i, (u i).IsHomogeneous d) → (MvPolynomial.aeval u (fermatQuintic R)).IsHomogeneous (5 * d)) := by sorry

end OMA.S_mo_239598
