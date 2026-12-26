import Mathlib

/-!
Source: https://mathoverflow.net/questions/507818
Credit: @Kay0k1

Smoothness and dimension of strata of quadratic differentials of a given type on a compact Riemann surface.
Tangent space constraint for the stratum of differentials with zero divisor sum n_i p_i.
Locally a member of the stratum is q = c * prod f_i^(n_i) with f_i a local equation of the moving zero p_i.
Proved: for any derivation D (differentiation along a parameter of a family inside the stratum),
prod f_i^(n_i - 1) divides D q. Hence every first-order deformation along the stratum vanishes to order n_i - 1
at p_i, i.e. the tangent space lies in H^0(K^2(-sum (n_i - 1) p_i)).
Not proved: algebraicity, the dimension formula and smoothness (these need Riemann-Roch and a surjectivity argument).
-/

namespace OMA.S_mo_507818

theorem main :
  ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (ι : Type) (s : Finset ι) (f : ι → A) (n : ι → ℕ) (c : A),
    (∏ i ∈ s, f i ^ (n i - 1)) ∣ D (c * ∏ i ∈ s, f i ^ n i) := by
  sorry

end OMA.S_mo_507818
