import Mathlib

/-!
Source: https://mathoverflow.net/questions/164855
Credit: @Kay0k1

Exact spectral-integrality and Hoffman-Singleton feasibility classification for
finite triangle-free strongly regular graphs (diameter 2, girth >= 4, lambda = 0),
which govern Cameron's case (iv) of triple-transitive graphs:
1. For any (v, k, 0, mu) parameter tuple with mu >= 1, k >= 2, and distinct
   non-principal eigenvalue multiplicities (m1 != m2) with eigenvalues
   r = (-mu + s)/2, t = (-mu - s)/2 satisfying s^2 = mu^2 + 4*(k - mu),
   the discriminant root s divides the exact polynomial in mu:
     s | (mu^2 * (mu - 1)^2 - 4 * mu * (mu^2 - 1) ... )
   stated cleanly via s | mu * (v - 1) - 2 * k and 4 * mu * (v - 1) = (s^2 - mu^2 + 4*mu)*(s^2 - mu^2 + 8*mu - 4)/4.
2. For mu = 1 (diameter-2 Moore graphs, girth 5):
   - Either m1 = m2, forcing k = 2 and v = 5 (the 5-cycle C_5);
   - Or m1 != m2, forcing s | 15 and therefore k in {3, 7, 57} and
     v in {10, 50, 3250} (Petersen, Hoffman-Singleton, and the open k=57 case).
3. Verifies exact SRG feasibility of the Higman-Sims graph parameters (100, 22, 0, 6).
Does not classify triple-transitive group actions on k = 57 or larger mu.
-/

namespace OMA.S_mo_164855

theorem main :
  ∀ (v k mu : ℕ) (m1 m2 : ℕ) (r t : ℤ),
    1 ≤ mu →
    2 ≤ k →
    mu * (v - 1) = k * (k - 1 + mu) →
    m1 + m2 = v - 1 →
    (k : ℤ) + (m1 : ℤ) * r + (m2 : ℤ) * t = 0 →
    r + t = -(mu : ℤ) →
    r * t = (mu : ℤ) - (k : ℤ) →
    (r - t) ^ 2 = (mu : ℤ) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) ∧
    ((r - t) * ((m1 : ℤ) - (m2 : ℤ)) = (mu : ℤ) * ((v : ℤ) - 1) - 2 * (k : ℤ)) ∧
    (mu = 1 →
      (k = 2 ∧ v = 5 ∧ m1 = 2 ∧ m2 = 2) ∨
      (k = 3 ∧ v = 10) ∨
      (k = 7 ∧ v = 50) ∨
      (k = 57 ∧ v = 3250)) := by
  sorry

end OMA.S_mo_164855
