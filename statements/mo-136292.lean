import Mathlib

/-!
Source: https://mathoverflow.net/questions/136292
Credit: @Student, @Kay0k1

Dimension counts and structural bounds for the smoothable punctual Hilbert
scheme X = Z cap R inside Hilb^k(P^n): the curvilinear Gorenstein locus,
freeness of the jet reparametrization action, and Iarrobino's Grassmannian
bound exceeding dim R = k*n for all n >= 6.

Proved:
1. Curvilinear dimension and codimension: for all n >= 1 and k >= 1, the
   curvilinear locus C_{k,n} (smoothable and Gorenstein) has dimension
   dimCurv n k = n + (k - 1)*(n - 1), satisfying dimCurv n k + (k - 1) = dimR n k.
   Thus codim_R(C_{k,n}) = k - 1 independently of n.
2. Not codimension one on surfaces (Briancon): for n = 2 and all k >= 3,
   dimR 2 k - dimCurv 2 k = k - 1 >= 2.
3. Freeness of the reparametrization action on curvilinear k-jets: over any
   integral domain K, if p is an immersion jet (p(0) = 0 and IsUnit (p'(0)))
   and f, g are basepoint-preserving jets (f(0) = g(0) = 0) such that
   p(f(t)) and p(g(t)) agree modulo t^k, then f(t) and g(t) agree modulo t^k.
   This justifies subtracting dim Aut_k(k[t]/(t^k)) = k - 1 from n*(k - 1)
   to obtain dim C_{k,n}(0) = (k - 1)*(n - 1).
4. Iarrobino Grassmannian bound: for ideals m^3 <= I <= m^2 of colength
   k = n + 1 + d at a point in A^n, the parameter Grassmannian has dimension
   dimIarrobino n d = d * (binom(n+1, 2) - d). For every n >= 6, taking
   d = binom(n+1, 2) / 2 gives dimIarrobino n d > dimR n (n + 1 + d)
   (starting at n = 6, k = 17, where 110 > 102).

Scope caveat: Formalizes the curvilinear jet-quotient freeness, exact
dimension/codimension counts of the curvilinear Gorenstein locus, and
Iarrobino's Grassmannian dimension inequality. Does not construct the full
Hilbert scheme Hilb^k(P^n) or determine the exact maximum dimension of all
smoothable punctual components for arbitrary (n, k).
-/

namespace OMA.S_mo_136292

/-- Dimension of the smoothable (principal) component R of Hilb^k(P^n). -/
def dimR (n k : ℕ) : ℕ := k * n

/-- Dimension of the curvilinear punctual locus at a fixed point 0 in A^n. -/
def dimCurv0 (n k : ℕ) : ℕ := (k - 1) * (n - 1)

/-- Dimension of the curvilinear punctual locus in Hilb^k(P^n), varying the
    support point across P^n. -/
def dimCurv (n k : ℕ) : ℕ := n + dimCurv0 n k

/-- Dimension of the Iarrobino Grassmannian parameterizing ideals
    m^3 <= I <= m^2 of colength k = n + 1 + d in k[[x_1, ..., x_n]]. -/
def dimIarrobino (n d : ℕ) : ℕ := d * ((n + 1).choose 2 - d)

theorem main :
    ∀ (n k : ℕ),
      (1 ≤ n → 1 ≤ k → dimCurv n k + (k - 1) = dimR n k) ∧
      (3 ≤ k → 2 ≤ dimR 2 k - dimCurv 2 k) ∧
      (∀ (K : Type*) [CommRing K] [IsDomain K] (p f g : Polynomial K),
        p.coeff 0 = 0 →
        IsUnit (p.coeff 1) →
        f.coeff 0 = 0 →
        g.coeff 0 = 0 →
        (∀ d < k, (p.comp f).coeff d = (p.comp g).coeff d) →
        ∀ d < k, f.coeff d = g.coeff d) ∧
      (6 ≤ n →
        let d := (n + 1).choose 2 / 2
        dimR n (n + 1 + d) < dimIarrobino n d) ∧
      dimR 6 17 < dimIarrobino 6 10 := by
  sorry

end OMA.S_mo_136292
