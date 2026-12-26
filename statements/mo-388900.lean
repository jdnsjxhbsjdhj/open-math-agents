import Mathlib

namespace OMA.S_mo_388900

/-!
# Minimal hypersurfaces in S^n and minimal cones C(Sigma) in R^{n+1}

Source: https://mathoverflow.net/q/388900 (question body discusses an embedded codimension-one
minimal surface Sigma subset S^n, its minimal cone C(Sigma) subset R^{n+1}, the condition that
Sigma is a homology sphere, and area-minimizing cones).

Formalized here are the exact geometric, volume-scaling, and homology-sphere identities:
(1) exact cone scaling invariance of minimality: for any principal curvature list k : List R and
    scale r > 0, scaling principal curvatures by 1/r gives mean curvature H(k/r) = H(k)/r and
    squared second fundamental form norm |A(k/r)|^2 = |A(k)|^2 / r^2, so H(k/r) = 0 <-> H(k) = 0;
(2) exact cone volume formula and radial derivative: for any R >= 0 and n : N,
    int_0^R volSigma * r^n dr = volSigma * R^{n+1} / (n + 1), whose derivative with respect to R
    is volSigma * R^n, and whose monotonicity density ratio
    (int_0^R volSigma * r^n dr) / (omega * R^{n+1}) = volSigma / ((n + 1) * omega) is constant
    for all R > 0 (when omega > 0);
(3) exact homology-sphere Euler characteristic: for n >= 2 with Betti numbers b_0 = 1,
    b_{n-1} = 1, and b_i = 0 for all other 0 <= i < n,
    chi(Sigma) = sum_{i=0}^{n-1} (-1)^i b_i = 1 + (-1)^{n-1} (equals 2 for odd n, 0 for even n);
(4) exact cone scaling of unit-sphere membership and radial homogeneity: if x != 0 in a real
    normed space and ||x|| = 1, then for every r > 0, ||r * x|| = r and (r * x) / ||r * x|| = x.

Not formalized: White's construction of asymptotic minimal surfaces or Hsiang-Sterling's
non-equatorial minimal hyperspheres.

Credit: @yhay81
-/

universe u

noncomputable def coneVol (n : ℕ) (volSigma R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, volSigma * r ^ n

def meanCurv (ks : List ℝ) : ℝ := ks.sum

def normASq (ks : List ℝ) : ℝ := (ks.map fun x => x ^ 2).sum

theorem main : (∀ (ks : List ℝ) (r : ℝ), 0 < r → meanCurv (ks.map fun x => x / r) = meanCurv ks / r ∧ normASq (ks.map fun x => x / r) = normASq ks / r ^ 2 ∧ (meanCurv (ks.map fun x => x / r) = 0 ↔ meanCurv ks = 0)) ∧ (∀ (n : ℕ) (volSigma ω : ℝ), (∀ R : ℝ, coneVol n volSigma R = volSigma * R ^ (n + 1) / ((n : ℝ) + 1)) ∧ (∀ R : ℝ, HasDerivAt (coneVol n volSigma) (volSigma * R ^ n) R) ∧ (0 < ω → ∀ R : ℝ, 0 < R → coneVol n volSigma R / (ω * R ^ (n + 1)) = volSigma / (((n : ℝ) + 1) * ω))) ∧ (∀ n : ℕ, 2 ≤ n → let b : Fin n → ℤ := fun i => if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then 1 else 0; (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * b i = 1 + (-1 : ℤ) ^ (n - 1)) ∧ (Odd n → ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * b i = 2) ∧ (Even n → ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * b i = 0)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (r : ℝ), ‖x‖ = 1 → 0 < r → ‖r • x‖ = r ∧ (‖r • x‖)⁻¹ • (r • x) = x) := by sorry

end OMA.S_mo_388900
