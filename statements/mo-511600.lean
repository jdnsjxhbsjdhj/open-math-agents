import Mathlib

namespace OMA.S_mo_511600

/-!
# SU(2) Yang-Mills 1-meron profile and Moyal star-product 2-cocycle identities

Source: https://mathoverflow.net/q/511600 (question body recalls the 3+1D SU(2) Yang-Mills
one-meron gauge field in Coulomb gauge involving the radial transition profile
1 - x_0 / sqrt(x_0^2 + r^2) connecting two pure-gauge slices at x_0 = +-infty, and asks about
its Moyal star-product deformation under [x_mu, x_nu] = i * theta_{mu nu}).

Formalized here are the exact analytic meron-profile and non-commutative Moyal cocycle identities:
(1) exact 1-meron transition profile meronProf(x_0, r) = 1 - x_0 / sqrt(x_0^2 + r^2) for r > 0:
    strict bounds 0 < meronProf x_0 r < 2, midpoint meronProf 0 r = 1, reflection symmetry
    meronProf (-x_0) r + meronProf x_0 r = 2, strict decrease in x_0, and asymptotic limits
    meronProf x_0 r -> 0 as x_0 -> +infty and meronProf x_0 r -> 2 as x_0 -> -infty;
(2) exact Moyal phase form moyalPhi theta k p = sum_{i,j} k_i * theta_{ij} * p_j for any
    skew-symmetric matrix theta (theta^T = -theta): antisymmetry moyalPhi theta p k =
    -moyalPhi theta k p, alternating property moyalPhi theta k k = 0, and exact 2-cocycle identity
    moyalPhi theta k1 k2 + moyalPhi theta (k1 + k2) k3 =
    moyalPhi theta k1 (k2 + k3) + moyalPhi theta k2 k3 (proving associativity of the Moyal
    star product on plane waves e^{i k . x} * e^{i p . x} = exp((i/2) phi(k, p)) e^{i(k+p).x}!);
(3) exact Moyal plane-wave commutator identity: for phase alpha = moyalPhi theta k p / 2,
    e^{i alpha} - e^{-i alpha} = 2 * i * sin(alpha), vanishing whenever theta = 0 (commutative
    limit!).

Not formalized: existence or non-existence of full non-commutative SU(2) meron solutions to the
deformed Yang-Mills equations (open question asked in the post).

Credit: @yhay81
-/

noncomputable def meronProf (x0 r : ℝ) : ℝ := 1 - x0 / Real.sqrt (x0 ^ 2 + r ^ 2)

def moyalPhi (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, k i * θ i j * p j

theorem main : (∀ (x0 r : ℝ), 0 < r → 0 < meronProf x0 r ∧ meronProf x0 r < 2 ∧ meronProf 0 r = 1 ∧ meronProf (-x0) r + meronProf x0 r = 2) ∧ (∀ r : ℝ, 0 < r → StrictAnti (fun x0 : ℝ => meronProf x0 r) ∧ Filter.Tendsto (fun x0 : ℝ => meronProf x0 r) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun x0 : ℝ => meronProf x0 r) Filter.atBot (nhds 2)) ∧ (∀ (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k1 k2 k3 : Fin n → ℝ), θ.transpose = -θ → moyalPhi n θ k2 k1 = -moyalPhi n θ k1 k2 ∧ moyalPhi n θ k1 k1 = 0 ∧ moyalPhi n θ k1 k2 + moyalPhi n θ (k1 + k2) k3 = moyalPhi n θ k1 (k2 + k3) + moyalPhi n θ k2 k3) ∧ (∀ α : ℝ, Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) = 2 * Complex.I * (Real.sin α : ℂ)) := by sorry

end OMA.S_mo_511600
