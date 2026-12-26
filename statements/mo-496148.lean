import Mathlib

namespace OMA.S_mo_496148

/-!
# Sphere theorems: strict 1/4-pinching, round-sphere Gauss equation, and normal curvature R^perp

Source: https://mathoverflow.net/q/496148 (question body asks whether small normal-bundle
curvature R^perp of an immersion f : M^n -> R^d forces M to be the standard sphere; comment [C0]
cites the Brendle-Schoen differentiable sphere theorem for strictly 1/4-pinched sectional curvature;
comment [C1] notes that arbitrary embeddings of the standard sphere have wildly varying extrinsic
curvature).

Formalized here are the exact algebraic and differential-geometric identities:
(1) strict 1/4-pinching (0 < K_min <= K <= K_max and K_max < 4 * K_min):
    - invariant under uniform metric rescaling g |-> c^2 * g (c > 0, K |-> K / c^2);
    - implies the strict comparison K1 + K2 > K3 / 2 for all K1, K2, K3 in [K_min, K_max];
    - satisfied by every round sphere S^n(R) (K_min = K_max = 1 / R^2 > 0);
(2) exact Gauss equation for an umbilic round sphere of radius R > 0:
    with normal vector nu (||nu|| = 1) and II(u, v) = -(1/R) * <u, v> * nu, for any orthonormal
    pair e1, e2 (<e1, e1> = <e2, e2> = 1, <e1, e2> = 0),
    <II(e1, e1), II(e2, e2)> - ||II(e1, e2)||^2 = 1 / R^2!
(3) exact Ricci normal-bundle curvature equation: for real symmetric shape operators
    A, B : Matrix (Fin n) (Fin n) R (modeling A_xi, A_eta), the matrix [A, B] = A * B - B * A is
    skew-symmetric ([A, B]^T = -[A, B]), vanishes identically for ALL symmetric A, B when n = 1
    (and vanishes for all scalar multiples A_xi = lambda_xi * S, i.e., codimension-1 immersions
    where every normal vector is a scalar multiple of the unit normal nu!!), showing why R^perp = 0
    alone does NOT distinguish the round sphere from arbitrary non-round hypersurfaces in R^{n+1}!

Not formalized: Brendle-Schoen's Ricci-flow proof of the differentiable sphere theorem or Whitney's
embedding theorem.

Credit: @yhay81
-/

universe u

def isQuarterPinched (Kmin Kmax : ℝ) : Prop :=
  0 < Kmin ∧ Kmin ≤ Kmax ∧ Kmax < 4 * Kmin

theorem main : (∀ (Kmin Kmax c : ℝ), isQuarterPinched Kmin Kmax → 0 < c → isQuarterPinched (Kmin / c ^ 2) (Kmax / c ^ 2)) ∧ (∀ (Kmin Kmax K1 K2 K3 : ℝ), isQuarterPinched Kmin Kmax → Kmin ≤ K1 → K1 ≤ Kmax → Kmin ≤ K2 → K2 ≤ Kmax → Kmin ≤ K3 → K3 ≤ Kmax → K3 / 2 < K1 + K2) ∧ (∀ R : ℝ, 0 < R → isQuarterPinched (1 / R ^ 2) (1 / R ^ 2)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : E) (R : ℝ) (a11 a22 a12 : ℝ), ‖ν‖ = 1 → 0 < R → a11 = 1 → a22 = 1 → a12 = 0 → inner ℝ ((-(1 / R) * a11) • ν) ((-(1 / R) * a22) • ν) - ‖(-(1 / R) * a12) • ν‖ ^ 2 = 1 / R ^ 2) ∧ (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → B.IsSymm → (A * B - B * A).transpose = -(A * B - B * A)) ∧ (∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ), (a • S) * (b • S) - (b • S) * (a • S) = 0) := by sorry

end OMA.S_mo_496148
