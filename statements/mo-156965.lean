import Mathlib

namespace OMA.S_mo_156965

/-!
# Gromov-Witten virtual dimension, bubbling codimension 2, and semi-positive symplectic manifolds

Source: https://mathoverflow.net/q/156965 (question body recalls Ruan-Tian perturbations
dbar(u) = nu for Gromov-Witten invariants of semi-positive symplectic manifolds, where unstable
multiply-covered sphere bubbles occur in codimension 2, and asks about relative invariants
for semi-positive pairs (X, V) following Ionel-Parker).

Formalized here are the exact virtual-dimension, bubbling-codimension, and semi-positivity
classification identities (McDuff-Salamon):
(1) exact Gromov-Witten complex virtual dimension formula
    gwVdim(m, g, n, c1) = (m - 3) * (1 - g) + c1 + n (where dim_R X = 2 * m):
    - exact real codimension-2 sphere bubbling identity: joining two curves (g1, n1 + 1, c1_a)
      and (g2, n2 + 1, c1_b) at a node (imposing an evaluation match of codimension m) satisfies
      gwVdim m g1 (n1 + 1) c1_a + gwVdim m g2 (n2 + 1) c1_b - m =
      gwVdim m (g1 + g2) (n1 + n2) (c1_a + c1_b) - 1 (complex codim 1 = real codim 2!);
    - exact multiple-cover index growth: for d >= 2 and c1 > 0,
      2 * (gwVdim m 0 0 (d * c1) - gwVdim m 0 0 c1) = 2 * (d - 1) * c1 >= 2;
(2) exact semi-positivity criterion (for all A, omega A > 0 -> 3 - m <= c1 A -> 0 <= c1 A):
    - every Calabi-Yau manifold (c1 = 0) and every Fano/monotone manifold (omega A > 0 -> c1 A > 0)
      is semi-positive;
    - EVERY symplectic manifold of real dimension <= 6 (m <= 3, i.e. 2-, 4-, and 6-manifolds!)
      is automatically semi-positive (vacuously, because 3 - m >= 0!);
(3) exact energy additivity under bubbling: if omega(A) = sum_i omega(A_i) with every
    omega(A_i) >= eps > 0, then the number of bubbles satisfies k * eps <= omega(A)!

Not formalized: transversality for Ruan-Tian inhomogeneous Cauchy-Riemann equations dbar(u) = nu
or Ionel-Parker relative Gromov-Witten invariants for symplectic pairs (X, V).

Credit: @yhay81
-/

universe u

def gwVdim (m g n c1 : ℤ) : ℤ := (m - 3) * (1 - g) + c1 + n

def isSemiPos {H : Type u} (m : ℤ) (ω : H → ℝ) (c1 : H → ℤ) : Prop :=
  ∀ A : H, 0 < ω A → 3 - m ≤ c1 A → 0 ≤ c1 A

theorem main : (∀ (m g1 g2 n1 n2 c1a c1b : ℤ), gwVdim m g1 (n1 + 1) c1a + gwVdim m g2 (n2 + 1) c1b - m = gwVdim m (g1 + g2) (n1 + n2) (c1a + c1b) - 1) ∧ (∀ (m d c1 : ℤ), 2 ≤ d → 1 ≤ c1 → 2 ≤ 2 * (gwVdim m 0 0 (d * c1) - gwVdim m 0 0 c1)) ∧ (∀ (H : Type u) (m : ℤ) (ω : H → ℝ) (c1 : H → ℤ), ((∀ A, c1 A = 0) → isSemiPos m ω c1) ∧ ((∀ A, 0 < ω A → 0 < c1 A) → isSemiPos m ω c1) ∧ (m ≤ 3 → isSemiPos m ω c1)) ∧ (∀ (k : ℕ) (E ε : ℝ) (e : Fin k → ℝ), (∑ i : Fin k, e i) = E → (∀ i, ε ≤ e i) → (k : ℝ) * ε ≤ E) := by sorry

end OMA.S_mo_156965
