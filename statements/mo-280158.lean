import Mathlib

/-!
# An abstract Kuranishi theorem: the analysis reduces to a bounded Hodge decomposition

Source: https://mathoverflow.net/questions/280158

The post asks whether there are general theorems giving conditions on a deformation problem
which guarantee a local Kuranishi family, so that the elliptic analysis need not be redone for
each problem. main proves such a black box. The deformation problem is encoded by Banach spaces
L1, L2, L3 (completions of the degree 1, 2, 3 parts of a DGLA), the differentials d1, d2, the
bracket b on L1 x L1 -> L2 with b' : L1 x L2 -> L3 (b' x y standing for the bracket of y and x),
satisfying the Leibniz rule d2 [x, x] = 2 [d1 x, x] and the Jacobi identity [[x, x], x] = 0 for
odd x, and a bounded Hodge decomposition on L2: H (harmonic projection), Q = d* G on L2 and
Q' = d* G on L3 with x = H x + d1 (Q x) + Q' (d2 x) and H (d1 x) = 0. These are exactly the
outputs of elliptic theory (Hodge theory with bounded Green operators) for the problem at hand.

main states: there is eps > 0 such that for every closed t in L1 (the infinitesimal deformation)
with norm less than eps, the Kuranishi equation phi = t - 1/2 Q [phi, phi] has a unique solution
phi(t) with norm at most 2 norm(t), and phi(t) solves the Maurer-Cartan equation
d1 phi + 1/2 [phi, phi] = 0 if and only if the obstruction H [phi(t), phi(t)] vanishes. So the
Kuranishi family over the zero locus of the obstruction map exists for every problem with such
a bounded Hodge decomposition.
-/

namespace OMA.S_mo_280158

/-- The algebraic and Hodge theoretic input of a deformation problem. -/
def IsKuranishiData {L1 L2 L3 : Type} [NormedAddCommGroup L1] [NormedSpace ℝ L1]
    [NormedAddCommGroup L2] [NormedSpace ℝ L2] [NormedAddCommGroup L3] [NormedSpace ℝ L3]
    (d1 : L1 →L[ℝ] L2) (d2 : L2 →L[ℝ] L3) (b : L1 →L[ℝ] L1 →L[ℝ] L2)
    (b' : L1 →L[ℝ] L2 →L[ℝ] L3) (H : L2 →L[ℝ] L2) (Q : L2 →L[ℝ] L1) (Q' : L3 →L[ℝ] L2) :
    Prop :=
  (∀ x, d2 (d1 x) = 0) ∧ (∀ x y, b x y = b y x) ∧
  (∀ x, d2 (b x x) = (2 : ℝ) • b' x (d1 x)) ∧ (∀ x, b' x (b x x) = 0) ∧
  (∀ x, x = H x + d1 (Q x) + Q' (d2 x)) ∧ (∀ x, H (d1 x) = 0)

theorem main :
    ∀ (L1 L2 L3 : Type) [NormedAddCommGroup L1] [NormedSpace ℝ L1] [CompleteSpace L1]
      [NormedAddCommGroup L2] [NormedSpace ℝ L2] [NormedAddCommGroup L3] [NormedSpace ℝ L3]
      (d1 : L1 →L[ℝ] L2) (d2 : L2 →L[ℝ] L3) (b : L1 →L[ℝ] L1 →L[ℝ] L2)
      (b' : L1 →L[ℝ] L2 →L[ℝ] L3) (H : L2 →L[ℝ] L2) (Q : L2 →L[ℝ] L1) (Q' : L3 →L[ℝ] L2),
      IsKuranishiData d1 d2 b b' H Q Q' →
      ∃ ε > 0, ∀ t : L1, d1 t = 0 → ‖t‖ < ε →
        (∃! φ : L1, ‖φ‖ ≤ 2 * ‖t‖ ∧ φ = t - (1 / 2 : ℝ) • Q (b φ φ)) ∧
        ∀ φ : L1, ‖φ‖ ≤ 2 * ‖t‖ → φ = t - (1 / 2 : ℝ) • Q (b φ φ) →
          (d1 φ + (1 / 2 : ℝ) • b φ φ = 0 ↔ H (b φ φ) = 0) := by
  sorry

end OMA.S_mo_280158
