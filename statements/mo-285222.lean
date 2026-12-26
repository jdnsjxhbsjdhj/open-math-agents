import Mathlib

/- MathOverflow 285222: the first sentence of the proof of Lemma 2 of Gromov and Lawson.

Fermi chart around the submanifold S: x in X runs along S, v in Y is the normal vector.
G is the coefficient field of the pulled back metric exp^* g and H that of the metric built from
the normal connection. They agree (all components) at the points v = 0.
The sphere bundle of radius e has the points (x, e th) with th a unit normal vector. In the
rescaled coordinates (x, th) its tangent vectors are pushed to (a, e b), so the comparison of the
two induced metrics is the comparison of G and H at (x, e th) on such vectors.

Part 1: for every order n, all derivatives of order n of the rescaled difference are O(e),
uniformly on compact sets.
Part 2: the two metrics are uniformly (1 + C e) close, relative to H itself. -/
namespace OMA.S_mo_285222

open Metric

theorem main :
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (G H : X × Y → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) H →
      (∀ x : X, G (x, 0) = H (x, 0)) →
      (∀ (x : X) (w : X × Y), w ≠ 0 → 0 < H (x, 0) w w) →
      ∀ R : ℝ, 0 < R →
        (∀ n : ℕ, ∃ C : ℝ, ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : X × Y) R,
          ‖iteratedFDeriv ℝ n
              (fun q : X × Y => G (q.1, e • q.2) - H (q.1, e • q.2)) p‖ ≤ C * e) ∧
        (∃ C e0 : ℝ, 0 < e0 ∧ ∀ e ∈ Set.Ioc (0 : ℝ) e0,
          ∀ x ∈ closedBall (0 : X) R, ∀ th ∈ sphere (0 : Y) 1, ∀ (a : X) (b : Y),
            0 ≤ H (x, e • th) (a, e • b) (a, e • b) ∧
            |G (x, e • th) (a, e • b) (a, e • b) - H (x, e • th) (a, e • b) (a, e • b)|
              ≤ C * e * H (x, e • th) (a, e • b) (a, e • b)) := by
  sorry

end OMA.S_mo_285222
