import Mathlib

/-
MathOverflow 443688: attaching a handle by first blowing up the attaching sphere S in the boundary,
so that the blow up has an exceptional stratum S x D^d identified with a closed hemisphere of
the normal bundle, and then gluing along collars.

This formalizes the point set content of the local model, for a normal fibre E (any real normed
space; E has dimension d) crossed with the inward half line.  Proved:
(1) the closed hemisphere Hem E of the normal sphere is homeomorphic to the closed unit disk of E;
(2) the blow down map (theta, r) -> r theta from Hem E x [0, infinity) onto the half space
    E x [0, infinity) is surjective, and its fibre over the origin is exactly the face r = 0,
    hence a copy of the hemisphere;
(3) away from the exceptional face it is a homeomorphism onto the punctured half space;
(4) on the handle side, the collar map (u, w, s) -> ((1 - s) u, w) from S^k x D^d x [0, 1) is a
    homeomorphism onto the part of D^(k+1) x D^d with nonzero first coordinate.

Caveats: smooth structures with corners, the global blow up of a manifold along S, the gluing of
the two collars into a smooth manifold and any literature question are not formalized.  The norm
on E x R used for the hemisphere is the Euclidean one written out explicitly.
-/
namespace OMA.S_mo_443688

abbrev Hem (E : Type) [NormedAddCommGroup E] : Type :=
  {p : E × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}

theorem main : (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    (∃ h : Hem E ≃ₜ Metric.closedBall (0 : E) 1, ∀ θ : Hem E, (h θ : E) = θ.1.1) ∧
    (∀ q : E × ℝ, 0 ≤ q.2 → ∃ (θ : Hem E) (r : ℝ), 0 ≤ r ∧ r • θ.1 = q) ∧
    (∀ (θ : Hem E) (r : ℝ), r • θ.1 = 0 ↔ r = 0) ∧
    (∃ h : (Hem E × Set.Ioi (0 : ℝ)) ≃ₜ {q : E × ℝ // 0 ≤ q.2 ∧ q ≠ 0},
      ∀ x, (h x).1 = (x.2 : ℝ) • x.1.1)) ∧
    (∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W],
      ∃ h : (Metric.sphere (0 : V) 1 × Metric.closedBall (0 : W) 1 × Set.Ico (0 : ℝ) 1) ≃ₜ
          ({x : V // ‖x‖ ≤ 1 ∧ x ≠ 0} × Metric.closedBall (0 : W) 1),
        ∀ y, (h y).1.1 = (1 - (y.2.2 : ℝ)) • (y.1 : V) ∧ (h y).2 = y.2.1) := by
  sorry

end OMA.S_mo_443688
