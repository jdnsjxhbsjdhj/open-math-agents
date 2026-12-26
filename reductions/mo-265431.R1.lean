import OMAStatements.S_mo_265431
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of `mo-265431` to Local Stability on Near-Disks

Decomposes `OMA.S_mo_265431.main` into four independent steps:
- `H1`: Positive limiting volume almost surely implies the limit is a closed disk of positive radius
  (using invariant preservation, almost sure tail density of `angleStream`, and centroid convergence).
- `H2`: Zero-one reduction: a uniform positive lower bound on the probability of positive limiting
  volume across all compact convex bodies with nonempty interior implies almost sure positive limit.
- `H3`: Finite-step reduction to near-disks: a uniform positive survival probability on compact
  convex `ε`-disks centered at `0` implies a uniform positive survival probability on all compact
  convex bodies with nonempty interior (via one-step rounding and finite dyadic symmetrization).
- `H4`: Local stability on near-disks: there exist `ε > 0` and `p > 0` such that every compact
  convex body with centroid `0` sandwiched between `closedBall 0 1` and `closedBall 0 (1 + ε)`
  has positive limiting volume with probability at least `p`.
-/

namespace OMA.R_mo_265431_R1

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal

/-- Positive limit volume almost surely implies the limit is a closed disk of positive radius. -/
def H1 : Prop :=
  ∀ R : Set ℂ, IsCompact R → Convex ℝ R → (interior R).Nonempty →
    ∀ᵐ θ ∂angleStream,
      0 < volume (⋂ n : ℕ, region R θ n) →
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (⋂ n : ℕ, region R θ n) = Metric.closedBall c r

/-- Zero-one reduction: a uniform positive lower bound on the probability of positive limit volume
implies almost sure positive limit volume. -/
def H2 : Prop :=
  (∃ p : ℝ≥0∞, 0 < p ∧
    ∀ R : Set ℂ, IsCompact R → Convex ℝ R → (interior R).Nonempty →
      p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region R θ n)}) →
  ∀ R : Set ℂ, IsCompact R → Convex ℝ R → (interior R).Nonempty →
    ∀ᵐ θ ∂angleStream, 0 < volume (⋂ n : ℕ, region R θ n)

/-- Finite-step reduction from all compact convex bodies to centroid-centered `ε`-disks. -/
def H3 : Prop :=
  (∃ (ε : ℝ) (p : ℝ≥0∞), 0 < ε ∧ 0 < p ∧
    ∀ R : Set ℂ, IsCompact R → Convex ℝ R →
      Metric.closedBall (0 : ℂ) 1 ⊆ R → R ⊆ Metric.closedBall (0 : ℂ) (1 + ε) →
      centroid R = 0 →
        p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region R θ n)}) →
  ∃ p : ℝ≥0∞, 0 < p ∧
    ∀ R : Set ℂ, IsCompact R → Convex ℝ R → (interior R).Nonempty →
      p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region R θ n)}

/-- Local stability on centroid-centered `ε`-disks. -/
def H4 : Prop :=
  ∃ (ε : ℝ) (p : ℝ≥0∞), 0 < ε ∧ 0 < p ∧
    ∀ R : Set ℂ, IsCompact R → Convex ℝ R →
      Metric.closedBall (0 : ℂ) 1 ⊆ R → R ⊆ Metric.closedBall (0 : ℂ) (1 + ε) →
      centroid R = 0 →
        p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region R θ n)}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_265431.main := by
  intro h1 h2 h3 h4 R hK hC hI
  have hpos := h2 (h3 h4) R hK hC hI
  have hdisk := h1 R hK hC hI
  filter_upwards [hpos, hdisk] with θ hθpos hθdisk
  exact hθdisk hθpos

end OMA.R_mo_265431_R1
