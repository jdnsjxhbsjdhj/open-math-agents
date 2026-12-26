import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cutting n circles into pseudosegments

Source: https://lefttosolve.com/cs/p/e-pseudosegment-cutting
Timothy M. Chan and Da Wei Zheng, Cutting Circles and Parabolas into Fewer Pseudosegments,
https://arxiv.org/abs/2612.08300 (Dec 2026);
Hisao Tamaki and Takeshi Tokuyama, How to cut pseudo-parabolas into segments,
Discrete & Computational Geometry 19 (1998), 265–290.

Every circle is given by a center in ℝ² and a positive radius. Cutting a circle at
m ≥ 3 strictly increasing angles in [0, 2π) decomposes it into m closed circular arcs
whose union is the whole circle, each strictly shorter than 2π (a simple Jordan arc),
with any two arcs of the same circle meeting in at most one endpoint. Requiring at least
3 arcs per circle adds at most 3n pieces in total and does not affect the asymptotic
O(n^(4/3 + ε)) bound.

This formalizes the Tamaki–Tokuyama conjecture stated in the catalogue entry: for every
ε > 0, any arrangement of n distinct circles in the plane can be cut into O_ε(n^(4/3 + ε))
pseudosegments (circular arcs any two of which intersect in at most one point).
-/

namespace OMA.S_e_pseudosegment_cutting

/-- A circle in the Euclidean plane, specified by its center and positive radius. -/
structure Circle where
  center : ℝ × ℝ
  radius : ℝ
  radius_pos : 0 < radius

/-- The point on circle `C` at angle `θ` (in radians). -/
noncomputable def Circle.point (C : Circle) (θ : ℝ) : ℝ × ℝ :=
  (C.center.1 + C.radius * Real.cos θ, C.center.2 + C.radius * Real.sin θ)

/-- The closed circular arc of `C` between angles `a` and `b`. -/
def Circle.arc (C : Circle) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ θ : ℝ, a ≤ θ ∧ θ ≤ b ∧ p = C.point θ}

/-- A cutting of a circle into `count ≥ 3` closed circular arcs at strictly increasing
angles in `[0, 2π)`. -/
structure CircleCut where
  count : ℕ
  three_le : 3 ≤ count
  angle : Fin count → ℝ
  angle_nonneg : ∀ j, 0 ≤ angle j
  angle_lt_two_pi : ∀ j, angle j < 2 * Real.pi
  angle_strictMono : StrictMono angle

/-- The `j`-th closed circular arc produced by `cut` on circle `C`, wrapping around
from the last cut angle to the first plus `2π`. -/
noncomputable def CircleCut.piece (C : Circle) (cut : CircleCut) (j : Fin cut.count) :
    Set (ℝ × ℝ) :=
  let a := cut.angle j
  let b :=
    if h : j.val + 1 < cut.count then
      cut.angle ⟨j.val + 1, h⟩
    else
      cut.angle ⟨0, Nat.lt_of_lt_of_le (by decide) cut.three_le⟩ + 2 * Real.pi
  C.arc a b

/-- The resulting family of circular arcs is a family of pseudosegments: any two
distinct arcs intersect in at most one point. -/
def IsPseudosegmentFamily {n : ℕ} (C : Fin n → Circle) (cuts : ∀ i : Fin n, CircleCut) : Prop :=
  ∀ (i₁ : Fin n) (j₁ : Fin (cuts i₁).count) (i₂ : Fin n) (j₂ : Fin (cuts i₂).count),
    (⟨i₁, j₁⟩ : Σ i : Fin n, Fin (cuts i).count) ≠ ⟨i₂, j₂⟩ →
    ∀ p q : ℝ × ℝ,
      p ∈ (cuts i₁).piece (C i₁) j₁ → p ∈ (cuts i₂).piece (C i₂) j₂ →
      q ∈ (cuts i₁).piece (C i₁) j₁ → q ∈ (cuts i₂).piece (C i₂) j₂ →
      p = q

/-- Tamaki–Tokuyama conjecture for circles: for every `ε > 0`, there is a constant `K > 0`
such that every arrangement of `n ≥ 1` distinct circles in the plane can be cut into at most
`K * n ^ (4 / 3 + ε)` pseudosegments. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∀ C : Fin n → Circle, Function.Injective C →
          ∃ cuts : ∀ i : Fin n, CircleCut,
            ((∑ i : Fin n, (cuts i).count : ℕ) : ℝ) ≤ K * (n : ℝ) ^ ((4 : ℝ) / 3 + ε) ∧
            IsPseudosegmentFamily C cuts := by
  sorry

end OMA.S_e_pseudosegment_cutting
