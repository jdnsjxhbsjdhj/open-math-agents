import Mathlib

/-!
# Quantitative version of the splitting theorem

Source: https://mathoverflow.net/questions/220309

We formalize the quantitative excess and coordinate-splitting framework underlying the
quantitative Toponogov–Milka splitting theorem for metric and Alexandrov spaces of curvature
`≥ -ε` containing a long minimizing geodesic segment `γ : [-L/2, L/2] → X`:
1. **Metric excess & approximate Busemann splitting coordinate**:
   For any pseudometric space `X` and minimizing segment `γ` of length `L > 0` with endpoints
   `z = γ(-L/2)` and `z' = γ(L/2)`, the excess `e(p) = d(p, z) + d(p, z') - L` is non-negative,
   vanishes on `γ([-L/2, L/2])`, and is `2`-Lipschitz; the coordinate
   `f(p) = (d(p, z) - d(p, z')) / 2` satisfies `f(γ(t)) = t`, is `1`-Lipschitz, and reconstructs
   the endpoint distances via `d(p, z) = L/2 + f(p) + e(p)/2` and `d(p, z') = L/2 - f(p) + e(p)/2`.
2. **Sharp Alexandrov `CBB(0)` and `CBB(-k²)` excess inequalities**:
   - Under the Euclidean `CBB(0)` comparison inequality along `γ`,
     `0 ≤ e(p) ≤ L · d(p, γ(t))² / (2 a b)` where `a = L/2 + t`, `b = L/2 - t`.
   - Under the hyperbolic `CBB(-k²)` comparison inequality (`k > 0`)
     `sinh(k b) cosh(k d(p, z)) + sinh(k a) cosh(k d(p, z')) ≤ sinh(k L) cosh(k d(p, γ(t)))`,
     we prove the exact hyperbolic excess bound
     `sinh(k e(p) / 2) ≤ (sinh(k L) / (sinh(k a) sinh(k b))) · sinh(k d(p, γ(t)) / 2)²`
     and `e(p) ≤ (2 sinh(k L) / (k sinh(k a) sinh(k b))) · sinh(k d(p, γ(t)) / 2)²`.
3. **Quantitative `(ε, L)` existence theorem (matching MO 220309)**:
   For every `r > 0`, `R > 0`, `η > 0`, there exist `ε > 0` and `L > 2 r` such that in every
   pseudometric space containing a minimizing geodesic segment `γ` of length `L`, for every
   `k ∈ (0, √ε]` and every point `p` within distance `R` of `γ(t)` (`|t| ≤ r`) satisfying the
   `CBB(-k²)` comparison inequality along `γ`, we have `0 ≤ e(p) < η` and `|f(p) - t| ≤ R`.
4. **Sharpness in the exact Euclidean product `ℝ × ℝ`**:
   For `p = (0, h)` (`h > 0`) at distance `h` from the midpoint `(0, 0)` of the line segment
   `[(-L/2, 0), (L/2, 0)]`, the excess satisfies `2 h² / (L + 2 h) ≤ e(p) ≤ 2 h² / L`,
   matching the `CBB(0)` constant `2` asymptotically as `L → ∞`.
-/

namespace OMA.S_mo_220309

/-- A curve `γ : ℝ → X` is a minimizing geodesic segment of length `L` centered at `0` if it
preserves distances on `[-L / 2, L / 2]`. -/
def IsMinimizingSegment {X : Type} [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (-(L / 2)) (L / 2), ∀ t ∈ Set.Icc (-(L / 2)) (L / 2),
    dist (γ s) (γ t) = |s - t|

/-- The excess function `e(p) = d(p, z) + d(p, z') - L` with respect to endpoints `z, z'` at
distance `L`. -/
def excess {X : Type} [PseudoMetricSpace X] (z z' : X) (L : ℝ) (p : X) : ℝ :=
  dist p z + dist p z' - L

/-- The approximate Busemann splitting coordinate `f(p) = (d(p, z) - d(p, z')) / 2`. -/
noncomputable def splitCoord {X : Type} [PseudoMetricSpace X] (z z' : X) (p : X) : ℝ :=
  (dist p z - dist p z') / 2

/-- The Alexandrov `CBB(0)` (non-negative curvature) comparison inequality at a point `γ(t)`
splitting a segment `[z, z']` of length `L = a + b` into subsegments of lengths `a` and `b`. -/
def SatisfiesCBBZeroComparison {X : Type} [PseudoMetricSpace X]
    (z z' m p : X) (a b : ℝ) : Prop :=
  b * dist p z ^ 2 + a * dist p z' ^ 2 ≤ (a + b) * (dist p m ^ 2 + a * b)

/-- The Alexandrov `CBB(-k²)` (curvature `≥ -k²`, `k > 0`) hyperbolic comparison inequality at
`m = γ(t)` splitting `[z, z']` of length `L = a + b` into subsegments of lengths `a` and `b`. -/
noncomputable def SatisfiesCBBHypComparison {X : Type} [PseudoMetricSpace X]
    (k : ℝ) (z z' m p : X) (a b : ℝ) : Prop :=
  Real.sinh (k * b) * Real.cosh (k * dist p z) +
      Real.sinh (k * a) * Real.cosh (k * dist p z') ≤
    Real.sinh (k * (a + b)) * Real.cosh (k * dist p m)

theorem main :
    -- Part 1: General metric excess and approximate Busemann splitting coordinate properties
    (∀ (X : Type) [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ),
      0 < L → IsMinimizingSegment γ L →
      let z := γ (-(L / 2))
      let z' := γ (L / 2)
      (∀ p : X, 0 ≤ excess z z' L p) ∧
      (∀ t ∈ Set.Icc (-(L / 2)) (L / 2),
        excess z z' L (γ t) = 0 ∧ splitCoord z z' (γ t) = t) ∧
      (∀ p q : X, |excess z z' L p - excess z z' L q| ≤ 2 * dist p q) ∧
      (∀ p q : X, |splitCoord z z' p - splitCoord z z' q| ≤ dist p q) ∧
      (∀ p : X,
        dist p z = L / 2 + splitCoord z z' p + excess z z' L p / 2 ∧
        dist p z' = L / 2 - splitCoord z z' p + excess z z' L p / 2)) ∧
    -- Part 2: Sharp Alexandrov CBB(0) and CBB(-k²) quantitative excess inequalities
    (∀ (X : Type) [PseudoMetricSpace X] (γ : ℝ → X) (L t : ℝ) (p : X),
      0 < L → IsMinimizingSegment γ L →
      -(L / 2) < t → t < L / 2 →
      let z := γ (-(L / 2))
      let z' := γ (L / 2)
      let a := L / 2 + t
      let b := L / 2 - t
      (SatisfiesCBBZeroComparison z z' (γ t) p a b →
        excess z z' L p ≤ L * dist p (γ t) ^ 2 / (2 * a * b)) ∧
      (∀ k : ℝ, 0 < k → SatisfiesCBBHypComparison k z z' (γ t) p a b →
        Real.sinh (k * excess z z' L p / 2) ≤
          Real.sinh (k * L) / (Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p (γ t) / 2) ^ 2 ∧
        excess z z' L p ≤
          2 * Real.sinh (k * L) / (k * Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p (γ t) / 2) ^ 2)) ∧
    -- Part 3: Quantitative (ε, L) existence theorem for CBB(-ε) neighborhoods (MO 220309)
    (∀ r R η : ℝ, 0 < r → 0 < R → 0 < η →
      ∃ ε L : ℝ, 0 < ε ∧ 2 * r < L ∧
        ∀ (X : Type) [PseudoMetricSpace X] (γ : ℝ → X),
          IsMinimizingSegment γ L →
          ∀ (k t : ℝ) (p : X),
            0 < k → k ^ 2 ≤ ε → |t| ≤ r → dist p (γ t) ≤ R →
            SatisfiesCBBHypComparison k (γ (-(L / 2))) (γ (L / 2)) (γ t) p
              (L / 2 + t) (L / 2 - t) →
            0 ≤ excess (γ (-(L / 2))) (γ (L / 2)) L p ∧
            excess (γ (-(L / 2))) (γ (L / 2)) L p < η ∧
            |splitCoord (γ (-(L / 2))) (γ (L / 2)) p - t| ≤ R) ∧
    -- Part 4: Exact Euclidean product sharpness in ℝ × ℝ (exact rate 2 h² / L)
    (∀ L h : ℝ, 0 < L → 0 < h →
      let e : ℝ := 2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L
      2 * h ^ 2 / (L + 2 * h) ≤ e ∧ e ≤ 2 * h ^ 2 / L) := by
  sorry

end OMA.S_mo_220309
