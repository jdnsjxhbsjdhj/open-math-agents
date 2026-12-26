import Mathlib

/-!
# Convergence rates in the functional CLT for martingale triangular arrays

Source: https://mathoverflow.net/questions/445570

MathOverflow 445570 asks whether quantitative convergence rates hold in the functional CLT
(weak invariance principle) for martingale difference triangular arrays, analogous to the
martingale difference sequence results such as Theorem 4.5 of Hall and Heyde.

This formalization states a quantitative comparison bound between the polygonal partial-sum
path `polygonalPath v (fun j => X j ω)` of a row of a martingale difference triangular array
and a continuous path `B ω'` (representing Brownian motion on `[0, 1]` with increments
`Z k ω' = B ω' (knot v (k.val + 1)) - B ω' (knot v k.val)`):

1. Comparing the polygonal partial sums with the Brownian skeleton on the product space
   `Ω × Ω'` with weak conditional moment identities (linear martingale-difference
   cancellation and weak conditional variance errors `δ k`).
2. Replacing increments one by one via a telescoping hybrid path sum.
3. Capping the cubic Taylor remainder by `min (M₂ * x ^ 2) (M₃ / 6 * |x| ^ 3)` so that the
   comparison estimate requires only second moments.
4. Adding the interpolation error via the within-cell oscillation `osc` of `B` relative to
   its polygonal interpolation.
5. Using bridge reflection symmetry `2 * P_B - B ≝ B` to improve the interpolation error to
   `(M₂ / 2) * E[osc^2]`, yielding a rate of order `1 / √m` under third-moment and
   `E[osc^2] ≤ C_R / m` bounds.
-/

open MeasureTheory

namespace OMA.S_mo_445570

/-- Partial sum of the time increments `v` up to index `k`. -/
def knot {m : ℕ} (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, if i.val < k then v i else 0

/-- Linear ramp supported on the `j`-th cell `[knot v j, knot v j + v j]`. -/
noncomputable def cellRamp {m : ℕ} (v : Fin m → ℝ) (j : Fin m) (s : ℝ) : ℝ :=
  if v j ≤ 0 then
    if knot v j.val ≤ s then 1 else 0
  else
    max 0 (min 1 ((s - knot v j.val) / v j))

/-- Polygonal interpolation of the partial sums of increments `x` over time increments `v`. -/
noncomputable def polygonalPath {m : ℕ} (v x : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin m, x j * cellRamp v j s

/-- Hybrid increment vector replacing the first `k` coordinates by `X` and the rest by `Z`,
with value `u` at coordinate `k`. -/
def hybrid {m : ℕ} {Ω Ω' : Type*} (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ)
    (k : Fin m) (p : Ω × Ω') (u : ℝ) : Fin m → ℝ :=
  fun j => if j.val < k.val then X j p.1 else if j = k then u else Z j p.2

/-- One-dimensional slice of a path functional `F` along coordinate `k` of the hybrid vector. -/
noncomputable def stepFun {m : ℕ} {Ω Ω' : Type*} (F : (ℝ → ℝ) → ℝ) (v : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ) (k : Fin m) (p : Ω × Ω') (u : ℝ) : ℝ :=
  F (polygonalPath v (hybrid X Z k p u))

/-- Quantitative functional CLT bound for a martingale triangular array row via telescoping
replacement with capped cubic remainders and Brownian-bridge reflection symmetry, together
with the resulting `O(η + 1 / √m)` rate corollary. -/
theorem main :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m : ℕ} (v : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ) (B : Ω' → ℝ → ℝ) (osc : Ω' → ℝ)
    (F : (ℝ → ℝ) → ℝ) (M₂ M₃ : ℝ) (δ : Fin m → ℝ),
    0 ≤ M₂ → 0 ≤ M₃ →
    (∀ (w : ℝ → ℝ) (k : Fin m),
      ContDiff ℝ 3 (fun u : ℝ => F (fun s => w s + u * cellRamp v k s))) →
    (∀ (w : ℝ → ℝ) (k : Fin m) (u : ℝ),
      |iteratedDeriv 2 (fun t : ℝ => F (fun s => w s + t * cellRamp v k s)) u| ≤ M₂) →
    (∀ (w : ℝ → ℝ) (k : Fin m) (u : ℝ),
      |iteratedDeriv 3 (fun t : ℝ => F (fun s => w s + t * cellRamp v k s)) u| ≤ M₃) →
    (∀ (w h : ℝ → ℝ) (r : ℝ), 0 ≤ r →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ r) →
      |F (fun s => w s + h s) + F (fun s => w s - h s) - 2 * F w| ≤ M₂ * r ^ 2) →
    Integrable (fun ω => F (polygonalPath v (fun j => X j ω))) P →
    Integrable (fun ω' => F (polygonalPath v (fun j => Z j ω'))) Q →
    Integrable (fun ω' => F (B ω')) Q →
    (∀ k : Fin m, Integrable (fun p => stepFun F v X Z k p (X k p.1)) (P.prod Q)) →
    (∀ k : Fin m, Integrable (fun p => stepFun F v X Z k p (Z k p.2)) (P.prod Q)) →
    (∀ k : Fin m, Integrable (fun p => stepFun F v X Z k p 0) (P.prod Q)) →
    (∀ k : Fin m,
      Integrable (fun p => deriv (stepFun F v X Z k p) 0 * X k p.1) (P.prod Q)) →
    (∀ k : Fin m,
      Integrable (fun p => deriv (stepFun F v X Z k p) 0 * Z k p.2) (P.prod Q)) →
    (∀ k : Fin m,
      Integrable (fun p => iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2) (P.prod Q)) →
    (∀ k : Fin m,
      Integrable (fun p => iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2) (P.prod Q)) →
    (∀ k : Fin m,
      Integrable (fun ω => min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3)) P) →
    (∀ k : Fin m,
      Integrable (fun ω' => min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3)) Q) →
    (∀ k : Fin m,
      ∫ p, deriv (stepFun F v X Z k p) 0 * X k p.1 ∂(P.prod Q) = 0) →
    (∀ k : Fin m,
      ∫ p, deriv (stepFun F v X Z k p) 0 * Z k p.2 ∂(P.prod Q) = 0) →
    (∀ k : Fin m,
      |∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 * (X k p.1) ^ 2 ∂(P.prod Q) -
        ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 * (Z k p.2) ^ 2 ∂(P.prod Q)| ≤ M₂ * δ k) →
    (∫ ω', F (fun s => 2 * polygonalPath v (fun j => Z j ω') s - B ω' s) ∂Q =
        ∫ ω', F (B ω') ∂Q) →
    Integrable (fun ω' => F (fun s => 2 * polygonalPath v (fun j => Z j ω') s - B ω' s)) Q →
    (∀ ω', 0 ≤ osc ω') →
    (∀ ω' s, s ∈ Set.Icc (0 : ℝ) 1 →
      |B ω' s - polygonalPath v (fun j => Z j ω') s| ≤ osc ω') →
    Integrable (fun ω' => (osc ω') ^ 2) Q →
    (|∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P - ∫ ω', F (B ω') ∂Q| ≤
      (M₂ / 2) * ∑ k : Fin m, δ k +
      ∑ k : Fin m,
        (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
          ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) +
      (M₂ / 2) * ∫ ω', (osc ω') ^ 2 ∂Q) ∧
    (∀ (η B₃ G₃ C_R : ℝ), 0 < m → 0 ≤ C_R →
      ∑ k : Fin m, δ k ≤ η →
      (∀ k : Fin m, Integrable (fun ω => |X k ω| ^ 3) P) →
      (∀ k : Fin m, Integrable (fun ω' => |Z k ω'| ^ 3) Q) →
      (∀ k : Fin m, ∫ ω, |X k ω| ^ 3 ∂P ≤ B₃ / ((m : ℝ) * Real.sqrt m)) →
      (∀ k : Fin m, ∫ ω', |Z k ω'| ^ 3 ∂Q ≤ G₃ / ((m : ℝ) * Real.sqrt m)) →
      ∫ ω', (osc ω') ^ 2 ∂Q ≤ C_R / (m : ℝ) →
      |∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P - ∫ ω', F (B ω') ∂Q| ≤
        (M₂ / 2) * η + (M₃ * (B₃ + G₃) / 6 + M₂ * C_R / 2) / Real.sqrt m) := by
  sorry

end OMA.S_mo_445570
