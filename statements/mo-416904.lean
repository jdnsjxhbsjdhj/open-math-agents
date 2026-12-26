import Mathlib

/-! Flat torus tower R^d / (L Z)^d. The Laplace eigenvalues are (2 pi / L)^2 times the squared norm of
the lattice vector k, so the counting function N(L, T) counts lattice points in a ball of radius
L sqrt T / (2 pi). -/

namespace OMA.S_mo_416904

open MeasureTheory

noncomputable def vec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- Number of Laplace eigenvalues at most T, with multiplicity, on the torus of side L. -/
noncomputable def N (d : ℕ) (L T : ℝ) : ℕ :=
  Nat.card {k : Fin d → ℤ // (2 * Real.pi / L) ^ 2 * ‖vec k‖ ^ 2 ≤ T}

/-- Volume of the unit ball. -/
noncomputable def omega (d : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem main :
    ∀ d : ℕ, 0 < d →
      (∀ L T : ℝ, 0 < L → 0 ≤ T →
        let R := L * Real.sqrt T / (2 * Real.pi)
        let c := Real.sqrt d / 2
        (c ≤ R → omega d * (R - c) ^ d ≤ N d L T) ∧ (N d L T : ℝ) ≤ omega d * (R + c) ^ d) ∧
      (∀ (ι : Type) (F : Filter ι) (L T : ι → ℝ), (∀ i, 0 < L i) → (∀ i, 0 ≤ T i) →
        Filter.Tendsto (fun i => L i * Real.sqrt (T i)) F Filter.atTop →
        Filter.Tendsto (fun i => (N d (L i) (T i) : ℝ) / (L i * Real.sqrt (T i) / (2 * Real.pi)) ^ d)
          F (nhds (omega d))) := by
  sorry

end OMA.S_mo_416904
