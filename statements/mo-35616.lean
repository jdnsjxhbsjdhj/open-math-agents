import Mathlib

/-!
# Convergence to stable processes in the asymmetric case, for all indices, including index at most 1

Source: https://mathoverflow.net/questions/35616
Credit: @Kay0k1

The post asks for references on invariance principles with stable, non-Gaussian limits.  It asks how the picture differs from
the case of index 2, when a Skorokhod embedding can hold, and is most interested in asymmetric laws with index α at most 1.
main collects basic facts of this theory for independent identically distributed variables with law μ.

* expo α c is the characteristic exponent of a strictly stable law of index α.  Its value is c t ^ α for t ≥ 0, and it is
  extended to t < 0 by complex conjugation.  The law is symmetric if c is real.
* Attracted α c μ says that 1 - φ(t) is asymptotic to c t ^ α as t decreases to 0, where φ is the characteristic function
  of μ.
-/

namespace OMA.S_mo_35616

open MeasureTheory ProbabilityTheory Filter Topology

/-- The characteristic exponent of a strictly stable law. -/
noncomputable def expo (α : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then ((t ^ α : ℝ) : ℂ) * c else (((-t) ^ α : ℝ) : ℂ) * (starRingEnd ℂ) c

/-- The characteristic function φ of μ satisfies 1 - φ(t) = c t ^ α + o(t ^ α) as t decreases to 0. -/
def Attracted (α : ℝ) (c : ℂ) (μ : Measure ℝ) : Prop :=
  Tendsto (fun t : ℝ => (1 - charFun μ t) / ((t ^ α : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c)

theorem main :
    -- the stable limit theorem, with no assumption of symmetry and no centering
    (∀ (α : ℝ) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ], 0 < α → Attracted α c μ →
      ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), (∀ t, charFun ν t = Complex.exp (-expo α c t)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
          iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
          -- convergence in distribution of the normalised sums
          TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range n, X k ω) atTop
            (id : ℝ → ℝ) (fun _ => P) ν ∧
          -- the increments of the partial sum process over the times τ 0 ≤ τ 1 ≤ ... ≤ τ m converge jointly in distribution
          -- to independent stable increments, in terms of joint characteristic functions
          ∀ τ : ℕ → ℝ, Monotone τ → 0 ≤ τ 0 → ∀ (θ : ℕ → ℝ) (m : ℕ),
            Tendsto (fun n : ℕ => ∫ ω, Complex.exp (((∑ j ∈ Finset.range m, θ j * ((n : ℝ) ^ (-(1 / α)) *
                ∑ k ∈ Finset.Ico ⌊τ j * n⌋₊ ⌊τ (j + 1) * n⌋₊, X k ω) : ℝ) : ℂ) * Complex.I) ∂P) atTop
              (𝓝 (∏ j ∈ Finset.range m, Complex.exp (-(((τ (j + 1) - τ j : ℝ) : ℂ) * expo α c (θ j)))))) ∧
    -- the moments needed for a Skorokhod embedding with integrable stopping times are infinite
    (∀ (α : ℝ) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ], Attracted α c μ →
      (α < 1 → c ≠ 0 → ¬ Integrable id μ) ∧ (α < 2 → c.re ≠ 0 → ¬ MemLp id 2 μ)) ∧
    -- for each α in (0, 1) there is a law on the positive integers which is attracted, and here c is not real
    (∀ α : ℝ, 0 < α → α < 1 → ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ))ᶜ = 0 ∧
        Attracted α (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) μ) := by
  sorry

end OMA.S_mo_35616
