import OMAReductions.R_arxiv_2002_06221_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_arxiv_2002_06221_R1_H2_R1

open Filter MeasureTheory
open OMA.S_arxiv_2002_06221 (Approximable)

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 2 ≤ d →
  ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    0 < Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    (¬ ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q) →
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 2 ≤ d →
  ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    0 < Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    (¬ ∀ᶠ q : ℕ+ in atTop, ((q : ℕ) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ψ q) →
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0

theorem main : H1 → H2 → OMA.R_arxiv_2002_06221_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2002_06221_R1_H2_R1
