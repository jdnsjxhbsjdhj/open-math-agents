import Mathlib

/-!
# The positive lossless Lorentz ENZ frequency

Robert V. Kohn and Raghavendra Venkatraman,
*Transverse Magnetic ENZ Resonators: Robustness and Optimal Shape Design*,
the lossless Lorentz model calculation (3.4)–(3.5).
https://arxiv.org/abs/2403.11242

The lossless permittivity has exactly one positive real zero on its domain.
The nonzero plasma frequency and permittivity scale exclude degenerate models
in which the asserted unique zero would fail.
-/

namespace OMA.S_arxiv_2403_11242

noncomputable def losslessPermittivity (εinf ωp ω₀ ω : ℝ) : ℝ :=
  εinf * (1 + ωp ^ 2 / (ω₀ ^ 2 - ω ^ 2))

theorem main :
    ∀ (εinf ωp ω₀ : ℝ), 0 < εinf → 0 < ωp → 0 ≤ ω₀ →
      {ω : ℝ | 0 < ω ∧ ω₀ ^ 2 ≠ ω ^ 2 ∧ losslessPermittivity εinf ωp ω₀ ω = 0} =
        {Real.sqrt (ωp ^ 2 + ω₀ ^ 2)} := by
  sorry

end OMA.S_arxiv_2403_11242
