import OMAStatements.S_mo_144261

open MeasureTheory

-- Density measure via withDensity; total mass from eLpNorm_nnreal_pow_eq_lintegral with p = 2.
theorem OMA.solution : type_of% @OMA.S_mo_144261.main := fun X _ μ ψ hψ => by
  refine ⟨μ.withDensity _, ⟨⟨?_⟩, fun s => withDensity_apply _⟩, fun ν h => Measure.ext fun s hs => (h.2 s hs).trans (withDensity_apply _ hs).symm⟩
  have := eLpNorm_nnreal_pow_eq_lintegral (f := ψ) (μ := μ) (p := 2) two_ne_zero
  simp_all [(ENNReal.toReal_eq_one_iff _).1 hψ, ENNReal.ofReal_pow, ofReal_norm]
