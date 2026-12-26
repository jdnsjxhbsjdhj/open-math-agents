import OMAStatements.S_mo_76171

-- Pathwise divergence theorem via Filter.Eventually.mono, moments by integral_congr_ae.
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_76171.main := fun μ _ n a b F _ _ _ hF => by
  have hae := hF.mono fun ω ⟨hle, hd, hi⟩ => (integral_divergence_of_hasFDerivAt_off_countable _ _ hle _ _ ∅
      countable_empty hd.continuous.continuousOn (fun x _ => (hd x).hasFDerivAt) hi).symm
  exact ⟨hae, fun p _ => integral_congr_ae (hae.mono fun ω h => congrArg (· ^ p) h)⟩
