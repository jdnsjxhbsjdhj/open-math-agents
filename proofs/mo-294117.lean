import OMAStatements.S_mo_294117

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_294117.main := by
  intro X _ μ _ f hf I hI hd
  have hm (n : ℕ) : MeasurableSet (f^[n] ⁻¹' I) :=
    (hf.iterate n).measurable hI
  have he (n : ℕ) : μ (f^[n] ⁻¹' I) = μ I :=
    (hf.iterate n).measure_preimage hI.nullMeasurableSet
  have hu := measure_iUnion (μ := μ) (f := fun n : ℕ => f^[n] ⁻¹' I) hd hm
  rw [show (fun n : ℕ => μ (f^[n] ⁻¹' I)) = fun _ => μ I from funext he] at hu
  by_contra hn
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hn] at hu
  exact (measure_ne_top μ _) hu
