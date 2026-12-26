import OMAStatements.S_mo_371759

theorem OMA.solution : type_of% @OMA.S_mo_371759.main := fun _ _ _ _ hX _ h_ae =>
  MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n => (hX n).aestronglyMeasurable) h_ae
