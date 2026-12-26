import OMAStatements.S_mo_267701

-- Off the closure, propagation holds on a neighbourhood; pull it back along the zero section.
theorem OMA.solution : type_of% @OMA.S_mo_267701.main := fun _ _ _ _ _ _ _ _ _ h =>
  (Bundle.Trivialization.continuousAt_zeroSection ℝ _).eventually
    (by simpa [Bundle.zeroSection] using mt mem_closure_iff_frequently.2 h)
