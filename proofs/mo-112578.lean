import OMAStatements.S_mo_112578


theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L _ _ _ _ a u v V i j χ cls add z U dbl twice br rel deg
    cancel span uz dz plus dp commute natural left right post pre cone att hep glue rd degree
  have scale (x : P) : U x = dbl (dbl x) := by
    apply cancel
    rw [← commute]
    obtain ⟨l,hl⟩ := span x
    rw [hl]
    clear hl
    induction l with
    | nil => simp [uz,dz]
    | cons b l ih =>
      simp only [List.foldr,plus,dp,natural,left,right,ih]
  have compat : cls (a.comp v) = cls (u.comp a) := by rw [pre,post,scale]
  obtain ⟨d,bd,hrel⟩ := hep (χ.comp V) (a.comp v) (u.comp a)
    (fun s => by simp [cone,att]) compat
  obtain ⟨F,hF,hD⟩ := glue (j.comp u) d bd
  refine ⟨F,?_,hF⟩
  have e : F.comp χ = d := ContinuousMap.ext hD
  rw [degree F (fun w => ⟨u w,hF w⟩),e,hrel,rd]
