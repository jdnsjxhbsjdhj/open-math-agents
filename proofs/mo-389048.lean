import OMAStatements.S_mo_389048

theorem OMA.solution : type_of% @OMA.S_mo_389048.main := by
  intro X I Y Z T M zero z f g comp H hz hc hs he
  obtain ⟨e, he⟩ := he
  by_contra hn
  apply Function.cantor_injective (fun s => Set.range (f (e s)))
  intro a b hab
  change Set.range (f (e a)) = Set.range (f (e b)) at hab
  by_contra h
  obtain ⟨t, ht, hu⟩ := hs (e a) (e b) (he.ne h)
  apply hn
  refine ⟨e b, _, hu, ?_⟩
  funext y
  have hy : f (e b) y ∈ Set.range (f (e a)) := by rw [hab]; exact Set.mem_range_self y
  obtain ⟨x, hx⟩ := hy
  rw [hc, ← hx, ← hc, ht, hz, hz]
