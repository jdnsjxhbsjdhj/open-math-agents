import OMAStatements.S_mo_37684

open OMA.S_mo_37684

theorem OMA.solution : type_of% @OMA.S_mo_37684.main := by
  intro K k C H V a m F unit comp simple x U inv
  let W : ∀ i, Submodule K (V i) := fun i => {
    carrier := {v | ∀ f : H i x, F f v ∈ U}
    zero_mem' := fun f => by simp
    add_mem' := fun {v w} hv hw f => by rw [map_add]; exact U.add_mem (hv f) (hw f)
    smul_mem' := fun c v hv f => by rw [map_smul]; exact U.smul_mem c (hv f)
  }
  have hw : W x = U := by
    apply le_antisymm
    · intro v hv
      obtain ⟨e, he⟩ := unit x
      have h : F e v ∈ U := hv e
      rwa [he] at h
    · intro v hv
      exact fun f => inv f v hv
  rw [← hw]
  have stable : ∀ {i j} (f : H i j) v, v ∈ W i → F f v ∈ W j := by
    intro i j f v hv
    intro g
    obtain ⟨h, hh⟩ := comp f g
    have hm : F h v ∈ U := hv h
    rw [hh] at hm
    exact hm
  exact (simple W stable).imp (fun h => h x) (fun h => h x)
