import OMAStatements.S_mo_464095

/- Split principal bundle model for indexed families. A section and simple transitivity on fibers give a product equivalence over the base, hence reindexing all families of objects by base and group. No categorical descent or nonsplit IndCoh reconstruction is asserted. -/
open OMA.S_mo_464095

theorem OMA.solution : type_of% @OMA.S_mo_464095.main := by
  intro B E G C _ _ π s hs hp ht
  let f : B × G → E := fun p => p.2 • s p.1
  have hf (p : B × G) : π (f p) = p.1 := (hp _ _).trans (hs _)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨b,g⟩ ⟨c,h⟩ eq
      have bc : b = c := (hf (b,g)).symm.trans ((congrArg π eq).trans (hf (c,h)))
      subst c
      have u := ht (s b) (h • s b) (hp h (s b)).symm
      exact Prod.ext rfl (u.unique eq rfl)
    · intro x
      obtain ⟨g,hg,_⟩ := ht (s (π x)) x (hs _)
      exact ⟨(π x,g),hg⟩
  let e := Equiv.ofBijective f bij
  refine ⟨e, fun _ _ => rfl, hf, ?_⟩
  intro F
  refine ⟨fun x => F (e.symm x).1 (e.symm x).2, ?_, ?_⟩
  · intro b g
    simp
  · intro H h
    funext x
    exact (congrArg H (e.apply_symm_apply x)).symm.trans (h _ _)
