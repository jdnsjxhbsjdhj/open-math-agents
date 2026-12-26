import OMAStatements.S_mo_264208

open OMA.S_mo_264208

theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have zero : ∀ (k : ℤ) (g : G k), M.fibre k g = alpha → k = 0 := by
    intro k g h
    have e := M.commutator k g 0
    rw [h] at e
    simpa [alpha] using e
  let base : T → Vec := fun _ => M.normalize (fun i => (alpha i : ℝ))
  have connect (g : G 0) (hg : M.fibre 0 g = alpha) :
      JoinedIn (fields M) base (fun x => M.normalize (M.velocity 0 g x)) := by
    obtain ⟨l, path, deriv⟩ := M.linearize g
    have hl : (fun x => M.normalize (M.velocity 0 l x)) = base := by
      funext x
      apply congrArg M.normalize
      funext i
      rw [deriv, ← M.column, hg]
    have mapped := path.map M.transport
    rw [hl] at mapped
    refine mapped.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    change M.H u = M.H g at hu
    refine ⟨0, u, ?_, rfl⟩
    funext i
    rw [M.column, hu, ← M.column, hg]
  have hi : M.fibre 0 M.identity = alpha :=
    funext fun i => (M.column M.identity i).trans (M.idColumn i)
  refine ⟨zero, base, (connect M.identity hi).source_mem, ?_⟩
  rintro _ ⟨k, g, hg, rfl⟩
  have := zero k g hg
  subst k
  exact connect g hg
