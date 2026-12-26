import OMAStatements.S_mo_239957

open OMA.S_mo_239957

theorem OMA.solution : type_of% @OMA.S_mo_239957.main := by
  intro V W _ _ B q sur alt rad
  have surCopy := sur
  choose r hr using surCopy
  have skew (x y : V) : B x y = -B y x := by
    have h := alt (x+y)
    simp only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero] at h
    linarith
  have left (x y : V) : B (r (q x)) y = B x y := by
    have h := (rad (r (q x) - x)).mp (by rw [map_sub, hr, sub_self]) y
    simpa [sub_eq_zero] using h
  let F := fun a b => B (r a) (r b)
  have desc (x y : V) : F (q x) (q y) = B x y := by
    unfold F
    rw [left, skew, left, ← skew]
  refine ⟨F, ⟨desc, ?_, fun a b => skew _ _, fun a => alt _, ?_⟩, ?_⟩
  · intro a b c
    obtain ⟨x, rfl⟩ := sur a
    obtain ⟨y, rfl⟩ := sur b
    obtain ⟨z, rfl⟩ := sur c
    rw [← map_add, desc, desc, desc, map_add, AddMonoidHom.add_apply]
  · intro a ha
    obtain ⟨x, rfl⟩ := sur a
    exact (rad x).mpr fun y => (desc x y).symm.trans (ha _)
  · intro g hg
    funext a b
    obtain ⟨x, rfl⟩ := sur a
    obtain ⟨y, rfl⟩ := sur b
    exact (hg.1 x y).trans (desc x y).symm
