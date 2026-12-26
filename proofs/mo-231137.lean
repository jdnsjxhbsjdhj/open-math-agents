import OMAStatements.S_mo_231137

/-!
Source: https://mathoverflow.net/questions/231137
Credit: @Kay0k1

Conditional Chern comparison in one degree. Perfect pairings identify both homologies with full complex linear duals. Pairing compatibility and a cohomological equivalence imply homological bijectivity. No assertion of perfectness for general Frechet algebras.
-/

open OMA.S_mo_231137

theorem OMA.solution : type_of% @OMA.S_mo_231137.main := by
  intro A B C D _ _ _ _ _ _ _ _ e u v f h
  constructor
  · intro x y he
    apply u.injective
    ext z
    rw [← h, ← h y, he]
  · intro y
    obtain ⟨x,hx⟩ := u.surjective ((v y).comp e.toLinearMap)
    refine ⟨x,v.injective ?_⟩
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [h,hx]
    rfl
