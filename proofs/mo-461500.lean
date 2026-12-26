import OMAStatements.S_mo_461500

/-!
Source: https://mathoverflow.net/questions/461500
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Delooping for 1-groups: the one-object groupoid BG is connected and the automorphism group of its point is isomorphic to G. Degree n = 1 case of the delooping hypothesis only.
-/

theorem helper_461500 (G : Type*) [Group G] :
    Nonempty (CategoryTheory.Aut (CategoryTheory.SingleObj.star G) ≃* G) ∧
    ∀ X Y : CategoryTheory.SingleObj G, Nonempty (X ≅ Y) := by
  refine ⟨⟨(CategoryTheory.Aut.unitsEndEquivAut _).symm.trans
    ((Units.mapEquiv (CategoryTheory.SingleObj.toEnd G).symm).trans (toUnits.symm))⟩, ?_⟩
  intro X Y
  cases X; cases Y
  exact ⟨CategoryTheory.Iso.refl _⟩

theorem OMA.solution : type_of% @OMA.S_mo_461500.main := @helper_461500
