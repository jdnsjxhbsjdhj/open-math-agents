import OMAStatements.S_mo_248893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248893.main := by
  intro F G B _ _ _ i p hi hp h1 h2
  refine ⟨MulEquiv.ofBijective (i.codRestrict p.ker (fun x => h1 x)) ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    exact hi (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := h2 g hg
    exact ⟨x, Subtype.ext hx⟩
  · intro x
    rfl
  · exact ⟨QuotientGroup.quotientKerEquivOfSurjective p hp, fun g => rfl⟩
