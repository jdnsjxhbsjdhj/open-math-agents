import OMAStatements.S_mo_239285

open OMA.S_mo_239285 Equiv

-- G is the centralizer of one transposition s. Its image in aut M commutes with everything, and then strong
-- amalgamation of two copies of {x, s x} over {x} forces it to fix every x, although s is not the identity.
theorem OMA.solution : type_of% @OMA.S_mo_239285.main := by
  let s : Perm X := .swap (0, true) (1, true)
  refine ⟨.centralizer {s}, fun p h _ r => ext fun x => ?_, fun A => ?_, fun M H S ⟨e⟩ => ?_⟩
  · have ⟨g, k⟩ := h {x, s x}
    have := congr($(g.2 _ r) x)
    simp_all
  · have i := ({(0, true), (1, true)} ∪ A).finite_toSet.infinite_compl
    have ⟨x, q⟩ := i.nonempty
    use x, i.mono fun y r => ⟨⟨.swap x y, fun _ _ => ext fun _ => ?_⟩, ?_, by simp⟩ <;> simp at * <;> grind
  · let z : Subgroup.centralizer {s} := ⟨s, fun _ r => by rw [r]⟩
    have q a : Commute a (e z) := by
      have ⟨g, r⟩ := e.surjective a
      exact r ▸ .map (Subtype.ext (g.2 _ rfl).symm) e
    cases congr(($(e.map_eq_one_iff.1 (Subtype.ext (ext fun x => by
      by_contra i
      have ⟨f, h, F, G, E, D⟩ := S {x} {x, (e z).1 x} {x, (e z).1 x} (by simp) (by simp)
      have ⟨a, j⟩ := H _ _ F
      have ⟨b, k⟩ := H _ _ G
      have := congr(($(q a)).1 x)
      have := congr(($(q b)).1 x)
      simp_all) : e z = 1))).1 (0, true))
