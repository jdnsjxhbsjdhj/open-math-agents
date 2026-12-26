import OMAStatements.S_mo_470507

open OMA.S_mo_470507 ContinuousMap in
-- First part: a bijection from the discrete naturals to the convergent sequence (OnePoint of the naturals).
-- The target is totally disconnected, so homotopic maps into it are equal (E), and maps from locally
-- connected spaces lift; the identity of the compact infinite target does not lift to a discrete space.
theorem OMA.solution : type_of% @OMA.S_mo_470507.main := by
  constructor
  · have ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := OnePoint ℕ)
    have E {A} [TopologicalSpace A] {f g : C(A, OnePoint ℕ)} : f.Homotopic g → ∀ a, f a = g a := fun ⟨H⟩ a => by
      simpa using TotallyDisconnectedSpace.eq_of_continuous _ (H.evalAt a).continuous 0 1
    exact ⟨ℕ, _, _, _, ⟨e, by fun_prop⟩, fun P _ _ => ⟨fun g => ⟨⟨e.symm ∘ g, (IsLocallyConstant.of_constant_on_connected_components fun x _ h => congrArg e.symm ((g.2.image_connectedComponent_eq_singleton x).subset ⟨_, h, rfl⟩)).continuous⟩, by simp [comp, Function.comp_def]; rfl⟩, fun h j H => ext (e.injective <| E H ·) ▸ .refl _⟩, _, _, inferInstance, inferInstance, fun ⟨h, _⟩ =>
      have ⟨h, H⟩ := h (.id _)
      Set.infinite_range_of_injective (f := h) (Function.LeftInverse.injective (E H)) (isCompact_range h.2).finite_of_discrete⟩
  · rintro X Y _ _ f ⟨_, _, _, _, i, r, u⟩ ⟨_, _, _, _, j, s, v⟩ T
    have ⟨h, H⟩ := (T _).1 s
    have w := (H.comp (.refl j)).trans v
    let a := (h.comp j).comp f
    exact ⟨h.comp j, ((Homotopic.refl a).comp u.symm).trans ((((T _).2 (a.comp r) r (w.comp (.refl (f.comp r)))).comp (.refl i)).trans u), w⟩
