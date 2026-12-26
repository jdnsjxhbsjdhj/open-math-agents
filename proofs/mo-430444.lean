import OMAStatements.S_mo_430444

theorem OMA.solution : type_of% @OMA.S_mo_430444.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B α s hcover ω hcompat
    have hx (x : B) : ∃ i, x ∈ s i := by
      apply Set.mem_iUnion.mp
      rw [hcover]
      exact Set.mem_univ x
    let g (x : B) := ω (Classical.choose (hx x)) x
    have hg (i : ℕ) (x : B) (hi : x ∈ s i) : g x = ω i x :=
      hcompat _ i x (Classical.choose_spec (hx x)) hi
    refine ⟨g, hg, ?_⟩
    intro f hf
    funext x
    obtain ⟨i, hi⟩ := hx x
    exact (hf i x hi).trans (hg i x hi).symm
  · intro B α s hcover f g h
    funext x
    have hx : x ∈ ⋃ i : ℕ, s i := by
      rw [hcover]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact h i x hi
  · intro B R _ s i f g
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro B kerDim cokerDim ind k hind hk b₁ b₂
    have h₁ := hind b₁
    have h₂ := hind b₂
    rw [hk b₁] at h₁
    rw [hk b₂] at h₂
    omega
