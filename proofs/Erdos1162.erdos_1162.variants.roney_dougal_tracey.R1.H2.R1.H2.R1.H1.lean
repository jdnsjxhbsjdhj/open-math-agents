import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n blocks S hinj
  have self_mem (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :
      x ∈ blocks G x := ⟨1, G.one_mem, rfl⟩
  have same (G : Subgroup (Equiv.Perm (Fin n))) (x y : Fin n)
      (hy : y ∈ blocks G x) : blocks G x = blocks G y := by
    obtain ⟨g, hg, rfl⟩ := hy
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), by simp⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g, G.mul_mem hh hg, rfl⟩
  let label (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :=
    Classical.choose (show (blocks G x).Nonempty from ⟨x, self_mem G x⟩)
  have recover (G : Subgroup (Equiv.Perm (Fin n))) (x y : Fin n) :
      y ∈ blocks G x ↔ label G x = label G y := by
    constructor
    · intro hy
      unfold label
      congr 1
      exact same G x y hy
    · intro he
      have mem (z : Fin n) : label G z ∈ blocks G z :=
        Classical.choose_spec (show (blocks G z).Nonempty from ⟨z, self_mem G z⟩)
      rw [same G x _ (mem x), he, ← same G y _ (mem y)]
      exact self_mem G y
  have inj : Function.Injective (fun G : ↥S => label G.val) := by
    intro G K h
    apply Subtype.ext
    apply hinj G.property K.property
    funext x
    ext y
    change label G.val = label K.val at h
    rw [recover, recover, h]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
