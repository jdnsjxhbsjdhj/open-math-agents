import OMAReductions.R_Erdos155_erdos_155_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R2_H2_R1.H1 := by
  intro t N S sub sid
  have lower : ∀ x ∈ S, t < x := fun _ hx => (Finset.mem_Icc.mp (sub hx)).1
  refine ⟨S.image (fun x => x - t), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (sub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb c hc d hd eq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have lx := lower x hx
    have ly := lower y hy
    have lz := lower z hz
    have lw := lower w hw
    rcases sid x hx y hy z hz w hw (by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · apply Finset.card_image_of_injOn
    intro x hx y hy eq
    have lx := lower x hx
    have ly := lower y hy
    change x - t = y - t at eq
    omega
