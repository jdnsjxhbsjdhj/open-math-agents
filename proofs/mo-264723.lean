import OMAStatements.S_mo_264723

open CategoryTheory OMA.S_mo_264723 in
-- Every g fixes the image of i pointwise, so that image is a union of orbits (saturated) and its complement descends.
theorem OMA.solution : type_of% @OMA.S_mo_264723.main := by
  intro G _ _ X Y F a q i _ f ⟨s, o, t, r⟩
  have e g z : (a g).hom (i z) = i z := congr($((f F i).1 ⟨𝟙 _, by simp⟩ g) z)
  have p : q ⁻¹' (q '' Set.range i)ᶜ = (Set.range i)ᶜ := by ext; simp [o, e]
  refine ⟨⟨_, (t _ fun _ _ => trivial).2 (p ▸ i.isClosedEmbedding.isClosed_range.1)⟩, rfl, p, ?_⟩
  simp_all [QuotientOver]
