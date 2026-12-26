import OMAReductions.R_mo_243358_R1_H2_R1

-- Credit: @Qwert-ly (original triangle construction)
-- Source: https://mathoverflow.net/questions/243358

open Finset SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_mo_243358_R1_H2_R1.H2 := by
  classical
  intro A E _ _ x y z h
  let f (i : E) := (x i, y i, z i)
  let t := univ.image f
  have unpack {a b c : A} (m : (a, b, c) ∈ t) :
      ∃ i : E, x i = a ∧ y i = b ∧ z i = c := by
    obtain ⟨i, _, eq⟩ := mem_image.mp m
    exact ⟨i, by simpa only [f, Prod.mk.injEq] using eq⟩
  letI : ExplicitDisjoint t :=
    { inj₀ := by
        intro a b c a' m m'
        obtain ⟨i, rfl, rfl, rfl⟩ := unpack m
        obtain ⟨j, rfl, hy, hz⟩ := unpack m'
        exact congrArg x (h i j i hz.symm rfl hy).1
      inj₁ := by
        intro a b c b' m m'
        obtain ⟨i, rfl, rfl, rfl⟩ := unpack m
        obtain ⟨j, hx, rfl, hz⟩ := unpack m'
        exact congrArg y (h i j j hz.symm hx.symm rfl).1
      inj₂ := by
        intro a b c c' m m'
        obtain ⟨i, rfl, rfl, rfl⟩ := unpack m
        obtain ⟨j, hx, hy, rfl⟩ := unpack m'
        exact congrArg z (h i i j rfl hx.symm hy.symm).2 }
  letI : NoAccidental t :=
    ⟨by
      intro a a' b b' c c' m₁ m₂ m₃
      obtain ⟨j, rfl, rfl, rfl⟩ := unpack m₁
      obtain ⟨i, rfl, rfl, hz⟩ := unpack m₂
      obtain ⟨k, hx, hy, _⟩ := unpack m₃
      exact Or.inl (congrArg x (h i j k hz hx.symm hy.symm).1)⟩
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨hx, hy, _⟩ := (show x i = x j ∧ y i = y j ∧ z i = z j from
      by simpa only [f, Prod.mk.injEq] using eq)
    exact (h i i j rfl hx hy).2
  have size : Fintype.card (A ⊕ A ⊕ A) = 3 * Fintype.card A := by
    simp only [Fintype.card_sum]
    omega
  rw [← size, ruzsaSzemerediNumberNat_card, ← card_univ (α := E),
    ← card_image_of_injective univ inj, ← card_triangles t]
  exact (locallyLinear t).le_ruzsaSzemerediNumber
