import OMAStatements.S_mo_497499

open OMA.S_mo_497499 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_497499.main := by
  classical
  intro M G I _ _ _ _ a s hn hi hs hd
  constructor
  · intro i f g
    have e : s i = {(0,a i), (a i,0)} := by
      ext ⟨x,y⟩
      rw [hs, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases hi i x y h with rfl | rfl
        · left
          simp_all
        · right
          simp_all
      · rintro (h|h) <;> simp_all
    simp [coeffProd, e, (hn i).symm]
  · intro c h i
    let f : M → ℂ := fun x => if ∃ u : G, u • a i = x then 1 else 0
    have hf : Invariant G f := by
      intro u x
      have e : (∃ v : G, v • a i = u • x) ↔ ∃ v : G, v • a i = x := by
        constructor
        · rintro ⟨v,hv⟩
          exact ⟨u⁻¹*v, by rw [mul_smul, hv, inv_smul_smul]⟩
        · rintro ⟨v,hv⟩
          exact ⟨u*v, by rw [mul_smul, hv]⟩
      simp only [f, e]
    have w := h f hf
    rw [Finset.sum_eq_single i] at w
    · simpa [f, show ∃ u : G, u • a i = a i from ⟨1, one_smul G _⟩] using w
    · intro j _ hj
      have ne : ¬ ∃ u : G, u • a i = a j := by
        rintro ⟨u,hu⟩
        exact hj (hd i j u hu).symm
      simp [f, ne]
    · simp
