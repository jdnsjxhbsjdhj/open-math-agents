import OMAStatements.S_mo_359914

-- Credit: @mjkang-estrella

open OMA.S_mo_359914 Finset Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_359914.main := by
  intro G _ X _ _ _ A
  constructor
  · refine fun hA g x y => span_induction (fun _ ⟨_, _, _, _, _, _, _, e⟩ => e ▸ Nat.cast_inj.2 (card_equiv (MulAction.toPerm g) (by simp [*])).symm) ?_ ?_ ?_ hA <;> aesop
  intro hA
  let M c := corrMatrix (fun q : {q // A.uncurry q = c} => q.1.2) (·.1.1)
  have key x y c : M c x y = if A.uncurry (x, y) = c then 1 else 0 := by
    split_ifs with h <;> simp [M, corrMatrix, card_eq_one]
    · exact ⟨_, _, h, by ext ⟨⟨⟩⟩; simp⟩
    aesop
  rw [show A = ∑ c ∈ univ.image A.uncurry, c • M c by ext; simp [Matrix.sum_apply, key]; rfl]
  exact sum_smul_mem _ _ fun c _ => subset_span ⟨{q // A.uncurry q = c}, _, { smul g q := ⟨g • q.1, (hA g ..).trans q.2⟩, one_smul _ := Subtype.ext (one_smul ..), mul_smul _ _ _ := Subtype.ext (mul_smul ..) }, _, _, fun g z => rfl, fun g z => rfl, rfl⟩
