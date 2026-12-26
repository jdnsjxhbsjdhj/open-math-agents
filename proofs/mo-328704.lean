import OMAStatements.S_mo_328704

open OMA.S_mo_328704

theorem OMA.solution : type_of% @OMA.S_mo_328704.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    ext <;> simp [ev, prodJ] <;> ring
  · intro h
    let g : K × K → K × K := fun z => ((z.1+z.2)/2, (z.1-z.2)/2)
    have l : Function.LeftInverse g ev := by
      intro z
      ext <;> simp [g, ev] <;> field_simp <;> ring
    have r : Function.RightInverse g ev := by
      intro z
      ext <;> simp [g, ev] <;> field_simp <;> ring
    exact ⟨l.injective, r.surjective⟩
  · intro h
    refine ⟨⟨(1,1), by simp, by ext <;> norm_num [ev] <;> exact h⟩, ?_⟩
    rintro ⟨a,b⟩ he
    have hp : a+b = 0 := congrArg Prod.fst he
    have hm : a-b = 0 := congrArg Prod.snd he
    have hab := sub_eq_zero.mp hm
    subst b
    ext <;> simp [prodJ] <;> linear_combination a*hp
