import OMAStatements.S_mo_482508

open CategoryTheory OMA.S_mo_482508

theorem OMA.solution : type_of% @OMA.S_mo_482508.main := by
  intro K _ a b c h hn
  constructor
  · by_cases hb : b = 0
    · subst b
      have ha : a = 0 := by simpa using h
      subst a
      have hc : c ≠ 0 := by simpa using hn
      exact ⟨0,c,1,0,by simp [hc]⟩
    · refine ⟨b,-a,0,1,?_,?_,?_,?_,?_⟩
      · simpa using hb
      · ring
      · linear_combination h
      · ring
      · ring
  · intro t ht hs
    have hc : t*c = 0 := by linear_combination hs - h
    have hz := (mul_eq_zero.mp hc).resolve_left ht
    exact ⟨by simpa [hz] using h, hz⟩
