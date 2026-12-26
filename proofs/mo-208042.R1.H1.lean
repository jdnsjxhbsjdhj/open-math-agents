import OMAReductions.R_mo_208042_R1


private lemma cube_ge_eight_of_ge_two {x : ℕ} (hx : 2 ≤ x) : 8 ≤ x ^ 3 := by
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3

theorem OMA.solution : OMA.R_mo_208042_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c, ha, hb, hc, heq⟩
    have ha3 : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    have hb3 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb
    have hc3 : 1 ≤ c ^ 3 := Nat.one_le_pow 3 c hc
    omega
  · rintro ⟨a, b, c, ha, hb, hc, heq⟩
    have ha3 : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    have hb3 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb
    have hc3 : 1 ≤ c ^ 3 := Nat.one_le_pow 3 c hc
    have ha1 : a = 1 := by
      by_contra h
      have : 8 ≤ a ^ 3 := cube_ge_eight_of_ge_two (by omega)
      omega
    have hb1 : b = 1 := by
      by_contra h
      have : 8 ≤ b ^ 3 := cube_ge_eight_of_ge_two (by omega)
      omega
    have hc1 : c = 1 := by
      by_contra h
      have : 8 ≤ c ^ 3 := cube_ge_eight_of_ge_two (by omega)
      omega
    subst ha1; subst hb1; subst hc1
    omega
  · intro hunb
    refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    obtain ⟨N, hN, hmem⟩ := hunb (max (k + 1) 3) (le_max_right (k + 1) 3)
    exact ⟨N, hmem, by omega⟩
