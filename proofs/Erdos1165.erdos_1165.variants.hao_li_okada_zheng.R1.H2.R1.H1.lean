import OMAReductions.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1

/-! Two horizontal dominoes force three columns. Two vertical dominoes leave at most two. -/
theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1.H1 := by
  intro S h
  by_contra! hn
  have e2 : ∃ a b : ℤ, (a, b) ∈ S ∧ (a, b + 1) ∈ S ∧ (a + b) % 2 = 0 := by
    have bad := hn 2
    change ¬ (∀ x ∈ S, _ ∉ S) at bad
    push Not at bad
    obtain ⟨⟨a,b⟩, ha, hb⟩ := bad
    change (a, b + (if (a + b) % 2 = 0 then 1 else -1)) ∈ S at hb
    split at hb
    · exact ⟨a, b, ha, by simpa using hb, by omega⟩
    · refine ⟨a, b - 1, by simpa [sub_eq_add_neg] using hb, by simpa using ha, by omega⟩
  have e3 : ∃ a b : ℤ, (a, b) ∈ S ∧ (a, b + 1) ∈ S ∧ (a + b) % 2 = 1 := by
    have bad := hn 3
    change ¬ (∀ x ∈ S, _ ∉ S) at bad
    push Not at bad
    obtain ⟨⟨a,b⟩, ha, hb⟩ := bad
    change (a, b - (if (a + b) % 2 = 0 then 1 else -1)) ∈ S at hb
    split at hb
    · refine ⟨a, b - 1, by simpa using hb, by simpa using ha, by omega⟩
    · exact ⟨a, b, ha, by simpa using hb, by omega⟩
  have e4 : ∃ a b : ℤ, (a, b) ∈ S ∧ (a + 1, b) ∈ S ∧ a % 2 = 0 := by
    have bad := hn 4
    change ¬ (∀ x ∈ S, _ ∉ S) at bad
    push Not at bad
    obtain ⟨⟨a,b⟩, ha, hb⟩ := bad
    change (a + (if a % 2 = 0 then 1 else -1), b) ∈ S at hb
    split at hb
    · exact ⟨a, b, ha, by simpa using hb, by omega⟩
    · refine ⟨a - 1, b, by simpa [sub_eq_add_neg] using hb, by simpa using ha, by omega⟩
  have e5 : ∃ a b : ℤ, (a, b) ∈ S ∧ (a + 1, b) ∈ S ∧ a % 2 = 1 := by
    have bad := hn 5
    change ¬ (∀ x ∈ S, _ ∉ S) at bad
    push Not at bad
    obtain ⟨⟨a,b⟩, ha, hb⟩ := bad
    change (a - (if a % 2 = 0 then 1 else -1), b) ∈ S at hb
    split at hb
    · refine ⟨a - 1, b, by simpa using hb, by simpa using ha, by omega⟩
    · exact ⟨a, b, ha, by simpa using hb, by omega⟩
  obtain ⟨a,b,ha,hb,he⟩ := e2
  obtain ⟨c,d,hc,hd,ho⟩ := e3
  let T : Set (ℤ × ℤ) := {(a,b+1), (c,d+1)}
  have sub : T ⊆ S := Set.insert_subset hb (Set.singleton_subset_iff.mpr hd)
  have count := Set.encard_diff_add_encard_of_subset sub
  have ct : T.encard = 2 := by
    unfold T
    rw [Set.encard_insert_of_notMem (by simp; omega), Set.encard_singleton]
    norm_num
  rw [ct, h] at count
  let X := Prod.fst '' (S \ T)
  have col (x y : ℤ) (hy : (x,y) ∈ S) : x ∈ X := by
    by_cases ht : (x,y) ∈ T
    · simp [T] at ht
      by_cases hx : x = a ∧ (a,b) ∉ T
      · exact ⟨(a,b), ⟨ha,hx.2⟩, hx.1.symm⟩
      have hxc : x = c ∧ (c,d) ∉ T := by
        simp [T] at hx ⊢
        omega
      exact ⟨(c,d), ⟨hc,hxc.2⟩, hxc.1.symm⟩
    exact ⟨(x,y), ⟨hy,ht⟩, rfl⟩
  obtain ⟨u,v,hu,hv,eu⟩ := e4
  obtain ⟨w,z,hw,hz,ew⟩ := e5
  have three (i j k : ℤ) (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
      (hij : i < j) (hjk : j < k) : False := by
    have hs : ({i,j,k} : Set ℤ) ⊆ X := Set.insert_subset hi (Set.insert_subset hj (Set.singleton_subset_iff.mpr hk))
    have le := (Set.encard_le_encard hs).trans (Set.encard_image_le _ _)
    rw [Set.encard_insert_of_notMem (by simp; omega),
      Set.encard_insert_of_notMem (by simp; omega), Set.encard_singleton] at le
    have absurd := (add_le_add_left le 2).trans_eq count
    norm_num at absurd
  rcases lt_or_ge u w with hl | hl
  · exact three _ _ _ (col _ _ hu) (col _ _ hw) (col _ _ hz) hl (by omega)
  exact three _ _ _ (col _ _ hw) (col _ _ hu) (col _ _ hv) (by omega) (by omega)
