import OMAReductions.R_oeis_a257879_R1_H2_R1_H1_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

private lemma head_mem (a : ℕ) (d : ℤ) (t : ℕ) :
    (state a d t).1.getD 0 0 ∈ (state a d t).1 := by
  have hlen : 0 < (state a d t).1.length := by
    rw [(inv a d t).2.2.1]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem hlen

private lemma step2_bound (A : List ℕ) (D : List ℤ) (x h : ℕ) (hx : x ∈ A)
    (hg0 : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A) (x - 1) = 0)
    (hhpos : 0 < h)
    (hh : ∀ j : ℕ, 0 < j → j < h → (j : ℤ) ∈ D ∨ x + j ∈ A) :
    x + h ≤ A.toFinset.card + D.toFinset.card + 1 := by
  have hx' : x ∈ A.toFinset := List.mem_toFinset.mpr hx
  set S₁ : Finset ℕ := (Finset.Ico 1 x).filter (fun v => v ∉ A.toFinset)
  set T₁ : Finset ℕ := (Finset.Ico 1 x).filter (fun v => v ∈ A.toFinset)
  have hcard1 : S₁.card + T₁.card = x - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 x) (p := fun v => v ∈ A.toFinset)
    rw [Nat.card_Ico] at h
    exact (add_comm S₁.card T₁.card).trans h
  set Dneg : Finset ℤ := D.toFinset.filter (fun e : ℤ => e < 0)
  have hS1 : S₁.card ≤ Dneg.card := by
    refine Finset.card_le_card_of_injOn (fun v : ℕ => (v : ℤ) - x) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, S₁, Dneg] at hv ⊢
      refine ⟨?_, by omega⟩
      by_contra hnotD
      have hle := Nat.le_findGreatest (P := fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A)
        (n := x - 1) (by omega) ⟨hv.1.1, hnotD, hv.2⟩
      omega
    · intro u _ v _ huv; dsimp only at huv; omega
  set S₂ : Finset ℕ := (Finset.Ico 1 h).filter (fun j : ℕ => (j : ℤ) ∉ D.toFinset)
  set T₂ : Finset ℕ := (Finset.Ico 1 h).filter (fun j : ℕ => (j : ℤ) ∈ D.toFinset)
  have hcard2 : S₂.card + T₂.card = h - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 h) (p := fun j : ℕ => (j : ℤ) ∈ D.toFinset)
    rw [Nat.card_Ico] at h
    exact (add_comm S₂.card T₂.card).trans h
  set Ahi : Finset ℕ := A.toFinset.filter (fun w => x < w)
  have hS2 : S₂.card ≤ Ahi.card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => x + j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, S₂, Ahi] at hj ⊢
      exact (hh j hj.1.1 hj.1.2).elim (fun hD => (hj.2 hD).elim) (fun hA => ⟨hA, by omega⟩)
    · intro u _ v _ huv; dsimp only at huv; omega
  set Dpos : Finset ℤ := D.toFinset.filter (fun e : ℤ => 0 < e)
  have hT2 : T₂.card ≤ Dpos.card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, T₂, Dpos] at hj ⊢
      exact ⟨hj.2, by omega⟩
    · intro u _ v _ huv; dsimp only at huv; omega
  have hDsum : Dneg.card + Dpos.card ≤ D.toFinset.card := by
    have hdisj : Disjoint Dneg Dpos := Finset.disjoint_left.mpr fun e he1 he2 => by
      simp only [Finset.mem_filter, Dneg, Dpos] at he1 he2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hAsum : T₁.card + Ahi.card ≤ A.toFinset.card - 1 := by
    have hdisj : Disjoint T₁ Ahi := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [Finset.mem_filter, Finset.mem_Ico, T₁, Ahi] at hw1 hw2; omega
    have hsub : T₁ ∪ Ahi ⊆ A.toFinset.erase x := fun w hw => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase, T₁, Ahi] at hw ⊢
      rcases hw with ⟨⟨_, hlt⟩, hA⟩ | ⟨hA, hgt⟩ <;> exact ⟨by omega, hA⟩
    calc T₁.card + Ahi.card = (T₁ ∪ Ahi).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (A.toFinset.erase x).card := Finset.card_le_card hsub
      _ = A.toFinset.card - 1 := Finset.card_erase_of_mem hx'
  have hApos : 1 ≤ A.toFinset.card := Finset.card_pos.mpr ⟨x, hx'⟩
  omega

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1_H1_R1.H2 := by
  intro a d t _hd
  induction t with
  | zero =>
    intro v hv
    simp only [state, List.mem_singleton] at hv
    omega
  | succ t ih =>
    intro v hv
    have hx : (state a d t).1.getD 0 0 ∈ (state a d t).1 := head_mem a d t
    change v ∈ (step (state a d t)).1 at hv
    unfold step at hv
    simp only at hv
    set A := (state a d t).1
    set D := (state a d t).2
    set x := A.getD 0 0
    set g := Nat.findGreatest (fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A) (x - 1)
    by_cases hg0 : g ≠ 0
    · rw [if_pos hg0] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
        have hxle : x ≤ a + 2 * t + 2 := ih x hx
        omega
      · have := ih v hv; omega
    · rw [if_neg hg0] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · set S := {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}
        have hne : S.Nonempty := by
          refine ⟨A.sum + (D.map Int.natAbs).sum + 1, by omega, ?_, ?_⟩
          · intro hmem
            have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := Int.natAbs) hmem)
            rw [Int.natAbs_natCast] at h1
            omega
          · intro hmem
            have := List.le_sum_of_mem hmem; omega
        set h := sInf S
        have hs : h ∈ S := Nat.sInf_mem hne
        have hhmin : ∀ j : ℕ, 0 < j → j < h → (j : ℤ) ∈ D ∨ x + j ∈ A := by
          intro j hjpos hjlt
          by_contra hnor
          push Not at hnor
          have : h ≤ j := Nat.sInf_le ⟨hjpos, hnor.1, hnor.2⟩
          omega
        have hbd := step2_bound A D x h hx (of_not_not hg0) hs.1 hhmin
        have hAcard : A.toFinset.card ≤ t + 1 :=
          le_trans (List.toFinset_card_le A) (by rw [(inv a d t).2.2.1])
        have hDcard : D.toFinset.card ≤ t + 1 :=
          le_trans (List.toFinset_card_le D) (by rw [(inv a d t).2.2.2.1])
        omega
      · have := ih v hv; omega
