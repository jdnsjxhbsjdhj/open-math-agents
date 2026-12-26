import OMAReductions.R_oeis_a257879_R1_H2_R1_H1_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

private lemma step_down_one (x : ℕ) (A : List ℕ) (D : List ℤ)
    (hx : 2 ≤ x) (hD : (-1 : ℤ) ∉ D) (hA : x - 1 ∉ x :: A) :
    step (x :: A, D) = ((x - 1) :: x :: A, (-1 : ℤ) :: D) := by
  unfold step
  simp only [List.getD_cons_zero]
  have hsub : ((x - 1 : ℕ) : ℤ) - x = -1 := by omega
  have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ x :: A) (x - 1) = x - 1 :=
    le_antisymm (Nat.findGreatest_le (x - 1))
      (Nat.le_findGreatest le_rfl ⟨by omega, by rw [hsub]; exact hD, hA⟩)
  rw [hg, if_pos (by omega), hsub]

private lemma fg_eq_zero_of_not_mem (x : ℕ) (A : List ℕ) (D : List ℤ)
    (h : ∀ v, 1 ≤ v → v ≤ x - 1 → v ∈ x :: A) :
    Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ x :: A) (x - 1) = 0 := by
  by_contra hne
  have hle := Nat.findGreatest_le (P := fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ x :: A) (x - 1)
  have hspec := Nat.findGreatest_of_ne_zero (P := fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ x :: A) rfl hne
  exact hspec.2.2 (h _ hspec.1 hle)

private lemma step_up (x h : ℕ) (A : List ℕ) (D : List ℤ)
    (hg0 : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ x :: A) (x - 1) = 0)
    (hpos : 0 < h) (hD : (h : ℤ) ∉ D) (hA : x + h ∉ x :: A)
    (hmin : ∀ m : ℕ, 0 < m → m < h → (m : ℤ) ∈ D ∨ x + m ∈ x :: A) :
    step (x :: A, D) = ((x + h) :: x :: A, (h : ℤ) :: D) := by
  unfold step
  simp only [List.getD_cons_zero, hg0, ne_eq, not_true_eq_false, ↓reduceIte]
  have hne : {m : ℕ | 0 < m ∧ (m : ℤ) ∉ D ∧ x + m ∉ x :: A}.Nonempty := ⟨h, hpos, hD, hA⟩
  have hsInf : sInf {m : ℕ | 0 < m ∧ (m : ℤ) ∉ D ∧ x + m ∉ x :: A} = h := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hpos, hD, hA⟩
    · apply le_csInf hne
      intro m hm
      by_contra hlt
      exact (hmin m hm.1 (Nat.lt_of_not_ge hlt)).elim hm.2.1 hm.2.2
  rw [hsInf]

private lemma dSeq_of_snd_head (a : ℕ) (d e : ℤ) (k : ℕ) (D : List ℤ)
    (hD : (state a d (k + 1)).2 = e :: D) :
    dSeq a d (k + 2) = e := by
  have hlen : D.length = k + 1 := by
    have := (inv a d (k + 1)).2.2.2.1
    rw [hD, List.length_cons] at this
    omega
  unfold dSeq
  have h1 : (state a d (k + 2)).2.reverse.getD (k + 1) 0 =
      (state a d (k + 1)).2.reverse.getD (k + 1) 0 :=
    snd_getD_le a d (k + 1) (k + 2) (k + 1) (by omega) (by omega)
  change (state a d (k + 2)).2.reverse.getD (k + 1) 0 = e
  rw [h1, hD, List.reverse_cons,
    List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_reverse, List.length_singleton, hlen]; omega),
    List.getElem_append_right (by simp only [List.length_reverse, hlen]; omega)]
  simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem_cons_zero]

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1_H1_R1.H1 := by
  intro a d hd
  by_cases ha2 : 2 ≤ a
  · refine ⟨2, by omega, by omega, ?_⟩
    have hs1 : state a d 1 = ([a - 1, a], [-1, d]) := by
      show step ([a], [d]) = _
      exact step_down_one a [] [d] ha2
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    exact dSeq_of_snd_head a d (-1) 0 [d] (by rw [hs1])
  · have ha1 : a ≤ 1 := by omega
    have hfg0 : ∀ D : List ℤ,
        Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - a) ∉ D ∧ v ∉ [a]) (a - 1) = 0 :=
      fun D => fg_eq_zero_of_not_mem a [] D (fun v hv1 hv2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    by_cases hd1 : d = 1
    · subst hd1
      have hs1 : state a 1 1 = ([a + 2, a], [2, 1]) := by
        show step ([a], [1]) = _
        exact step_up a 2 [] [1] (hfg0 [1]) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (fun m hm1 hm2 => Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
      have hs2 : state a 1 2 = ([a + 1, a + 2, a], [-1, 2, 1]) := by
        show step (state a 1 1) = _
        rw [hs1]
        exact step_down_one (a + 2) [a] [2, 1] (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      exact ⟨3, by omega, by omega, dSeq_of_snd_head a 1 (-1) 1 [2, 1] (by rw [hs2])⟩
    · have hs1 : state a d 1 = ([a + 1, a], [1, d]) := by
        show step ([a], [d]) = _
        exact step_up a 1 [] [d] (hfg0 [d]) (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (fun m hm1 hm2 => by omega)
      have hfg1 : ∀ D : List ℤ,
          Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - ↑(a + 1)) ∉ D ∧ v ∉ [a + 1, a])
            ((a + 1) - 1) = 0 :=
        fun D => fg_eq_zero_of_not_mem (a + 1) [a] D (fun v hv1 hv2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      by_cases hd2 : d = 2
      · subst hd2
        have hs2 : state a 2 2 = ([a + 4, a + 1, a], [3, 1, 2]) := by
          show step (state a 2 1) = _
          rw [hs1]
          exact step_up (a + 1) 3 [a] [1, 2] (hfg1 [1, 2]) (by omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (fun m hm1 hm2 => Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
        have hs3 : state a 2 3 = ([a + 3, a + 4, a + 1, a], [-1, 3, 1, 2]) := by
          show step (state a 2 2) = _
          rw [hs2]
          exact step_down_one (a + 4) [a + 1, a] [3, 1, 2] (by omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        exact ⟨4, by omega, by omega, dSeq_of_snd_head a 2 (-1) 2 [3, 1, 2] (by rw [hs3])⟩
      · have hs2 : state a d 2 = ([a + 3, a + 1, a], [2, 1, d]) := by
          show step (state a d 1) = _
          rw [hs1]
          exact step_up (a + 1) 2 [a] [1, d] (hfg1 [1, d]) (by omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (fun m hm1 hm2 => Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
        have hs3 : state a d 3 = ([a + 2, a + 3, a + 1, a], [-1, 2, 1, d]) := by
          show step (state a d 2) = _
          rw [hs2]
          exact step_down_one (a + 3) [a + 1, a] [2, 1, d] (by omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        exact ⟨4, by omega, by omega, dSeq_of_snd_head a d (-1) 2 [2, 1, d] (by rw [hs3])⟩
