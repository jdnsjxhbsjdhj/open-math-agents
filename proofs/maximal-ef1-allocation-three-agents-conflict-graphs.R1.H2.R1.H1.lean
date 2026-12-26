import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1.H1 := by
  intro G w _ _
  -- Each agent picks a favorite among the goods still available.
  obtain ⟨a, ha, best₀⟩ := Finset.exists_max_image Finset.univ (w 0) Finset.univ_nonempty
  let s := Finset.univ.erase a
  have hs : s.card = 3 := by simp [s]
  obtain ⟨b, hb, best₁⟩ := s.exists_max_image (w 1) (Finset.card_pos.mp (by omega))
  let t := s.erase b
  have ht : t.card = 2 := by rw [show t = s.erase b from rfl, Finset.card_erase_of_mem hb, hs]
  obtain ⟨c, hc, best₂⟩ := t.exists_max_image (w 2) (Finset.card_pos.mp (by omega))
  obtain ⟨d, hd⟩ : ∃ d, t.erase c = {d} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_erase_of_mem hc, ht]
  have hd' : d ∈ t.erase c := by rw [hd]; exact Finset.mem_singleton_self _
  obtain ⟨hdc, hdt⟩ := Finset.mem_erase.mp hd'
  obtain ⟨hdb, hds⟩ := Finset.mem_erase.mp hdt
  have hda := (Finset.mem_erase.mp hds).1
  have hba := (Finset.mem_erase.mp hb).1
  obtain ⟨hcb, hcs⟩ := Finset.mem_erase.mp hc
  have hca := (Finset.mem_erase.mp hcs).1
  let p : Fin 3 → Fin 4 := ![a, b, c]
  have hinj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p, hba, hca, hcb, hba.symm, hca.symm, hcb.symm]
  have hdiff : ∀ i, d ≠ p i := by
    intro i
    fin_cases i
    · exact hda
    · exact hdb
    · exact hdc
  have hbest : ∀ i, w i d ≤ w i (p i) := by
    intro i
    fin_cases i
    · exact best₀ d (Finset.mem_univ _)
    · exact best₁ d hds
    · exact best₂ d hdt
  -- Choose one compatible recipient for d if possible.
  obtain ⟨R, unique, compatible, blocked⟩ : ∃ R : Finset (Fin 3),
      (∀ i ∈ R, ∀ j ∈ R, i = j) ∧ (∀ i ∈ R, ¬ G.Adj d (p i)) ∧
      ((∀ i, i ∉ R) → ∀ i, G.Adj d (p i)) := by
    by_cases h : ∃ k, ¬ G.Adj d (p k)
    · obtain ⟨k, hk⟩ := h
      refine ⟨{k}, ?_, ?_, ?_⟩
      · simp
      · simpa using hk
      · exact fun hnone => (hnone k (Finset.mem_singleton_self _)).elim
    · push Not at h
      exact ⟨∅, by simp, by simp, fun _ => h⟩
  let A (i : Fin 3) : Finset (Fin 4) := insert (p i) (if i ∈ R then {d} else ∅)
  have mem (i : Fin 3) (x : Fin 4) : x ∈ A i ↔ x = p i ∨ x = d ∧ i ∈ R := by
    by_cases hi : i ∈ R <;> simp [A, hi]
  have own (i : Fin 3) : p i ∈ A i := (mem i _).mpr (.inl rfl)
  refine ⟨A, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    rcases (mem i x).mp hxi with rfl | ⟨rfl, hi⟩
    · rcases (mem j _).mp hxj with he | ⟨he, _⟩
      · exact hij (hinj he)
      · exact hdiff i he.symm
    · rcases (mem j _).mp hxj with he | ⟨_, hj⟩
      · exact hdiff j he
      · exact hij (unique i hi j hj)
  · intro i x hx y hy
    rcases (mem i x).mp hx with rfl | ⟨rfl, hi⟩ <;>
      rcases (mem i y).mp hy with rfl | ⟨rfl, hj⟩
    · exact fun h => h.ne rfl
    · exact fun h => compatible i hj h.symm
    · exact compatible i hi
    · exact fun h => h.ne rfl
  · intro x hx i
    have hxp (j : Fin 3) : x ≠ p j := fun he => hx j ((mem j x).mpr (.inl he))
    have hxd : x = d := by
      apply Finset.mem_singleton.mp
      rw [← hd]
      exact Finset.mem_erase.mpr ⟨hxp 2, Finset.mem_erase.mpr
        ⟨hxp 1, Finset.mem_erase.mpr ⟨hxp 0, Finset.mem_univ _⟩⟩⟩
    subst x
    exact ⟨p i, own i, blocked (fun j hj => hx j ((mem j d).mpr (.inr ⟨rfl, hj⟩))) i⟩
  · intro i j
    -- Removing the first pick leaves at most d, which was available at every turn.
    refine Or.inr ⟨p j, own j, ?_⟩
    have hsub : (A j).erase (p j) ⊆ {d} := by
      intro x hx
      obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_singleton.mpr (((mem j x).mp hxA).resolve_left hne).1
    calc
      _ ≤ ∑ x ∈ ({d} : Finset (Fin 4)), w i x := Finset.sum_le_sum_of_subset hsub
      _ = w i d := Finset.sum_singleton _ _
      _ ≤ w i (p i) := hbest i
      _ ≤ ∑ x ∈ A i, w i x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (own i)
