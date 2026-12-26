import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R1_H2_R1

open Finset
private abbrev pref (n : ℕ) := (greedySidon.aux n).1.1

private theorem in_pref (i n : ℕ) (h : i ≤ n) : greedySidon i ∈ pref n := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp [pref, greedySidon, greedySidon.aux]
  | succ n ih =>
    change greedySidon i ∈ pref n ∪ {greedySidon (n + 1)}
    rcases Nat.eq_or_lt_of_le h with rfl | hl
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (ih (Nat.le_of_lt_succ hl))

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R1_H2_R1.H1 := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    have hm := in_pref n n le_rfl
    have hn : (pref n).Nonempty := ⟨_, hm⟩
    change greedySidon n < (greedySidon.go (pref n) (greedySidon.aux n).1.2
      (if h : (pref n).Nonempty then (pref n).max' h + 1 else greedySidon n)).1
    rw [dif_pos hn]
    exact lt_of_le_of_lt (Finset.le_max' _ _ hm)
      (greedySidon.go (pref n) (greedySidon.aux n).1.2 ((pref n).max' hn + 1)).2.1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ e
    let n := i + j + k + l
    exact (greedySidon.aux n).1.2 _ (in_pref i n (by unfold n; omega))
      _ (in_pref j n (by unfold n; omega)) _ (in_pref k n (by unfold n; omega))
      _ (in_pref l n (by unfold n; omega)) e
