import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1.H2 := by
  intro s t hs ht he
  let f := fun p : ℕ => p * (p + 1)
  have eq : (∏ p ∈ s \ t, f p) = ∏ p ∈ t \ s, f p := by
    have pos : 0 < ∏ p ∈ s ∩ t, f p := by
      apply prod_pos
      intro p hp
      exact Nat.mul_pos (hs p (mem_inter.mp hp).1).1.pos (Nat.succ_pos p)
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [prod_inter_mul_prod_sdiff, inter_comm, prod_inter_mul_prod_sdiff]
    exact he
  have ascend : ∀ (a b : Finset ℕ), (∀ p ∈ a, Nat.Prime p ∧ 2 < p) →
      (∀ p ∈ b, Nat.Prime p ∧ 2 < p) →
      (∏ p ∈ a \ b, f p) = (∏ p ∈ b \ a, f p) →
      ∀ p ∈ a \ b, ∃ q ∈ b \ a, p < q := by
    intro a b ha hb e p hp
    obtain ⟨pp, lp⟩ := ha p (mem_sdiff.mp hp).1
    have hd : p ∣ ∏ q ∈ b \ a, f q := by
      rw [← e]
      exact dvd_trans (dvd_mul_right p (p + 1)) (dvd_prod_of_mem f hp)
    obtain ⟨q, hq, d⟩ := (pp.prime.dvd_finsetProd_iff f).mp hd
    refine ⟨q, hq, ?_⟩
    obtain ⟨pq, lq⟩ := hb q (mem_sdiff.mp hq).1
    have ne : p ≠ q := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ (mem_sdiff.mp hq).1)
    rcases pp.dvd_mul.mp d with h | h
    · exact lt_of_le_of_ne (Nat.le_of_dvd pq.pos h) ne
    · have le := Nat.le_of_dvd (Nat.succ_pos q) h
      have op := pp.odd_of_ne_two (by omega)
      have oq := pq.odd_of_ne_two (by omega)
      obtain ⟨i, hi⟩ := op
      obtain ⟨j, hj⟩ := oq
      omega
  by_contra h
  have hn : ((s \ t) ∪ (t \ s)).Nonempty := by
    by_contra! empty
    apply h
    ext p
    have hm : p ∉ (s \ t) ∪ (t \ s) := by simp [empty]
    simp only [mem_union, mem_sdiff] at hm
    tauto
  rcases mem_union.mp (max'_mem _ hn) with hp | hp
  · obtain ⟨q, hq, lt⟩ := ascend s t hs ht eq _ hp
    exact lt.not_ge (le_max' _ q (mem_union_right _ hq))
  · obtain ⟨q, hq, lt⟩ := ascend t s ht hs eq.symm _ hp
    exact lt.not_ge (le_max' _ q (mem_union_left _ hq))
