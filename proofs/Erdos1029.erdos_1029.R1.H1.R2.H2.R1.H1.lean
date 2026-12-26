import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1.H1 := by
  classical
  intro X I inst A B d hd
  have count (P : X → Prop) :
      (Nat.card {x // P x} : ℤ) = ∑ x : X, if P x then (1 : ℤ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
    simp
  simp only [count, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∀ i ∈ A, x ∉ B i
  · rw [if_pos h, sum_eq_single ∅]
    · simp
    · intro F hF hn
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
      have ha := mem_powerset.mp (mem_filter.mp hF).1 hi
      rw [if_neg (fun H => h i ha (H i hi)), mul_zero]
    · simp
  rw [if_neg h, sum_filter]
  push Not at h
  obtain ⟨i, hi, hx⟩ := h
  conv_lhs =>
    arg 1
    rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i A), ← sum_add_distrib]
  apply sum_nonpos
  intro F hF
  have hn : i ∉ F := fun H => notMem_erase i A (mem_powerset.mp hF H)
  simp only [card_insert_of_notMem hn, forall_mem_insert, hx, true_and, pow_succ]
  by_cases he : F.card = d
  · simp [he, hd.neg_one_pow]
    split <;> norm_num
  · have iff' : F.card + 1 ≤ d ↔ F.card ≤ d := by omega
    simp only [iff']
    split <;> ring_nf <;> simp
