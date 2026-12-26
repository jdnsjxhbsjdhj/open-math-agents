import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1_H2_R1.H1 := by
  intro n t F W h
  let U := (univ : Finset (Fin n)).powerset
  let P := fun (e S : Finset (Fin n)) => e ⊆ S ∧ Disjoint S (W e)
  have count : ∀ e ∈ F, U.card ≤ 2 ^ (2 * t) * (U.filter (P e)).card := by
    intro e he
    obtain ⟨et, wt, hd⟩ := h e he
    have sub : e ≤ (W e)ᶜ := le_compl_iff_disjoint_right.mpr hd
    have eq : U.filter (P e) = Icc e (W e)ᶜ := by
      ext S
      simp [U, P, le_compl_iff_disjoint_right, Finset.le_eq_subset]
    rw [eq, card_Icc_finset sub, card_compl, et, ← pow_add]
    unfold U
    rw [card_powerset, card_univ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have swap : (∑ e ∈ F, (U.filter (P e)).card) =
      ∑ S ∈ U, (F.filter fun e => P e S).card := by
    calc
      _ = ∑ e ∈ F, ∑ S ∈ U, if P e S then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ S ∈ U, ∑ e ∈ F, if P e S then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  by_contra! bad
  have strict : (∑ S ∈ U, 2 ^ (2 * t) * (F.filter fun e => P e S).card) <
      ∑ _S ∈ U, F.card :=
    sum_lt_sum_of_nonempty (by exact ⟨∅, mem_powerset.mpr (empty_subset _)⟩)
      (fun S _ => bad S)
  have lower := sum_le_sum count
  rw [← mul_sum, swap, sum_const, smul_eq_mul] at lower
  rw [← mul_sum, sum_const, smul_eq_mul, Nat.mul_comm U.card] at strict
  exact (not_lt_of_ge lower) strict
