import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1.H1 := by
  intro d R
  split
  · rename_i conflict
    obtain ⟨i, ht, hf⟩ := conflict
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases (mem_filter.mp hx).2 with h | h
    · exact (by decide : true ≠ false) ((h i true ht).symm.trans (h i false hf))
    · cases e : x i with
      | true => exact h i true ht e
      | false => exact h i false hf e
  · let free := univ.filter (fun i => ¬ ∃ b, R i b)
    let agrees := fun x : Fin d → Bool => ∀ i b, R i b → x i = b
    let encode := fun x : Fin d → Bool =>
      (decide (agrees x), fun i : ↥free => x i.val)
    have count : (univ : Finset (Bool × (↥free → Bool))).card =
        2 * 2 ^ free.card := by simp [Fintype.card_fun]
    refine le_trans ?_ count.le
    apply card_le_card_of_injOn encode (fun _ _ => mem_univ _)
    intro x hx y hy h
    have same : agrees x ↔ agrees y := by
      simpa [encode] using congrArg Prod.fst h
    funext i
    by_cases hi : ∃ b, R i b
    · obtain ⟨b, hb⟩ := hi
      by_cases ha : agrees x
      · exact (ha i b hb).trans (same.mp ha i b hb).symm
      · have nx := (Or.resolve_left (mem_filter.mp hx).2 ha) i b hb
        have ny := (Or.resolve_left (mem_filter.mp hy).2 (mt same.mpr ha)) i b hb
        cases b <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false] <;> exact nx.trans ny.symm
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
