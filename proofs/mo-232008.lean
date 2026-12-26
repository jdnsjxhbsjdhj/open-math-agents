import OMAStatements.S_mo_232008
import Mathlib

open OMA.S_mo_232008

theorem OMA.solution : type_of% @OMA.S_mo_232008.main := by
  refine ⟨?_, by decide, by decide⟩
  intro n d _
  let e : {a : Fin n → ℕ // ∑ i, a i = d} ≃ Sym (Fin n) d :=
    { toFun := fun a => ⟨∑ i, Multiset.replicate (a.val i) i, by
        simpa only [Multiset.card_sum, Multiset.card_replicate] using a.property⟩
      invFun := fun s => ⟨fun i => Multiset.count i (s : Multiset (Fin n)), by
        rw [Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i), Sym.card_coe]⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext i
        change Multiset.count i (∑ j, Multiset.replicate (a.val j) j) = a.val i
        rw [Multiset.count_sum']
        simp [Multiset.count_replicate]
      right_inv := by
        intro s
        apply Sym.ext
        apply Multiset.ext'
        intro i
        change Multiset.count i (∑ j, Multiset.replicate (Multiset.count j
          (s : Multiset (Fin n))) j) = Multiset.count i (s : Multiset (Fin n))
        rw [Multiset.count_sum']
        simp [Multiset.count_replicate] }
  rw [Nat.card_congr e, Sym.natCard_sym_eq_choose, Nat.card_fin, Nat.add_comm n d]
