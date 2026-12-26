import OMAStatements.S_mo_403068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403068.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K M _ _ _ _ n
    rw [Module.finrank_pi_fintype K]
    simp
  · intro n m t
    classical
    calc (∑ i ∈ Finset.range (n + 1), t ^ i) * (∑ j ∈ Finset.range (m + 1), t ^ j)
        = (∑ i : Fin (n + 1), t ^ i.val) * (∑ j : Fin (m + 1), t ^ j.val) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i),
            Fin.sum_univ_eq_sum_range (fun j ↦ t ^ j)]
      _ = ∑ p : Fin (n + 1) × Fin (m + 1), t ^ (p.1.val + p.2.val) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ (pow_add t i.val j.val).symm
      _ = ∑ k ∈ Finset.range (n + m + 1),
            ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val = k),
              t ^ (p.1.val + p.2.val) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + m + 1)) (g := fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val)]
          intro p _
          exact Finset.mem_range.mpr (by have := p.1.isLt; have := p.2.isLt; omega)
      _ = ∑ k ∈ Finset.range (n + m + 1),
            (Nat.card {p : Fin (n + 1) × Fin (m + 1) // p.1.val + p.2.val = k} : ℂ) * t ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hconst : (∑ p ∈ Finset.univ.filter
              (fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val = k),
                t ^ (p.1.val + p.2.val)) =
              ((Finset.univ.filter
                (fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val = k)).card : ℂ) * t ^ k := by
            calc _ = ∑ _p ∈ Finset.univ.filter
                  (fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val = k), t ^ k :=
                  Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
              _ = _ := by simp
          rw [hconst, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro n m
    classical
    calc (∑ k ∈ Finset.range (n + m + 1),
            Nat.card {p : Fin (n + 1) × Fin (m + 1) // p.1.val + p.2.val = k})
        = ∑ k ∈ Finset.range (n + m + 1),
            (Finset.univ.filter (fun p : Fin (n + 1) × Fin (m + 1) ↦ p.1.val + p.2.val = k)).card :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1)))
            (Finset.range (n + m + 1)) (fun p ↦ p.1.val + p.2.val)
          rw [this, Finset.filter_true_of_mem]
          intro p _; exact Finset.mem_range.mpr (by have := p.1.isLt; have := p.2.isLt; omega)
      _ = (n + 1) * (m + 1) := by simp
  · intro n t ht
    have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    rw [eq_div_iff hsub]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
