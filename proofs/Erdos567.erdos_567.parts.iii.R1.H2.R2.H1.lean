import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1_H2_R2

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R2.H1 := by
  intro n H S
  let f := fun x y : Fin n => if x < y ∧ H.Adj x y then 1 else (0 : ℕ)
  have split (x y : Fin n) :
      (if H.Adj x y then 1 else (0 : ℕ)) = f x y + f y x := by
    rcases lt_trichotomy x y with h | h | h
    · simp [f, h, h.asymm]
    · subst y
      simp [f]
    · simp [f, h, h.asymm, H.adj_comm (v := y) (u := x)]
  calc
    _ ≤ ∑ x : Fin n, (univ.filter (H.Adj x)).card := by
      apply le_trans _ (sum_le_sum_of_subset (subset_univ S))
      exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_univ S))
    _ = ∑ x : Fin n, ∑ y : Fin n, (f x y + f y x) := by
      simp only [← split, sum_boole, Nat.cast_id]
    _ = 2 * ∑ x : Fin n, ∑ y : Fin n, f x y := by
      simp only [sum_add_distrib, two_mul]
      congr 1
      exact sum_comm
    _ = _ := by
      have count := Finset.sum_boole (R := ℕ) (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2) univ
      rw [Fintype.sum_prod_type, Nat.cast_id] at count
      exact congrArg (2 * ·) count
