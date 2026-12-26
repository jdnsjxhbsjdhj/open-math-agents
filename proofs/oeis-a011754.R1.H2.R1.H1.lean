import OMAReductions.R_oeis_a011754_R1_H2_R1
import Mathlib

private lemma binary_list_partition :
    ∀ (l : List ℕ), (∀ d ∈ l, d < 2) →
      (l.filter (· = 0)).length + (l.filter (· = 1)).length = l.length
  | [], _ => rfl
  | d :: ds, h => by
      have hd : d < 2 := h d (List.mem_cons_self ..)
      have hds : ∀ x ∈ ds, x < 2 := fun x hx => h x (List.mem_cons_of_mem d hx)
      have ih := binary_list_partition ds hds
      interval_cases d <;> simp [List.filter_cons] <;> omega

theorem OMA.solution : OMA.R_oeis_a011754_R1_H2_R1.H1 := by
  intro n
  unfold OMA.S_oeis_a011754.a
  exact binary_list_partition (Nat.digits 2 (3 ^ n)) fun d hd =>
    Nat.digits_lt_base (by decide : 1 < 2) hd
