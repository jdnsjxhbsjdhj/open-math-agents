import OMAReductions.R_oeis_a289119_R1

open OMA.S_oeis_a289119

private lemma p2_eq : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : (5 : ℕ).Prime)

private lemma p3_eq : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : (7 : ℕ).Prime)

private lemma p4_eq : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : (11 : ℕ).Prime)

private lemma p5_eq : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : (13 : ℕ).Prime)

theorem OMA.solution : OMA.R_oeis_a289119_R1.H1 := by
  intro n hn
  refine ⟨2, ?_, ?_⟩
  · intro j hj
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjc with rfl | rfl | rfl | rfl
    · rw [p2_eq]; omega
    · rw [p3_eq]; omega
    · rw [p4_eq]; omega
    · rw [p5_eq]; omega
  · intro j hj
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjc with rfl | rfl | rfl
    · change Nat.nth Nat.Prime 2 % 6 ≠ Nat.nth Nat.Prime 3 % 6
      rw [p2_eq, p3_eq]; omega
    · change Nat.nth Nat.Prime 3 % 6 ≠ Nat.nth Nat.Prime 4 % 6
      rw [p3_eq, p4_eq]; omega
    · change Nat.nth Nat.Prime 4 % 6 ≠ Nat.nth Nat.Prime 5 % 6
      rw [p4_eq, p5_eq]; omega
