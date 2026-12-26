import OMAReductions.R_Erdos1052_erdos_1052_R28_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R28_H2_R1.H1 := by
  intro s e h
  suffices bound : ∀ b : ℕ, 3 ≤ b → (∀ p ∈ s, b ≤ p) →
      b * (∏ p ∈ s, (1 + p ^ e p)) ≤ (b + 1) * (∏ p ∈ s, p ^ e p) from
    bound 3 le_rfl (fun p hp => (h p hp).1)
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert p s hmin ih =>
    intro b hb hbp
    obtain ⟨hp, ho, he⟩ := h p (mem_insert_self _ _)
    have hs := fun q (hq : q ∈ s) => h q (mem_insert_of_mem hq)
    have tail := ih hs (p + 2) (by omega) (by
      intro q hq
      have lt := hmin q hq
      obtain ⟨i, hi⟩ := ho
      obtain ⟨j, hj⟩ := (hs q hq).2.1
      omega)
    have sq : p ^ 2 ≤ p ^ e p := Nat.pow_le_pow_right (by omega) he
    have step : p * (1 + p ^ e p) * (p + 3) ≤ (p + 1) * p ^ e p * (p + 2) := by
      nlinarith [Nat.mul_le_mul_left p hp]
    have hn : p ∉ s := fun hmem => (lt_irrefl p) (hmin p hmem)
    have bp := hbp p (mem_insert_self _ _)
    rw [prod_insert hn, prod_insert hn]
    generalize ha : (∏ q ∈ s, (1 + q ^ e q)) = A at *
    generalize hc : (∏ q ∈ s, q ^ e q) = B at *
    have mid : p * ((1 + p ^ e p) * A) ≤ (p + 1) * (p ^ e p * B) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p + 2 by omega)
      calc
        _ = p * (1 + p ^ e p) * ((p + 2) * A) := by ring
        _ ≤ p * (1 + p ^ e p) * ((p + 3) * B) := Nat.mul_le_mul_left _ tail
        _ = p * (1 + p ^ e p) * (p + 3) * B := by ring
        _ ≤ (p + 1) * p ^ e p * (p + 2) * B := Nat.mul_le_mul_right _ step
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    nlinarith only [Nat.mul_le_mul_left b mid, Nat.mul_le_mul_right (p ^ e p * B) bp]
