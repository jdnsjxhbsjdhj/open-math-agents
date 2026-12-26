import OMAReductions.R_Erdos1052_erdos_1052_R12_H3_R1_H2_R1

open Finset

-- Clear denominators in the estimate for the product of the ratios.
private lemma ratio_bound (s : Finset ℕ) (x : ℕ → ℕ) (M : ℕ)
    (hm : 1 ≤ M) (hx : ∀ i ∈ s, M ≤ x i) :
    M * (∏ i ∈ s, (1 + x i)) ≤ (M + 3 ^ s.card) * ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := ih (fun j hj => hx j (mem_insert_of_mem hj))
    have hxi := hx i (mem_insert_self i s)
    have hc : 1 ≤ 3 ^ s.card := Nat.one_le_pow _ _ (by decide)
    have he : M + 3 ^ s.card ≤ 2 * 3 ^ s.card * x i := by
      nlinarith [Nat.mul_le_mul_right (x i) hc, Nat.mul_le_mul_left (3 ^ s.card) (hm.trans hxi)]
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    calc
      _ = (1 + x i) * (M * ∏ j ∈ s, (1 + x j)) := by ring
      _ ≤ (1 + x i) * ((M + 3 ^ s.card) * ∏ j ∈ s, x j) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)

-- Only the coefficient on the left needs a uniform bound.
private lemma bounded_products (k A : ℕ) :
    ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ), s.card ≤ k →
      0 < a → a ≤ A → (∀ i ∈ s, 0 < x i) →
      a * (∏ i ∈ s, (1 + x i)) = b * ∏ i ∈ s, x i →
      (∏ i ∈ s, x i) ≤ B := by
  induction k generalizing A with
  | zero =>
    refine ⟨1, ?_⟩
    intro s x a b hs _ _ _ _
    simp [card_eq_zero.mp (by omega : s.card = 0)]
  | succ k ih =>
    let M := A * 3 ^ (k + 1) + 1
    obtain ⟨B, hB⟩ := ih (A * (1 + M))
    refine ⟨M * B + 1, ?_⟩
    intro s x a b hs ha hA hx eqn
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    have hp : 0 < ∏ i ∈ s, x i := prod_pos hx
    have hab : a < b := by
      have hlt : (∏ i ∈ s, x i) < ∏ i ∈ s, (1 + x i) := by
        exact prod_lt_prod_of_nonempty hx (fun i _ => by omega) hn
      exact lt_of_mul_lt_mul_right (eqn ▸ Nat.mul_lt_mul_of_pos_left hlt ha :
        a * (∏ i ∈ s, x i) < b * ∏ i ∈ s, x i) (Nat.zero_le _)
    have small : ∃ i ∈ s, x i < M := by
      by_contra! h
      have hr := Nat.mul_le_mul_left a (ratio_bound s x M (by unfold M; omega) h)
      rw [mul_left_comm a M, eqn, ← mul_assoc, ← mul_assoc] at hr
      have hc := Nat.le_of_mul_le_mul_right hr hp
      have hd : a * 3 ^ s.card < M :=
        Nat.lt_succ_of_le (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide) hs))
      nlinarith [Nat.mul_le_mul_left M hab]
    obtain ⟨i, hi, hxi⟩ := small
    rw [← mul_prod_erase s _ hi, ← mul_prod_erase s x hi, ← mul_assoc, ← mul_assoc] at eqn
    have ht := hB (s.erase i) x (a * (1 + x i)) (b * x i)
      (by rw [card_erase_of_mem hi]; omega) (by positivity)
      (Nat.mul_le_mul hA (by omega)) (fun j hj => hx j (mem_erase.mp hj).2) eqn
    rw [← mul_prod_erase s x hi]
    exact (Nat.mul_le_mul hxi.le ht).trans (Nat.le_succ _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R12_H3_R1_H2_R1.H1 := by
  intro k
  obtain ⟨B, hB⟩ := bounded_products k 1
  refine ⟨B, ?_⟩
  intro s x hs hx he
  exact hB s x 1 2 hs (by decide) le_rfl hx (by simpa using he)
