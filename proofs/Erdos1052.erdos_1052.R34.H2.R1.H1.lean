import OMAReductions.R_Erdos1052_erdos_1052_R34_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R34_H2_R1

-- Absorb small factors into the two coefficients. Only the coefficient
-- on the right needs a bound, since the left one must be strictly smaller.
private theorem bounded_gap (k B : ℕ) :
    ∃ D : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ), b ≤ B →
      s.card ≤ k → (∀ i ∈ s, 0 < f i) →
      a * (∏ i ∈ s, (1 + f i)) < b * (∏ i ∈ s, f i) →
      D * (a * ∏ i ∈ s, (1 + f i)) + b * (∏ i ∈ s, f i) ≤
        D * (b * ∏ i ∈ s, f i) := by
  induction k generalizing B with
  | zero =>
    refine ⟨B, ?_⟩
    intro s f a b hb hc hp h
    have hs : s = ∅ := card_eq_zero.mp (by omega)
    simp only [hs, prod_empty, mul_one] at h ⊢
    nlinarith [Nat.mul_le_mul_left B (show a + 1 ≤ b from h)]
  | succ k ih =>
    let M := 2 * B * (k + 1) + 1
    obtain ⟨D, hd⟩ := ih (B * M)
    refine ⟨D + 2 * B, ?_⟩
    intro s f a b hb hc hp h
    by_cases small : ∃ i ∈ s, f i < M
    · obtain ⟨i, hi, hm⟩ := small
      have g := hd (s.erase i) f (a * (1 + f i)) (b * f i)
        (Nat.mul_le_mul hb hm.le) (by rw [card_erase_of_mem hi]; omega)
        (fun j hj => hp j (mem_of_mem_erase hj))
      rw [mul_assoc a, mul_assoc b, mul_prod_erase s f hi, mul_prod_erase s (fun j => 1 + f j) hi] at g
      nlinarith only [g h, Nat.mul_le_mul_left (2 * B) h.le]
    · have tail := tail_bound s f M (fun i hi => le_of_not_gt fun lt => small ⟨i, hi, lt⟩)
      let x := ∏ i ∈ s, f i
      let y := ∏ i ∈ s, (1 + f i)
      change a*y < b*x at h
      change M*y ≤ M*x + s.card*y at tail
      change (D + 2*B)*(a*y) + b*x ≤ (D + 2*B)*(b*x)
      have ab : a + 1 ≤ b := by
        have xy : x ≤ y := prod_le_prod' (fun i _ => Nat.le_add_left _ _)
        by_contra! hn
        exact h.not_ge (Nat.mul_le_mul (by omega) xy)
      have err : s.card * (a*y) ≤ B * (k+1) * x := by
        calc
          _ ≤ (k+1) * (B*x) := Nat.mul_le_mul hc (h.le.trans (Nat.mul_le_mul_right x hb))
          _ = _ := by ring
      have gap : 2 * (a*y) + x ≤ 2 * (b*x) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < M by unfold M; omega)
        have e : 2 * (s.card * (a*y)) ≤ M*x := by
          unfold M
          nlinarith only [err, Nat.zero_le x]
        nlinarith only [e, Nat.mul_le_mul_left a tail, Nat.mul_le_mul_right (M*x) ab]
      nlinarith only [Nat.mul_le_mul_left B gap, Nat.mul_le_mul_right x hb,
        Nat.mul_le_mul_left D h.le]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R34_H2_R1.H1 := by
  intro k
  obtain ⟨D, hd⟩ := bounded_gap k 2
  refine ⟨D, ?_⟩
  intro s f hc hp
  simpa only [one_mul] using hd s f 1 2 le_rfl hc hp
