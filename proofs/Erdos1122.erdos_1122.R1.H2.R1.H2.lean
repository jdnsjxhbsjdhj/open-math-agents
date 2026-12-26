import OMAReductions.R_Erdos1122_erdos_1122_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1122_erdos_1122_R1_H2_R1.H2 := by
  intro n hn
  let p := n * (n + 1)
  let a := n * p
  have hp : 0 < p := by unfold p; positivity
  have ha : 0 < a := by unfold a; positivity
  refine ⟨8 * a, 8 * a, ?_⟩
  intro X hX B hB
  let q := X / a
  let K := fun i : ℕ => p * (q + 1 + i) + 1
  have inj : Function.Injective K := by
    intro i j e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel e))
  -- Every forbidden product rules out its quotient as a multiplier.
  let bad := B.image (fun x => x / n) ∪ B.image (fun x => x / (n + 1))
  have small : bad.card ≤ B.card + B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have more : bad.card < ((Finset.range (2 * B.card + 1)).image K).card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
    omega
  obtain ⟨k, hk, clean⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  have bound := Nat.mul_le_mul_left a (show i ≤ 2 * B.card from
    Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have cp : p.Coprime (K i) := by
    unfold K
    rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨c₁, c₂⟩ := Nat.coprime_mul_iff_left.mp cp
  have eq : n * K i = a * q + a + a * i + n := by
    unfold K a
    ring
  have lo : X < a * (q + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self q)
  have hiq : a * q ≤ X := Nat.mul_div_le X a
  have na : n ≤ a := Nat.le_mul_of_pos_right n hp
  have upper : 2 * (n * K i) ≤ 3 * X := by
    nlinarith only [eq, bound, hX, hB, hiq, na]
  refine ⟨K i, Nat.succ_pos _, c₁, c₂, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one] at lo
    omega
  · rw [← Nat.mul_assoc, Nat.mul_comm 2] at upper
    exact (Nat.mul_le_mul_right _ (by omega : n + 1 ≤ n * 2)).trans upper
  · intro h
    exact clean (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, h, Nat.mul_div_cancel_left _ hn⟩))
  · intro h
    exact clean (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, h, Nat.mul_div_cancel_left _ (Nat.succ_pos n)⟩))
