import OMAStatements.S_mo_325459

open OMA.S_mo_325459
open Finset

private theorem chern_zero (n d : ℕ) : chernHyp n d 0 = 1 := by
  simp [chernHyp]

private theorem chern_succ (n d k : ℕ) :
    chernHyp n d (k + 1) =
      (Nat.choose (n + 2) (k + 1) : ℤ) + chernHyp n d k * (-(d : ℤ)) := by
  unfold chernHyp
  rw [sum_range_succ', sum_mul]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_add_right]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [pow_succ, mul_assoc]

private theorem convolution (n d k : ℕ) :
    ∑ i ∈ range (k + 1), chernHyp n d i *
      (if k - i = 0 then (1 : ℤ) else if k - i = 1 then d else 0) =
      (Nat.choose (n + 2) k : ℤ) := by
  cases k with
  | zero => simp [chern_zero]
  | succ k =>
    rw [sum_range_succ, sum_range_succ]
    have earlier :
        ∑ i ∈ range k, chernHyp n d i *
          (if k + 1 - i = 0 then (1 : ℤ) else if k + 1 - i = 1 then d else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have h := mem_range.mp hi
      have h0 : k + 1 - i ≠ 0 := by omega
      have h1 : k + 1 - i ≠ 1 := by omega
      simp [h0, h1]
    change _ + _ + _ = (Nat.choose (n + 2) (k + 1) : ℤ)
    rw [earlier]
    have h : k + 1 - k = 1 := by omega
    simp [h, chern_succ]

theorem OMA.solution : type_of% @OMA.S_mo_325459.main := by
  refine ⟨convolution, ?_, ?_⟩
  · intro n d
    have h : chernHyp n d 1 = (n : ℤ) + 2 - d := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, chern_succ, chern_zero]
      simp [sub_eq_add_neg]
    exact ⟨chern_zero n d, h, by rw [h]; omega⟩
  · norm_num [eulerHyp, chernHyp, Finset.sum_range_succ, Nat.choose]
    intro d
    refine ⟨⟨by ring_nf <;> simp, fun _ => by ring_nf <;> simp⟩,
      by ring_nf <;> simp, by ring_nf <;> simp⟩
