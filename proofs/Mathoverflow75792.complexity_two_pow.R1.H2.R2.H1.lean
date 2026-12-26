import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

/-! The difference of squares gives a recursive upper bound for the odd predecessors. -/

open Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero => exact ⟨1, .one, by decide⟩
  | succ j ih =>
      obtain ⟨b, hb, hbound⟩ := ih
      have hp := Reachable.pow 2 (2 ^ j) (by decide) (by positivity)
      have hm := hb.mul (hp.add .one)
      have hf :
          (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) = 2 ^ (2 ^ (j + 1)) - 1 := by
        rw [pow_succ 2 j, pow_mul, pow_two, Nat.sub_one_mul, Nat.mul_add, Nat.mul_one]
        omega
      rw [hf] at hm
      refine ⟨_, hm, ?_⟩
      rw [pow_succ]
      omega
