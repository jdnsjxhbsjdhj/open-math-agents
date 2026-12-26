import OMAReductions.R_Erdos1052_erdos_1052_R16_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R16.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R16.H2.R2
-- Credit: @mattdax
-- H1 := ∀ M P d k : ℕ, M % 3 = 1 → P % 3 = 2 ^ k % 3 →     3 ∣ 1 + d → 2 * P * (1 + d) = 3 * M * d →     let g := Nat.gcd M (2 * P)     2 * P / g = d ∧ 3 * (M / g) = 1 + d ∧       d % 9 = (if k % 2 = 0 then 2 else 5)

namespace Component1052

private theorem mod_three (k : ℕ) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

-- The difference 3M - 2P is itself a common divisor. Every
-- common divisor divides that difference, so it is the gcd.
theorem recover (M P d k : ℕ) (hM : M % 3 = 1)
    (hP : P % 3 = 2 ^ k % 3) (hd : 3 ∣ 1 + d)
    (he : 2 * P * (1 + d) = 3 * M * d) :
    let g := Nat.gcd M (2 * P)
    2 * P / g = d ∧ 3 * (M / g) = 1 + d ∧
      d % 9 = (if k % 2 = 0 then 2 else 5) := by
  obtain ⟨e,heq⟩ := hd
  have hlt : 2*P < 3*M := by
    by_contra! h
    have hh := Nat.mul_le_mul_right d h
    rw [mul_add, mul_one] at he
    omega
  let q := 3*M - 2*P
  have hq : 0 < q := Nat.sub_pos_of_lt hlt
  have hqd : q*d = 2*P := by
    dsimp [q]
    rw [Nat.sub_mul]
    rw [mul_add, mul_one] at he
    omega
  have hqe : q*e = M := by
    have ha : q*(1+d) = 3*M := by
      rw [mul_add, mul_one, hqd]
      dsimp [q]
      omega
    rw [heq, mul_left_comm] at ha
    exact Nat.mul_left_cancel (by decide : 0 < 3) ha
  have hg : Nat.gcd M (2*P) = q := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left M (2*P)) 3)
        (Nat.gcd_dvd_right M (2*P))
    · exact Nat.dvd_gcd ⟨e, hqe.symm⟩ ⟨d, hqd.symm⟩
  dsimp only
  rw [hg]
  refine ⟨?_, ?_, ?_⟩
  · exact hqd ▸ Nat.mul_div_cancel_left d hq
  · have hdiv : M/q = e := by rw [← hqe, Nat.mul_div_cancel_left e hq]
    rw [hdiv, heq]
  · have hmod : q % 3 = P % 3 := by dsimp [q]; omega
    have hprod : (q % 3 * (e % 3)) % 3 = 1 := by
      rw [← Nat.mul_mod, hqe, hM]
    rw [hmod, hP, mod_three] at hprod
    split_ifs at hprod ⊢ <;> omega

end Component1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R16_H2_R2.H1 := by
  exact Component1052.recover
