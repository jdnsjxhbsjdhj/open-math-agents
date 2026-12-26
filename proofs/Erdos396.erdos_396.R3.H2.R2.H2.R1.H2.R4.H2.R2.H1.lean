import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R2
-- Credit: @cristianuibar
-- H1 := digit-count of high base-p digits bounded by the Legendre floor-difference carry sum

open Finset

private lemma digit_implies_carry {p n r : ℕ} (hr : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

private lemma floor_diff_eq_one {p n j : ℕ} (hp : p.Prime) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdm]
      _ = _ := by ring
  have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    rw [h2n, Nat.mul_add_div hq]
  have hquot : (2 * (n % p ^ j)) / p ^ j = 1 := by
    refine Nat.div_eq_of_lt_le (by simpa using h) ?_
    have : 2 * (n % p ^ j) < 2 * p ^ j := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro n p hp
  let L := Nat.log p (2 * n)
  let S := (range L).filter fun r => p ≤ 2 * ((n / p ^ r) % p)
  let C := (Icc 1 L).filter fun j => (2 * n) / p ^ j - 2 * (n / p ^ j) = 1
  let T := ∑ j ∈ Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j))
  have h : S.card ≤ C.card := by
    refine card_le_card_of_injOn (fun r => r + 1) ?_ ?_
    · intro r hr
      have hr' := mem_filter.mp (mem_coe.mp hr)
      have hc := floor_diff_eq_one hp (digit_implies_carry hr'.2)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt (mem_range.mp hr'.1)⟩, hc⟩)
    · intro a _ b _ h
      simpa using h
  have hs : C.card ≤ T := by
    calc
      C.card = ∑ j ∈ C, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ C, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        sum_le_sum fun j hj => (mem_filter.mp hj).2.symm.le
      _ ≤ T := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  exact h.trans hs
