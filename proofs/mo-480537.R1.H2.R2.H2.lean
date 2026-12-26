import OMAReductions.R_mo_480537_R1_H2_R2

/-!
# Exact modular hit test for the large-square tail

An integer interval (a,b] of length at most q contains at most the last
multiple of q up to b. It contains that multiple exactly when b modulo q
is strictly smaller than the interval length.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.last_multiple_card {a b q : ℕ} (hq : 0 < q) (hlen : b - a ≤ q) :
    ((Ioc a b).filter (fun n => q ∣ n)).card =
      if b % q < b - a then 1 else 0 := by
  have he := Nat.mod_add_div b q
  have mem (n : ℕ) : n ∈ (Ioc a b).filter (fun n => q ∣ n) ↔
      n = q * (b / q) ∧ b % q < b - a := by
    rw [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hlo, hup⟩, m, rfl⟩
      have hle : m ≤ b / q := (Nat.le_div_iff_mul_le hq).mpr (by rwa [Nat.mul_comm])
      have hm : m = b / q := by
        by_contra! hh
        have hs := Nat.mul_le_mul_left q (show m + 1 ≤ b / q by omega)
        rw [Nat.mul_succ] at hs
        omega
      subst m
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h⟩
      exact ⟨by omega, dvd_mul_right _ _⟩
  split_ifs with h
  · have hs : (Ioc a b).filter (fun n => q ∣ n) = {q * (b / q)} := by
      ext n
      simp only [mem n, h, and_true, mem_singleton]
    rw [hs, card_singleton]
  · have hs : (Ioc a b).filter (fun n => q ∣ n) = ∅ := by
      ext n
      simp [mem n, h]
    rw [hs, card_empty]

theorem OMA.solution : OMA.R_mo_480537_R1_H2_R2.H2 := by
  intro θ x y ht ht1 hy hyx
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hlo := (mem_Ioc.mp hd).1
  have hroot : Real.sqrt y < (d : ℝ) := by
    apply lt_of_le_of_lt _ (Nat.lt_of_floor_lt hlo)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hs : y < (d : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ y by linarith), Real.sqrt_nonneg y]
  have hq : 0 < d ^ 2 := by
    have hz : 0 < d := by exact_mod_cast (Real.sqrt_nonneg y).trans_lt hroot
    positivity
  have hlen : ⌊x⌋₊ - ⌊x - y⌋₊ ≤ d ^ 2 := by
    have hb := Nat.floor_le (show 0 ≤ x by linarith)
    have ha := Nat.lt_floor_add_one (x - y)
    have hh : (⌊x⌋₊ : ℝ) < (⌊x - y⌋₊ : ℝ) + (d : ℝ)^2 + 1 := by linarith
    have : ⌊x⌋₊ < ⌊x - y⌋₊ + d^2 + 1 := by exact_mod_cast hh
    omega
  rw [OMA.last_multiple_card hq hlen]
  split_ifs <;> simp

