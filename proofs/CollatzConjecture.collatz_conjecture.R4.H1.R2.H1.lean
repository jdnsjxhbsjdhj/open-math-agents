import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R2
import Mathlib

-- Credit: @aaddbda

/-! Halving closure plus dyadic shells for `CollatzConjecture.collatz_conjecture.R4.H1.R2.H1`.

If `S (2 * n) → S n`, every even element `2 * k` of `S` below `Y` comes from an element `k` of
`S` below `Y`, so the harmonic weight `T` of `S` satisfies `T ≤ O + T / 2`, where `O` is the
weight of the odd elements. The odd weight below `2 ^ (K + 1)` is at most the normalized shell
count `B`, and the hypothesis with `8 * d` gives `8 * d * B ≤ K + 1`. The harmonic sum below
`X ≥ 2 ^ K` is `> K / 2`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1

theorem dyadic (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))).symm

theorem dyadicF (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter P, f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, f n := by
  rw [Finset.sum_filter, dyadic]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_filter]

theorem block_le (j : ℕ) : ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n ≤ 1 := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  calc ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n
      ≤ ∑ _n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / 2 ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        have h2 : ((2 : ℚ) ^ j) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        exact one_div_le_one_div_of_le hj h2
    _ = 1 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
        push_cast
        rw [mul_one_div, div_self (ne_of_gt hj)]

theorem block_gt (j : ℕ) :
    (1 : ℚ) / 2 < ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n := by
  have hne : (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).Nonempty := by
    rw [Finset.nonempty_Ico, pow_succ]
    have := @Nat.one_le_two_pow j
    omega
  calc (1 : ℚ) / 2 = ∑ _n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / 2 ^ (j + 1) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
        push_cast
        rw [mul_one_div, pow_succ, eq_div_iff (by positivity)]
        ring
    _ < ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro n hn
        have h1 := Finset.mem_Ico.mp hn
        have hpos : 0 < n := by have := @Nat.one_le_two_pow j; omega
        have hn0 : (0 : ℚ) < n := by exact_mod_cast hpos
        have h2 : (n : ℚ) < 2 ^ (j + 1) := by exact_mod_cast h1.2
        exact one_div_lt_one_div_of_lt hn0 h2

theorem fblock_le (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n ≤
      (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  calc ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n
      ≤ ∑ _n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / 2 ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        have h2 : ((2 : ℚ) ^ j) ≤ n := by
          exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        exact one_div_le_one_div_of_le hj h2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem fblock_ge (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j ≤
      2 * ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  rw [Finset.mul_sum]
  calc (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j
      = ∑ _n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / 2 ^ j := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, 2 * ((1 : ℚ) / n) := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        have hpos : 0 < n := by have := @Nat.one_le_two_pow j; omega
        have hn0 : (0 : ℚ) < n := by exact_mod_cast hpos
        have h2 : (n : ℚ) ≤ 2 * 2 ^ j := by
          have : n ≤ 2 * 2 ^ j := by have := h1.2; rw [pow_succ] at this; omega
          exact_mod_cast this
        rw [mul_one_div, div_le_div_iff₀ hj hn0]
        linarith

theorem harm_gt (K : ℕ) (hK : 1 ≤ K) :
    (K : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / n := by
  rw [dyadic]
  calc (K : ℚ) / 2 = ∑ _j ∈ Finset.range K, (1 : ℚ) / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ < ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          (fun j _ => block_gt j)

theorem halve (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n : ℕ, 1 ≤ n → P (2 * n) → P n)
    (Y : ℕ) :
    ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n ≤
      2 * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter (fun n => Odd n ∧ P n), (1 : ℚ) / n := by
  have hsplit : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => Odd n), (1 : ℚ) / n +
      ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n =
      ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hodd : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => Odd n), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter (fun n => Odd n ∧ P n), (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.2, hn.1.2⟩
    · intro _ _ _
      positivity
  have heven : ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n ≤
      (1 / 2) * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n := by
    calc ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).filter (fun n => ¬ Odd n), (1 : ℚ) / n
        ≤ ∑ n ∈ ((Finset.Ico (1 : ℕ) Y).filter P).image (fun k : ℕ => (2 * k : ℕ)), (1 : ℚ) / n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
            obtain ⟨⟨⟨h1, h2⟩, hPn⟩, hne⟩ := hn
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := by
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨k, hk⟩ := hne
              exact ⟨k, by omega⟩
            exact ⟨k, ⟨⟨by omega, by omega⟩, hP k (by omega) hPn⟩, rfl⟩
          · intro _ _ _
            positivity
      _ = ∑ k ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / ((2 * k : ℕ) : ℚ) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) hab
      _ = (1 / 2) * ∑ n ∈ (Finset.Ico (1 : ℕ) Y).filter P, (1 : ℚ) / n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          push_cast
          ring
  linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2.H1 := by
  intro S hS hB d hd
  obtain ⟨K₀, hK₀⟩ := hB (8 * d) (by omega)
  refine ⟨2 ^ (K₀ + 1), fun X hX => ?_⟩
  have hXpos : 0 < X := (pow_pos (by norm_num) _).trans_le hX
  have hlow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hup : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hKK : K₀ + 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hBK := hK₀ (Nat.log 2 X + 1) (by omega)
  push_cast at hBK
  have hO : ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter (fun m => Odd m ∧ S m), (1 : ℚ) / n ≤
      ∑ j ∈ Finset.range (Nat.log 2 X + 1),
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) := by
    calc ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter (fun m => Odd m ∧ S m), (1 : ℚ) / n
        ≤ ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ (Nat.log 2 X + 1))).filter (fun m => Odd m ∧ S m),
            (1 : ℚ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hup.le))
            (fun _ _ _ => by positivity)
      _ = _ := dyadicF _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => fblock_le _ j)
  have hT : ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter S, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by norm_num)))
      (fun _ _ _ => by positivity)
  have hhalf := halve S hS X
  have hH : ((Nat.log 2 X : ℕ) : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / n := by
    calc ((Nat.log 2 X : ℕ) : ℚ) / 2
        < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ Nat.log 2 X), (1 : ℚ) / n := harm_gt _ (by omega)
      _ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hlow)
            (fun _ _ _ => by positivity)
  have hK1 : (1 : ℚ) ≤ ((Nat.log 2 X : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
  have hd' : (0 : ℚ) ≤ d := by positivity
  have hL : ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤
      2 * ∑ j ∈ Finset.range (Nat.log 2 X + 1),
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hL hd'
  linarith

end CollatzProof
