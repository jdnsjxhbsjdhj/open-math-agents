import OMAReductions.R_oeis_a241601_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a241601.R1.H3.R1.H2.R1 at B = 17; witness n = 18, A246006 18 = 43867 prime. -/

namespace OMA.R_oeis_a241601_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a241601

private lemma bernoulli_rec (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), ((n.choose (n - k) : ℚ) / (n - k + 1 : ℕ)) * bernoulli k) = 0 := by
  have h := bernoulli_spec' n
  rw [if_neg hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((a + b).choose b : ℚ) / (b + 1) * bernoulli a)] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hadd : k + (n - k) = n := by omega
  rw [hadd]; push_cast; rfl

private lemma bernoulli_odd_zero (n : ℕ) (ho : Odd n) (h1 : 1 < n) : bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd ho h1

private lemma bernoulli_4 : bernoulli 4 = -1 / 30 := by
  have h := bernoulli_rec 4 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_6 : bernoulli 6 = 1 / 42 := by
  have h := bernoulli_rec 6 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_8 : bernoulli 8 = -1 / 30 := by
  have h := bernoulli_rec 8 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_10 : bernoulli 10 = 5 / 66 := by
  have h := bernoulli_rec 10 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7,
    bernoulli_8, h9] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_12 : bernoulli 12 = -691 / 2730 := by
  have h := bernoulli_rec 12 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_zero 11 ⟨5, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7,
    bernoulli_8, h9, bernoulli_10, h11] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_14 : bernoulli 14 = 7 / 6 := by
  have h := bernoulli_rec 14 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_zero 11 ⟨5, rfl⟩ (by norm_num)
  have h13 : bernoulli 13 = 0 := bernoulli_odd_zero 13 ⟨6, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7, bernoulli_8, h9, bernoulli_10, h11, bernoulli_12, h13] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_16 : bernoulli 16 = -3617 / 510 := by
  have h := bernoulli_rec 16 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_zero 11 ⟨5, rfl⟩ (by norm_num)
  have h13 : bernoulli 13 = 0 := bernoulli_odd_zero 13 ⟨6, rfl⟩ (by norm_num)
  have h15 : bernoulli 15 = 0 := bernoulli_odd_zero 15 ⟨7, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7, bernoulli_8, h9, bernoulli_10, h11, bernoulli_12, h13, bernoulli_14, h15] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_18 : bernoulli 18 = 43867 / 798 := by
  have h := bernoulli_rec 18 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_zero 11 ⟨5, rfl⟩ (by norm_num)
  have h13 : bernoulli 13 = 0 := bernoulli_odd_zero 13 ⟨6, rfl⟩ (by norm_num)
  have h15 : bernoulli 15 = 0 := bernoulli_odd_zero 15 ⟨7, rfl⟩ (by norm_num)
  have h17 : bernoulli 17 = 0 := bernoulli_odd_zero 17 ⟨8, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7, bernoulli_8, h9, bernoulli_10, h11, bernoulli_12, h13, bernoulli_14, h15, bernoulli_16, h17] at h
  norm_num [Nat.choose] at h
  linarith

def H1 : Prop := ∀ B : ℕ, 15 < B → B ≤ 17 → ∃ n > B, ∃! p : ℕ, p.Prime ∧ n + 2 ≤ p ∧ p ∣ A246006 n

def H2 : Prop := ∀ B : ℕ, 17 < B → ∃ n > B, ∃! p : ℕ, p.Prime ∧ n + 2 ≤ p ∧ p ∣ A246006 n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨18, by omega, 43867, ?_, ?_⟩
  ·
    have hA : A246006 18 = 43867 := by
      unfold A246006
      rw [if_pos (by decide : Even 18), bernoulli_18]
      norm_num
    rw [hA]
    exact ⟨by norm_num, by norm_num, dvd_rfl⟩
  · rintro p ⟨hp, _, hdvd⟩
    have hA : A246006 18 = 43867 := by
      unfold A246006
      rw [if_pos (by decide : Even 18), bernoulli_18]
      norm_num
    rw [hA] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd

theorem main : H1 → H2 → OMA.R_oeis_a241601_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 17
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a241601_R1_H3_R1_H2_R1_H2_R1
