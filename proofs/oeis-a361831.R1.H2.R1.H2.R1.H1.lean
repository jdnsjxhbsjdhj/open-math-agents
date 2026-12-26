import OMAReductions.R_oeis_a361831_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a361831

private lemma tail_no_zero_lt_100 {m : ℕ} (hm : m < 100) : 0 ∉ (Nat.digits 10 m).tail := by
  by_cases h10 : m < 10
  · by_cases h0 : m = 0
    · subst h0
      simp
    · rw [Nat.digits_of_lt 10 m h0 h10]
      simp
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : m ≠ 0), List.tail_cons,
      Nat.digits_of_lt 10 (m / 10) (by omega) (by omega)]
    simp
    omega

private lemma tail_no_zero_of_witness {n m w i p : ℕ} (hf : IsFirst n m)
    (hw100 : w < 100) (hp : p.Prime) (hform : w = 3 ^ i * p) (hsum : (Nat.digits 10 w).sum = n) :
    0 ∉ (Nat.digits 10 m).tail := by
  have hle : m ≤ w := by
    by_contra hgt
    exact hf.2.2 w (Nat.lt_of_not_ge hgt) ⟨i, p, hp, hform⟩ hsum
  exact tail_no_zero_lt_100 (lt_of_le_of_lt hle hw100)

theorem OMA.solution : OMA.R_oeis_a361831_R1_H2_R1_H2_R1.H1 := by
  intro n m hn2 hn18 hf
  interval_cases n
  · exact tail_no_zero_of_witness hf (w := 2) (i := 0) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 3) (i := 0) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 13) (i := 0) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 5) (i := 0) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 6) (i := 1) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 7) (i := 0) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 17) (i := 0) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 9) (i := 1) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 19) (i := 0) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 29) (i := 0) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 39) (i := 1) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 67) (i := 0) (p := 67) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 59) (i := 0) (p := 59) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 69) (i := 1) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 79) (i := 0) (p := 79) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 89) (i := 0) (p := 89) (by decide) (by norm_num) (by decide) (by decide)
  · exact tail_no_zero_of_witness hf (w := 99) (i := 2) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
