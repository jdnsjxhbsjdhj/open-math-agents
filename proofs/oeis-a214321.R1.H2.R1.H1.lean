import OMAReductions.R_oeis_a214321_R1_H2_R1
import Mathlib

open OMA.S_oeis_a214321

private lemma mem1 : (1 : ℕ) ∈ known := Or.inl rfl
private lemma mem2 : (2 : ℕ) ∈ known := Or.inr (Or.inl rfl)
private lemma mem3 : (3 : ℕ) ∈ known := Or.inr (Or.inr (Or.inl rfl))
private lemma mem4 : (4 : ℕ) ∈ known := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
private lemma mem5 : (5 : ℕ) ∈ known := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
private lemma mem6 : (6 : ℕ) ∈ known := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
private lemma mem7 : (7 : ℕ) ∈ known := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem OMA.solution : OMA.R_oeis_a214321_R1_H2_R1.H1 := by
  intro u v hcop _ hnot
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · have hv : v = 1 := Nat.coprime_zero_left v |>.mp hcop
      subst hv
      exact False.elim (hnot mem1)
    · exact hpos
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · have hu : u = 1 := Nat.coprime_zero_right u |>.mp hcop
      subst hu
      exact False.elim (hnot mem1)
    · exact hpos
  have hne : u ≠ v := by
    rintro rfl
    have hu : u = 1 := Nat.coprime_self u |>.mp hcop
    subst hu
    exact hnot mem2
  have h8 : 8 ≤ u + v := by
    by_contra hlt
    rcases (by omega : u + v = 2 ∨ u + v = 3 ∨ u + v = 4 ∨ u + v = 5 ∨ u + v = 6 ∨ u + v = 7) with
      h | h | h | h | h | h <;> rw [h] at hnot
    · exact hnot mem2
    · exact hnot mem3
    · exact hnot mem4
    · exact hnot mem5
    · exact hnot mem6
    · exact hnot mem7
  exact ⟨hu1, hv1, hne, h8⟩
