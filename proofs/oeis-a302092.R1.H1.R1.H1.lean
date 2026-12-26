import OMAReductions.R_oeis_a302092_R1_H1_R1

/-!
Prove `OMA.R_oeis_a302092_R1_H1_R1.H1`:
since `reverseDigits b ≥ 1` for `b > 0` and `Nat.bell` is monotone with `Nat.bell 7 = 877 > 300`,
any `n` with `a n ≤ 300` satisfies `n ≤ 6`; checking `n = 0..6` leaves only `a 2 = 4` and `a 3 = 25`.
-/

namespace OMA.P_oeis_a302092_R1_H1_R1_H1

open OMA.S_oeis_a302092

private lemma iic_eq_range (k : ℕ) : Finset.Iic k = Finset.range (k + 1) := by
  ext x
  simp

private lemma bell_le_succ (n : ℕ) : Nat.bell n ≤ Nat.bell (n + 1) := by
  rw [Nat.bell_succ]
  calc Nat.bell n
      = n.choose 0 * (n - 0).bell := by simp
    _ ≤ ∑ i ∈ Finset.Iic n, n.choose i * (n - i).bell :=
        Finset.single_le_sum (f := fun i => n.choose i * (n - i).bell)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))

private lemma bell_mono {m n : ℕ} (h : m ≤ n) : Nat.bell m ≤ Nat.bell n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (bell_le_succ _)

private lemma bell_pos (n : ℕ) : 0 < Nat.bell n := by
  have h := bell_mono (Nat.zero_le n)
  rw [Nat.bell_zero] at h
  omega

private lemma bell_three : Nat.bell 3 = 5 := OMA.R_oeis_a302092_R1.bell_three

private lemma bell_four : Nat.bell 4 = 15 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.bell_succ, iic_eq_range]
  norm_num [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell_three]

private lemma bell_five : Nat.bell 5 = 52 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Nat.bell_succ, iic_eq_range]
  norm_num [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell_three, bell_four]
  decide

private lemma bell_six : Nat.bell 6 = 203 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, Nat.bell_succ, iic_eq_range]
  norm_num [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell_three, bell_four,
    bell_five]
  decide

private lemma bell_seven : Nat.bell 7 = 877 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, Nat.bell_succ, iic_eq_range]
  norm_num [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell_three, bell_four,
    bell_five, bell_six]
  decide

private lemma reverseDigits_pos {b : ℕ} (hb : 0 < b) : 0 < reverseDigits b := by
  unfold reverseDigits
  have hne : Nat.digits 10 b ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  have hlast : (Nat.digits 10 b).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hb.ne'
  match h : (Nat.digits 10 b).reverse with
  | [] =>
    have := congrArg List.length h
    simp [List.length_eq_zero_iff, hne] at this
  | d :: ds =>
    have hd : d = (Nat.digits 10 b).getLast hne := by
      have hh := congrArg List.head? h
      simp only [List.head?_reverse, List.head?_cons, List.getLast?_eq_some_getLast hne] at hh
      exact (Option.some.inj hh).symm
    rw [Nat.ofDigits_cons]
    omega

private lemma a_ge_bell (n : ℕ) : Nat.bell n ≤ a n := by
  unfold a
  have hpos : 1 ≤ reverseDigits n.bell := reverseDigits_pos (bell_pos n)
  calc Nat.bell n = Nat.bell n * 1 := (Nat.mul_one _).symm
    _ ≤ Nat.bell n * reverseDigits n.bell := Nat.mul_le_mul_left _ hpos

end OMA.P_oeis_a302092_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a302092_R1_H1_R1.H1 := by
  intro x hx ⟨⟨n, hn⟩, hsemi⟩
  have hle6 : n ≤ 6 := by
    by_contra h
    push Not at h
    have hb : 877 ≤ Nat.bell n := by
      rw [← OMA.P_oeis_a302092_R1_H1_R1_H1.bell_seven]
      exact OMA.P_oeis_a302092_R1_H1_R1_H1.bell_mono h
    have ha : Nat.bell n ≤ x := hn ▸ OMA.P_oeis_a302092_R1_H1_R1_H1.a_ge_bell n
    omega
  interval_cases n
  · have hx1 : x = 1 := by
      rw [← hn]
      simp [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits, Nat.bell_zero]
    rw [hx1] at hsemi
    simp [OMA.S_oeis_a302092.IsSemiprime] at hsemi
  · have hx1 : x = 1 := by
      rw [← hn]
      simp [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits, Nat.bell_one]
    rw [hx1] at hsemi
    simp [OMA.S_oeis_a302092.IsSemiprime] at hsemi
  · left
    rw [← hn]
    simp [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits, Nat.bell_two]
  · right
    rw [← hn]
    simp [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits,
      OMA.P_oeis_a302092_R1_H1_R1_H1.bell_three]
  · exfalso
    have hx4 : x = 765 := by
      rw [← hn]
      norm_num [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits,
        OMA.P_oeis_a302092_R1_H1_R1_H1.bell_four]
      decide
    omega
  · exfalso
    have hx5 : x = 1300 := by
      rw [← hn]
      norm_num [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits,
        OMA.P_oeis_a302092_R1_H1_R1_H1.bell_five]
      decide
    omega
  · exfalso
    have hx6 : x = 61306 := by
      rw [← hn]
      norm_num [OMA.S_oeis_a302092.a, OMA.S_oeis_a302092.reverseDigits,
        OMA.P_oeis_a302092_R1_H1_R1_H1.bell_six]
      decide
    omega
