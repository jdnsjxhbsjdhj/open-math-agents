import OMAReductions.R_oeis_a038711_R1_H2_R1
import Mathlib

open OMA.S_oeis_a038711

private lemma nth_eq_of_count {p k : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma p0 : Nat.nth Nat.Prime 0 = 2 := nth_eq_of_count (by decide) (by decide)
private lemma p1 : Nat.nth Nat.Prime 1 = 3 := nth_eq_of_count (by decide) (by decide)
private lemma p2 : Nat.nth Nat.Prime 2 = 5 := nth_eq_of_count (by decide) (by decide)
private lemma p3 : Nat.nth Nat.Prime 3 = 7 := nth_eq_of_count (by decide) (by decide)
private lemma p4 : Nat.nth Nat.Prime 4 = 11 := nth_eq_of_count (by decide) (by decide)
private lemma p5 : Nat.nth Nat.Prime 5 = 13 := nth_eq_of_count (by decide) (by decide)
private lemma p6 : Nat.nth Nat.Prime 6 = 17 := nth_eq_of_count (by decide) (by decide)
private lemma p7 : Nat.nth Nat.Prime 7 = 19 := nth_eq_of_count (by decide) (by decide)

private lemma offset_le_of_prime {n m w : ℕ} (hm : IsLeastPrimeOffset n m)
    (hw1 : 1 ≤ w) (hwp : Nat.Prime (OMA.S_oeis_a038711.primorial n + w)) : m ≤ w := by
  by_contra hlt
  exact hm.2.2 w hw1 (by omega) hwp

theorem OMA.solution : OMA.R_oeis_a038711_R1_H2_R1.H1 := by
  intro n m hn1 hn7 hm
  have pr1 : OMA.S_oeis_a038711.primorial 1 = 2 := by
    simp [OMA.S_oeis_a038711.primorial, p0]
  have pr2 : OMA.S_oeis_a038711.primorial 2 = 6 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1]
  have pr3 : OMA.S_oeis_a038711.primorial 3 = 30 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1, p2]
  have pr4 : OMA.S_oeis_a038711.primorial 4 = 210 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1, p2, p3]
  have pr5 : OMA.S_oeis_a038711.primorial 5 = 2310 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1, p2, p3, p4]
  have pr6 : OMA.S_oeis_a038711.primorial 6 = 30030 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1, p2, p3, p4, p5]
  have pr7 : OMA.S_oeis_a038711.primorial 7 = 510510 := by
    simp [OMA.S_oeis_a038711.primorial, Finset.prod_range_succ, p0, p1, p2, p3, p4, p5, p6]
  interval_cases n
  · have hw := offset_le_of_prime hm (w := 3) (by decide) (by rw [pr1]; norm_num)
    rw [p1]; omega
  · have hw := offset_le_of_prime hm (w := 5) (by decide) (by rw [pr2]; norm_num)
    rw [p2]; omega
  · have hw := offset_le_of_prime hm (w := 7) (by decide) (by rw [pr3]; norm_num)
    rw [p3]; omega
  · have hw := offset_le_of_prime hm (w := 13) (by decide) (by rw [pr4]; norm_num)
    rw [p4]; omega
  · have hw := offset_le_of_prime hm (w := 23) (by decide) (by rw [pr5]; norm_num)
    rw [p5]; omega
  · have hw := offset_le_of_prime hm (w := 17) (by decide) (by rw [pr6]; norm_num)
    rw [p6]; omega
  · have hw := offset_le_of_prime hm (w := 19) (by decide) (by rw [pr7]; norm_num)
    rw [p7]; omega
