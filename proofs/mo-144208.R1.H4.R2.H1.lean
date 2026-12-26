import OMAReductions.R_mo_144208_R1_H4_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! The square of the sum of the powers is at most the sum with exponent twice as large plus one. -/

open Finset

namespace OMA.P_mo_144208_R1_H4_R2_H1

private def P (e n : ℕ) : ℕ := ∑ k ∈ range (n + 1), k ^ e

private lemma target_sum {e : ℕ} (he : 0 < e) (n : ℕ) :
    (∑ k ∈ Icc 1 n, k ^ e) = P e n := by
  unfold P
  rw [Nat.range_succ_eq_Icc_zero]
  have hs : insert 0 (Icc 1 n) = Icc 0 n := by
    ext k
    simp
    omega
  rw [← hs, sum_insert (by simp), zero_pow (by omega : e ≠ 0), zero_add]

private lemma P_succ (e n : ℕ) : P e (n + 1) = P e n + (n + 1) ^ e := by
  unfold P
  rw [sum_range_succ]

private lemma twice_linear (n : ℕ) : 2 * P 1 n = n * (n + 1) := by
  unfold P
  simpa [pow_one, mul_comm] using sum_range_id_mul_two (n + 1)

private lemma cubes (n : ℕ) : P 1 n ^ 2 = P 3 n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P_succ, P_succ, pow_one]
    have hh := congrArg (fun x : ℕ => (n + 1) * x) (twice_linear n)
    nlinarith only [ih, hh]

private lemma square_bound (e : ℕ) (he : 0 < e) (n : ℕ) :
    P e n ^ 2 ≤ P (2 * e + 1) n ∧ (1 < e → 2 ≤ n → P e n ^ 2 < P (2 * e + 1) n) := by
  induction n with
  | zero => exact ⟨by simp [P, zero_pow (by omega : e ≠ 0)], by omega⟩
  | succ n ih =>
    have hf (k : ℕ) (hk : k ∈ range (n + 1)) :
        k ^ e ≤ k * (n + 1) ^ (e - 1) := by
      calc
        k ^ e = k * k ^ (e - 1) := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
        _ ≤ k * (n + 1) ^ (e - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (mem_range.mp hk)) _)
    have hsum : P e n ≤ P 1 n * (n + 1) ^ (e - 1) := by
      simpa [P, sum_mul, pow_one] using sum_le_sum hf
    have hfac : (n + 1) ^ (e - 1) * (n + 1) = (n + 1) ^ e := by
      rw [← pow_succ, show e - 1 + 1 = e by omega]
    have hcoef : 2 * P e n ≤ n * (n + 1) ^ e := by
      calc
        2 * P e n ≤ 2 * (P 1 n * (n + 1) ^ (e - 1)) := Nat.mul_le_mul_left _ hsum
        _ = n * (n + 1) ^ e := by
          rw [← mul_assoc, twice_linear, mul_right_comm, mul_assoc, hfac]
    have hstrict (he' : 1 < e) (hn : 1 ≤ n) : 2 * P e n < n * (n + 1) ^ e := by
      have hpoint : 1 ^ e < 1 * (n + 1) ^ (e - 1) := by
        simpa using (Nat.pow_lt_pow_left (a := 1) (b := n + 1) (n := e - 1)
          (by omega) (by omega))
      have hs : P e n < P 1 n * (n + 1) ^ (e - 1) := by
        simpa [P, sum_mul, pow_one] using
          sum_lt_sum hf ⟨1, mem_range.mpr (by omega), hpoint⟩
      calc
        2 * P e n < 2 * (P 1 n * (n + 1) ^ (e - 1)) := Nat.mul_lt_mul_of_pos_left hs (by decide)
        _ = n * (n + 1) ^ e := by
          rw [← mul_assoc, twice_linear, mul_right_comm, mul_assoc, hfac]
    have hexp : (n + 1) ^ (2 * e + 1) = ((n + 1) ^ e) ^ 2 * (n + 1) := by
      rw [show 2 * e + 1 = e * 2 + 1 by omega, pow_succ, pow_mul]
    rw [P_succ, P_succ, hexp]
    constructor
    · have := Nat.mul_le_mul_right ((n + 1) ^ e) hcoef
      nlinarith only [this, ih.1]
    · intro he' hn
      have := Nat.mul_lt_mul_of_pos_right (hstrict he' (by omega))
        (pow_pos (by omega : 0 < n + 1) e)
      nlinarith only [this, ih.1]

private lemma lt_power {n e f : ℕ} (hn : 2 ≤ n) (he : 0 < e) (hef : e < f) : P e n < P f n := by
  unfold P
  refine sum_lt_sum (fun k hk => ?_) ⟨2, mem_range.mpr (by omega), ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [zero_pow he.ne', zero_pow (by omega : f ≠ 0)]
    · exact Nat.pow_le_pow_right hk' hef.le
  · exact Nat.pow_lt_pow_right (by decide) hef

private lemma square_case {a c n : ℕ} (ha : 0 < a) (hc : 2 * a < c) (hn : 2 ≤ n)
    (h : P a n ^ 2 = P c n) : a = 1 ∧ c = 3 := by
  have ha' : a = 1 := by
    by_contra hne
    have hlt := (square_bound a ha n).2 (by omega) hn
    have hle : P (2 * a + 1) n ≤ P c n := by
      rcases (show 2 * a + 1 = c ∨ 2 * a + 1 < c by omega) with heq | hlt'
      · rw [heq]
      · exact (lt_power hn (by omega) hlt').le
    omega
  subst a
  rw [cubes] at h
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases (show 3 < c ∨ c < 3 by omega) with hlt | hlt
  · exact (ne_of_lt (lt_power hn (by decide) hlt)) h
  · exact (ne_of_lt (lt_power hn (by omega) hlt)) h.symm

theorem uniqueness : OMA.R_mo_144208_R1_H4_R2.H1 := by
  intro a c n ha hc hn h
  rw [target_sum ha n, target_sum (by omega : 0 < c) n] at h
  exact square_case ha (by omega) (by omega) h

end OMA.P_mo_144208_R1_H4_R2_H1

theorem OMA.solution : OMA.R_mo_144208_R1_H4_R2.H1 :=
  OMA.P_mo_144208_R1_H4_R2_H1.uniqueness
