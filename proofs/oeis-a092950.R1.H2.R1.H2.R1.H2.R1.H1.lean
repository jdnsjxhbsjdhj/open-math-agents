import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a092950

namespace EvenTimes

-- Factorial sieve from @QYshen-0521's oeis-a259764.R1.H1 (#204342).
private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

-- Only even time indices are needed for these odd starting values.
private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks =>
    let x := seqVal n (2*k)
    decide (2*k ≤ 2*(n-1) ∧ 1100 < x ∧ x ≤ 1100^2 ∧ x.gcd (Nat.factorial 1100) = 1) &&
      check (n+2) ks

private theorem sound (ks : List ℕ) (a i : ℕ) (h : check a ks = true) (hi : i < ks.length) :
    ∃ j : ℕ, j ≤ 2*(a+2*i-1) ∧ Nat.Prime (seqVal (a+2*i) j) := by
  induction ks generalizing a i with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      obtain ⟨⟨hb,hl,hu,hg⟩,_⟩ := h
      exact ⟨2*k,hb,(gcd_iff (by decide) hl hu).mp hg⟩
    | succ i =>
      rw [show a + 2*(i+1) = a+2+2*i by omega]
      exact ih (a+2) i h.2 (by simpa using hi)

private def witnesses : List ℕ :=
  [2, 5, 1, 0, 6, 1, 0, 6, 4, 2, 3, 1, 0, 2, 7, 1, 0, 1, 0, 3,
   13, 6, 2, 22, 1, 0, 49, 1, 0, 22, 8, 6, 4, 12, 8, 7, 3, 5, 7, 2,
   14, 1, 0, 24, 7, 6, 3, 19, 5, 2, 19, 1, 0, 4, 13, 5, 4, 3, 9, 13,
   2, 14, 1, 0, 3, 1, 0, 2, 19, 1, 0, 1, 0, 15, 28, 7, 5, 49, 12, 8,
   7, 4, 6, 7, 11, 3, 19, 6, 2, 31, 1, 0, 19, 4, 6, 10, 5, 3, 4, 8,
   2, 4, 1, 0, 16, 2, 18, 1, 0, 3, 1, 0, 2, 19, 1, 0, 4, 7, 14, 46,
   3, 8, 7, 2, 3, 1, 0, 2, 7, 1, 0, 19, 2, 20, 1, 0, 6, 28, 7, 3,
   4, 5, 2, 7, 1, 0, 4, 2, 9, 1, 0, 3, 10, 2, 2, 1, 0, 0, 34, 1,
   0, 4, 9, 2, 16, 1, 0, 13, 2, 57, 1, 0, 6, 22, 11, 14, 10, 11, 5, 7,
   12, 8, 10, 4, 11, 10, 6, 3, 10, 7, 2, 13, 1, 0, 22, 7, 6, 4, 9, 12,
   22, 3, 5, 7, 2, 9, 1, 0, 5, 7, 6, 3, 7, 4, 2, 7, 1, 0, 22, 6,
   2, 4, 1, 0, 16, 3, 8, 4, 2, 6, 1, 0, 9, 4, 2, 5, 1, 0, 9, 1,
   0, 5, 1, 0, 3, 10, 4, 2, 4, 1, 0, 19, 3, 2, 7, 1, 0, 1, 0, 2,
   4, 1, 0, 19, 3, 5, 4, 2, 5, 1, 0, 3, 4, 2, 2, 1, 0, 0, 22, 1,
   0, 1, 0, 0, 7, 5, 9, 4, 4, 8, 4, 3, 3, 4, 2, 2, 1, 0, 0, 1,
   0, 20, 1, 0, 6, 10, 3, 8, 25, 2, 5, 1, 0, 14, 13, 3, 5, 16, 2, 3,
   1, 0, 2, 10, 1, 0, 10, 12, 2, 46, 1, 0, 7, 4, 21, 13, 9, 3, 55, 6,
   2, 19, 1, 0, 16, 5, 3, 28, 12, 2, 4, 1, 0, 7, 3, 14, 13, 2, 15, 1,
   0, 14, 13, 5, 11, 19, 5, 21, 4, 8, 12, 4, 3, 9, 31, 2, 15, 1, 0, 18,
   1, 0, 8, 22, 6, 9, 10, 11, 12, 13, 5, 14, 10, 10, 8, 4, 9, 6, 7, 3,
   11, 28, 2, 5, 1, 0, 9, 16, 4, 6, 46, 5, 3, 7, 11, 2, 4, 1, 0, 7,
   3, 9, 13, 2, 3, 1, 0, 2, 25, 1, 0, 4, 5, 5, 16, 3, 5, 4, 2, 6,
   1, 0, 3, 4, 2, 2, 1, 0, 0, 16, 1, 0, 1, 0, 3, 46, 4, 2, 7, 1,
   0, 4, 10, 2, 13, 1, 0, 19, 2, 3, 1, 0, 2, 34, 1, 0, 4, 1, 0, 1,
   0, 5, 25, 2, 11, 1, 0, 8, 10, 7, 3, 58, 6, 2, 13, 1, 0, 10, 5, 11]

set_option maxHeartbeats 4000000 in
private theorem verified : witnesses.length = 500 ∧ check 1048577 witnesses = true := by
  decide +kernel

end EvenTimes

open EvenTimes in
theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro n lo hi ⟨m, rfl⟩
  let i := m - 524288
  rw [show 2*m + 1 = 1048577 + 2*i by unfold i; omega]
  exact sound witnesses 1048577 i verified.2 (by rw [verified.1]; unfold i; omega)
