import OMAReductions.R_oeis_a239328_R1_H2_R1_H2_R1

-- Adapt the factorial sieve and count lemma of @QYshen-0521 (#204342).
-- For this interval all witness endpoints are below 140².
namespace PrimeIntervals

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

private def test (q : ℕ) : Bool :=
  if q ≤ 32 then decide q.Prime
  else if q ≤ 1024 then q.gcd (Nat.factorial 32) == 1
  else q.gcd (Nat.factorial 140) == 1

private theorem test_eq {q : ℕ} (h : q ≤ 19600) : test q = true ↔ q.Prime := by
  unfold test
  split_ifs with h₁ h₂
  · simp
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h₂
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h

private def block (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => block x i + if test (x + i) then 1 else 0

private theorem block_add (x n : ℕ) (h : x + n ≤ 19600) :
    Nat.count Nat.Prime (x + n) = Nat.count Nat.Prime x + block x n := by
  induction n with
  | zero => simp [block]
  | succ i ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega), block, add_assoc]
    simp only [test_eq (by omega : x + i ≤ 19600)]

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => decide (p < n ∧ p ≤ 19600 ∧ p*n+1+n ≤ 19600) && test p &&
      test (block (p*n+1) n) && check (n+1) ps

private theorem sound (ps : List ℕ) (a n : ℕ) (h : check a ps = true)
    (lo : a ≤ n) (hi : n < a + ps.length) :
    ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p+1)*n) - Nat.primeCounting (p*n)).Prime := by
  induction ps generalizing a with
  | nil => simp at hi; omega
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, hp', hb⟩, ht⟩, hc⟩, hs⟩ := h
    by_cases he : n = a
    · subst n
      refine ⟨p,hp,(test_eq hp').mp ht,?_⟩
      change (Nat.count Nat.Prime ((p+1)*a+1) - Nat.count Nat.Prime (p*a+1)).Prime
      rw [show (p+1)*a+1 = p*a+1+a by ring, block_add _ _ hb, Nat.add_sub_cancel_left]
      have hcount := Nat.count_le (p := Nat.Prime) (n := p*a+1+a)
      rw [block_add _ _ hb] at hcount
      exact (test_eq (by omega : block (p*a+1) a ≤ 19600)).mp hc
    · rw [List.length_cons] at hi
      exact ih (a+1) hs (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private theorem c25 : check 25 [5, 5, 5, 2, 2, 2, 11, 3, 2, 2, 3, 7, 3, 5, 5, 3, 5, 2, 23, 7] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c45 : check 45 [7, 7, 17, 13, 17, 3, 23, 13, 13, 13, 53, 17, 5, 7, 3, 2, 3, 3, 7, 3] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c65 : check 65 [2, 2, 23, 5, 2, 3, 2, 2, 2, 2, 2, 2, 3, 3, 11, 7, 3, 3, 11, 3] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c85 : check 85 [11, 3, 11, 13, 5, 13, 5, 5, 2, 19, 2, 5, 2, 7, 2, 13, 3, 3, 2, 5] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c105 : check 105 [2, 2, 2, 2, 2, 2, 3, 2, 3, 2, 5, 2, 2, 5, 5, 5, 2, 2, 7, 7] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c125 : check 125 [11, 5, 19, 13, 7, 5, 7, 17, 31, 2, 13, 13, 41, 7, 17, 13, 11, 5, 3, 11] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c145 : check 145 [2, 2, 2, 5, 13, 11, 3, 7, 3, 3, 7, 3, 3, 5, 7, 3, 5, 13, 11, 19] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c165 : check 165 [5, 11, 5, 2, 7, 2, 2, 2, 2, 2, 2, 2, 17, 13, 23, 3, 29, 3, 2, 3] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c185 : check 185 [5, 2, 5, 2, 2, 2, 11, 2, 5, 3, 2, 59, 3, 2, 5, 2, 2, 2, 5, 5] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c205 : check 205 [3, 7, 5, 3, 3, 5, 3, 3, 3, 3, 5, 7, 31, 3, 3, 3, 5, 5, 5, 7] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c225 : check 225 [5, 3, 5, 2, 5, 5, 43, 31, 5, 23, 17, 17, 5, 17, 5, 13, 5, 7, 2, 7] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c245 : check 245 [2, 7, 2, 7, 7, 2, 7, 2, 29, 17, 17, 3, 11, 67, 3, 11, 11, 11, 19, 17] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c265 : check 265 [13, 17, 19, 3, 3, 2, 2, 2, 2, 2, 3, 2, 17, 3, 2, 3, 5, 2, 2, 2] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c285 : check 285 [2, 2, 5, 5, 3, 3, 31, 43, 5, 3, 5, 2, 3, 3, 23, 17, 3, 3, 7, 5] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem c305 : check 305 [3, 5, 3, 5, 19, 7, 7, 13, 7, 7, 11, 5, 5, 2, 2, 2, 5, 13, 3, 7] = true := by decide +kernel

end PrimeIntervals

open PrimeIntervals in
theorem OMA.solution : OMA.R_oeis_a239328_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  by_cases h25 : n < 45
  · exact sound _ 25 n c25 (by omega) (by simp; omega)
  by_cases h45 : n < 65
  · exact sound _ 45 n c45 (by omega) (by simp; omega)
  by_cases h65 : n < 85
  · exact sound _ 65 n c65 (by omega) (by simp; omega)
  by_cases h85 : n < 105
  · exact sound _ 85 n c85 (by omega) (by simp; omega)
  by_cases h105 : n < 125
  · exact sound _ 105 n c105 (by omega) (by simp; omega)
  by_cases h125 : n < 145
  · exact sound _ 125 n c125 (by omega) (by simp; omega)
  by_cases h145 : n < 165
  · exact sound _ 145 n c145 (by omega) (by simp; omega)
  by_cases h165 : n < 185
  · exact sound _ 165 n c165 (by omega) (by simp; omega)
  by_cases h185 : n < 205
  · exact sound _ 185 n c185 (by omega) (by simp; omega)
  by_cases h205 : n < 225
  · exact sound _ 205 n c205 (by omega) (by simp; omega)
  by_cases h225 : n < 245
  · exact sound _ 225 n c225 (by omega) (by simp; omega)
  by_cases h245 : n < 265
  · exact sound _ 245 n c245 (by omega) (by simp; omega)
  by_cases h265 : n < 285
  · exact sound _ 265 n c265 (by omega) (by simp; omega)
  by_cases h285 : n < 305
  · exact sound _ 285 n c285 (by omega) (by simp; omega)
  exact sound _ 305 n c305 (by omega) (by simp; omega)
