import OMAReductions.R_arxiv_2602_08286_R1_H2_R1_H2_R1

namespace CoprimePairs

-- Factorial sieve adapted from @QYshen-0521 (#204342).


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

private def testPair (n y : ℕ) : Bool :=
  let x := n-y
  let p := x+n*y
  let q := x^2+n*y^2
  decide (1 < x ∧ 1 < y ∧ n = x+y ∧ x.gcd y = 1 ∧
    1500 < p ∧ p ≤ 1500^2 ∧ p.gcd (Nat.factorial 1500) = 1 ∧
    32000 < q ∧ q ≤ 32000^2 ∧ q.gcd (Nat.factorial 32000) = 1)

private def checkPairs : ℕ → List ℕ → Bool
  | _, [] => true
  | n, y :: ys => testPair n y && checkPairs (n+1) ys

private def good (n : ℕ) := ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

private theorem sound (l : List ℕ) (a : ℕ) (h : checkPairs a l = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a + l.length) : good n := by
  induction l generalizing a with
  | nil => simp at hi; omega
  | cons y ys ih =>
    simp only [checkPairs, testPair, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx,hy,he,hc,hl,hu,hg,hl',hu',hg'⟩,hr⟩ := h
    by_cases e : a = n
    · subst n
      exact ⟨a-y,y,hx,hy,he,hc,(gcd_iff (by decide) hl hu).mp hg,
        (gcd_iff (by decide) hl' hu').mp hg'⟩
    · rw [List.length_cons] at hi
      exact ih (a+1) hr (by omega) (by omega)

private def pairs4197 : List ℕ := [
  2, 5, 6, 59, 21, 17, 35, 5, 42, 41, 6, 39, 73, 33, 5, 47, 39, 45, 7, 91,
  89, 53, 5, 51, 23, 7, 20, 59, 6, 93, 5, 23, 26, 59, 40, 135, 77, 9, 3, 23,
  11, 5, 44, 9, 35, 71, 7, 23, 28, 3, 9, 47, 36, 77, 23, 19, 18, 289, 34, 23,
  31, 7, 24, 13, 23, 39, 13, 51, 17, 173, 7, 23, 88, 11, 21, 67, 5, 3, 161, 63,
  5, 13, 18, 33, 110, 27, 12, 23, 2, 101, 10, 45, 26, 19, 33, 95, 7, 5, 12, 35,
  9, 17, 10, 23, 90, 31, 2, 5, 13, 43, 15, 7, 14, 93, 11, 65, 17, 35, 47, 93,
  49, 7, 69, 17, 23, 117, 13, 21, 2, 23, 11, 9, 5, 97, 135, 49, 9, 183, 7, 3,
  5, 23, 49, 41, 13, 7, 5, 23, 16, 23, 34, 3, 8, 77, 35, 117, 19, 5, 9, 151,
  10, 33, 34, 33, 5, 19, 34, 45, 11, 33, 2, 55, 30, 29, 26, 61, 30, 13, 8, 51,
  25, 17, 20, 47, 18, 41, 2, 13, 87, 55, 2, 39, 31, 9, 23, 5, 10, 63, 7, 43]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem block4197 (n : ℕ) (lo : 4197 ≤ n) (hi : n < 4397) : good n :=
  sound pairs4197 4197 (by decide +kernel) n lo hi

private def pairs4397 : List ℕ := [
  50, 17, 35, 3, 26, 51, 23, 49, 6, 63, 2, 23, 29, 179, 6, 9, 52, 5, 77, 11,
  5, 3, 23, 7, 51, 35, 9, 5, 11, 51, 6, 143, 65, 11, 26, 55, 2, 41, 19, 315,
  32, 3, 26, 23, 6, 87, 55, 15, 23, 113, 6, 75, 26, 83, 5, 19, 7, 9, 31, 23,
  14, 29, 15, 17, 28, 21, 17, 13, 11, 41, 2, 15, 101, 7, 16, 15, 34, 21, 9, 101,
  32, 135, 56, 29, 45, 11, 3, 51, 19, 15, 17, 25, 21, 27, 11, 89, 33, 11, 46, 83,
  7, 33, 26, 43, 11, 71, 44, 61, 18, 461, 6, 29, 13, 7, 3, 5, 9, 9, 8, 3,
  44, 17, 11, 9, 58, 45, 2, 31, 13, 21, 26, 75, 33, 127, 8, 59, 10, 13, 53, 73,
  17, 17, 10, 69, 23, 47, 2, 11, 7, 35, 42, 5, 16, 51, 10, 31, 17, 61, 16, 33,
  2, 3, 6, 47, 5, 51, 7, 9, 3, 53, 5, 17, 35, 9, 6, 5, 3, 63, 2, 105,
  20, 23, 3, 41, 38, 11, 20, 25, 6, 33, 70, 17, 5, 121, 5, 65, 44, 13, 12, 41]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem block4397 (n : ℕ) (lo : 4397 ≤ n) (hi : n < 4597) : good n :=
  sound pairs4397 4397 (by decide +kernel) n lo hi

private def pairs4597 : List ℕ := [
  20, 9, 16, 63, 11, 41, 14, 191, 11, 171, 24, 13, 3, 47, 26, 89, 18, 59, 3, 5,
  7, 9, 33, 29, 6, 35, 35, 5, 6, 5, 2, 107, 10, 3, 90, 77, 5, 75, 13, 25,
  24, 7, 19, 21, 55, 9, 17, 13, 18, 125, 37, 103, 3, 109, 20, 11, 34, 11, 2, 13,
  20, 173, 55, 7, 15, 55, 8, 23, 28, 41, 5, 25, 13, 51, 25, 55, 12, 13, 12, 65,
  7, 9, 3, 53, 83, 57, 22, 5, 6, 5, 9, 5, 25, 3, 6, 7, 10, 95, 13, 21,
  41, 5, 11, 41, 11, 219, 47, 55, 7, 45, 19, 7, 14, 253, 8, 11, 20, 5, 62, 23,
  5, 39, 23, 31, 33, 17, 23, 63, 2, 5, 6, 97, 10, 69, 13, 25, 5, 25, 21, 93,
  56, 29, 8, 53, 6, 45, 59, 9, 12, 85, 6, 87, 19, 7, 23, 71, 5, 11, 8, 115,
  20, 47, 5, 3, 8, 25, 5, 5, 7, 35, 22, 3, 6, 89, 18, 147, 7, 23, 2, 13,
  35, 33, 19, 11, 45, 19, 2, 21, 17, 33, 12, 23, 9, 39, 35, 9, 12, 29, 17, 3]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem block4597 (n : ℕ) (lo : 4597 ≤ n) (hi : n < 4797) : good n :=
  sound pairs4597 4597 (by decide +kernel) n lo hi

private def pairs4797 : List ℕ := [
  10, 117, 5, 13, 8, 57, 25, 3, 33, 73, 7, 27, 29, 3, 8, 31, 3, 9, 118, 15,
  2, 25, 5, 23, 20, 15, 3, 59, 7, 33, 7, 195, 9, 17, 18, 11, 73, 53, 27, 23,
  15, 225, 13, 69, 18, 79, 13, 5, 2, 3, 24, 67, 9, 9, 13, 25, 8, 55, 2, 41,
  5, 45, 59, 11, 3, 47, 20, 5, 38, 13, 10, 27, 5, 21, 5, 11, 7, 23, 59, 5,
  51, 37, 6, 33, 76, 45, 9, 23, 21, 41, 20, 9, 6, 7, 35, 41, 37, 19, 6, 61,
  25, 69, 14, 33, 48, 65, 10, 35, 26, 95, 27, 5, 9, 287, 23, 117, 2, 55, 21, 255,
  20, 25, 30, 71, 16, 15, 25, 49, 12, 65, 2, 87, 16, 3, 5, 19, 44, 51, 58, 25,
  20, 143, 3, 47, 41, 27, 24, 23, 3, 11, 7, 15, 9, 133, 53, 257, 17, 49, 6, 85,
  2, 29, 40, 13, 6, 61, 19, 3, 16, 3, 30, 205, 51, 51, 85, 7, 5, 13, 9, 5,
  2, 5, 18, 19, 5, 189, 8, 31, 12, 41, 20, 9, 91, 9, 15, 5, 18, 3, 7, 33]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem block4797 (n : ℕ) (lo : 4797 ≤ n) (hi : n < 4997) : good n :=
  sound pairs4797 4797 (by decide +kernel) n lo hi

private def pairs4997 : List ℕ := [
  20, 23, 5, 17, 76, 111, 12, 11, 17, 23, 16, 3, 18, 91, 93, 69, 28, 9, 6, 31,
  7, 27, 20, 27, 30, 7, 10, 41, 7, 3, 9, 37, 3, 27, 35, 27, 48, 29, 28, 45,
  7, 23, 8, 103, 8, 11, 35, 3, 9, 23, 12, 119, 10, 83, 3, 5, 5, 39, 7, 21,
  41, 23, 9, 27, 10, 179, 2, 385, 2, 35, 89, 23, 8, 17, 56, 5, 14, 41, 9, 361,
  6, 27, 19, 49, 68, 65, 5, 59, 38, 3, 2, 25, 11, 77, 86, 45, 3, 5, 11, 53,
  5, 3, 14, 73, 83, 21, 2, 9, 44, 5, 9, 77, 20, 59, 3, 11, 73, 11, 26, 11,
  2, 5, 23, 17, 11, 77, 8, 23, 7, 45, 20, 23, 65, 29, 5, 69, 7, 41, 23, 91,
  5, 3, 13, 7, 5, 37, 58, 21, 19, 5, 2, 7, 6, 27, 8, 9, 39, 11, 38, 165,
  37, 7, 15, 11, 8, 35, 49, 103, 26, 11, 22, 59, 13, 53, 6, 11, 8, 3, 41, 91,
  12, 149, 20, 3, 25, 21, 77, 31, 14, 63, 145, 9, 23, 7, 33, 27, 5, 45, 8, 65]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem block4997 (n : ℕ) (lo : 4997 ≤ n) (hi : n < 5197) : good n :=
  sound pairs4997 4997 (by decide +kernel) n lo hi

end CoprimePairs

open CoprimePairs in
theorem OMA.solution : OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  by_cases h4197 : n < 4397
  · exact block4197 n (by omega) h4197
  by_cases h4397 : n < 4597
  · exact block4397 n (by omega) h4397
  by_cases h4597 : n < 4797
  · exact block4597 n (by omega) h4597
  by_cases h4797 : n < 4997
  · exact block4797 n (by omega) h4797
  by_cases h4997 : n < 5197
  · exact block4997 n (by omega) h4997
  omega
