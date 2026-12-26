import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2
import Mathlib

/-!
Bounded verification of the fourteen residue classes modulo 162 up to 200000.
Each kernel block checks 64 consecutive exponents in a residue class using
rolling multiplication modulo 3 ^ 29.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powTwoMod m fuel (n / 2)
    (t * t * (if n % 2 = 0 then 1 else 2)) % m

theorem powTwoMod_eq (m fuel n : ℕ) (h : n < 2 ^ fuel) :
    powTwoMod m fuel n = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powTwoMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powTwoMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else 2) = (2 : ℕ) ^ (n % 2) := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh <;> simp [hh]
    rw [hbit]
    calc
      _ = (2 ^ (n / 2) * 2 ^ (n / 2) * 2 ^ (n % 2)) % m :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)
      _ = 2 ^ n % m := by rw [← pow_add, ← pow_add]; congr 2; omega

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def modulus : ℕ := 3 ^ 29

private def factor : ℕ := 2 ^ 162 % modulus

private def stop : ℕ := 200000

private def checkRun : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, n, x =>
    (decide (n ≤ 8) || decide (stop < n) || hasTwo 29 x) &&
      checkRun count (n + 162) ((x * factor) % modulus)

private theorem checkRunSound (count n x j : ℕ) (hx : x = 2 ^ n % modulus)
    (h : checkRun count n x = true) (hj : j < count)
    (h8 : 8 < n + 162 * j) (hn : n + 162 * j ≤ stop) :
    2 ∈ Nat.digits 3 (2 ^ (n + 162 * j)) := by
  induction count generalizing n x j with
  | zero => omega
  | succ count ih =>
    rw [checkRun, Bool.and_eq_true] at h
    rcases j with _ | j
    · simp only [mul_zero, add_zero] at h8 hn ⊢
      have hd : hasTwo 29 x = true := by
        simpa only [decide_eq_false_iff_not.mpr (by omega : ¬ n ≤ 8),
          decide_eq_false_iff_not.mpr (by omega : ¬ stop < n),
          Bool.false_or] using h.1
      obtain ⟨i, hi, hd⟩ := hasTwoSound _ _ hd
      apply digitTwo (i := i)
      rw [digitModPow _ 29 _ hi]
      exact hx ▸ hd
    · have he : n + 162 * j.succ = n + 162 + 162 * j := by omega
      rw [he] at h8 hn ⊢
      have hh : x * factor % modulus = 2 ^ (n + 162) % modulus := by
        rw [hx, factor, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      exact ih _ _ _ hh h.2 (by omega) h8 hn

private def blockStart (r b : ℕ) : ℕ := 162 * (64 * b) + r

private def block (r b : ℕ) : Prop :=
  checkRun 64 (blockStart r b) (powTwoMod modulus 18 (blockStart r b)) = true

private theorem block2_0 : block 2 0 := by
  unfold block
  decide +kernel

private theorem block2_1 : block 2 1 := by
  unfold block
  decide +kernel

private theorem block2_2 : block 2 2 := by
  unfold block
  decide +kernel

private theorem block2_3 : block 2 3 := by
  unfold block
  decide +kernel

private theorem block2_4 : block 2 4 := by
  unfold block
  decide +kernel

private theorem block2_5 : block 2 5 := by
  unfold block
  decide +kernel

private theorem block2_6 : block 2 6 := by
  unfold block
  decide +kernel

private theorem block2_7 : block 2 7 := by
  unfold block
  decide +kernel

private theorem block2_8 : block 2 8 := by
  unfold block
  decide +kernel

private theorem block2_9 : block 2 9 := by
  unfold block
  decide +kernel

private theorem block2_10 : block 2 10 := by
  unfold block
  decide +kernel

private theorem block2_11 : block 2 11 := by
  unfold block
  decide +kernel

private theorem block2_12 : block 2 12 := by
  unfold block
  decide +kernel

private theorem block2_13 : block 2 13 := by
  unfold block
  decide +kernel

private theorem block2_14 : block 2 14 := by
  unfold block
  decide +kernel

private theorem block2_15 : block 2 15 := by
  unfold block
  decide +kernel

private theorem block2_16 : block 2 16 := by
  unfold block
  decide +kernel

private theorem block2_17 : block 2 17 := by
  unfold block
  decide +kernel

private theorem block2_18 : block 2 18 := by
  unfold block
  decide +kernel

private theorem block2_19 : block 2 19 := by
  unfold block
  decide +kernel

private theorem row2 (b : ℕ) (hb : b < 20) : block 2 b := by
  interval_cases b
  · exact block2_0
  · exact block2_1
  · exact block2_2
  · exact block2_3
  · exact block2_4
  · exact block2_5
  · exact block2_6
  · exact block2_7
  · exact block2_8
  · exact block2_9
  · exact block2_10
  · exact block2_11
  · exact block2_12
  · exact block2_13
  · exact block2_14
  · exact block2_15
  · exact block2_16
  · exact block2_17
  · exact block2_18
  · exact block2_19

private theorem block8_0 : block 8 0 := by
  unfold block
  decide +kernel

private theorem block8_1 : block 8 1 := by
  unfold block
  decide +kernel

private theorem block8_2 : block 8 2 := by
  unfold block
  decide +kernel

private theorem block8_3 : block 8 3 := by
  unfold block
  decide +kernel

private theorem block8_4 : block 8 4 := by
  unfold block
  decide +kernel

private theorem block8_5 : block 8 5 := by
  unfold block
  decide +kernel

private theorem block8_6 : block 8 6 := by
  unfold block
  decide +kernel

private theorem block8_7 : block 8 7 := by
  unfold block
  decide +kernel

private theorem block8_8 : block 8 8 := by
  unfold block
  decide +kernel

private theorem block8_9 : block 8 9 := by
  unfold block
  decide +kernel

private theorem block8_10 : block 8 10 := by
  unfold block
  decide +kernel

private theorem block8_11 : block 8 11 := by
  unfold block
  decide +kernel

private theorem block8_12 : block 8 12 := by
  unfold block
  decide +kernel

private theorem block8_13 : block 8 13 := by
  unfold block
  decide +kernel

private theorem block8_14 : block 8 14 := by
  unfold block
  decide +kernel

private theorem block8_15 : block 8 15 := by
  unfold block
  decide +kernel

private theorem block8_16 : block 8 16 := by
  unfold block
  decide +kernel

private theorem block8_17 : block 8 17 := by
  unfold block
  decide +kernel

private theorem block8_18 : block 8 18 := by
  unfold block
  decide +kernel

private theorem block8_19 : block 8 19 := by
  unfold block
  decide +kernel

private theorem row8 (b : ℕ) (hb : b < 20) : block 8 b := by
  interval_cases b
  · exact block8_0
  · exact block8_1
  · exact block8_2
  · exact block8_3
  · exact block8_4
  · exact block8_5
  · exact block8_6
  · exact block8_7
  · exact block8_8
  · exact block8_9
  · exact block8_10
  · exact block8_11
  · exact block8_12
  · exact block8_13
  · exact block8_14
  · exact block8_15
  · exact block8_16
  · exact block8_17
  · exact block8_18
  · exact block8_19

private theorem block20_0 : block 20 0 := by
  unfold block
  decide +kernel

private theorem block20_1 : block 20 1 := by
  unfold block
  decide +kernel

private theorem block20_2 : block 20 2 := by
  unfold block
  decide +kernel

private theorem block20_3 : block 20 3 := by
  unfold block
  decide +kernel

private theorem block20_4 : block 20 4 := by
  unfold block
  decide +kernel

private theorem block20_5 : block 20 5 := by
  unfold block
  decide +kernel

private theorem block20_6 : block 20 6 := by
  unfold block
  decide +kernel

private theorem block20_7 : block 20 7 := by
  unfold block
  decide +kernel

private theorem block20_8 : block 20 8 := by
  unfold block
  decide +kernel

private theorem block20_9 : block 20 9 := by
  unfold block
  decide +kernel

private theorem block20_10 : block 20 10 := by
  unfold block
  decide +kernel

private theorem block20_11 : block 20 11 := by
  unfold block
  decide +kernel

private theorem block20_12 : block 20 12 := by
  unfold block
  decide +kernel

private theorem block20_13 : block 20 13 := by
  unfold block
  decide +kernel

private theorem block20_14 : block 20 14 := by
  unfold block
  decide +kernel

private theorem block20_15 : block 20 15 := by
  unfold block
  decide +kernel

private theorem block20_16 : block 20 16 := by
  unfold block
  decide +kernel

private theorem block20_17 : block 20 17 := by
  unfold block
  decide +kernel

private theorem block20_18 : block 20 18 := by
  unfold block
  decide +kernel

private theorem block20_19 : block 20 19 := by
  unfold block
  decide +kernel

private theorem row20 (b : ℕ) (hb : b < 20) : block 20 b := by
  interval_cases b
  · exact block20_0
  · exact block20_1
  · exact block20_2
  · exact block20_3
  · exact block20_4
  · exact block20_5
  · exact block20_6
  · exact block20_7
  · exact block20_8
  · exact block20_9
  · exact block20_10
  · exact block20_11
  · exact block20_12
  · exact block20_13
  · exact block20_14
  · exact block20_15
  · exact block20_16
  · exact block20_17
  · exact block20_18
  · exact block20_19

private theorem block24_0 : block 24 0 := by
  unfold block
  decide +kernel

private theorem block24_1 : block 24 1 := by
  unfold block
  decide +kernel

private theorem block24_2 : block 24 2 := by
  unfold block
  decide +kernel

private theorem block24_3 : block 24 3 := by
  unfold block
  decide +kernel

private theorem block24_4 : block 24 4 := by
  unfold block
  decide +kernel

private theorem block24_5 : block 24 5 := by
  unfold block
  decide +kernel

private theorem block24_6 : block 24 6 := by
  unfold block
  decide +kernel

private theorem block24_7 : block 24 7 := by
  unfold block
  decide +kernel

private theorem block24_8 : block 24 8 := by
  unfold block
  decide +kernel

private theorem block24_9 : block 24 9 := by
  unfold block
  decide +kernel

private theorem block24_10 : block 24 10 := by
  unfold block
  decide +kernel

private theorem block24_11 : block 24 11 := by
  unfold block
  decide +kernel

private theorem block24_12 : block 24 12 := by
  unfold block
  decide +kernel

private theorem block24_13 : block 24 13 := by
  unfold block
  decide +kernel

private theorem block24_14 : block 24 14 := by
  unfold block
  decide +kernel

private theorem block24_15 : block 24 15 := by
  unfold block
  decide +kernel

private theorem block24_16 : block 24 16 := by
  unfold block
  decide +kernel

private theorem block24_17 : block 24 17 := by
  unfold block
  decide +kernel

private theorem block24_18 : block 24 18 := by
  unfold block
  decide +kernel

private theorem block24_19 : block 24 19 := by
  unfold block
  decide +kernel

private theorem row24 (b : ℕ) (hb : b < 20) : block 24 b := by
  interval_cases b
  · exact block24_0
  · exact block24_1
  · exact block24_2
  · exact block24_3
  · exact block24_4
  · exact block24_5
  · exact block24_6
  · exact block24_7
  · exact block24_8
  · exact block24_9
  · exact block24_10
  · exact block24_11
  · exact block24_12
  · exact block24_13
  · exact block24_14
  · exact block24_15
  · exact block24_16
  · exact block24_17
  · exact block24_18
  · exact block24_19

private theorem block26_0 : block 26 0 := by
  unfold block
  decide +kernel

private theorem block26_1 : block 26 1 := by
  unfold block
  decide +kernel

private theorem block26_2 : block 26 2 := by
  unfold block
  decide +kernel

private theorem block26_3 : block 26 3 := by
  unfold block
  decide +kernel

private theorem block26_4 : block 26 4 := by
  unfold block
  decide +kernel

private theorem block26_5 : block 26 5 := by
  unfold block
  decide +kernel

private theorem block26_6 : block 26 6 := by
  unfold block
  decide +kernel

private theorem block26_7 : block 26 7 := by
  unfold block
  decide +kernel

private theorem block26_8 : block 26 8 := by
  unfold block
  decide +kernel

private theorem block26_9 : block 26 9 := by
  unfold block
  decide +kernel

private theorem block26_10 : block 26 10 := by
  unfold block
  decide +kernel

private theorem block26_11 : block 26 11 := by
  unfold block
  decide +kernel

private theorem block26_12 : block 26 12 := by
  unfold block
  decide +kernel

private theorem block26_13 : block 26 13 := by
  unfold block
  decide +kernel

private theorem block26_14 : block 26 14 := by
  unfold block
  decide +kernel

private theorem block26_15 : block 26 15 := by
  unfold block
  decide +kernel

private theorem block26_16 : block 26 16 := by
  unfold block
  decide +kernel

private theorem block26_17 : block 26 17 := by
  unfold block
  decide +kernel

private theorem block26_18 : block 26 18 := by
  unfold block
  decide +kernel

private theorem block26_19 : block 26 19 := by
  unfold block
  decide +kernel

private theorem row26 (b : ℕ) (hb : b < 20) : block 26 b := by
  interval_cases b
  · exact block26_0
  · exact block26_1
  · exact block26_2
  · exact block26_3
  · exact block26_4
  · exact block26_5
  · exact block26_6
  · exact block26_7
  · exact block26_8
  · exact block26_9
  · exact block26_10
  · exact block26_11
  · exact block26_12
  · exact block26_13
  · exact block26_14
  · exact block26_15
  · exact block26_16
  · exact block26_17
  · exact block26_18
  · exact block26_19

private theorem block56_0 : block 56 0 := by
  unfold block
  decide +kernel

private theorem block56_1 : block 56 1 := by
  unfold block
  decide +kernel

private theorem block56_2 : block 56 2 := by
  unfold block
  decide +kernel

private theorem block56_3 : block 56 3 := by
  unfold block
  decide +kernel

private theorem block56_4 : block 56 4 := by
  unfold block
  decide +kernel

private theorem block56_5 : block 56 5 := by
  unfold block
  decide +kernel

private theorem block56_6 : block 56 6 := by
  unfold block
  decide +kernel

private theorem block56_7 : block 56 7 := by
  unfold block
  decide +kernel

private theorem block56_8 : block 56 8 := by
  unfold block
  decide +kernel

private theorem block56_9 : block 56 9 := by
  unfold block
  decide +kernel

private theorem block56_10 : block 56 10 := by
  unfold block
  decide +kernel

private theorem block56_11 : block 56 11 := by
  unfold block
  decide +kernel

private theorem block56_12 : block 56 12 := by
  unfold block
  decide +kernel

private theorem block56_13 : block 56 13 := by
  unfold block
  decide +kernel

private theorem block56_14 : block 56 14 := by
  unfold block
  decide +kernel

private theorem block56_15 : block 56 15 := by
  unfold block
  decide +kernel

private theorem block56_16 : block 56 16 := by
  unfold block
  decide +kernel

private theorem block56_17 : block 56 17 := by
  unfold block
  decide +kernel

private theorem block56_18 : block 56 18 := by
  unfold block
  decide +kernel

private theorem block56_19 : block 56 19 := by
  unfold block
  decide +kernel

private theorem row56 (b : ℕ) (hb : b < 20) : block 56 b := by
  interval_cases b
  · exact block56_0
  · exact block56_1
  · exact block56_2
  · exact block56_3
  · exact block56_4
  · exact block56_5
  · exact block56_6
  · exact block56_7
  · exact block56_8
  · exact block56_9
  · exact block56_10
  · exact block56_11
  · exact block56_12
  · exact block56_13
  · exact block56_14
  · exact block56_15
  · exact block56_16
  · exact block56_17
  · exact block56_18
  · exact block56_19

private theorem block62_0 : block 62 0 := by
  unfold block
  decide +kernel

private theorem block62_1 : block 62 1 := by
  unfold block
  decide +kernel

private theorem block62_2 : block 62 2 := by
  unfold block
  decide +kernel

private theorem block62_3 : block 62 3 := by
  unfold block
  decide +kernel

private theorem block62_4 : block 62 4 := by
  unfold block
  decide +kernel

private theorem block62_5 : block 62 5 := by
  unfold block
  decide +kernel

private theorem block62_6 : block 62 6 := by
  unfold block
  decide +kernel

private theorem block62_7 : block 62 7 := by
  unfold block
  decide +kernel

private theorem block62_8 : block 62 8 := by
  unfold block
  decide +kernel

private theorem block62_9 : block 62 9 := by
  unfold block
  decide +kernel

private theorem block62_10 : block 62 10 := by
  unfold block
  decide +kernel

private theorem block62_11 : block 62 11 := by
  unfold block
  decide +kernel

private theorem block62_12 : block 62 12 := by
  unfold block
  decide +kernel

private theorem block62_13 : block 62 13 := by
  unfold block
  decide +kernel

private theorem block62_14 : block 62 14 := by
  unfold block
  decide +kernel

private theorem block62_15 : block 62 15 := by
  unfold block
  decide +kernel

private theorem block62_16 : block 62 16 := by
  unfold block
  decide +kernel

private theorem block62_17 : block 62 17 := by
  unfold block
  decide +kernel

private theorem block62_18 : block 62 18 := by
  unfold block
  decide +kernel

private theorem block62_19 : block 62 19 := by
  unfold block
  decide +kernel

private theorem row62 (b : ℕ) (hb : b < 20) : block 62 b := by
  interval_cases b
  · exact block62_0
  · exact block62_1
  · exact block62_2
  · exact block62_3
  · exact block62_4
  · exact block62_5
  · exact block62_6
  · exact block62_7
  · exact block62_8
  · exact block62_9
  · exact block62_10
  · exact block62_11
  · exact block62_12
  · exact block62_13
  · exact block62_14
  · exact block62_15
  · exact block62_16
  · exact block62_17
  · exact block62_18
  · exact block62_19

private theorem block72_0 : block 72 0 := by
  unfold block
  decide +kernel

private theorem block72_1 : block 72 1 := by
  unfold block
  decide +kernel

private theorem block72_2 : block 72 2 := by
  unfold block
  decide +kernel

private theorem block72_3 : block 72 3 := by
  unfold block
  decide +kernel

private theorem block72_4 : block 72 4 := by
  unfold block
  decide +kernel

private theorem block72_5 : block 72 5 := by
  unfold block
  decide +kernel

private theorem block72_6 : block 72 6 := by
  unfold block
  decide +kernel

private theorem block72_7 : block 72 7 := by
  unfold block
  decide +kernel

private theorem block72_8 : block 72 8 := by
  unfold block
  decide +kernel

private theorem block72_9 : block 72 9 := by
  unfold block
  decide +kernel

private theorem block72_10 : block 72 10 := by
  unfold block
  decide +kernel

private theorem block72_11 : block 72 11 := by
  unfold block
  decide +kernel

private theorem block72_12 : block 72 12 := by
  unfold block
  decide +kernel

private theorem block72_13 : block 72 13 := by
  unfold block
  decide +kernel

private theorem block72_14 : block 72 14 := by
  unfold block
  decide +kernel

private theorem block72_15 : block 72 15 := by
  unfold block
  decide +kernel

private theorem block72_16 : block 72 16 := by
  unfold block
  decide +kernel

private theorem block72_17 : block 72 17 := by
  unfold block
  decide +kernel

private theorem block72_18 : block 72 18 := by
  unfold block
  decide +kernel

private theorem block72_19 : block 72 19 := by
  unfold block
  decide +kernel

private theorem row72 (b : ℕ) (hb : b < 20) : block 72 b := by
  interval_cases b
  · exact block72_0
  · exact block72_1
  · exact block72_2
  · exact block72_3
  · exact block72_4
  · exact block72_5
  · exact block72_6
  · exact block72_7
  · exact block72_8
  · exact block72_9
  · exact block72_10
  · exact block72_11
  · exact block72_12
  · exact block72_13
  · exact block72_14
  · exact block72_15
  · exact block72_16
  · exact block72_17
  · exact block72_18
  · exact block72_19

private theorem block74_0 : block 74 0 := by
  unfold block
  decide +kernel

private theorem block74_1 : block 74 1 := by
  unfold block
  decide +kernel

private theorem block74_2 : block 74 2 := by
  unfold block
  decide +kernel

private theorem block74_3 : block 74 3 := by
  unfold block
  decide +kernel

private theorem block74_4 : block 74 4 := by
  unfold block
  decide +kernel

private theorem block74_5 : block 74 5 := by
  unfold block
  decide +kernel

private theorem block74_6 : block 74 6 := by
  unfold block
  decide +kernel

private theorem block74_7 : block 74 7 := by
  unfold block
  decide +kernel

private theorem block74_8 : block 74 8 := by
  unfold block
  decide +kernel

private theorem block74_9 : block 74 9 := by
  unfold block
  decide +kernel

private theorem block74_10 : block 74 10 := by
  unfold block
  decide +kernel

private theorem block74_11 : block 74 11 := by
  unfold block
  decide +kernel

private theorem block74_12 : block 74 12 := by
  unfold block
  decide +kernel

private theorem block74_13 : block 74 13 := by
  unfold block
  decide +kernel

private theorem block74_14 : block 74 14 := by
  unfold block
  decide +kernel

private theorem block74_15 : block 74 15 := by
  unfold block
  decide +kernel

private theorem block74_16 : block 74 16 := by
  unfold block
  decide +kernel

private theorem block74_17 : block 74 17 := by
  unfold block
  decide +kernel

private theorem block74_18 : block 74 18 := by
  unfold block
  decide +kernel

private theorem block74_19 : block 74 19 := by
  unfold block
  decide +kernel

private theorem row74 (b : ℕ) (hb : b < 20) : block 74 b := by
  interval_cases b
  · exact block74_0
  · exact block74_1
  · exact block74_2
  · exact block74_3
  · exact block74_4
  · exact block74_5
  · exact block74_6
  · exact block74_7
  · exact block74_8
  · exact block74_9
  · exact block74_10
  · exact block74_11
  · exact block74_12
  · exact block74_13
  · exact block74_14
  · exact block74_15
  · exact block74_16
  · exact block74_17
  · exact block74_18
  · exact block74_19

private theorem block78_0 : block 78 0 := by
  unfold block
  decide +kernel

private theorem block78_1 : block 78 1 := by
  unfold block
  decide +kernel

private theorem block78_2 : block 78 2 := by
  unfold block
  decide +kernel

private theorem block78_3 : block 78 3 := by
  unfold block
  decide +kernel

private theorem block78_4 : block 78 4 := by
  unfold block
  decide +kernel

private theorem block78_5 : block 78 5 := by
  unfold block
  decide +kernel

private theorem block78_6 : block 78 6 := by
  unfold block
  decide +kernel

private theorem block78_7 : block 78 7 := by
  unfold block
  decide +kernel

private theorem block78_8 : block 78 8 := by
  unfold block
  decide +kernel

private theorem block78_9 : block 78 9 := by
  unfold block
  decide +kernel

private theorem block78_10 : block 78 10 := by
  unfold block
  decide +kernel

private theorem block78_11 : block 78 11 := by
  unfold block
  decide +kernel

private theorem block78_12 : block 78 12 := by
  unfold block
  decide +kernel

private theorem block78_13 : block 78 13 := by
  unfold block
  decide +kernel

private theorem block78_14 : block 78 14 := by
  unfold block
  decide +kernel

private theorem block78_15 : block 78 15 := by
  unfold block
  decide +kernel

private theorem block78_16 : block 78 16 := by
  unfold block
  decide +kernel

private theorem block78_17 : block 78 17 := by
  unfold block
  decide +kernel

private theorem block78_18 : block 78 18 := by
  unfold block
  decide +kernel

private theorem block78_19 : block 78 19 := by
  unfold block
  decide +kernel

private theorem row78 (b : ℕ) (hb : b < 20) : block 78 b := by
  interval_cases b
  · exact block78_0
  · exact block78_1
  · exact block78_2
  · exact block78_3
  · exact block78_4
  · exact block78_5
  · exact block78_6
  · exact block78_7
  · exact block78_8
  · exact block78_9
  · exact block78_10
  · exact block78_11
  · exact block78_12
  · exact block78_13
  · exact block78_14
  · exact block78_15
  · exact block78_16
  · exact block78_17
  · exact block78_18
  · exact block78_19

private theorem block80_0 : block 80 0 := by
  unfold block
  decide +kernel

private theorem block80_1 : block 80 1 := by
  unfold block
  decide +kernel

private theorem block80_2 : block 80 2 := by
  unfold block
  decide +kernel

private theorem block80_3 : block 80 3 := by
  unfold block
  decide +kernel

private theorem block80_4 : block 80 4 := by
  unfold block
  decide +kernel

private theorem block80_5 : block 80 5 := by
  unfold block
  decide +kernel

private theorem block80_6 : block 80 6 := by
  unfold block
  decide +kernel

private theorem block80_7 : block 80 7 := by
  unfold block
  decide +kernel

private theorem block80_8 : block 80 8 := by
  unfold block
  decide +kernel

private theorem block80_9 : block 80 9 := by
  unfold block
  decide +kernel

private theorem block80_10 : block 80 10 := by
  unfold block
  decide +kernel

private theorem block80_11 : block 80 11 := by
  unfold block
  decide +kernel

private theorem block80_12 : block 80 12 := by
  unfold block
  decide +kernel

private theorem block80_13 : block 80 13 := by
  unfold block
  decide +kernel

private theorem block80_14 : block 80 14 := by
  unfold block
  decide +kernel

private theorem block80_15 : block 80 15 := by
  unfold block
  decide +kernel

private theorem block80_16 : block 80 16 := by
  unfold block
  decide +kernel

private theorem block80_17 : block 80 17 := by
  unfold block
  decide +kernel

private theorem block80_18 : block 80 18 := by
  unfold block
  decide +kernel

private theorem block80_19 : block 80 19 := by
  unfold block
  decide +kernel

private theorem row80 (b : ℕ) (hb : b < 20) : block 80 b := by
  interval_cases b
  · exact block80_0
  · exact block80_1
  · exact block80_2
  · exact block80_3
  · exact block80_4
  · exact block80_5
  · exact block80_6
  · exact block80_7
  · exact block80_8
  · exact block80_9
  · exact block80_10
  · exact block80_11
  · exact block80_12
  · exact block80_13
  · exact block80_14
  · exact block80_15
  · exact block80_16
  · exact block80_17
  · exact block80_18
  · exact block80_19

private theorem block96_0 : block 96 0 := by
  unfold block
  decide +kernel

private theorem block96_1 : block 96 1 := by
  unfold block
  decide +kernel

private theorem block96_2 : block 96 2 := by
  unfold block
  decide +kernel

private theorem block96_3 : block 96 3 := by
  unfold block
  decide +kernel

private theorem block96_4 : block 96 4 := by
  unfold block
  decide +kernel

private theorem block96_5 : block 96 5 := by
  unfold block
  decide +kernel

private theorem block96_6 : block 96 6 := by
  unfold block
  decide +kernel

private theorem block96_7 : block 96 7 := by
  unfold block
  decide +kernel

private theorem block96_8 : block 96 8 := by
  unfold block
  decide +kernel

private theorem block96_9 : block 96 9 := by
  unfold block
  decide +kernel

private theorem block96_10 : block 96 10 := by
  unfold block
  decide +kernel

private theorem block96_11 : block 96 11 := by
  unfold block
  decide +kernel

private theorem block96_12 : block 96 12 := by
  unfold block
  decide +kernel

private theorem block96_13 : block 96 13 := by
  unfold block
  decide +kernel

private theorem block96_14 : block 96 14 := by
  unfold block
  decide +kernel

private theorem block96_15 : block 96 15 := by
  unfold block
  decide +kernel

private theorem block96_16 : block 96 16 := by
  unfold block
  decide +kernel

private theorem block96_17 : block 96 17 := by
  unfold block
  decide +kernel

private theorem block96_18 : block 96 18 := by
  unfold block
  decide +kernel

private theorem block96_19 : block 96 19 := by
  unfold block
  decide +kernel

private theorem row96 (b : ℕ) (hb : b < 20) : block 96 b := by
  interval_cases b
  · exact block96_0
  · exact block96_1
  · exact block96_2
  · exact block96_3
  · exact block96_4
  · exact block96_5
  · exact block96_6
  · exact block96_7
  · exact block96_8
  · exact block96_9
  · exact block96_10
  · exact block96_11
  · exact block96_12
  · exact block96_13
  · exact block96_14
  · exact block96_15
  · exact block96_16
  · exact block96_17
  · exact block96_18
  · exact block96_19

private theorem block126_0 : block 126 0 := by
  unfold block
  decide +kernel

private theorem block126_1 : block 126 1 := by
  unfold block
  decide +kernel

private theorem block126_2 : block 126 2 := by
  unfold block
  decide +kernel

private theorem block126_3 : block 126 3 := by
  unfold block
  decide +kernel

private theorem block126_4 : block 126 4 := by
  unfold block
  decide +kernel

private theorem block126_5 : block 126 5 := by
  unfold block
  decide +kernel

private theorem block126_6 : block 126 6 := by
  unfold block
  decide +kernel

private theorem block126_7 : block 126 7 := by
  unfold block
  decide +kernel

private theorem block126_8 : block 126 8 := by
  unfold block
  decide +kernel

private theorem block126_9 : block 126 9 := by
  unfold block
  decide +kernel

private theorem block126_10 : block 126 10 := by
  unfold block
  decide +kernel

private theorem block126_11 : block 126 11 := by
  unfold block
  decide +kernel

private theorem block126_12 : block 126 12 := by
  unfold block
  decide +kernel

private theorem block126_13 : block 126 13 := by
  unfold block
  decide +kernel

private theorem block126_14 : block 126 14 := by
  unfold block
  decide +kernel

private theorem block126_15 : block 126 15 := by
  unfold block
  decide +kernel

private theorem block126_16 : block 126 16 := by
  unfold block
  decide +kernel

private theorem block126_17 : block 126 17 := by
  unfold block
  decide +kernel

private theorem block126_18 : block 126 18 := by
  unfold block
  decide +kernel

private theorem block126_19 : block 126 19 := by
  unfold block
  decide +kernel

private theorem row126 (b : ℕ) (hb : b < 20) : block 126 b := by
  interval_cases b
  · exact block126_0
  · exact block126_1
  · exact block126_2
  · exact block126_3
  · exact block126_4
  · exact block126_5
  · exact block126_6
  · exact block126_7
  · exact block126_8
  · exact block126_9
  · exact block126_10
  · exact block126_11
  · exact block126_12
  · exact block126_13
  · exact block126_14
  · exact block126_15
  · exact block126_16
  · exact block126_17
  · exact block126_18
  · exact block126_19

private theorem block150_0 : block 150 0 := by
  unfold block
  decide +kernel

private theorem block150_1 : block 150 1 := by
  unfold block
  decide +kernel

private theorem block150_2 : block 150 2 := by
  unfold block
  decide +kernel

private theorem block150_3 : block 150 3 := by
  unfold block
  decide +kernel

private theorem block150_4 : block 150 4 := by
  unfold block
  decide +kernel

private theorem block150_5 : block 150 5 := by
  unfold block
  decide +kernel

private theorem block150_6 : block 150 6 := by
  unfold block
  decide +kernel

private theorem block150_7 : block 150 7 := by
  unfold block
  decide +kernel

private theorem block150_8 : block 150 8 := by
  unfold block
  decide +kernel

private theorem block150_9 : block 150 9 := by
  unfold block
  decide +kernel

private theorem block150_10 : block 150 10 := by
  unfold block
  decide +kernel

private theorem block150_11 : block 150 11 := by
  unfold block
  decide +kernel

private theorem block150_12 : block 150 12 := by
  unfold block
  decide +kernel

private theorem block150_13 : block 150 13 := by
  unfold block
  decide +kernel

private theorem block150_14 : block 150 14 := by
  unfold block
  decide +kernel

private theorem block150_15 : block 150 15 := by
  unfold block
  decide +kernel

private theorem block150_16 : block 150 16 := by
  unfold block
  decide +kernel

private theorem block150_17 : block 150 17 := by
  unfold block
  decide +kernel

private theorem block150_18 : block 150 18 := by
  unfold block
  decide +kernel

private theorem block150_19 : block 150 19 := by
  unfold block
  decide +kernel

private theorem row150 (b : ℕ) (hb : b < 20) : block 150 b := by
  interval_cases b
  · exact block150_0
  · exact block150_1
  · exact block150_2
  · exact block150_3
  · exact block150_4
  · exact block150_5
  · exact block150_6
  · exact block150_7
  · exact block150_8
  · exact block150_9
  · exact block150_10
  · exact block150_11
  · exact block150_12
  · exact block150_13
  · exact block150_14
  · exact block150_15
  · exact block150_16
  · exact block150_17
  · exact block150_18
  · exact block150_19

private theorem allRows (r b : ℕ) (hb : b < 20)
    (hr : r ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ)) :
    block r b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2 b hb
  · exact row8 b hb
  · exact row20 b hb
  · exact row24 b hb
  · exact row26 b hb
  · exact row56 b hb
  · exact row62 b hb
  · exact row72 b hb
  · exact row74 b hb
  · exact row78 b hb
  · exact row80 b hb
  · exact row96 b hb
  · exact row126 b hb
  · exact row150 b hb

theorem boundedCheck : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2.H1 := by
  intro n h8 hle hr
  let r : ℕ := n % 162
  let q : ℕ := n / 162
  let b : ℕ := q / 64
  let j : ℕ := q % 64
  have hrlt : r < 162 := Nat.mod_lt _ (by decide)
  have hb : b < 20 := by dsimp only [b, q]; omega
  have hj : j < 64 := by dsimp only [j]; omega
  have hstart : blockStart r b < 2 ^ 18 := by
    dsimp only [blockStart]
    omega
  have hn_eq : blockStart r b + 162 * j = n := by
    dsimp only [blockStart, b, j, q, r]
    omega
  have hblk : checkRun 64 (blockStart r b) (powTwoMod modulus 18 (blockStart r b)) = true :=
    allRows r b hb hr
  have hx : powTwoMod modulus 18 (blockStart r b) = 2 ^ blockStart r b % modulus :=
    powTwoMod_eq modulus 18 (blockStart r b) hstart
  have hres := checkRunSound 64 (blockStart r b) _ j hx hblk hj (hn_eq.symm ▸ h8) (hn_eq.symm ▸ hle)
  rwa [hn_eq] at hres

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H1.boundedCheck
