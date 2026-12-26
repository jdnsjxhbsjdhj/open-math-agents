import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H2.

We settle all infinite 3-adic families around 0, 2, and 8 with 3-free part w <= 500:
* For v < 14, rolling modular multiplication modulo 3 ^ 34 settles every w <= 500
  in blocks of 64.
* For 14 <= v < 22, the 15-digit valuation filter settles all w <= 500 except
  w in {97, 466} around 0 and w = 427 around 8; those 24 individual (v, w) pairs
  are checked directly modulo 3 ^ 48.
* For 22 <= v, the 23-digit valuation filters settle every w <= 500 with no
  exceptions across all three shifts.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
  (valDigit0_15 valDigit0_23 valDigit2_15 valDigit8_15 valDigit8_23)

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

private def powMod (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powMod m b fuel (n / 2)
    ((t * t) % m * (if n % 2 = 0 then 1 else b % m)) % m

private theorem powMod_eq (m b fuel n : ℕ) (h : n < 2 ^ fuel) :
    powMod m b fuel n = b ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else b % m) ≡ b ^ (n % 2) [MOD m] := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh
      · simp [hh, Nat.ModEq.refl]
      · simp [hh, Nat.mod_modEq]
    have hsq : ((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m ≡
        b ^ (n / 2) * b ^ (n / 2) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    have hmul : (((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m *
        (if n % 2 = 0 then 1 else b % m)) ≡
        b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) [MOD m] :=
      hsq.mul hbit
    have hexp : b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) = b ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hexp] at hmul
    exact hmul

private def basePow (m : ℕ) : ℕ → ℕ
  | 0 => 4 % m
  | v + 1 => let t := basePow m v; ((t * t) % m * t) % m

private theorem basePow_eq (m v : ℕ) : basePow m v = 4 ^ (3 ^ v) % m := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [basePow, ih]
    have hpow : 4 ^ (3 ^ (v + 1)) = 4 ^ (3 ^ v) * 4 ^ (3 ^ v) * 4 ^ (3 ^ v) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    have h1 : ((4 ^ (3 ^ v) % m) * (4 ^ (3 ^ v) % m)) % m ≡
        4 ^ (3 ^ v) * 4 ^ (3 ^ v) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    exact h1.mul (Nat.mod_modEq _ _)

-- Part 1: High valuations (v >= 14 and v >= 22)
private def highBlock (k c : ℕ) (W : Finset ℕ) : Prop :=
  ∀ w ∈ W, w % 3 = 0 ∨ hasTwo k ((c * w) % 3 ^ k) = true

private def highBlockEx2 (k c e1 e2 : ℕ) (W : Finset ℕ) : Prop :=
  ∀ w ∈ W, w % 3 = 0 ∨ w = e1 ∨ w = e2 ∨ hasTwo k ((c * w) % 3 ^ k) = true

private def highBlockEx1 (k c e1 : ℕ) (W : Finset ℕ) : Prop :=
  ∀ w ∈ W, w % 3 = 0 ∨ w = e1 ∨ hasTwo k ((c * w) % 3 ^ k) = true

private theorem h0_23_0 : highBlock 23 73457824903 (Finset.Icc 0 63) := by unfold highBlock; decide +kernel
private theorem h0_23_1 : highBlock 23 73457824903 (Finset.Icc 64 127) := by unfold highBlock; decide +kernel
private theorem h0_23_2 : highBlock 23 73457824903 (Finset.Icc 128 191) := by unfold highBlock; decide +kernel
private theorem h0_23_3 : highBlock 23 73457824903 (Finset.Icc 192 255) := by unfold highBlock; decide +kernel
private theorem h0_23_4 : highBlock 23 73457824903 (Finset.Icc 256 319) := by unfold highBlock; decide +kernel
private theorem h0_23_5 : highBlock 23 73457824903 (Finset.Icc 320 383) := by unfold highBlock; decide +kernel
private theorem h0_23_6 : highBlock 23 73457824903 (Finset.Icc 384 447) := by unfold highBlock; decide +kernel
private theorem h0_23_7 : highBlock 23 73457824903 (Finset.Icc 448 500) := by unfold highBlock; decide +kernel
private theorem h0_23_all (w : ℕ) (hw : w ≤ 500) : w % 3 = 0 ∨ hasTwo 23 ((73457824903 * w) % 3 ^ 23) = true := by
  by_cases hc0 : w ≤ 63
  · exact h0_23_0 w (Finset.mem_Icc.mpr ⟨by omega, hc0⟩)
  by_cases hc1 : w ≤ 127
  · exact h0_23_1 w (Finset.mem_Icc.mpr ⟨by omega, hc1⟩)
  by_cases hc2 : w ≤ 191
  · exact h0_23_2 w (Finset.mem_Icc.mpr ⟨by omega, hc2⟩)
  by_cases hc3 : w ≤ 255
  · exact h0_23_3 w (Finset.mem_Icc.mpr ⟨by omega, hc3⟩)
  by_cases hc4 : w ≤ 319
  · exact h0_23_4 w (Finset.mem_Icc.mpr ⟨by omega, hc4⟩)
  by_cases hc5 : w ≤ 383
  · exact h0_23_5 w (Finset.mem_Icc.mpr ⟨by omega, hc5⟩)
  by_cases hc6 : w ≤ 447
  · exact h0_23_6 w (Finset.mem_Icc.mpr ⟨by omega, hc6⟩)
  exact h0_23_7 w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)
private theorem h0_15_0 : highBlockEx2 15 5769970 97 466 (Finset.Icc 0 63) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_1 : highBlockEx2 15 5769970 97 466 (Finset.Icc 64 127) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_2 : highBlockEx2 15 5769970 97 466 (Finset.Icc 128 191) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_3 : highBlockEx2 15 5769970 97 466 (Finset.Icc 192 255) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_4 : highBlockEx2 15 5769970 97 466 (Finset.Icc 256 319) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_5 : highBlockEx2 15 5769970 97 466 (Finset.Icc 320 383) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_6 : highBlockEx2 15 5769970 97 466 (Finset.Icc 384 447) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_7 : highBlockEx2 15 5769970 97 466 (Finset.Icc 448 500) := by unfold highBlockEx2; decide +kernel
private theorem h0_15_all (w : ℕ) (hw : w ≤ 500) : w % 3 = 0 ∨ w = 97 ∨ w = 466 ∨ hasTwo 15 ((5769970 * w) % 3 ^ 15) = true := by
  by_cases hc0 : w ≤ 63
  · exact h0_15_0 w (Finset.mem_Icc.mpr ⟨by omega, hc0⟩)
  by_cases hc1 : w ≤ 127
  · exact h0_15_1 w (Finset.mem_Icc.mpr ⟨by omega, hc1⟩)
  by_cases hc2 : w ≤ 191
  · exact h0_15_2 w (Finset.mem_Icc.mpr ⟨by omega, hc2⟩)
  by_cases hc3 : w ≤ 255
  · exact h0_15_3 w (Finset.mem_Icc.mpr ⟨by omega, hc3⟩)
  by_cases hc4 : w ≤ 319
  · exact h0_15_4 w (Finset.mem_Icc.mpr ⟨by omega, hc4⟩)
  by_cases hc5 : w ≤ 383
  · exact h0_15_5 w (Finset.mem_Icc.mpr ⟨by omega, hc5⟩)
  by_cases hc6 : w ≤ 447
  · exact h0_15_6 w (Finset.mem_Icc.mpr ⟨by omega, hc6⟩)
  exact h0_15_7 w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)
private theorem h2_15_0 : highBlock 15 8730973 (Finset.Icc 0 63) := by unfold highBlock; decide +kernel
private theorem h2_15_1 : highBlock 15 8730973 (Finset.Icc 64 127) := by unfold highBlock; decide +kernel
private theorem h2_15_2 : highBlock 15 8730973 (Finset.Icc 128 191) := by unfold highBlock; decide +kernel
private theorem h2_15_3 : highBlock 15 8730973 (Finset.Icc 192 255) := by unfold highBlock; decide +kernel
private theorem h2_15_4 : highBlock 15 8730973 (Finset.Icc 256 319) := by unfold highBlock; decide +kernel
private theorem h2_15_5 : highBlock 15 8730973 (Finset.Icc 320 383) := by unfold highBlock; decide +kernel
private theorem h2_15_6 : highBlock 15 8730973 (Finset.Icc 384 447) := by unfold highBlock; decide +kernel
private theorem h2_15_7 : highBlock 15 8730973 (Finset.Icc 448 500) := by unfold highBlock; decide +kernel
private theorem h2_15_all (w : ℕ) (hw : w ≤ 500) : w % 3 = 0 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by
  by_cases hc0 : w ≤ 63
  · exact h2_15_0 w (Finset.mem_Icc.mpr ⟨by omega, hc0⟩)
  by_cases hc1 : w ≤ 127
  · exact h2_15_1 w (Finset.mem_Icc.mpr ⟨by omega, hc1⟩)
  by_cases hc2 : w ≤ 191
  · exact h2_15_2 w (Finset.mem_Icc.mpr ⟨by omega, hc2⟩)
  by_cases hc3 : w ≤ 255
  · exact h2_15_3 w (Finset.mem_Icc.mpr ⟨by omega, hc3⟩)
  by_cases hc4 : w ≤ 319
  · exact h2_15_4 w (Finset.mem_Icc.mpr ⟨by omega, hc4⟩)
  by_cases hc5 : w ≤ 383
  · exact h2_15_5 w (Finset.mem_Icc.mpr ⟨by omega, hc5⟩)
  by_cases hc6 : w ≤ 447
  · exact h2_15_6 w (Finset.mem_Icc.mpr ⟨by omega, hc6⟩)
  exact h2_15_7 w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)
private theorem h8_23_0 : highBlock 23 70710588595 (Finset.Icc 0 63) := by unfold highBlock; decide +kernel
private theorem h8_23_1 : highBlock 23 70710588595 (Finset.Icc 64 127) := by unfold highBlock; decide +kernel
private theorem h8_23_2 : highBlock 23 70710588595 (Finset.Icc 128 191) := by unfold highBlock; decide +kernel
private theorem h8_23_3 : highBlock 23 70710588595 (Finset.Icc 192 255) := by unfold highBlock; decide +kernel
private theorem h8_23_4 : highBlock 23 70710588595 (Finset.Icc 256 319) := by unfold highBlock; decide +kernel
private theorem h8_23_5 : highBlock 23 70710588595 (Finset.Icc 320 383) := by unfold highBlock; decide +kernel
private theorem h8_23_6 : highBlock 23 70710588595 (Finset.Icc 384 447) := by unfold highBlock; decide +kernel
private theorem h8_23_7 : highBlock 23 70710588595 (Finset.Icc 448 500) := by unfold highBlock; decide +kernel
private theorem h8_23_all (w : ℕ) (hw : w ≤ 500) : w % 3 = 0 ∨ hasTwo 23 ((70710588595 * w) % 3 ^ 23) = true := by
  by_cases hc0 : w ≤ 63
  · exact h8_23_0 w (Finset.mem_Icc.mpr ⟨by omega, hc0⟩)
  by_cases hc1 : w ≤ 127
  · exact h8_23_1 w (Finset.mem_Icc.mpr ⟨by omega, hc1⟩)
  by_cases hc2 : w ≤ 191
  · exact h8_23_2 w (Finset.mem_Icc.mpr ⟨by omega, hc2⟩)
  by_cases hc3 : w ≤ 255
  · exact h8_23_3 w (Finset.mem_Icc.mpr ⟨by omega, hc3⟩)
  by_cases hc4 : w ≤ 319
  · exact h8_23_4 w (Finset.mem_Icc.mpr ⟨by omega, hc4⟩)
  by_cases hc5 : w ≤ 383
  · exact h8_23_5 w (Finset.mem_Icc.mpr ⟨by omega, hc5⟩)
  by_cases hc6 : w ≤ 447
  · exact h8_23_6 w (Finset.mem_Icc.mpr ⟨by omega, hc6⟩)
  exact h8_23_7 w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)
private theorem h8_15_0 : highBlockEx1 15 13523806 427 (Finset.Icc 0 63) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_1 : highBlockEx1 15 13523806 427 (Finset.Icc 64 127) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_2 : highBlockEx1 15 13523806 427 (Finset.Icc 128 191) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_3 : highBlockEx1 15 13523806 427 (Finset.Icc 192 255) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_4 : highBlockEx1 15 13523806 427 (Finset.Icc 256 319) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_5 : highBlockEx1 15 13523806 427 (Finset.Icc 320 383) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_6 : highBlockEx1 15 13523806 427 (Finset.Icc 384 447) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_7 : highBlockEx1 15 13523806 427 (Finset.Icc 448 500) := by unfold highBlockEx1; decide +kernel
private theorem h8_15_all (w : ℕ) (hw : w ≤ 500) : w % 3 = 0 ∨ w = 427 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by
  by_cases hc0 : w ≤ 63
  · exact h8_15_0 w (Finset.mem_Icc.mpr ⟨by omega, hc0⟩)
  by_cases hc1 : w ≤ 127
  · exact h8_15_1 w (Finset.mem_Icc.mpr ⟨by omega, hc1⟩)
  by_cases hc2 : w ≤ 191
  · exact h8_15_2 w (Finset.mem_Icc.mpr ⟨by omega, hc2⟩)
  by_cases hc3 : w ≤ 255
  · exact h8_15_3 w (Finset.mem_Icc.mpr ⟨by omega, hc3⟩)
  by_cases hc4 : w ≤ 319
  · exact h8_15_4 w (Finset.mem_Icc.mpr ⟨by omega, hc4⟩)
  by_cases hc5 : w ≤ 383
  · exact h8_15_5 w (Finset.mem_Icc.mpr ⟨by omega, hc5⟩)
  by_cases hc6 : w ≤ 447
  · exact h8_15_6 w (Finset.mem_Icc.mpr ⟨by omega, hc6⟩)
  exact h8_15_7 w (Finset.mem_Icc.mpr ⟨by omega, hw⟩)

private def M48 : ℕ := 3 ^ 48

private def exPair (s v w : ℕ) : Prop :=
  hasTwo 48 ((2 ^ s * powMod M48 (basePow M48 v) 10 w) % M48) = true

private theorem exPair_sound (s v w : ℕ) (hw : w < 2 ^ 10) (h : exPair s v w) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod M48 (basePow M48 v) 10 w) % M48 =
      2 ^ (s + 2 * (3 ^ v * w)) % M48 := by
    rw [powMod_eq M48 (basePow M48 v) 10 w hw, basePow_eq M48 v, hpow]
    have hp : (4 ^ (3 ^ v) % M48) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M48] :=
      (Nat.mod_modEq _ _).pow w
    exact ((Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp))
  obtain ⟨i, hi, hdig⟩ := hasTwoSound 48 _ h
  apply digitTwo (i := i)
  rw [digitModPow _ 48 i hi, show (3 : ℕ) ^ 48 = M48 from rfl, ← hmod]
  exact hdig

private theorem ex_0_97_14 : exPair 0 14 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_15 : exPair 0 15 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_16 : exPair 0 16 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_17 : exPair 0 17 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_18 : exPair 0 18 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_19 : exPair 0 19 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_20 : exPair 0 20 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_21 : exPair 0 21 97 := by unfold exPair; decide +kernel
private theorem ex_0_97_all (v : ℕ) (hv1 : 14 ≤ v) (hv2 : v < 22) : 2 ∈ Nat.digits 3 (2 ^ (0 + 2 * (3 ^ v * 97))) := by
  interval_cases v
  · exact exPair_sound 0 14 97 (by decide) ex_0_97_14
  · exact exPair_sound 0 15 97 (by decide) ex_0_97_15
  · exact exPair_sound 0 16 97 (by decide) ex_0_97_16
  · exact exPair_sound 0 17 97 (by decide) ex_0_97_17
  · exact exPair_sound 0 18 97 (by decide) ex_0_97_18
  · exact exPair_sound 0 19 97 (by decide) ex_0_97_19
  · exact exPair_sound 0 20 97 (by decide) ex_0_97_20
  · exact exPair_sound 0 21 97 (by decide) ex_0_97_21
private theorem ex_0_466_14 : exPair 0 14 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_15 : exPair 0 15 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_16 : exPair 0 16 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_17 : exPair 0 17 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_18 : exPair 0 18 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_19 : exPair 0 19 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_20 : exPair 0 20 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_21 : exPair 0 21 466 := by unfold exPair; decide +kernel
private theorem ex_0_466_all (v : ℕ) (hv1 : 14 ≤ v) (hv2 : v < 22) : 2 ∈ Nat.digits 3 (2 ^ (0 + 2 * (3 ^ v * 466))) := by
  interval_cases v
  · exact exPair_sound 0 14 466 (by decide) ex_0_466_14
  · exact exPair_sound 0 15 466 (by decide) ex_0_466_15
  · exact exPair_sound 0 16 466 (by decide) ex_0_466_16
  · exact exPair_sound 0 17 466 (by decide) ex_0_466_17
  · exact exPair_sound 0 18 466 (by decide) ex_0_466_18
  · exact exPair_sound 0 19 466 (by decide) ex_0_466_19
  · exact exPair_sound 0 20 466 (by decide) ex_0_466_20
  · exact exPair_sound 0 21 466 (by decide) ex_0_466_21
private theorem ex_8_427_14 : exPair 8 14 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_15 : exPair 8 15 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_16 : exPair 8 16 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_17 : exPair 8 17 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_18 : exPair 8 18 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_19 : exPair 8 19 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_20 : exPair 8 20 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_21 : exPair 8 21 427 := by unfold exPair; decide +kernel
private theorem ex_8_427_all (v : ℕ) (hv1 : 14 ≤ v) (hv2 : v < 22) : 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * 427))) := by
  interval_cases v
  · exact exPair_sound 8 14 427 (by decide) ex_8_427_14
  · exact exPair_sound 8 15 427 (by decide) ex_8_427_15
  · exact exPair_sound 8 16 427 (by decide) ex_8_427_16
  · exact exPair_sound 8 17 427 (by decide) ex_8_427_17
  · exact exPair_sound 8 18 427 (by decide) ex_8_427_18
  · exact exPair_sound 8 19 427 (by decide) ex_8_427_19
  · exact exPair_sound 8 20 427 (by decide) ex_8_427_20
  · exact exPair_sound 8 21 427 (by decide) ex_8_427_21

private def M34 : ℕ := 3 ^ 34

private def rollRun (s v base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, w, x =>
    (decide (w % 3 = 0) || decide (s + 2 * (3 ^ v * w) ≤ 8) || hasTwo 34 x) &&
      rollRun s v base count (w + 1) ((x * base) % M34)

private theorem rollRun_sound (s v base : ℕ) (hbase : base = 4 ^ (3 ^ v) % M34) :
    ∀ (count w x j : ℕ),
      x = 2 ^ (s + 2 * (3 ^ v * w)) % M34 →
      rollRun s v base count w x = true →
      j < count →
      (w + j) % 3 ≠ 0 →
      8 < s + 2 * (3 ^ v * (w + j)) →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * (w + j))))
  | 0, _, _, _, _, _, hj, _, _ => by omega
  | count + 1, w, x, 0, hx, hok, _, hw3, h8 => by
    simp only [add_zero] at hw3 h8 ⊢
    rw [rollRun, Bool.and_eq_true] at hok
    have hd : hasTwo 34 x = true := by
      simpa only [decide_eq_false_iff_not.mpr hw3,
        decide_eq_false_iff_not.mpr (by omega : ¬ s + 2 * (3 ^ v * w) ≤ 8),
        Bool.false_or] using hok.1
    obtain ⟨i, hi, hdig⟩ := hasTwoSound 34 x hd
    apply digitTwo (i := i)
    rw [digitModPow _ 34 i hi, show (3 : ℕ) ^ 34 = M34 from rfl, ← hx]
    exact hdig
  | count + 1, w, x, j + 1, hx, hok, hj, hw3, h8 => by
    rw [rollRun, Bool.and_eq_true] at hok
    have heq : w + (j + 1) = (w + 1) + j := by omega
    rw [heq] at hw3 h8 ⊢
    have hx' : (x * base) % M34 = 2 ^ (s + 2 * (3 ^ v * (w + 1))) % M34 := by
      have hpow : 2 ^ (s + 2 * (3 ^ v * (w + 1))) = 2 ^ (s + 2 * (3 ^ v * w)) * 4 ^ (3 ^ v) := by
        have h4 : (4 : ℕ) ^ (3 ^ v) = 2 ^ (2 * 3 ^ v) := by rw [pow_mul]; norm_num
        rw [h4, ← pow_add]; congr 1; ring
      rw [hx, hbase, hpow]
      exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    exact rollRun_sound s v base hbase count (w + 1) ((x * base) % M34) j hx' hok.2 (by omega) hw3 h8

private def blockLow (s v b : ℕ) : Prop :=
  let base := basePow M34 v
  let w0 := 64 * b
  let x0 := (2 ^ s * powMod M34 base 10 w0) % M34
  rollRun s v base 64 w0 x0 = true

private theorem blockLow_sound (s v b j : ℕ) (hb : b < 8) (hj : j < 64)
    (hok : blockLow s v b) (hw3 : (64 * b + j) % 3 ≠ 0)
    (h8 : 8 < s + 2 * (3 ^ v * (64 * b + j))) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * (64 * b + j)))) := by
  have hbase : basePow M34 v = 4 ^ (3 ^ v) % M34 := basePow_eq M34 v
  have hx0 : (2 ^ s * powMod M34 (basePow M34 v) 10 (64 * b)) % M34 =
      2 ^ (s + 2 * (3 ^ v * (64 * b))) % M34 := by
    have hwlt : 64 * b < 2 ^ 10 := by omega
    rw [powMod_eq M34 (basePow M34 v) 10 (64 * b) hwlt, hbase]
    have hpow : 2 ^ (s + 2 * (3 ^ v * (64 * b))) = 2 ^ s * (4 ^ (3 ^ v)) ^ (64 * b) := by
      rw [pow_add, pow_mul, pow_mul]; norm_num
    rw [hpow]
    have hp : (4 ^ (3 ^ v) % M34) ^ (64 * b) ≡ (4 ^ (3 ^ v)) ^ (64 * b) [MOD M34] :=
      (Nat.mod_modEq _ _).pow (64 * b)
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  exact rollRun_sound s v (basePow M34 v) hbase 64 (64 * b) _ j hx0 hok hj hw3 h8

private theorem bl_0_0_0 : blockLow 0 0 0 := by unfold blockLow; decide +kernel
private theorem bl_0_0_1 : blockLow 0 0 1 := by unfold blockLow; decide +kernel
private theorem bl_0_0_2 : blockLow 0 0 2 := by unfold blockLow; decide +kernel
private theorem bl_0_0_3 : blockLow 0 0 3 := by unfold blockLow; decide +kernel
private theorem bl_0_0_4 : blockLow 0 0 4 := by unfold blockLow; decide +kernel
private theorem bl_0_0_5 : blockLow 0 0 5 := by unfold blockLow; decide +kernel
private theorem bl_0_0_6 : blockLow 0 0 6 := by unfold blockLow; decide +kernel
private theorem bl_0_0_7 : blockLow 0 0 7 := by unfold blockLow; decide +kernel
private theorem row_0_0 (b : ℕ) (hb : b < 8) : blockLow 0 0 b := by
  interval_cases b
  · exact bl_0_0_0
  · exact bl_0_0_1
  · exact bl_0_0_2
  · exact bl_0_0_3
  · exact bl_0_0_4
  · exact bl_0_0_5
  · exact bl_0_0_6
  · exact bl_0_0_7
private theorem bl_0_1_0 : blockLow 0 1 0 := by unfold blockLow; decide +kernel
private theorem bl_0_1_1 : blockLow 0 1 1 := by unfold blockLow; decide +kernel
private theorem bl_0_1_2 : blockLow 0 1 2 := by unfold blockLow; decide +kernel
private theorem bl_0_1_3 : blockLow 0 1 3 := by unfold blockLow; decide +kernel
private theorem bl_0_1_4 : blockLow 0 1 4 := by unfold blockLow; decide +kernel
private theorem bl_0_1_5 : blockLow 0 1 5 := by unfold blockLow; decide +kernel
private theorem bl_0_1_6 : blockLow 0 1 6 := by unfold blockLow; decide +kernel
private theorem bl_0_1_7 : blockLow 0 1 7 := by unfold blockLow; decide +kernel
private theorem row_0_1 (b : ℕ) (hb : b < 8) : blockLow 0 1 b := by
  interval_cases b
  · exact bl_0_1_0
  · exact bl_0_1_1
  · exact bl_0_1_2
  · exact bl_0_1_3
  · exact bl_0_1_4
  · exact bl_0_1_5
  · exact bl_0_1_6
  · exact bl_0_1_7
private theorem bl_0_2_0 : blockLow 0 2 0 := by unfold blockLow; decide +kernel
private theorem bl_0_2_1 : blockLow 0 2 1 := by unfold blockLow; decide +kernel
private theorem bl_0_2_2 : blockLow 0 2 2 := by unfold blockLow; decide +kernel
private theorem bl_0_2_3 : blockLow 0 2 3 := by unfold blockLow; decide +kernel
private theorem bl_0_2_4 : blockLow 0 2 4 := by unfold blockLow; decide +kernel
private theorem bl_0_2_5 : blockLow 0 2 5 := by unfold blockLow; decide +kernel
private theorem bl_0_2_6 : blockLow 0 2 6 := by unfold blockLow; decide +kernel
private theorem bl_0_2_7 : blockLow 0 2 7 := by unfold blockLow; decide +kernel
private theorem row_0_2 (b : ℕ) (hb : b < 8) : blockLow 0 2 b := by
  interval_cases b
  · exact bl_0_2_0
  · exact bl_0_2_1
  · exact bl_0_2_2
  · exact bl_0_2_3
  · exact bl_0_2_4
  · exact bl_0_2_5
  · exact bl_0_2_6
  · exact bl_0_2_7
private theorem bl_0_3_0 : blockLow 0 3 0 := by unfold blockLow; decide +kernel
private theorem bl_0_3_1 : blockLow 0 3 1 := by unfold blockLow; decide +kernel
private theorem bl_0_3_2 : blockLow 0 3 2 := by unfold blockLow; decide +kernel
private theorem bl_0_3_3 : blockLow 0 3 3 := by unfold blockLow; decide +kernel
private theorem bl_0_3_4 : blockLow 0 3 4 := by unfold blockLow; decide +kernel
private theorem bl_0_3_5 : blockLow 0 3 5 := by unfold blockLow; decide +kernel
private theorem bl_0_3_6 : blockLow 0 3 6 := by unfold blockLow; decide +kernel
private theorem bl_0_3_7 : blockLow 0 3 7 := by unfold blockLow; decide +kernel
private theorem row_0_3 (b : ℕ) (hb : b < 8) : blockLow 0 3 b := by
  interval_cases b
  · exact bl_0_3_0
  · exact bl_0_3_1
  · exact bl_0_3_2
  · exact bl_0_3_3
  · exact bl_0_3_4
  · exact bl_0_3_5
  · exact bl_0_3_6
  · exact bl_0_3_7
private theorem bl_0_4_0 : blockLow 0 4 0 := by unfold blockLow; decide +kernel
private theorem bl_0_4_1 : blockLow 0 4 1 := by unfold blockLow; decide +kernel
private theorem bl_0_4_2 : blockLow 0 4 2 := by unfold blockLow; decide +kernel
private theorem bl_0_4_3 : blockLow 0 4 3 := by unfold blockLow; decide +kernel
private theorem bl_0_4_4 : blockLow 0 4 4 := by unfold blockLow; decide +kernel
private theorem bl_0_4_5 : blockLow 0 4 5 := by unfold blockLow; decide +kernel
private theorem bl_0_4_6 : blockLow 0 4 6 := by unfold blockLow; decide +kernel
private theorem bl_0_4_7 : blockLow 0 4 7 := by unfold blockLow; decide +kernel
private theorem row_0_4 (b : ℕ) (hb : b < 8) : blockLow 0 4 b := by
  interval_cases b
  · exact bl_0_4_0
  · exact bl_0_4_1
  · exact bl_0_4_2
  · exact bl_0_4_3
  · exact bl_0_4_4
  · exact bl_0_4_5
  · exact bl_0_4_6
  · exact bl_0_4_7
private theorem bl_0_5_0 : blockLow 0 5 0 := by unfold blockLow; decide +kernel
private theorem bl_0_5_1 : blockLow 0 5 1 := by unfold blockLow; decide +kernel
private theorem bl_0_5_2 : blockLow 0 5 2 := by unfold blockLow; decide +kernel
private theorem bl_0_5_3 : blockLow 0 5 3 := by unfold blockLow; decide +kernel
private theorem bl_0_5_4 : blockLow 0 5 4 := by unfold blockLow; decide +kernel
private theorem bl_0_5_5 : blockLow 0 5 5 := by unfold blockLow; decide +kernel
private theorem bl_0_5_6 : blockLow 0 5 6 := by unfold blockLow; decide +kernel
private theorem bl_0_5_7 : blockLow 0 5 7 := by unfold blockLow; decide +kernel
private theorem row_0_5 (b : ℕ) (hb : b < 8) : blockLow 0 5 b := by
  interval_cases b
  · exact bl_0_5_0
  · exact bl_0_5_1
  · exact bl_0_5_2
  · exact bl_0_5_3
  · exact bl_0_5_4
  · exact bl_0_5_5
  · exact bl_0_5_6
  · exact bl_0_5_7
private theorem bl_0_6_0 : blockLow 0 6 0 := by unfold blockLow; decide +kernel
private theorem bl_0_6_1 : blockLow 0 6 1 := by unfold blockLow; decide +kernel
private theorem bl_0_6_2 : blockLow 0 6 2 := by unfold blockLow; decide +kernel
private theorem bl_0_6_3 : blockLow 0 6 3 := by unfold blockLow; decide +kernel
private theorem bl_0_6_4 : blockLow 0 6 4 := by unfold blockLow; decide +kernel
private theorem bl_0_6_5 : blockLow 0 6 5 := by unfold blockLow; decide +kernel
private theorem bl_0_6_6 : blockLow 0 6 6 := by unfold blockLow; decide +kernel
private theorem bl_0_6_7 : blockLow 0 6 7 := by unfold blockLow; decide +kernel
private theorem row_0_6 (b : ℕ) (hb : b < 8) : blockLow 0 6 b := by
  interval_cases b
  · exact bl_0_6_0
  · exact bl_0_6_1
  · exact bl_0_6_2
  · exact bl_0_6_3
  · exact bl_0_6_4
  · exact bl_0_6_5
  · exact bl_0_6_6
  · exact bl_0_6_7
private theorem bl_0_7_0 : blockLow 0 7 0 := by unfold blockLow; decide +kernel
private theorem bl_0_7_1 : blockLow 0 7 1 := by unfold blockLow; decide +kernel
private theorem bl_0_7_2 : blockLow 0 7 2 := by unfold blockLow; decide +kernel
private theorem bl_0_7_3 : blockLow 0 7 3 := by unfold blockLow; decide +kernel
private theorem bl_0_7_4 : blockLow 0 7 4 := by unfold blockLow; decide +kernel
private theorem bl_0_7_5 : blockLow 0 7 5 := by unfold blockLow; decide +kernel
private theorem bl_0_7_6 : blockLow 0 7 6 := by unfold blockLow; decide +kernel
private theorem bl_0_7_7 : blockLow 0 7 7 := by unfold blockLow; decide +kernel
private theorem row_0_7 (b : ℕ) (hb : b < 8) : blockLow 0 7 b := by
  interval_cases b
  · exact bl_0_7_0
  · exact bl_0_7_1
  · exact bl_0_7_2
  · exact bl_0_7_3
  · exact bl_0_7_4
  · exact bl_0_7_5
  · exact bl_0_7_6
  · exact bl_0_7_7
private theorem bl_0_8_0 : blockLow 0 8 0 := by unfold blockLow; decide +kernel
private theorem bl_0_8_1 : blockLow 0 8 1 := by unfold blockLow; decide +kernel
private theorem bl_0_8_2 : blockLow 0 8 2 := by unfold blockLow; decide +kernel
private theorem bl_0_8_3 : blockLow 0 8 3 := by unfold blockLow; decide +kernel
private theorem bl_0_8_4 : blockLow 0 8 4 := by unfold blockLow; decide +kernel
private theorem bl_0_8_5 : blockLow 0 8 5 := by unfold blockLow; decide +kernel
private theorem bl_0_8_6 : blockLow 0 8 6 := by unfold blockLow; decide +kernel
private theorem bl_0_8_7 : blockLow 0 8 7 := by unfold blockLow; decide +kernel
private theorem row_0_8 (b : ℕ) (hb : b < 8) : blockLow 0 8 b := by
  interval_cases b
  · exact bl_0_8_0
  · exact bl_0_8_1
  · exact bl_0_8_2
  · exact bl_0_8_3
  · exact bl_0_8_4
  · exact bl_0_8_5
  · exact bl_0_8_6
  · exact bl_0_8_7
private theorem bl_0_9_0 : blockLow 0 9 0 := by unfold blockLow; decide +kernel
private theorem bl_0_9_1 : blockLow 0 9 1 := by unfold blockLow; decide +kernel
private theorem bl_0_9_2 : blockLow 0 9 2 := by unfold blockLow; decide +kernel
private theorem bl_0_9_3 : blockLow 0 9 3 := by unfold blockLow; decide +kernel
private theorem bl_0_9_4 : blockLow 0 9 4 := by unfold blockLow; decide +kernel
private theorem bl_0_9_5 : blockLow 0 9 5 := by unfold blockLow; decide +kernel
private theorem bl_0_9_6 : blockLow 0 9 6 := by unfold blockLow; decide +kernel
private theorem bl_0_9_7 : blockLow 0 9 7 := by unfold blockLow; decide +kernel
private theorem row_0_9 (b : ℕ) (hb : b < 8) : blockLow 0 9 b := by
  interval_cases b
  · exact bl_0_9_0
  · exact bl_0_9_1
  · exact bl_0_9_2
  · exact bl_0_9_3
  · exact bl_0_9_4
  · exact bl_0_9_5
  · exact bl_0_9_6
  · exact bl_0_9_7
private theorem bl_0_10_0 : blockLow 0 10 0 := by unfold blockLow; decide +kernel
private theorem bl_0_10_1 : blockLow 0 10 1 := by unfold blockLow; decide +kernel
private theorem bl_0_10_2 : blockLow 0 10 2 := by unfold blockLow; decide +kernel
private theorem bl_0_10_3 : blockLow 0 10 3 := by unfold blockLow; decide +kernel
private theorem bl_0_10_4 : blockLow 0 10 4 := by unfold blockLow; decide +kernel
private theorem bl_0_10_5 : blockLow 0 10 5 := by unfold blockLow; decide +kernel
private theorem bl_0_10_6 : blockLow 0 10 6 := by unfold blockLow; decide +kernel
private theorem bl_0_10_7 : blockLow 0 10 7 := by unfold blockLow; decide +kernel
private theorem row_0_10 (b : ℕ) (hb : b < 8) : blockLow 0 10 b := by
  interval_cases b
  · exact bl_0_10_0
  · exact bl_0_10_1
  · exact bl_0_10_2
  · exact bl_0_10_3
  · exact bl_0_10_4
  · exact bl_0_10_5
  · exact bl_0_10_6
  · exact bl_0_10_7
private theorem bl_0_11_0 : blockLow 0 11 0 := by unfold blockLow; decide +kernel
private theorem bl_0_11_1 : blockLow 0 11 1 := by unfold blockLow; decide +kernel
private theorem bl_0_11_2 : blockLow 0 11 2 := by unfold blockLow; decide +kernel
private theorem bl_0_11_3 : blockLow 0 11 3 := by unfold blockLow; decide +kernel
private theorem bl_0_11_4 : blockLow 0 11 4 := by unfold blockLow; decide +kernel
private theorem bl_0_11_5 : blockLow 0 11 5 := by unfold blockLow; decide +kernel
private theorem bl_0_11_6 : blockLow 0 11 6 := by unfold blockLow; decide +kernel
private theorem bl_0_11_7 : blockLow 0 11 7 := by unfold blockLow; decide +kernel
private theorem row_0_11 (b : ℕ) (hb : b < 8) : blockLow 0 11 b := by
  interval_cases b
  · exact bl_0_11_0
  · exact bl_0_11_1
  · exact bl_0_11_2
  · exact bl_0_11_3
  · exact bl_0_11_4
  · exact bl_0_11_5
  · exact bl_0_11_6
  · exact bl_0_11_7
private theorem bl_0_12_0 : blockLow 0 12 0 := by unfold blockLow; decide +kernel
private theorem bl_0_12_1 : blockLow 0 12 1 := by unfold blockLow; decide +kernel
private theorem bl_0_12_2 : blockLow 0 12 2 := by unfold blockLow; decide +kernel
private theorem bl_0_12_3 : blockLow 0 12 3 := by unfold blockLow; decide +kernel
private theorem bl_0_12_4 : blockLow 0 12 4 := by unfold blockLow; decide +kernel
private theorem bl_0_12_5 : blockLow 0 12 5 := by unfold blockLow; decide +kernel
private theorem bl_0_12_6 : blockLow 0 12 6 := by unfold blockLow; decide +kernel
private theorem bl_0_12_7 : blockLow 0 12 7 := by unfold blockLow; decide +kernel
private theorem row_0_12 (b : ℕ) (hb : b < 8) : blockLow 0 12 b := by
  interval_cases b
  · exact bl_0_12_0
  · exact bl_0_12_1
  · exact bl_0_12_2
  · exact bl_0_12_3
  · exact bl_0_12_4
  · exact bl_0_12_5
  · exact bl_0_12_6
  · exact bl_0_12_7
private theorem bl_0_13_0 : blockLow 0 13 0 := by unfold blockLow; decide +kernel
private theorem bl_0_13_1 : blockLow 0 13 1 := by unfold blockLow; decide +kernel
private theorem bl_0_13_2 : blockLow 0 13 2 := by unfold blockLow; decide +kernel
private theorem bl_0_13_3 : blockLow 0 13 3 := by unfold blockLow; decide +kernel
private theorem bl_0_13_4 : blockLow 0 13 4 := by unfold blockLow; decide +kernel
private theorem bl_0_13_5 : blockLow 0 13 5 := by unfold blockLow; decide +kernel
private theorem bl_0_13_6 : blockLow 0 13 6 := by unfold blockLow; decide +kernel
private theorem bl_0_13_7 : blockLow 0 13 7 := by unfold blockLow; decide +kernel
private theorem row_0_13 (b : ℕ) (hb : b < 8) : blockLow 0 13 b := by
  interval_cases b
  · exact bl_0_13_0
  · exact bl_0_13_1
  · exact bl_0_13_2
  · exact bl_0_13_3
  · exact bl_0_13_4
  · exact bl_0_13_5
  · exact bl_0_13_6
  · exact bl_0_13_7
private theorem low_0 (v w : ℕ) (hv : v < 14) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0) (h8 : 8 < 0 + 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (0 + 2 * (3 ^ v * w))) := by
  have hdiv : 64 * (w / 64) + w % 64 = w := Nat.div_add_mod w 64
  rw [← hdiv] at hw3 h8 ⊢
  have hbl : blockLow 0 v (w / 64) := by
    have hb : w / 64 < 8 := by omega
    interval_cases v
    · exact row_0_0 (w / 64) hb
    · exact row_0_1 (w / 64) hb
    · exact row_0_2 (w / 64) hb
    · exact row_0_3 (w / 64) hb
    · exact row_0_4 (w / 64) hb
    · exact row_0_5 (w / 64) hb
    · exact row_0_6 (w / 64) hb
    · exact row_0_7 (w / 64) hb
    · exact row_0_8 (w / 64) hb
    · exact row_0_9 (w / 64) hb
    · exact row_0_10 (w / 64) hb
    · exact row_0_11 (w / 64) hb
    · exact row_0_12 (w / 64) hb
    · exact row_0_13 (w / 64) hb
  exact blockLow_sound 0 v (w / 64) (w % 64) (by omega) (Nat.mod_lt w (by decide)) hbl hw3 h8
private theorem bl_2_0_0 : blockLow 2 0 0 := by unfold blockLow; decide +kernel
private theorem bl_2_0_1 : blockLow 2 0 1 := by unfold blockLow; decide +kernel
private theorem bl_2_0_2 : blockLow 2 0 2 := by unfold blockLow; decide +kernel
private theorem bl_2_0_3 : blockLow 2 0 3 := by unfold blockLow; decide +kernel
private theorem bl_2_0_4 : blockLow 2 0 4 := by unfold blockLow; decide +kernel
private theorem bl_2_0_5 : blockLow 2 0 5 := by unfold blockLow; decide +kernel
private theorem bl_2_0_6 : blockLow 2 0 6 := by unfold blockLow; decide +kernel
private theorem bl_2_0_7 : blockLow 2 0 7 := by unfold blockLow; decide +kernel
private theorem row_2_0 (b : ℕ) (hb : b < 8) : blockLow 2 0 b := by
  interval_cases b
  · exact bl_2_0_0
  · exact bl_2_0_1
  · exact bl_2_0_2
  · exact bl_2_0_3
  · exact bl_2_0_4
  · exact bl_2_0_5
  · exact bl_2_0_6
  · exact bl_2_0_7
private theorem bl_2_1_0 : blockLow 2 1 0 := by unfold blockLow; decide +kernel
private theorem bl_2_1_1 : blockLow 2 1 1 := by unfold blockLow; decide +kernel
private theorem bl_2_1_2 : blockLow 2 1 2 := by unfold blockLow; decide +kernel
private theorem bl_2_1_3 : blockLow 2 1 3 := by unfold blockLow; decide +kernel
private theorem bl_2_1_4 : blockLow 2 1 4 := by unfold blockLow; decide +kernel
private theorem bl_2_1_5 : blockLow 2 1 5 := by unfold blockLow; decide +kernel
private theorem bl_2_1_6 : blockLow 2 1 6 := by unfold blockLow; decide +kernel
private theorem bl_2_1_7 : blockLow 2 1 7 := by unfold blockLow; decide +kernel
private theorem row_2_1 (b : ℕ) (hb : b < 8) : blockLow 2 1 b := by
  interval_cases b
  · exact bl_2_1_0
  · exact bl_2_1_1
  · exact bl_2_1_2
  · exact bl_2_1_3
  · exact bl_2_1_4
  · exact bl_2_1_5
  · exact bl_2_1_6
  · exact bl_2_1_7
private theorem bl_2_2_0 : blockLow 2 2 0 := by unfold blockLow; decide +kernel
private theorem bl_2_2_1 : blockLow 2 2 1 := by unfold blockLow; decide +kernel
private theorem bl_2_2_2 : blockLow 2 2 2 := by unfold blockLow; decide +kernel
private theorem bl_2_2_3 : blockLow 2 2 3 := by unfold blockLow; decide +kernel
private theorem bl_2_2_4 : blockLow 2 2 4 := by unfold blockLow; decide +kernel
private theorem bl_2_2_5 : blockLow 2 2 5 := by unfold blockLow; decide +kernel
private theorem bl_2_2_6 : blockLow 2 2 6 := by unfold blockLow; decide +kernel
private theorem bl_2_2_7 : blockLow 2 2 7 := by unfold blockLow; decide +kernel
private theorem row_2_2 (b : ℕ) (hb : b < 8) : blockLow 2 2 b := by
  interval_cases b
  · exact bl_2_2_0
  · exact bl_2_2_1
  · exact bl_2_2_2
  · exact bl_2_2_3
  · exact bl_2_2_4
  · exact bl_2_2_5
  · exact bl_2_2_6
  · exact bl_2_2_7
private theorem bl_2_3_0 : blockLow 2 3 0 := by unfold blockLow; decide +kernel
private theorem bl_2_3_1 : blockLow 2 3 1 := by unfold blockLow; decide +kernel
private theorem bl_2_3_2 : blockLow 2 3 2 := by unfold blockLow; decide +kernel
private theorem bl_2_3_3 : blockLow 2 3 3 := by unfold blockLow; decide +kernel
private theorem bl_2_3_4 : blockLow 2 3 4 := by unfold blockLow; decide +kernel
private theorem bl_2_3_5 : blockLow 2 3 5 := by unfold blockLow; decide +kernel
private theorem bl_2_3_6 : blockLow 2 3 6 := by unfold blockLow; decide +kernel
private theorem bl_2_3_7 : blockLow 2 3 7 := by unfold blockLow; decide +kernel
private theorem row_2_3 (b : ℕ) (hb : b < 8) : blockLow 2 3 b := by
  interval_cases b
  · exact bl_2_3_0
  · exact bl_2_3_1
  · exact bl_2_3_2
  · exact bl_2_3_3
  · exact bl_2_3_4
  · exact bl_2_3_5
  · exact bl_2_3_6
  · exact bl_2_3_7
private theorem bl_2_4_0 : blockLow 2 4 0 := by unfold blockLow; decide +kernel
private theorem bl_2_4_1 : blockLow 2 4 1 := by unfold blockLow; decide +kernel
private theorem bl_2_4_2 : blockLow 2 4 2 := by unfold blockLow; decide +kernel
private theorem bl_2_4_3 : blockLow 2 4 3 := by unfold blockLow; decide +kernel
private theorem bl_2_4_4 : blockLow 2 4 4 := by unfold blockLow; decide +kernel
private theorem bl_2_4_5 : blockLow 2 4 5 := by unfold blockLow; decide +kernel
private theorem bl_2_4_6 : blockLow 2 4 6 := by unfold blockLow; decide +kernel
private theorem bl_2_4_7 : blockLow 2 4 7 := by unfold blockLow; decide +kernel
private theorem row_2_4 (b : ℕ) (hb : b < 8) : blockLow 2 4 b := by
  interval_cases b
  · exact bl_2_4_0
  · exact bl_2_4_1
  · exact bl_2_4_2
  · exact bl_2_4_3
  · exact bl_2_4_4
  · exact bl_2_4_5
  · exact bl_2_4_6
  · exact bl_2_4_7
private theorem bl_2_5_0 : blockLow 2 5 0 := by unfold blockLow; decide +kernel
private theorem bl_2_5_1 : blockLow 2 5 1 := by unfold blockLow; decide +kernel
private theorem bl_2_5_2 : blockLow 2 5 2 := by unfold blockLow; decide +kernel
private theorem bl_2_5_3 : blockLow 2 5 3 := by unfold blockLow; decide +kernel
private theorem bl_2_5_4 : blockLow 2 5 4 := by unfold blockLow; decide +kernel
private theorem bl_2_5_5 : blockLow 2 5 5 := by unfold blockLow; decide +kernel
private theorem bl_2_5_6 : blockLow 2 5 6 := by unfold blockLow; decide +kernel
private theorem bl_2_5_7 : blockLow 2 5 7 := by unfold blockLow; decide +kernel
private theorem row_2_5 (b : ℕ) (hb : b < 8) : blockLow 2 5 b := by
  interval_cases b
  · exact bl_2_5_0
  · exact bl_2_5_1
  · exact bl_2_5_2
  · exact bl_2_5_3
  · exact bl_2_5_4
  · exact bl_2_5_5
  · exact bl_2_5_6
  · exact bl_2_5_7
private theorem bl_2_6_0 : blockLow 2 6 0 := by unfold blockLow; decide +kernel
private theorem bl_2_6_1 : blockLow 2 6 1 := by unfold blockLow; decide +kernel
private theorem bl_2_6_2 : blockLow 2 6 2 := by unfold blockLow; decide +kernel
private theorem bl_2_6_3 : blockLow 2 6 3 := by unfold blockLow; decide +kernel
private theorem bl_2_6_4 : blockLow 2 6 4 := by unfold blockLow; decide +kernel
private theorem bl_2_6_5 : blockLow 2 6 5 := by unfold blockLow; decide +kernel
private theorem bl_2_6_6 : blockLow 2 6 6 := by unfold blockLow; decide +kernel
private theorem bl_2_6_7 : blockLow 2 6 7 := by unfold blockLow; decide +kernel
private theorem row_2_6 (b : ℕ) (hb : b < 8) : blockLow 2 6 b := by
  interval_cases b
  · exact bl_2_6_0
  · exact bl_2_6_1
  · exact bl_2_6_2
  · exact bl_2_6_3
  · exact bl_2_6_4
  · exact bl_2_6_5
  · exact bl_2_6_6
  · exact bl_2_6_7
private theorem bl_2_7_0 : blockLow 2 7 0 := by unfold blockLow; decide +kernel
private theorem bl_2_7_1 : blockLow 2 7 1 := by unfold blockLow; decide +kernel
private theorem bl_2_7_2 : blockLow 2 7 2 := by unfold blockLow; decide +kernel
private theorem bl_2_7_3 : blockLow 2 7 3 := by unfold blockLow; decide +kernel
private theorem bl_2_7_4 : blockLow 2 7 4 := by unfold blockLow; decide +kernel
private theorem bl_2_7_5 : blockLow 2 7 5 := by unfold blockLow; decide +kernel
private theorem bl_2_7_6 : blockLow 2 7 6 := by unfold blockLow; decide +kernel
private theorem bl_2_7_7 : blockLow 2 7 7 := by unfold blockLow; decide +kernel
private theorem row_2_7 (b : ℕ) (hb : b < 8) : blockLow 2 7 b := by
  interval_cases b
  · exact bl_2_7_0
  · exact bl_2_7_1
  · exact bl_2_7_2
  · exact bl_2_7_3
  · exact bl_2_7_4
  · exact bl_2_7_5
  · exact bl_2_7_6
  · exact bl_2_7_7
private theorem bl_2_8_0 : blockLow 2 8 0 := by unfold blockLow; decide +kernel
private theorem bl_2_8_1 : blockLow 2 8 1 := by unfold blockLow; decide +kernel
private theorem bl_2_8_2 : blockLow 2 8 2 := by unfold blockLow; decide +kernel
private theorem bl_2_8_3 : blockLow 2 8 3 := by unfold blockLow; decide +kernel
private theorem bl_2_8_4 : blockLow 2 8 4 := by unfold blockLow; decide +kernel
private theorem bl_2_8_5 : blockLow 2 8 5 := by unfold blockLow; decide +kernel
private theorem bl_2_8_6 : blockLow 2 8 6 := by unfold blockLow; decide +kernel
private theorem bl_2_8_7 : blockLow 2 8 7 := by unfold blockLow; decide +kernel
private theorem row_2_8 (b : ℕ) (hb : b < 8) : blockLow 2 8 b := by
  interval_cases b
  · exact bl_2_8_0
  · exact bl_2_8_1
  · exact bl_2_8_2
  · exact bl_2_8_3
  · exact bl_2_8_4
  · exact bl_2_8_5
  · exact bl_2_8_6
  · exact bl_2_8_7
private theorem bl_2_9_0 : blockLow 2 9 0 := by unfold blockLow; decide +kernel
private theorem bl_2_9_1 : blockLow 2 9 1 := by unfold blockLow; decide +kernel
private theorem bl_2_9_2 : blockLow 2 9 2 := by unfold blockLow; decide +kernel
private theorem bl_2_9_3 : blockLow 2 9 3 := by unfold blockLow; decide +kernel
private theorem bl_2_9_4 : blockLow 2 9 4 := by unfold blockLow; decide +kernel
private theorem bl_2_9_5 : blockLow 2 9 5 := by unfold blockLow; decide +kernel
private theorem bl_2_9_6 : blockLow 2 9 6 := by unfold blockLow; decide +kernel
private theorem bl_2_9_7 : blockLow 2 9 7 := by unfold blockLow; decide +kernel
private theorem row_2_9 (b : ℕ) (hb : b < 8) : blockLow 2 9 b := by
  interval_cases b
  · exact bl_2_9_0
  · exact bl_2_9_1
  · exact bl_2_9_2
  · exact bl_2_9_3
  · exact bl_2_9_4
  · exact bl_2_9_5
  · exact bl_2_9_6
  · exact bl_2_9_7
private theorem bl_2_10_0 : blockLow 2 10 0 := by unfold blockLow; decide +kernel
private theorem bl_2_10_1 : blockLow 2 10 1 := by unfold blockLow; decide +kernel
private theorem bl_2_10_2 : blockLow 2 10 2 := by unfold blockLow; decide +kernel
private theorem bl_2_10_3 : blockLow 2 10 3 := by unfold blockLow; decide +kernel
private theorem bl_2_10_4 : blockLow 2 10 4 := by unfold blockLow; decide +kernel
private theorem bl_2_10_5 : blockLow 2 10 5 := by unfold blockLow; decide +kernel
private theorem bl_2_10_6 : blockLow 2 10 6 := by unfold blockLow; decide +kernel
private theorem bl_2_10_7 : blockLow 2 10 7 := by unfold blockLow; decide +kernel
private theorem row_2_10 (b : ℕ) (hb : b < 8) : blockLow 2 10 b := by
  interval_cases b
  · exact bl_2_10_0
  · exact bl_2_10_1
  · exact bl_2_10_2
  · exact bl_2_10_3
  · exact bl_2_10_4
  · exact bl_2_10_5
  · exact bl_2_10_6
  · exact bl_2_10_7
private theorem bl_2_11_0 : blockLow 2 11 0 := by unfold blockLow; decide +kernel
private theorem bl_2_11_1 : blockLow 2 11 1 := by unfold blockLow; decide +kernel
private theorem bl_2_11_2 : blockLow 2 11 2 := by unfold blockLow; decide +kernel
private theorem bl_2_11_3 : blockLow 2 11 3 := by unfold blockLow; decide +kernel
private theorem bl_2_11_4 : blockLow 2 11 4 := by unfold blockLow; decide +kernel
private theorem bl_2_11_5 : blockLow 2 11 5 := by unfold blockLow; decide +kernel
private theorem bl_2_11_6 : blockLow 2 11 6 := by unfold blockLow; decide +kernel
private theorem bl_2_11_7 : blockLow 2 11 7 := by unfold blockLow; decide +kernel
private theorem row_2_11 (b : ℕ) (hb : b < 8) : blockLow 2 11 b := by
  interval_cases b
  · exact bl_2_11_0
  · exact bl_2_11_1
  · exact bl_2_11_2
  · exact bl_2_11_3
  · exact bl_2_11_4
  · exact bl_2_11_5
  · exact bl_2_11_6
  · exact bl_2_11_7
private theorem bl_2_12_0 : blockLow 2 12 0 := by unfold blockLow; decide +kernel
private theorem bl_2_12_1 : blockLow 2 12 1 := by unfold blockLow; decide +kernel
private theorem bl_2_12_2 : blockLow 2 12 2 := by unfold blockLow; decide +kernel
private theorem bl_2_12_3 : blockLow 2 12 3 := by unfold blockLow; decide +kernel
private theorem bl_2_12_4 : blockLow 2 12 4 := by unfold blockLow; decide +kernel
private theorem bl_2_12_5 : blockLow 2 12 5 := by unfold blockLow; decide +kernel
private theorem bl_2_12_6 : blockLow 2 12 6 := by unfold blockLow; decide +kernel
private theorem bl_2_12_7 : blockLow 2 12 7 := by unfold blockLow; decide +kernel
private theorem row_2_12 (b : ℕ) (hb : b < 8) : blockLow 2 12 b := by
  interval_cases b
  · exact bl_2_12_0
  · exact bl_2_12_1
  · exact bl_2_12_2
  · exact bl_2_12_3
  · exact bl_2_12_4
  · exact bl_2_12_5
  · exact bl_2_12_6
  · exact bl_2_12_7
private theorem bl_2_13_0 : blockLow 2 13 0 := by unfold blockLow; decide +kernel
private theorem bl_2_13_1 : blockLow 2 13 1 := by unfold blockLow; decide +kernel
private theorem bl_2_13_2 : blockLow 2 13 2 := by unfold blockLow; decide +kernel
private theorem bl_2_13_3 : blockLow 2 13 3 := by unfold blockLow; decide +kernel
private theorem bl_2_13_4 : blockLow 2 13 4 := by unfold blockLow; decide +kernel
private theorem bl_2_13_5 : blockLow 2 13 5 := by unfold blockLow; decide +kernel
private theorem bl_2_13_6 : blockLow 2 13 6 := by unfold blockLow; decide +kernel
private theorem bl_2_13_7 : blockLow 2 13 7 := by unfold blockLow; decide +kernel
private theorem row_2_13 (b : ℕ) (hb : b < 8) : blockLow 2 13 b := by
  interval_cases b
  · exact bl_2_13_0
  · exact bl_2_13_1
  · exact bl_2_13_2
  · exact bl_2_13_3
  · exact bl_2_13_4
  · exact bl_2_13_5
  · exact bl_2_13_6
  · exact bl_2_13_7
private theorem low_2 (v w : ℕ) (hv : v < 14) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0) (h8 : 8 < 2 + 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hdiv : 64 * (w / 64) + w % 64 = w := Nat.div_add_mod w 64
  rw [← hdiv] at hw3 h8 ⊢
  have hbl : blockLow 2 v (w / 64) := by
    have hb : w / 64 < 8 := by omega
    interval_cases v
    · exact row_2_0 (w / 64) hb
    · exact row_2_1 (w / 64) hb
    · exact row_2_2 (w / 64) hb
    · exact row_2_3 (w / 64) hb
    · exact row_2_4 (w / 64) hb
    · exact row_2_5 (w / 64) hb
    · exact row_2_6 (w / 64) hb
    · exact row_2_7 (w / 64) hb
    · exact row_2_8 (w / 64) hb
    · exact row_2_9 (w / 64) hb
    · exact row_2_10 (w / 64) hb
    · exact row_2_11 (w / 64) hb
    · exact row_2_12 (w / 64) hb
    · exact row_2_13 (w / 64) hb
  exact blockLow_sound 2 v (w / 64) (w % 64) (by omega) (Nat.mod_lt w (by decide)) hbl hw3 h8
private theorem bl_8_0_0 : blockLow 8 0 0 := by unfold blockLow; decide +kernel
private theorem bl_8_0_1 : blockLow 8 0 1 := by unfold blockLow; decide +kernel
private theorem bl_8_0_2 : blockLow 8 0 2 := by unfold blockLow; decide +kernel
private theorem bl_8_0_3 : blockLow 8 0 3 := by unfold blockLow; decide +kernel
private theorem bl_8_0_4 : blockLow 8 0 4 := by unfold blockLow; decide +kernel
private theorem bl_8_0_5 : blockLow 8 0 5 := by unfold blockLow; decide +kernel
private theorem bl_8_0_6 : blockLow 8 0 6 := by unfold blockLow; decide +kernel
private theorem bl_8_0_7 : blockLow 8 0 7 := by unfold blockLow; decide +kernel
private theorem row_8_0 (b : ℕ) (hb : b < 8) : blockLow 8 0 b := by
  interval_cases b
  · exact bl_8_0_0
  · exact bl_8_0_1
  · exact bl_8_0_2
  · exact bl_8_0_3
  · exact bl_8_0_4
  · exact bl_8_0_5
  · exact bl_8_0_6
  · exact bl_8_0_7
private theorem bl_8_1_0 : blockLow 8 1 0 := by unfold blockLow; decide +kernel
private theorem bl_8_1_1 : blockLow 8 1 1 := by unfold blockLow; decide +kernel
private theorem bl_8_1_2 : blockLow 8 1 2 := by unfold blockLow; decide +kernel
private theorem bl_8_1_3 : blockLow 8 1 3 := by unfold blockLow; decide +kernel
private theorem bl_8_1_4 : blockLow 8 1 4 := by unfold blockLow; decide +kernel
private theorem bl_8_1_5 : blockLow 8 1 5 := by unfold blockLow; decide +kernel
private theorem bl_8_1_6 : blockLow 8 1 6 := by unfold blockLow; decide +kernel
private theorem bl_8_1_7 : blockLow 8 1 7 := by unfold blockLow; decide +kernel
private theorem row_8_1 (b : ℕ) (hb : b < 8) : blockLow 8 1 b := by
  interval_cases b
  · exact bl_8_1_0
  · exact bl_8_1_1
  · exact bl_8_1_2
  · exact bl_8_1_3
  · exact bl_8_1_4
  · exact bl_8_1_5
  · exact bl_8_1_6
  · exact bl_8_1_7
private theorem bl_8_2_0 : blockLow 8 2 0 := by unfold blockLow; decide +kernel
private theorem bl_8_2_1 : blockLow 8 2 1 := by unfold blockLow; decide +kernel
private theorem bl_8_2_2 : blockLow 8 2 2 := by unfold blockLow; decide +kernel
private theorem bl_8_2_3 : blockLow 8 2 3 := by unfold blockLow; decide +kernel
private theorem bl_8_2_4 : blockLow 8 2 4 := by unfold blockLow; decide +kernel
private theorem bl_8_2_5 : blockLow 8 2 5 := by unfold blockLow; decide +kernel
private theorem bl_8_2_6 : blockLow 8 2 6 := by unfold blockLow; decide +kernel
private theorem bl_8_2_7 : blockLow 8 2 7 := by unfold blockLow; decide +kernel
private theorem row_8_2 (b : ℕ) (hb : b < 8) : blockLow 8 2 b := by
  interval_cases b
  · exact bl_8_2_0
  · exact bl_8_2_1
  · exact bl_8_2_2
  · exact bl_8_2_3
  · exact bl_8_2_4
  · exact bl_8_2_5
  · exact bl_8_2_6
  · exact bl_8_2_7
private theorem bl_8_3_0 : blockLow 8 3 0 := by unfold blockLow; decide +kernel
private theorem bl_8_3_1 : blockLow 8 3 1 := by unfold blockLow; decide +kernel
private theorem bl_8_3_2 : blockLow 8 3 2 := by unfold blockLow; decide +kernel
private theorem bl_8_3_3 : blockLow 8 3 3 := by unfold blockLow; decide +kernel
private theorem bl_8_3_4 : blockLow 8 3 4 := by unfold blockLow; decide +kernel
private theorem bl_8_3_5 : blockLow 8 3 5 := by unfold blockLow; decide +kernel
private theorem bl_8_3_6 : blockLow 8 3 6 := by unfold blockLow; decide +kernel
private theorem bl_8_3_7 : blockLow 8 3 7 := by unfold blockLow; decide +kernel
private theorem row_8_3 (b : ℕ) (hb : b < 8) : blockLow 8 3 b := by
  interval_cases b
  · exact bl_8_3_0
  · exact bl_8_3_1
  · exact bl_8_3_2
  · exact bl_8_3_3
  · exact bl_8_3_4
  · exact bl_8_3_5
  · exact bl_8_3_6
  · exact bl_8_3_7
private theorem bl_8_4_0 : blockLow 8 4 0 := by unfold blockLow; decide +kernel
private theorem bl_8_4_1 : blockLow 8 4 1 := by unfold blockLow; decide +kernel
private theorem bl_8_4_2 : blockLow 8 4 2 := by unfold blockLow; decide +kernel
private theorem bl_8_4_3 : blockLow 8 4 3 := by unfold blockLow; decide +kernel
private theorem bl_8_4_4 : blockLow 8 4 4 := by unfold blockLow; decide +kernel
private theorem bl_8_4_5 : blockLow 8 4 5 := by unfold blockLow; decide +kernel
private theorem bl_8_4_6 : blockLow 8 4 6 := by unfold blockLow; decide +kernel
private theorem bl_8_4_7 : blockLow 8 4 7 := by unfold blockLow; decide +kernel
private theorem row_8_4 (b : ℕ) (hb : b < 8) : blockLow 8 4 b := by
  interval_cases b
  · exact bl_8_4_0
  · exact bl_8_4_1
  · exact bl_8_4_2
  · exact bl_8_4_3
  · exact bl_8_4_4
  · exact bl_8_4_5
  · exact bl_8_4_6
  · exact bl_8_4_7
private theorem bl_8_5_0 : blockLow 8 5 0 := by unfold blockLow; decide +kernel
private theorem bl_8_5_1 : blockLow 8 5 1 := by unfold blockLow; decide +kernel
private theorem bl_8_5_2 : blockLow 8 5 2 := by unfold blockLow; decide +kernel
private theorem bl_8_5_3 : blockLow 8 5 3 := by unfold blockLow; decide +kernel
private theorem bl_8_5_4 : blockLow 8 5 4 := by unfold blockLow; decide +kernel
private theorem bl_8_5_5 : blockLow 8 5 5 := by unfold blockLow; decide +kernel
private theorem bl_8_5_6 : blockLow 8 5 6 := by unfold blockLow; decide +kernel
private theorem bl_8_5_7 : blockLow 8 5 7 := by unfold blockLow; decide +kernel
private theorem row_8_5 (b : ℕ) (hb : b < 8) : blockLow 8 5 b := by
  interval_cases b
  · exact bl_8_5_0
  · exact bl_8_5_1
  · exact bl_8_5_2
  · exact bl_8_5_3
  · exact bl_8_5_4
  · exact bl_8_5_5
  · exact bl_8_5_6
  · exact bl_8_5_7
private theorem bl_8_6_0 : blockLow 8 6 0 := by unfold blockLow; decide +kernel
private theorem bl_8_6_1 : blockLow 8 6 1 := by unfold blockLow; decide +kernel
private theorem bl_8_6_2 : blockLow 8 6 2 := by unfold blockLow; decide +kernel
private theorem bl_8_6_3 : blockLow 8 6 3 := by unfold blockLow; decide +kernel
private theorem bl_8_6_4 : blockLow 8 6 4 := by unfold blockLow; decide +kernel
private theorem bl_8_6_5 : blockLow 8 6 5 := by unfold blockLow; decide +kernel
private theorem bl_8_6_6 : blockLow 8 6 6 := by unfold blockLow; decide +kernel
private theorem bl_8_6_7 : blockLow 8 6 7 := by unfold blockLow; decide +kernel
private theorem row_8_6 (b : ℕ) (hb : b < 8) : blockLow 8 6 b := by
  interval_cases b
  · exact bl_8_6_0
  · exact bl_8_6_1
  · exact bl_8_6_2
  · exact bl_8_6_3
  · exact bl_8_6_4
  · exact bl_8_6_5
  · exact bl_8_6_6
  · exact bl_8_6_7
private theorem bl_8_7_0 : blockLow 8 7 0 := by unfold blockLow; decide +kernel
private theorem bl_8_7_1 : blockLow 8 7 1 := by unfold blockLow; decide +kernel
private theorem bl_8_7_2 : blockLow 8 7 2 := by unfold blockLow; decide +kernel
private theorem bl_8_7_3 : blockLow 8 7 3 := by unfold blockLow; decide +kernel
private theorem bl_8_7_4 : blockLow 8 7 4 := by unfold blockLow; decide +kernel
private theorem bl_8_7_5 : blockLow 8 7 5 := by unfold blockLow; decide +kernel
private theorem bl_8_7_6 : blockLow 8 7 6 := by unfold blockLow; decide +kernel
private theorem bl_8_7_7 : blockLow 8 7 7 := by unfold blockLow; decide +kernel
private theorem row_8_7 (b : ℕ) (hb : b < 8) : blockLow 8 7 b := by
  interval_cases b
  · exact bl_8_7_0
  · exact bl_8_7_1
  · exact bl_8_7_2
  · exact bl_8_7_3
  · exact bl_8_7_4
  · exact bl_8_7_5
  · exact bl_8_7_6
  · exact bl_8_7_7
private theorem bl_8_8_0 : blockLow 8 8 0 := by unfold blockLow; decide +kernel
private theorem bl_8_8_1 : blockLow 8 8 1 := by unfold blockLow; decide +kernel
private theorem bl_8_8_2 : blockLow 8 8 2 := by unfold blockLow; decide +kernel
private theorem bl_8_8_3 : blockLow 8 8 3 := by unfold blockLow; decide +kernel
private theorem bl_8_8_4 : blockLow 8 8 4 := by unfold blockLow; decide +kernel
private theorem bl_8_8_5 : blockLow 8 8 5 := by unfold blockLow; decide +kernel
private theorem bl_8_8_6 : blockLow 8 8 6 := by unfold blockLow; decide +kernel
private theorem bl_8_8_7 : blockLow 8 8 7 := by unfold blockLow; decide +kernel
private theorem row_8_8 (b : ℕ) (hb : b < 8) : blockLow 8 8 b := by
  interval_cases b
  · exact bl_8_8_0
  · exact bl_8_8_1
  · exact bl_8_8_2
  · exact bl_8_8_3
  · exact bl_8_8_4
  · exact bl_8_8_5
  · exact bl_8_8_6
  · exact bl_8_8_7
private theorem bl_8_9_0 : blockLow 8 9 0 := by unfold blockLow; decide +kernel
private theorem bl_8_9_1 : blockLow 8 9 1 := by unfold blockLow; decide +kernel
private theorem bl_8_9_2 : blockLow 8 9 2 := by unfold blockLow; decide +kernel
private theorem bl_8_9_3 : blockLow 8 9 3 := by unfold blockLow; decide +kernel
private theorem bl_8_9_4 : blockLow 8 9 4 := by unfold blockLow; decide +kernel
private theorem bl_8_9_5 : blockLow 8 9 5 := by unfold blockLow; decide +kernel
private theorem bl_8_9_6 : blockLow 8 9 6 := by unfold blockLow; decide +kernel
private theorem bl_8_9_7 : blockLow 8 9 7 := by unfold blockLow; decide +kernel
private theorem row_8_9 (b : ℕ) (hb : b < 8) : blockLow 8 9 b := by
  interval_cases b
  · exact bl_8_9_0
  · exact bl_8_9_1
  · exact bl_8_9_2
  · exact bl_8_9_3
  · exact bl_8_9_4
  · exact bl_8_9_5
  · exact bl_8_9_6
  · exact bl_8_9_7
private theorem bl_8_10_0 : blockLow 8 10 0 := by unfold blockLow; decide +kernel
private theorem bl_8_10_1 : blockLow 8 10 1 := by unfold blockLow; decide +kernel
private theorem bl_8_10_2 : blockLow 8 10 2 := by unfold blockLow; decide +kernel
private theorem bl_8_10_3 : blockLow 8 10 3 := by unfold blockLow; decide +kernel
private theorem bl_8_10_4 : blockLow 8 10 4 := by unfold blockLow; decide +kernel
private theorem bl_8_10_5 : blockLow 8 10 5 := by unfold blockLow; decide +kernel
private theorem bl_8_10_6 : blockLow 8 10 6 := by unfold blockLow; decide +kernel
private theorem bl_8_10_7 : blockLow 8 10 7 := by unfold blockLow; decide +kernel
private theorem row_8_10 (b : ℕ) (hb : b < 8) : blockLow 8 10 b := by
  interval_cases b
  · exact bl_8_10_0
  · exact bl_8_10_1
  · exact bl_8_10_2
  · exact bl_8_10_3
  · exact bl_8_10_4
  · exact bl_8_10_5
  · exact bl_8_10_6
  · exact bl_8_10_7
private theorem bl_8_11_0 : blockLow 8 11 0 := by unfold blockLow; decide +kernel
private theorem bl_8_11_1 : blockLow 8 11 1 := by unfold blockLow; decide +kernel
private theorem bl_8_11_2 : blockLow 8 11 2 := by unfold blockLow; decide +kernel
private theorem bl_8_11_3 : blockLow 8 11 3 := by unfold blockLow; decide +kernel
private theorem bl_8_11_4 : blockLow 8 11 4 := by unfold blockLow; decide +kernel
private theorem bl_8_11_5 : blockLow 8 11 5 := by unfold blockLow; decide +kernel
private theorem bl_8_11_6 : blockLow 8 11 6 := by unfold blockLow; decide +kernel
private theorem bl_8_11_7 : blockLow 8 11 7 := by unfold blockLow; decide +kernel
private theorem row_8_11 (b : ℕ) (hb : b < 8) : blockLow 8 11 b := by
  interval_cases b
  · exact bl_8_11_0
  · exact bl_8_11_1
  · exact bl_8_11_2
  · exact bl_8_11_3
  · exact bl_8_11_4
  · exact bl_8_11_5
  · exact bl_8_11_6
  · exact bl_8_11_7
private theorem bl_8_12_0 : blockLow 8 12 0 := by unfold blockLow; decide +kernel
private theorem bl_8_12_1 : blockLow 8 12 1 := by unfold blockLow; decide +kernel
private theorem bl_8_12_2 : blockLow 8 12 2 := by unfold blockLow; decide +kernel
private theorem bl_8_12_3 : blockLow 8 12 3 := by unfold blockLow; decide +kernel
private theorem bl_8_12_4 : blockLow 8 12 4 := by unfold blockLow; decide +kernel
private theorem bl_8_12_5 : blockLow 8 12 5 := by unfold blockLow; decide +kernel
private theorem bl_8_12_6 : blockLow 8 12 6 := by unfold blockLow; decide +kernel
private theorem bl_8_12_7 : blockLow 8 12 7 := by unfold blockLow; decide +kernel
private theorem row_8_12 (b : ℕ) (hb : b < 8) : blockLow 8 12 b := by
  interval_cases b
  · exact bl_8_12_0
  · exact bl_8_12_1
  · exact bl_8_12_2
  · exact bl_8_12_3
  · exact bl_8_12_4
  · exact bl_8_12_5
  · exact bl_8_12_6
  · exact bl_8_12_7
private theorem bl_8_13_0 : blockLow 8 13 0 := by unfold blockLow; decide +kernel
private theorem bl_8_13_1 : blockLow 8 13 1 := by unfold blockLow; decide +kernel
private theorem bl_8_13_2 : blockLow 8 13 2 := by unfold blockLow; decide +kernel
private theorem bl_8_13_3 : blockLow 8 13 3 := by unfold blockLow; decide +kernel
private theorem bl_8_13_4 : blockLow 8 13 4 := by unfold blockLow; decide +kernel
private theorem bl_8_13_5 : blockLow 8 13 5 := by unfold blockLow; decide +kernel
private theorem bl_8_13_6 : blockLow 8 13 6 := by unfold blockLow; decide +kernel
private theorem bl_8_13_7 : blockLow 8 13 7 := by unfold blockLow; decide +kernel
private theorem row_8_13 (b : ℕ) (hb : b < 8) : blockLow 8 13 b := by
  interval_cases b
  · exact bl_8_13_0
  · exact bl_8_13_1
  · exact bl_8_13_2
  · exact bl_8_13_3
  · exact bl_8_13_4
  · exact bl_8_13_5
  · exact bl_8_13_6
  · exact bl_8_13_7
private theorem low_8 (v w : ℕ) (hv : v < 14) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0) (h8 : 8 < 8 + 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hdiv : 64 * (w / 64) + w % 64 = w := Nat.div_add_mod w 64
  rw [← hdiv] at hw3 h8 ⊢
  have hbl : blockLow 8 v (w / 64) := by
    have hb : w / 64 < 8 := by omega
    interval_cases v
    · exact row_8_0 (w / 64) hb
    · exact row_8_1 (w / 64) hb
    · exact row_8_2 (w / 64) hb
    · exact row_8_3 (w / 64) hb
    · exact row_8_4 (w / 64) hb
    · exact row_8_5 (w / 64) hb
    · exact row_8_6 (w / 64) hb
    · exact row_8_7 (w / 64) hb
    · exact row_8_8 (w / 64) hb
    · exact row_8_9 (w / 64) hb
    · exact row_8_10 (w / 64) hb
    · exact row_8_11 (w / 64) hb
    · exact row_8_12 (w / 64) hb
    · exact row_8_13 (w / 64) hb
  exact blockLow_sound 8 v (w / 64) (w % 64) (by omega) (Nat.mod_lt w (by decide)) hbl hw3 h8

private theorem fam0 (v w : ℕ) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0)
    (h8 : 8 < 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  by_cases hv14 : v < 14
  · simpa only [zero_add] using low_0 v w hv14 hw hw3 (by simpa only [zero_add] using h8)
  by_cases hv22 : v < 22
  · rcases h0_15_all w hw with h0 | h97 | h466 | hdig
    · exact absurd h0 hw3
    · subst h97; simpa only [zero_add] using ex_0_97_all v (by omega) hv22
    · subst h466; simpa only [zero_add] using ex_0_466_all v (by omega) hv22
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hdig
      exact valDigit0_15 v w i (by omega) hi hd
  · have hdig := (h0_23_all w hw).resolve_left hw3
    obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ hdig
    exact valDigit0_23 v w i (by omega) hi hd

private theorem fam2 (v w : ℕ) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0)
    (h8 : 8 < 2 + 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  by_cases hv14 : v < 14
  · exact low_2 v w hv14 hw hw3 h8
  · have hdig := (h2_15_all w hw).resolve_left hw3
    obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hdig
    exact valDigit2_15 v w i (by omega) hi hd

private theorem fam8 (v w : ℕ) (hw : w ≤ 500) (hw3 : w % 3 ≠ 0)
    (h8 : 8 < 8 + 2 * (3 ^ v * w)) : 2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  by_cases hv14 : v < 14
  · exact low_8 v w hv14 hw hw3 h8
  by_cases hv22 : v < 22
  · rcases h8_15_all w hw with h0 | h427 | hdig
    · exact absurd h0 hw3
    · subst h427; exact ex_8_427_all v (by omega) hv22
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hdig
      exact valDigit8_15 v w i (by omega) hi hd
  · have hdig := (h8_23_all w hw).resolve_left hw3
    obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ hdig
    exact valDigit8_23 v w i (by omega) hi hd

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1.H2 := by
  intro v w hw hw3
  exact ⟨fam0 v w hw hw3, fam2 v w hw hw3, fam8 v w hw hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H2.main
