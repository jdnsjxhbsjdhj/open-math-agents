import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 0, 2, and 8 with v >= 9 and
500 < w <= 5000 (w % 3 != 0):
* First, the 10-digit linear valuation filter (valid for every v >= 9) eliminates
  all but 40 (shift 0), 36 (shift 2), and 38 (shift 8) values of w in 71 blocks of 64.
* For those remaining w:
  - v >= 22 is discharged uniformly by the 23-digit linear valuation filter (zero exceptions).
  - 14 <= v < 22 is discharged by the 15-digit linear valuation filter except for 8 values
    of w total, checked directly modulo 3 ^ 48.
  - 9 <= v < 14 is checked directly modulo 3 ^ 48 across the surviving w values.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
  (valDigit0_15 valDigit0_23 valDigit2_15 valDigit2_23 valDigit8_15 valDigit8_23)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
  (valDigit0_10 valDigit2_10 valDigit8_10)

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

private def M48 : ℕ := 3 ^ 48

private def exListOk (s v : ℕ) (ws : List ℕ) : Prop :=
  let base := basePow M48 v
  ∀ w ∈ ws, hasTwo 48 ((2 ^ s * powMod M48 base 13 w) % M48) = true

private theorem exListOk_sound (s v : ℕ) (ws : List ℕ) (hok : exListOk s v ws)
    (w : ℕ) (hw : w ∈ ws) (hlt : w < 2 ^ 13) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have h := hok w hw
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod M48 (basePow M48 v) 13 w) % M48 =
      2 ^ (s + 2 * (3 ^ v * w)) % M48 := by
    rw [powMod_eq M48 (basePow M48 v) 13 w hlt, basePow_eq M48 v, hpow]
    have hp : (4 ^ (3 ^ v) % M48) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M48] :=
      (Nat.mod_modEq _ _).pow w
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  obtain ⟨i, hi, hdig⟩ := hasTwoSound 48 _ h
  apply digitTwo (i := i)
  rw [digitModPow _ 48 i hi, show (3 : ℕ) ^ 48 = M48 from rfl, ← hmod]
  exact hdig

private def block10 (c : ℕ) (exc : List ℕ) (b : ℕ) : Prop :=
  ∀ w ∈ Finset.Icc (501 + 64 * b) (501 + 64 * b + 63),
    w % 3 = 0 ∨ w ∈ exc ∨ hasTwo 10 ((c * w) % 3 ^ 10) = true

private def exc10_0 : List ℕ := [679, 817, 886, 907, 949, 1084, 1177, 1273, 1312, 1480, 1789, 1858, 1879, 1894, 2047, 2086, 2164, 2182, 2230, 2329, 2452, 2668, 2866, 2893, 3073, 3094, 3262, 3742, 3910, 3931, 4111, 4138, 4336, 4552, 4675, 4774, 4822, 4840, 4918, 4957]
private def exc15_0 : List ℕ := [679, 4111, 4552, 4822]

private theorem b10_0_0 : block10 42217 exc10_0 0 := by unfold block10; decide +kernel
private theorem b10_0_1 : block10 42217 exc10_0 1 := by unfold block10; decide +kernel
private theorem b10_0_2 : block10 42217 exc10_0 2 := by unfold block10; decide +kernel
private theorem b10_0_3 : block10 42217 exc10_0 3 := by unfold block10; decide +kernel
private theorem b10_0_4 : block10 42217 exc10_0 4 := by unfold block10; decide +kernel
private theorem b10_0_5 : block10 42217 exc10_0 5 := by unfold block10; decide +kernel
private theorem b10_0_6 : block10 42217 exc10_0 6 := by unfold block10; decide +kernel
private theorem b10_0_7 : block10 42217 exc10_0 7 := by unfold block10; decide +kernel
private theorem b10_0_8 : block10 42217 exc10_0 8 := by unfold block10; decide +kernel
private theorem b10_0_9 : block10 42217 exc10_0 9 := by unfold block10; decide +kernel
private theorem b10_0_10 : block10 42217 exc10_0 10 := by unfold block10; decide +kernel
private theorem b10_0_11 : block10 42217 exc10_0 11 := by unfold block10; decide +kernel
private theorem b10_0_12 : block10 42217 exc10_0 12 := by unfold block10; decide +kernel
private theorem b10_0_13 : block10 42217 exc10_0 13 := by unfold block10; decide +kernel
private theorem b10_0_14 : block10 42217 exc10_0 14 := by unfold block10; decide +kernel
private theorem b10_0_15 : block10 42217 exc10_0 15 := by unfold block10; decide +kernel
private theorem b10_0_16 : block10 42217 exc10_0 16 := by unfold block10; decide +kernel
private theorem b10_0_17 : block10 42217 exc10_0 17 := by unfold block10; decide +kernel
private theorem b10_0_18 : block10 42217 exc10_0 18 := by unfold block10; decide +kernel
private theorem b10_0_19 : block10 42217 exc10_0 19 := by unfold block10; decide +kernel
private theorem b10_0_20 : block10 42217 exc10_0 20 := by unfold block10; decide +kernel
private theorem b10_0_21 : block10 42217 exc10_0 21 := by unfold block10; decide +kernel
private theorem b10_0_22 : block10 42217 exc10_0 22 := by unfold block10; decide +kernel
private theorem b10_0_23 : block10 42217 exc10_0 23 := by unfold block10; decide +kernel
private theorem b10_0_24 : block10 42217 exc10_0 24 := by unfold block10; decide +kernel
private theorem b10_0_25 : block10 42217 exc10_0 25 := by unfold block10; decide +kernel
private theorem b10_0_26 : block10 42217 exc10_0 26 := by unfold block10; decide +kernel
private theorem b10_0_27 : block10 42217 exc10_0 27 := by unfold block10; decide +kernel
private theorem b10_0_28 : block10 42217 exc10_0 28 := by unfold block10; decide +kernel
private theorem b10_0_29 : block10 42217 exc10_0 29 := by unfold block10; decide +kernel
private theorem b10_0_30 : block10 42217 exc10_0 30 := by unfold block10; decide +kernel
private theorem b10_0_31 : block10 42217 exc10_0 31 := by unfold block10; decide +kernel
private theorem b10_0_32 : block10 42217 exc10_0 32 := by unfold block10; decide +kernel
private theorem b10_0_33 : block10 42217 exc10_0 33 := by unfold block10; decide +kernel
private theorem b10_0_34 : block10 42217 exc10_0 34 := by unfold block10; decide +kernel
private theorem b10_0_35 : block10 42217 exc10_0 35 := by unfold block10; decide +kernel
private theorem b10_0_36 : block10 42217 exc10_0 36 := by unfold block10; decide +kernel
private theorem b10_0_37 : block10 42217 exc10_0 37 := by unfold block10; decide +kernel
private theorem b10_0_38 : block10 42217 exc10_0 38 := by unfold block10; decide +kernel
private theorem b10_0_39 : block10 42217 exc10_0 39 := by unfold block10; decide +kernel
private theorem b10_0_40 : block10 42217 exc10_0 40 := by unfold block10; decide +kernel
private theorem b10_0_41 : block10 42217 exc10_0 41 := by unfold block10; decide +kernel
private theorem b10_0_42 : block10 42217 exc10_0 42 := by unfold block10; decide +kernel
private theorem b10_0_43 : block10 42217 exc10_0 43 := by unfold block10; decide +kernel
private theorem b10_0_44 : block10 42217 exc10_0 44 := by unfold block10; decide +kernel
private theorem b10_0_45 : block10 42217 exc10_0 45 := by unfold block10; decide +kernel
private theorem b10_0_46 : block10 42217 exc10_0 46 := by unfold block10; decide +kernel
private theorem b10_0_47 : block10 42217 exc10_0 47 := by unfold block10; decide +kernel
private theorem b10_0_48 : block10 42217 exc10_0 48 := by unfold block10; decide +kernel
private theorem b10_0_49 : block10 42217 exc10_0 49 := by unfold block10; decide +kernel
private theorem b10_0_50 : block10 42217 exc10_0 50 := by unfold block10; decide +kernel
private theorem b10_0_51 : block10 42217 exc10_0 51 := by unfold block10; decide +kernel
private theorem b10_0_52 : block10 42217 exc10_0 52 := by unfold block10; decide +kernel
private theorem b10_0_53 : block10 42217 exc10_0 53 := by unfold block10; decide +kernel
private theorem b10_0_54 : block10 42217 exc10_0 54 := by unfold block10; decide +kernel
private theorem b10_0_55 : block10 42217 exc10_0 55 := by unfold block10; decide +kernel
private theorem b10_0_56 : block10 42217 exc10_0 56 := by unfold block10; decide +kernel
private theorem b10_0_57 : block10 42217 exc10_0 57 := by unfold block10; decide +kernel
private theorem b10_0_58 : block10 42217 exc10_0 58 := by unfold block10; decide +kernel
private theorem b10_0_59 : block10 42217 exc10_0 59 := by unfold block10; decide +kernel
private theorem b10_0_60 : block10 42217 exc10_0 60 := by unfold block10; decide +kernel
private theorem b10_0_61 : block10 42217 exc10_0 61 := by unfold block10; decide +kernel
private theorem b10_0_62 : block10 42217 exc10_0 62 := by unfold block10; decide +kernel
private theorem b10_0_63 : block10 42217 exc10_0 63 := by unfold block10; decide +kernel
private theorem b10_0_64 : block10 42217 exc10_0 64 := by unfold block10; decide +kernel
private theorem b10_0_65 : block10 42217 exc10_0 65 := by unfold block10; decide +kernel
private theorem b10_0_66 : block10 42217 exc10_0 66 := by unfold block10; decide +kernel
private theorem b10_0_67 : block10 42217 exc10_0 67 := by unfold block10; decide +kernel
private theorem b10_0_68 : block10 42217 exc10_0 68 := by unfold block10; decide +kernel
private theorem b10_0_69 : block10 42217 exc10_0 69 := by unfold block10; decide +kernel
private theorem b10_0_70 : block10 42217 exc10_0 70 := by unfold block10; decide +kernel
private theorem b10_0_all (b : ℕ) (hb : b < 71) : block10 42217 exc10_0 b := by
  interval_cases b
  · exact b10_0_0
  · exact b10_0_1
  · exact b10_0_2
  · exact b10_0_3
  · exact b10_0_4
  · exact b10_0_5
  · exact b10_0_6
  · exact b10_0_7
  · exact b10_0_8
  · exact b10_0_9
  · exact b10_0_10
  · exact b10_0_11
  · exact b10_0_12
  · exact b10_0_13
  · exact b10_0_14
  · exact b10_0_15
  · exact b10_0_16
  · exact b10_0_17
  · exact b10_0_18
  · exact b10_0_19
  · exact b10_0_20
  · exact b10_0_21
  · exact b10_0_22
  · exact b10_0_23
  · exact b10_0_24
  · exact b10_0_25
  · exact b10_0_26
  · exact b10_0_27
  · exact b10_0_28
  · exact b10_0_29
  · exact b10_0_30
  · exact b10_0_31
  · exact b10_0_32
  · exact b10_0_33
  · exact b10_0_34
  · exact b10_0_35
  · exact b10_0_36
  · exact b10_0_37
  · exact b10_0_38
  · exact b10_0_39
  · exact b10_0_40
  · exact b10_0_41
  · exact b10_0_42
  · exact b10_0_43
  · exact b10_0_44
  · exact b10_0_45
  · exact b10_0_46
  · exact b10_0_47
  · exact b10_0_48
  · exact b10_0_49
  · exact b10_0_50
  · exact b10_0_51
  · exact b10_0_52
  · exact b10_0_53
  · exact b10_0_54
  · exact b10_0_55
  · exact b10_0_56
  · exact b10_0_57
  · exact b10_0_58
  · exact b10_0_59
  · exact b10_0_60
  · exact b10_0_61
  · exact b10_0_62
  · exact b10_0_63
  · exact b10_0_64
  · exact b10_0_65
  · exact b10_0_66
  · exact b10_0_67
  · exact b10_0_68
  · exact b10_0_69
  · exact b10_0_70
private theorem e23_0 : ∀ w ∈ exc10_0, hasTwo 23 ((73457824903 * w) % 3 ^ 23) = true := by decide +kernel
private theorem e15_0 : ∀ w ∈ exc10_0, w ∈ exc15_0 ∨ hasTwo 15 ((5769970 * w) % 3 ^ 15) = true := by decide +kernel
private theorem low_0_9 : exListOk 0 9 exc10_0 := by unfold exListOk; decide +kernel
private theorem low_0_10 : exListOk 0 10 exc10_0 := by unfold exListOk; decide +kernel
private theorem low_0_11 : exListOk 0 11 exc10_0 := by unfold exListOk; decide +kernel
private theorem low_0_12 : exListOk 0 12 exc10_0 := by unfold exListOk; decide +kernel
private theorem low_0_13 : exListOk 0 13 exc10_0 := by unfold exListOk; decide +kernel
private theorem mid_0_14 : exListOk 0 14 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_15 : exListOk 0 15 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_16 : exListOk 0 16 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_17 : exListOk 0 17 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_18 : exListOk 0 18 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_19 : exListOk 0 19 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_20 : exListOk 0 20 exc15_0 := by unfold exListOk; decide +kernel
private theorem mid_0_21 : exListOk 0 21 exc15_0 := by unfold exListOk; decide +kernel

private theorem solve_0 (v w : ℕ) (hv : 9 ≤ v) (hlo : 500 < w) (hhi : w ≤ 5000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 501) / 64
  have hb : b < 71 := by dsimp only [b]; omega
  have hmem : w ∈ Finset.Icc (501 + 64 * b) (501 + 64 * b + 63) := by
    rw [Finset.mem_Icc]; dsimp only [b]; omega
  rcases b10_0_all b hb w hmem with h3 | hexc | h10
  · exact absurd h3 hw3
  · by_cases hv22 : 22 ≤ v
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ (e23_0 w hexc)
      exact valDigit0_23 v w i hv22 hi hd
    by_cases hv14 : 14 ≤ v
    · rcases e15_0 w hexc with he15 | h15
      · have hlt : w < 2 ^ 13 := by omega
        have hvlt : v < 22 := by omega
        interval_cases v
        · simpa only [zero_add] using exListOk_sound 0 14 exc15_0 mid_0_14 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 15 exc15_0 mid_0_15 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 16 exc15_0 mid_0_16 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 17 exc15_0 mid_0_17 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 18 exc15_0 mid_0_18 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 19 exc15_0 mid_0_19 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 20 exc15_0 mid_0_20 w he15 hlt
        · simpa only [zero_add] using exListOk_sound 0 21 exc15_0 mid_0_21 w he15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit0_15 v w i hv14 hi hd
    · have hlt : w < 2 ^ 13 := by omega
      have hvlt : v < 14 := by omega
      interval_cases v
      · simpa only [zero_add] using exListOk_sound 0 9 exc10_0 low_0_9 w hexc hlt
      · simpa only [zero_add] using exListOk_sound 0 10 exc10_0 low_0_10 w hexc hlt
      · simpa only [zero_add] using exListOk_sound 0 11 exc10_0 low_0_11 w hexc hlt
      · simpa only [zero_add] using exListOk_sound 0 12 exc10_0 low_0_12 w hexc hlt
      · simpa only [zero_add] using exListOk_sound 0 13 exc10_0 low_0_13 w hexc hlt
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit0_10 v w i hv hi hd

private def exc10_2 : List ℕ := [541, 613, 667, 1084, 1138, 1210, 1381, 1423, 1480, 1858, 1894, 1909, 2080, 2110, 2215, 2287, 2425, 2458, 2515, 2539, 2557, 2809, 2971, 3028, 3073, 3181, 3187, 3271, 3502, 3829, 4258, 4315, 4483, 4486, 4612, 4726]
private def exc15_2 : List ℕ := [1138]

private theorem b10_2_0 : block10 50770 exc10_2 0 := by unfold block10; decide +kernel
private theorem b10_2_1 : block10 50770 exc10_2 1 := by unfold block10; decide +kernel
private theorem b10_2_2 : block10 50770 exc10_2 2 := by unfold block10; decide +kernel
private theorem b10_2_3 : block10 50770 exc10_2 3 := by unfold block10; decide +kernel
private theorem b10_2_4 : block10 50770 exc10_2 4 := by unfold block10; decide +kernel
private theorem b10_2_5 : block10 50770 exc10_2 5 := by unfold block10; decide +kernel
private theorem b10_2_6 : block10 50770 exc10_2 6 := by unfold block10; decide +kernel
private theorem b10_2_7 : block10 50770 exc10_2 7 := by unfold block10; decide +kernel
private theorem b10_2_8 : block10 50770 exc10_2 8 := by unfold block10; decide +kernel
private theorem b10_2_9 : block10 50770 exc10_2 9 := by unfold block10; decide +kernel
private theorem b10_2_10 : block10 50770 exc10_2 10 := by unfold block10; decide +kernel
private theorem b10_2_11 : block10 50770 exc10_2 11 := by unfold block10; decide +kernel
private theorem b10_2_12 : block10 50770 exc10_2 12 := by unfold block10; decide +kernel
private theorem b10_2_13 : block10 50770 exc10_2 13 := by unfold block10; decide +kernel
private theorem b10_2_14 : block10 50770 exc10_2 14 := by unfold block10; decide +kernel
private theorem b10_2_15 : block10 50770 exc10_2 15 := by unfold block10; decide +kernel
private theorem b10_2_16 : block10 50770 exc10_2 16 := by unfold block10; decide +kernel
private theorem b10_2_17 : block10 50770 exc10_2 17 := by unfold block10; decide +kernel
private theorem b10_2_18 : block10 50770 exc10_2 18 := by unfold block10; decide +kernel
private theorem b10_2_19 : block10 50770 exc10_2 19 := by unfold block10; decide +kernel
private theorem b10_2_20 : block10 50770 exc10_2 20 := by unfold block10; decide +kernel
private theorem b10_2_21 : block10 50770 exc10_2 21 := by unfold block10; decide +kernel
private theorem b10_2_22 : block10 50770 exc10_2 22 := by unfold block10; decide +kernel
private theorem b10_2_23 : block10 50770 exc10_2 23 := by unfold block10; decide +kernel
private theorem b10_2_24 : block10 50770 exc10_2 24 := by unfold block10; decide +kernel
private theorem b10_2_25 : block10 50770 exc10_2 25 := by unfold block10; decide +kernel
private theorem b10_2_26 : block10 50770 exc10_2 26 := by unfold block10; decide +kernel
private theorem b10_2_27 : block10 50770 exc10_2 27 := by unfold block10; decide +kernel
private theorem b10_2_28 : block10 50770 exc10_2 28 := by unfold block10; decide +kernel
private theorem b10_2_29 : block10 50770 exc10_2 29 := by unfold block10; decide +kernel
private theorem b10_2_30 : block10 50770 exc10_2 30 := by unfold block10; decide +kernel
private theorem b10_2_31 : block10 50770 exc10_2 31 := by unfold block10; decide +kernel
private theorem b10_2_32 : block10 50770 exc10_2 32 := by unfold block10; decide +kernel
private theorem b10_2_33 : block10 50770 exc10_2 33 := by unfold block10; decide +kernel
private theorem b10_2_34 : block10 50770 exc10_2 34 := by unfold block10; decide +kernel
private theorem b10_2_35 : block10 50770 exc10_2 35 := by unfold block10; decide +kernel
private theorem b10_2_36 : block10 50770 exc10_2 36 := by unfold block10; decide +kernel
private theorem b10_2_37 : block10 50770 exc10_2 37 := by unfold block10; decide +kernel
private theorem b10_2_38 : block10 50770 exc10_2 38 := by unfold block10; decide +kernel
private theorem b10_2_39 : block10 50770 exc10_2 39 := by unfold block10; decide +kernel
private theorem b10_2_40 : block10 50770 exc10_2 40 := by unfold block10; decide +kernel
private theorem b10_2_41 : block10 50770 exc10_2 41 := by unfold block10; decide +kernel
private theorem b10_2_42 : block10 50770 exc10_2 42 := by unfold block10; decide +kernel
private theorem b10_2_43 : block10 50770 exc10_2 43 := by unfold block10; decide +kernel
private theorem b10_2_44 : block10 50770 exc10_2 44 := by unfold block10; decide +kernel
private theorem b10_2_45 : block10 50770 exc10_2 45 := by unfold block10; decide +kernel
private theorem b10_2_46 : block10 50770 exc10_2 46 := by unfold block10; decide +kernel
private theorem b10_2_47 : block10 50770 exc10_2 47 := by unfold block10; decide +kernel
private theorem b10_2_48 : block10 50770 exc10_2 48 := by unfold block10; decide +kernel
private theorem b10_2_49 : block10 50770 exc10_2 49 := by unfold block10; decide +kernel
private theorem b10_2_50 : block10 50770 exc10_2 50 := by unfold block10; decide +kernel
private theorem b10_2_51 : block10 50770 exc10_2 51 := by unfold block10; decide +kernel
private theorem b10_2_52 : block10 50770 exc10_2 52 := by unfold block10; decide +kernel
private theorem b10_2_53 : block10 50770 exc10_2 53 := by unfold block10; decide +kernel
private theorem b10_2_54 : block10 50770 exc10_2 54 := by unfold block10; decide +kernel
private theorem b10_2_55 : block10 50770 exc10_2 55 := by unfold block10; decide +kernel
private theorem b10_2_56 : block10 50770 exc10_2 56 := by unfold block10; decide +kernel
private theorem b10_2_57 : block10 50770 exc10_2 57 := by unfold block10; decide +kernel
private theorem b10_2_58 : block10 50770 exc10_2 58 := by unfold block10; decide +kernel
private theorem b10_2_59 : block10 50770 exc10_2 59 := by unfold block10; decide +kernel
private theorem b10_2_60 : block10 50770 exc10_2 60 := by unfold block10; decide +kernel
private theorem b10_2_61 : block10 50770 exc10_2 61 := by unfold block10; decide +kernel
private theorem b10_2_62 : block10 50770 exc10_2 62 := by unfold block10; decide +kernel
private theorem b10_2_63 : block10 50770 exc10_2 63 := by unfold block10; decide +kernel
private theorem b10_2_64 : block10 50770 exc10_2 64 := by unfold block10; decide +kernel
private theorem b10_2_65 : block10 50770 exc10_2 65 := by unfold block10; decide +kernel
private theorem b10_2_66 : block10 50770 exc10_2 66 := by unfold block10; decide +kernel
private theorem b10_2_67 : block10 50770 exc10_2 67 := by unfold block10; decide +kernel
private theorem b10_2_68 : block10 50770 exc10_2 68 := by unfold block10; decide +kernel
private theorem b10_2_69 : block10 50770 exc10_2 69 := by unfold block10; decide +kernel
private theorem b10_2_70 : block10 50770 exc10_2 70 := by unfold block10; decide +kernel
private theorem b10_2_all (b : ℕ) (hb : b < 71) : block10 50770 exc10_2 b := by
  interval_cases b
  · exact b10_2_0
  · exact b10_2_1
  · exact b10_2_2
  · exact b10_2_3
  · exact b10_2_4
  · exact b10_2_5
  · exact b10_2_6
  · exact b10_2_7
  · exact b10_2_8
  · exact b10_2_9
  · exact b10_2_10
  · exact b10_2_11
  · exact b10_2_12
  · exact b10_2_13
  · exact b10_2_14
  · exact b10_2_15
  · exact b10_2_16
  · exact b10_2_17
  · exact b10_2_18
  · exact b10_2_19
  · exact b10_2_20
  · exact b10_2_21
  · exact b10_2_22
  · exact b10_2_23
  · exact b10_2_24
  · exact b10_2_25
  · exact b10_2_26
  · exact b10_2_27
  · exact b10_2_28
  · exact b10_2_29
  · exact b10_2_30
  · exact b10_2_31
  · exact b10_2_32
  · exact b10_2_33
  · exact b10_2_34
  · exact b10_2_35
  · exact b10_2_36
  · exact b10_2_37
  · exact b10_2_38
  · exact b10_2_39
  · exact b10_2_40
  · exact b10_2_41
  · exact b10_2_42
  · exact b10_2_43
  · exact b10_2_44
  · exact b10_2_45
  · exact b10_2_46
  · exact b10_2_47
  · exact b10_2_48
  · exact b10_2_49
  · exact b10_2_50
  · exact b10_2_51
  · exact b10_2_52
  · exact b10_2_53
  · exact b10_2_54
  · exact b10_2_55
  · exact b10_2_56
  · exact b10_2_57
  · exact b10_2_58
  · exact b10_2_59
  · exact b10_2_60
  · exact b10_2_61
  · exact b10_2_62
  · exact b10_2_63
  · exact b10_2_64
  · exact b10_2_65
  · exact b10_2_66
  · exact b10_2_67
  · exact b10_2_68
  · exact b10_2_69
  · exact b10_2_70
private theorem e23_2 : ∀ w ∈ exc10_2, hasTwo 23 ((11401763131 * w) % 3 ^ 23) = true := by decide +kernel
private theorem e15_2 : ∀ w ∈ exc10_2, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by decide +kernel
private theorem low_2_9 : exListOk 2 9 exc10_2 := by unfold exListOk; decide +kernel
private theorem low_2_10 : exListOk 2 10 exc10_2 := by unfold exListOk; decide +kernel
private theorem low_2_11 : exListOk 2 11 exc10_2 := by unfold exListOk; decide +kernel
private theorem low_2_12 : exListOk 2 12 exc10_2 := by unfold exListOk; decide +kernel
private theorem low_2_13 : exListOk 2 13 exc10_2 := by unfold exListOk; decide +kernel
private theorem mid_2_14 : exListOk 2 14 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_15 : exListOk 2 15 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_16 : exListOk 2 16 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_17 : exListOk 2 17 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_18 : exListOk 2 18 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_19 : exListOk 2 19 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_20 : exListOk 2 20 exc15_2 := by unfold exListOk; decide +kernel
private theorem mid_2_21 : exListOk 2 21 exc15_2 := by unfold exListOk; decide +kernel

private theorem solve_2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 500 < w) (hhi : w ≤ 5000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 501) / 64
  have hb : b < 71 := by dsimp only [b]; omega
  have hmem : w ∈ Finset.Icc (501 + 64 * b) (501 + 64 * b + 63) := by
    rw [Finset.mem_Icc]; dsimp only [b]; omega
  rcases b10_2_all b hb w hmem with h3 | hexc | h10
  · exact absurd h3 hw3
  · by_cases hv22 : 22 ≤ v
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ (e23_2 w hexc)
      exact valDigit2_23 v w i hv22 hi hd
    by_cases hv14 : 14 ≤ v
    · rcases e15_2 w hexc with he15 | h15
      · have hlt : w < 2 ^ 13 := by omega
        have hvlt : v < 22 := by omega
        interval_cases v
        · exact exListOk_sound 2 14 exc15_2 mid_2_14 w he15 hlt
        · exact exListOk_sound 2 15 exc15_2 mid_2_15 w he15 hlt
        · exact exListOk_sound 2 16 exc15_2 mid_2_16 w he15 hlt
        · exact exListOk_sound 2 17 exc15_2 mid_2_17 w he15 hlt
        · exact exListOk_sound 2 18 exc15_2 mid_2_18 w he15 hlt
        · exact exListOk_sound 2 19 exc15_2 mid_2_19 w he15 hlt
        · exact exListOk_sound 2 20 exc15_2 mid_2_20 w he15 hlt
        · exact exListOk_sound 2 21 exc15_2 mid_2_21 w he15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit2_15 v w i hv14 hi hd
    · have hlt : w < 2 ^ 13 := by omega
      have hvlt : v < 14 := by omega
      interval_cases v
      · exact exListOk_sound 2 9 exc10_2 low_2_9 w hexc hlt
      · exact exListOk_sound 2 10 exc10_2 low_2_10 w hexc hlt
      · exact exListOk_sound 2 11 exc10_2 low_2_11 w hexc hlt
      · exact exListOk_sound 2 12 exc10_2 low_2_12 w hexc hlt
      · exact exListOk_sound 2 13 exc10_2 low_2_13 w hexc hlt
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit2_10 v w i hv hi hd

private def exc10_8 : List ℕ := [523, 559, 634, 685, 712, 1045, 1099, 1453, 1495, 1504, 1615, 1765, 1768, 1900, 2092, 2314, 2476, 2614, 2695, 2848, 3073, 3142, 3181, 3469, 3556, 3577, 3628, 3802, 3955, 4036, 4042, 4285, 4438, 4558, 4663, 4744, 4882, 4897, 5035]
private def exc15_8 : List ℕ := [1453, 1768, 3802]

private theorem b10_8_0 : block10 1585 exc10_8 0 := by unfold block10; decide +kernel
private theorem b10_8_1 : block10 1585 exc10_8 1 := by unfold block10; decide +kernel
private theorem b10_8_2 : block10 1585 exc10_8 2 := by unfold block10; decide +kernel
private theorem b10_8_3 : block10 1585 exc10_8 3 := by unfold block10; decide +kernel
private theorem b10_8_4 : block10 1585 exc10_8 4 := by unfold block10; decide +kernel
private theorem b10_8_5 : block10 1585 exc10_8 5 := by unfold block10; decide +kernel
private theorem b10_8_6 : block10 1585 exc10_8 6 := by unfold block10; decide +kernel
private theorem b10_8_7 : block10 1585 exc10_8 7 := by unfold block10; decide +kernel
private theorem b10_8_8 : block10 1585 exc10_8 8 := by unfold block10; decide +kernel
private theorem b10_8_9 : block10 1585 exc10_8 9 := by unfold block10; decide +kernel
private theorem b10_8_10 : block10 1585 exc10_8 10 := by unfold block10; decide +kernel
private theorem b10_8_11 : block10 1585 exc10_8 11 := by unfold block10; decide +kernel
private theorem b10_8_12 : block10 1585 exc10_8 12 := by unfold block10; decide +kernel
private theorem b10_8_13 : block10 1585 exc10_8 13 := by unfold block10; decide +kernel
private theorem b10_8_14 : block10 1585 exc10_8 14 := by unfold block10; decide +kernel
private theorem b10_8_15 : block10 1585 exc10_8 15 := by unfold block10; decide +kernel
private theorem b10_8_16 : block10 1585 exc10_8 16 := by unfold block10; decide +kernel
private theorem b10_8_17 : block10 1585 exc10_8 17 := by unfold block10; decide +kernel
private theorem b10_8_18 : block10 1585 exc10_8 18 := by unfold block10; decide +kernel
private theorem b10_8_19 : block10 1585 exc10_8 19 := by unfold block10; decide +kernel
private theorem b10_8_20 : block10 1585 exc10_8 20 := by unfold block10; decide +kernel
private theorem b10_8_21 : block10 1585 exc10_8 21 := by unfold block10; decide +kernel
private theorem b10_8_22 : block10 1585 exc10_8 22 := by unfold block10; decide +kernel
private theorem b10_8_23 : block10 1585 exc10_8 23 := by unfold block10; decide +kernel
private theorem b10_8_24 : block10 1585 exc10_8 24 := by unfold block10; decide +kernel
private theorem b10_8_25 : block10 1585 exc10_8 25 := by unfold block10; decide +kernel
private theorem b10_8_26 : block10 1585 exc10_8 26 := by unfold block10; decide +kernel
private theorem b10_8_27 : block10 1585 exc10_8 27 := by unfold block10; decide +kernel
private theorem b10_8_28 : block10 1585 exc10_8 28 := by unfold block10; decide +kernel
private theorem b10_8_29 : block10 1585 exc10_8 29 := by unfold block10; decide +kernel
private theorem b10_8_30 : block10 1585 exc10_8 30 := by unfold block10; decide +kernel
private theorem b10_8_31 : block10 1585 exc10_8 31 := by unfold block10; decide +kernel
private theorem b10_8_32 : block10 1585 exc10_8 32 := by unfold block10; decide +kernel
private theorem b10_8_33 : block10 1585 exc10_8 33 := by unfold block10; decide +kernel
private theorem b10_8_34 : block10 1585 exc10_8 34 := by unfold block10; decide +kernel
private theorem b10_8_35 : block10 1585 exc10_8 35 := by unfold block10; decide +kernel
private theorem b10_8_36 : block10 1585 exc10_8 36 := by unfold block10; decide +kernel
private theorem b10_8_37 : block10 1585 exc10_8 37 := by unfold block10; decide +kernel
private theorem b10_8_38 : block10 1585 exc10_8 38 := by unfold block10; decide +kernel
private theorem b10_8_39 : block10 1585 exc10_8 39 := by unfold block10; decide +kernel
private theorem b10_8_40 : block10 1585 exc10_8 40 := by unfold block10; decide +kernel
private theorem b10_8_41 : block10 1585 exc10_8 41 := by unfold block10; decide +kernel
private theorem b10_8_42 : block10 1585 exc10_8 42 := by unfold block10; decide +kernel
private theorem b10_8_43 : block10 1585 exc10_8 43 := by unfold block10; decide +kernel
private theorem b10_8_44 : block10 1585 exc10_8 44 := by unfold block10; decide +kernel
private theorem b10_8_45 : block10 1585 exc10_8 45 := by unfold block10; decide +kernel
private theorem b10_8_46 : block10 1585 exc10_8 46 := by unfold block10; decide +kernel
private theorem b10_8_47 : block10 1585 exc10_8 47 := by unfold block10; decide +kernel
private theorem b10_8_48 : block10 1585 exc10_8 48 := by unfold block10; decide +kernel
private theorem b10_8_49 : block10 1585 exc10_8 49 := by unfold block10; decide +kernel
private theorem b10_8_50 : block10 1585 exc10_8 50 := by unfold block10; decide +kernel
private theorem b10_8_51 : block10 1585 exc10_8 51 := by unfold block10; decide +kernel
private theorem b10_8_52 : block10 1585 exc10_8 52 := by unfold block10; decide +kernel
private theorem b10_8_53 : block10 1585 exc10_8 53 := by unfold block10; decide +kernel
private theorem b10_8_54 : block10 1585 exc10_8 54 := by unfold block10; decide +kernel
private theorem b10_8_55 : block10 1585 exc10_8 55 := by unfold block10; decide +kernel
private theorem b10_8_56 : block10 1585 exc10_8 56 := by unfold block10; decide +kernel
private theorem b10_8_57 : block10 1585 exc10_8 57 := by unfold block10; decide +kernel
private theorem b10_8_58 : block10 1585 exc10_8 58 := by unfold block10; decide +kernel
private theorem b10_8_59 : block10 1585 exc10_8 59 := by unfold block10; decide +kernel
private theorem b10_8_60 : block10 1585 exc10_8 60 := by unfold block10; decide +kernel
private theorem b10_8_61 : block10 1585 exc10_8 61 := by unfold block10; decide +kernel
private theorem b10_8_62 : block10 1585 exc10_8 62 := by unfold block10; decide +kernel
private theorem b10_8_63 : block10 1585 exc10_8 63 := by unfold block10; decide +kernel
private theorem b10_8_64 : block10 1585 exc10_8 64 := by unfold block10; decide +kernel
private theorem b10_8_65 : block10 1585 exc10_8 65 := by unfold block10; decide +kernel
private theorem b10_8_66 : block10 1585 exc10_8 66 := by unfold block10; decide +kernel
private theorem b10_8_67 : block10 1585 exc10_8 67 := by unfold block10; decide +kernel
private theorem b10_8_68 : block10 1585 exc10_8 68 := by unfold block10; decide +kernel
private theorem b10_8_69 : block10 1585 exc10_8 69 := by unfold block10; decide +kernel
private theorem b10_8_70 : block10 1585 exc10_8 70 := by unfold block10; decide +kernel
private theorem b10_8_all (b : ℕ) (hb : b < 71) : block10 1585 exc10_8 b := by
  interval_cases b
  · exact b10_8_0
  · exact b10_8_1
  · exact b10_8_2
  · exact b10_8_3
  · exact b10_8_4
  · exact b10_8_5
  · exact b10_8_6
  · exact b10_8_7
  · exact b10_8_8
  · exact b10_8_9
  · exact b10_8_10
  · exact b10_8_11
  · exact b10_8_12
  · exact b10_8_13
  · exact b10_8_14
  · exact b10_8_15
  · exact b10_8_16
  · exact b10_8_17
  · exact b10_8_18
  · exact b10_8_19
  · exact b10_8_20
  · exact b10_8_21
  · exact b10_8_22
  · exact b10_8_23
  · exact b10_8_24
  · exact b10_8_25
  · exact b10_8_26
  · exact b10_8_27
  · exact b10_8_28
  · exact b10_8_29
  · exact b10_8_30
  · exact b10_8_31
  · exact b10_8_32
  · exact b10_8_33
  · exact b10_8_34
  · exact b10_8_35
  · exact b10_8_36
  · exact b10_8_37
  · exact b10_8_38
  · exact b10_8_39
  · exact b10_8_40
  · exact b10_8_41
  · exact b10_8_42
  · exact b10_8_43
  · exact b10_8_44
  · exact b10_8_45
  · exact b10_8_46
  · exact b10_8_47
  · exact b10_8_48
  · exact b10_8_49
  · exact b10_8_50
  · exact b10_8_51
  · exact b10_8_52
  · exact b10_8_53
  · exact b10_8_54
  · exact b10_8_55
  · exact b10_8_56
  · exact b10_8_57
  · exact b10_8_58
  · exact b10_8_59
  · exact b10_8_60
  · exact b10_8_61
  · exact b10_8_62
  · exact b10_8_63
  · exact b10_8_64
  · exact b10_8_65
  · exact b10_8_66
  · exact b10_8_67
  · exact b10_8_68
  · exact b10_8_69
  · exact b10_8_70
private theorem e23_8 : ∀ w ∈ exc10_8, hasTwo 23 ((70710588595 * w) % 3 ^ 23) = true := by decide +kernel
private theorem e15_8 : ∀ w ∈ exc10_8, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by decide +kernel
private theorem low_8_9 : exListOk 8 9 exc10_8 := by unfold exListOk; decide +kernel
private theorem low_8_10 : exListOk 8 10 exc10_8 := by unfold exListOk; decide +kernel
private theorem low_8_11 : exListOk 8 11 exc10_8 := by unfold exListOk; decide +kernel
private theorem low_8_12 : exListOk 8 12 exc10_8 := by unfold exListOk; decide +kernel
private theorem low_8_13 : exListOk 8 13 exc10_8 := by unfold exListOk; decide +kernel
private theorem mid_8_14 : exListOk 8 14 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_15 : exListOk 8 15 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_16 : exListOk 8 16 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_17 : exListOk 8 17 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_18 : exListOk 8 18 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_19 : exListOk 8 19 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_20 : exListOk 8 20 exc15_8 := by unfold exListOk; decide +kernel
private theorem mid_8_21 : exListOk 8 21 exc15_8 := by unfold exListOk; decide +kernel

private theorem solve_8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 500 < w) (hhi : w ≤ 5000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 501) / 64
  have hb : b < 71 := by dsimp only [b]; omega
  have hmem : w ∈ Finset.Icc (501 + 64 * b) (501 + 64 * b + 63) := by
    rw [Finset.mem_Icc]; dsimp only [b]; omega
  rcases b10_8_all b hb w hmem with h3 | hexc | h10
  · exact absurd h3 hw3
  · by_cases hv22 : 22 ≤ v
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ (e23_8 w hexc)
      exact valDigit8_23 v w i hv22 hi hd
    by_cases hv14 : 14 ≤ v
    · rcases e15_8 w hexc with he15 | h15
      · have hlt : w < 2 ^ 13 := by omega
        have hvlt : v < 22 := by omega
        interval_cases v
        · exact exListOk_sound 8 14 exc15_8 mid_8_14 w he15 hlt
        · exact exListOk_sound 8 15 exc15_8 mid_8_15 w he15 hlt
        · exact exListOk_sound 8 16 exc15_8 mid_8_16 w he15 hlt
        · exact exListOk_sound 8 17 exc15_8 mid_8_17 w he15 hlt
        · exact exListOk_sound 8 18 exc15_8 mid_8_18 w he15 hlt
        · exact exListOk_sound 8 19 exc15_8 mid_8_19 w he15 hlt
        · exact exListOk_sound 8 20 exc15_8 mid_8_20 w he15 hlt
        · exact exListOk_sound 8 21 exc15_8 mid_8_21 w he15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit8_15 v w i hv14 hi hd
    · have hlt : w < 2 ^ 13 := by omega
      have hvlt : v < 14 := by omega
      interval_cases v
      · exact exListOk_sound 8 9 exc10_8 low_8_9 w hexc hlt
      · exact exListOk_sound 8 10 exc10_8 low_8_10 w hexc hlt
      · exact exListOk_sound 8 11 exc10_8 low_8_11 w hexc hlt
      · exact exListOk_sound 8 12 exc10_8 low_8_12 w hexc hlt
      · exact exListOk_sound 8 13 exc10_8 low_8_13 w hexc hlt
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit8_10 v w i hv hi hd

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  exact ⟨solve_0 v w hv hlo hhi hw3, solve_2 v w hv hlo hhi hw3, solve_8 v w hv hlo hhi hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H2.main
