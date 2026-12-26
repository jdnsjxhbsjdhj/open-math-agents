import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 2 and 8 with v >= 9 and
5000 < w <= 19000 (w % 3 != 0):
* The 10-digit linear valuation filter (valid for every v >= 9) eliminates
  all but 124 (shift 2) and 124 (shift 8) values of w in 219 blocks of 64.
* For those remaining w:
  - v >= 24 is discharged uniformly by the 25-digit linear valuation filter (zero exceptions).
  - 19 <= v < 24 is discharged by the 20-digit linear valuation filter except for 1 (shift 2)
    and 2 (shift 8) values of w, checked directly modulo 3 ^ 50.
  - 14 <= v < 19 is discharged by the 15-digit linear valuation filter except for 5 (shift 2)
    and 19 (shift 8) values of w, checked directly modulo 3 ^ 50.
  - 9 <= v < 14 is checked directly modulo 3 ^ 50 across the surviving 124 values of w
    (split into two chunks of 62 each).
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1
  (valDigit2_15 valDigit8_10 valDigit8_15)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1
  (valDigit2_10 valDigit2_20 valDigit8_20)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1
  (valDigit2_25 valDigit8_25)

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

private def M50 : ℕ := 3 ^ 50

private def exListOk (s v : ℕ) (ws : List ℕ) : Prop :=
  let base := basePow M50 v
  ∀ w ∈ ws, hasTwo 50 ((2 ^ s * powMod M50 base 15 w) % M50) = true

private theorem exListOk_sound (s v : ℕ) (ws : List ℕ) (hok : exListOk s v ws)
    (w : ℕ) (hw : w ∈ ws) (hlt : w < 2 ^ 15) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have h := hok w hw
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod M50 (basePow M50 v) 15 w) % M50 =
      2 ^ (s + 2 * (3 ^ v * w)) % M50 := by
    rw [powMod_eq M50 (basePow M50 v) 15 w hlt, basePow_eq M50 v, hpow]
    have hp : (4 ^ (3 ^ v) % M50) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M50] :=
      (Nat.mod_modEq _ _).pow w
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  obtain ⟨i, hi, hdig⟩ := hasTwoSound 50 _ h
  apply digitTwo (i := i)
  rw [digitModPow _ 50 i hi, show (3 : ℕ) ^ 50 = M50 from rfl, ← hmod]
  exact hdig

private def block10 (c : ℕ) (excA excB : List ℕ) (b : ℕ) : Prop :=
  ∀ w ∈ Finset.Icc (5001 + 64 * b) (5001 + 64 * b + 63),
    w % 3 = 0 ∨ hasTwo 10 ((c * w) % 3 ^ 10) = true ∨ w ∈ excA ∨ w ∈ excB

private def exc10_2_a : List ℕ := [5125, 5239, 5284, 5341, 5368, 5503, 5689, 5755, 5770, 5941, 6097, 6160, 6202, 6418, 6445, 6454, 6502, 6526, 6697, 6754, 6832, 6889, 6916, 7132, 7174, 7645, 7771, 7831, 7942, 7957, 8371, 8428, 8470, 8641, 8713, 8848, 8986, 9019, 9076, 9100, 9184, 9229, 9505, 9742, 9832, 9928, 10063, 10147, 10261, 10306, 10363, 10399, 10777, 10819, 10876, 11047, 11119, 11173, 11287, 11476, 11602, 11929]
private def exc10_2_b : List ℕ := [12250, 12331, 12358, 12415, 12502, 12574, 12586, 12721, 12793, 12964, 13006, 13045, 13063, 13087, 13258, 13315, 13477, 13492, 13663, 13693, 13744, 14008, 14122, 14392, 14518, 14764, 14932, 14989, 15232, 15274, 15745, 15790, 15931, 16066, 16195, 16219, 16276, 16309, 16447, 16489, 16708, 16822, 16867, 16924, 16951, 16960, 17032, 17203, 17338, 17353, 17524, 17680, 18037, 18109, 18163, 18280, 18337, 18406, 18463, 18877, 18919, 18976]
private def exc15_2 : List ℕ := [5503, 6832, 12331, 15745, 18976]
private def exc20_2 : List ℕ := [15745]
private def exc10_8_a : List ℕ := [5035, 5197, 5230, 5329, 5419, 5626, 5743, 6016, 6223, 6259, 6385, 6412, 6607, 6745, 6799, 6868, 6931, 7084, 7120, 7195, 7204, 7246, 7465, 7600, 7606, 7687, 8014, 8065, 8176, 8308, 8326, 8461, 8794, 8842, 9055, 9256, 9328, 9514, 9703, 9742, 9874, 9985, 10036, 10138, 10189, 10363, 10432, 10444, 10597, 10846, 10891, 10930, 11029, 11119, 11251, 11305, 11326, 11377, 11443, 11791, 11890, 12034]
private def exc10_8_b : List ℕ := [12187, 12307, 12457, 12568, 12631, 12784, 12820, 12946, 13078, 13168, 13306, 13387, 13429, 13492, 13765, 13834, 14008, 14026, 14161, 14248, 14494, 14617, 14755, 14869, 14977, 15214, 15355, 15403, 15436, 15574, 15616, 15736, 15889, 16021, 16075, 16132, 16435, 16546, 16591, 16597, 16804, 16951, 16993, 17005, 17077, 17452, 17491, 17560, 17590, 17623, 17734, 17785, 17812, 17887, 17938, 18157, 18181, 18595, 18778, 18865, 18868, 19000]
private def exc15_8 : List ℕ := [6223, 6799, 6931, 7246, 9703, 10138, 10930, 11251, 12034, 14617, 15214, 15436, 15616, 15889, 17005, 17452, 17887, 18868, 19000]
private def exc20_8 : List ℕ := [10930, 19000]

private theorem b2_0 : block10 50770 exc10_2_a exc10_2_b 0 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_1 : block10 50770 exc10_2_a exc10_2_b 1 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_2 : block10 50770 exc10_2_a exc10_2_b 2 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_3 : block10 50770 exc10_2_a exc10_2_b 3 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_4 : block10 50770 exc10_2_a exc10_2_b 4 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_5 : block10 50770 exc10_2_a exc10_2_b 5 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_6 : block10 50770 exc10_2_a exc10_2_b 6 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_7 : block10 50770 exc10_2_a exc10_2_b 7 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_8 : block10 50770 exc10_2_a exc10_2_b 8 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_9 : block10 50770 exc10_2_a exc10_2_b 9 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_10 : block10 50770 exc10_2_a exc10_2_b 10 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_11 : block10 50770 exc10_2_a exc10_2_b 11 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_12 : block10 50770 exc10_2_a exc10_2_b 12 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_13 : block10 50770 exc10_2_a exc10_2_b 13 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_14 : block10 50770 exc10_2_a exc10_2_b 14 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_15 : block10 50770 exc10_2_a exc10_2_b 15 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_16 : block10 50770 exc10_2_a exc10_2_b 16 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_17 : block10 50770 exc10_2_a exc10_2_b 17 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_18 : block10 50770 exc10_2_a exc10_2_b 18 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_19 : block10 50770 exc10_2_a exc10_2_b 19 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_20 : block10 50770 exc10_2_a exc10_2_b 20 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_21 : block10 50770 exc10_2_a exc10_2_b 21 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_22 : block10 50770 exc10_2_a exc10_2_b 22 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_23 : block10 50770 exc10_2_a exc10_2_b 23 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_24 : block10 50770 exc10_2_a exc10_2_b 24 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_25 : block10 50770 exc10_2_a exc10_2_b 25 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_26 : block10 50770 exc10_2_a exc10_2_b 26 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_27 : block10 50770 exc10_2_a exc10_2_b 27 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_28 : block10 50770 exc10_2_a exc10_2_b 28 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_29 : block10 50770 exc10_2_a exc10_2_b 29 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_30 : block10 50770 exc10_2_a exc10_2_b 30 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_31 : block10 50770 exc10_2_a exc10_2_b 31 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_32 : block10 50770 exc10_2_a exc10_2_b 32 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_33 : block10 50770 exc10_2_a exc10_2_b 33 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_34 : block10 50770 exc10_2_a exc10_2_b 34 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_35 : block10 50770 exc10_2_a exc10_2_b 35 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_36 : block10 50770 exc10_2_a exc10_2_b 36 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_37 : block10 50770 exc10_2_a exc10_2_b 37 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_38 : block10 50770 exc10_2_a exc10_2_b 38 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_39 : block10 50770 exc10_2_a exc10_2_b 39 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_40 : block10 50770 exc10_2_a exc10_2_b 40 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_41 : block10 50770 exc10_2_a exc10_2_b 41 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_42 : block10 50770 exc10_2_a exc10_2_b 42 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_43 : block10 50770 exc10_2_a exc10_2_b 43 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_44 : block10 50770 exc10_2_a exc10_2_b 44 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_45 : block10 50770 exc10_2_a exc10_2_b 45 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_46 : block10 50770 exc10_2_a exc10_2_b 46 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_47 : block10 50770 exc10_2_a exc10_2_b 47 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_48 : block10 50770 exc10_2_a exc10_2_b 48 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_49 : block10 50770 exc10_2_a exc10_2_b 49 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_50 : block10 50770 exc10_2_a exc10_2_b 50 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_51 : block10 50770 exc10_2_a exc10_2_b 51 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_52 : block10 50770 exc10_2_a exc10_2_b 52 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_53 : block10 50770 exc10_2_a exc10_2_b 53 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_54 : block10 50770 exc10_2_a exc10_2_b 54 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_55 : block10 50770 exc10_2_a exc10_2_b 55 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_56 : block10 50770 exc10_2_a exc10_2_b 56 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_57 : block10 50770 exc10_2_a exc10_2_b 57 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_58 : block10 50770 exc10_2_a exc10_2_b 58 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_59 : block10 50770 exc10_2_a exc10_2_b 59 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_60 : block10 50770 exc10_2_a exc10_2_b 60 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_61 : block10 50770 exc10_2_a exc10_2_b 61 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_62 : block10 50770 exc10_2_a exc10_2_b 62 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_63 : block10 50770 exc10_2_a exc10_2_b 63 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_64 : block10 50770 exc10_2_a exc10_2_b 64 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_65 : block10 50770 exc10_2_a exc10_2_b 65 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_66 : block10 50770 exc10_2_a exc10_2_b 66 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_67 : block10 50770 exc10_2_a exc10_2_b 67 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_68 : block10 50770 exc10_2_a exc10_2_b 68 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_69 : block10 50770 exc10_2_a exc10_2_b 69 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_70 : block10 50770 exc10_2_a exc10_2_b 70 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_71 : block10 50770 exc10_2_a exc10_2_b 71 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_72 : block10 50770 exc10_2_a exc10_2_b 72 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_73 : block10 50770 exc10_2_a exc10_2_b 73 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_74 : block10 50770 exc10_2_a exc10_2_b 74 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_75 : block10 50770 exc10_2_a exc10_2_b 75 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_76 : block10 50770 exc10_2_a exc10_2_b 76 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_77 : block10 50770 exc10_2_a exc10_2_b 77 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_78 : block10 50770 exc10_2_a exc10_2_b 78 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_79 : block10 50770 exc10_2_a exc10_2_b 79 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_80 : block10 50770 exc10_2_a exc10_2_b 80 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_81 : block10 50770 exc10_2_a exc10_2_b 81 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_82 : block10 50770 exc10_2_a exc10_2_b 82 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_83 : block10 50770 exc10_2_a exc10_2_b 83 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_84 : block10 50770 exc10_2_a exc10_2_b 84 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_85 : block10 50770 exc10_2_a exc10_2_b 85 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_86 : block10 50770 exc10_2_a exc10_2_b 86 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_87 : block10 50770 exc10_2_a exc10_2_b 87 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_88 : block10 50770 exc10_2_a exc10_2_b 88 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_89 : block10 50770 exc10_2_a exc10_2_b 89 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_90 : block10 50770 exc10_2_a exc10_2_b 90 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_91 : block10 50770 exc10_2_a exc10_2_b 91 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_92 : block10 50770 exc10_2_a exc10_2_b 92 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_93 : block10 50770 exc10_2_a exc10_2_b 93 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_94 : block10 50770 exc10_2_a exc10_2_b 94 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_95 : block10 50770 exc10_2_a exc10_2_b 95 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_96 : block10 50770 exc10_2_a exc10_2_b 96 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_97 : block10 50770 exc10_2_a exc10_2_b 97 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_98 : block10 50770 exc10_2_a exc10_2_b 98 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_99 : block10 50770 exc10_2_a exc10_2_b 99 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_100 : block10 50770 exc10_2_a exc10_2_b 100 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_101 : block10 50770 exc10_2_a exc10_2_b 101 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_102 : block10 50770 exc10_2_a exc10_2_b 102 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_103 : block10 50770 exc10_2_a exc10_2_b 103 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_104 : block10 50770 exc10_2_a exc10_2_b 104 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_105 : block10 50770 exc10_2_a exc10_2_b 105 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_106 : block10 50770 exc10_2_a exc10_2_b 106 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_107 : block10 50770 exc10_2_a exc10_2_b 107 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_108 : block10 50770 exc10_2_a exc10_2_b 108 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_109 : block10 50770 exc10_2_a exc10_2_b 109 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_110 : block10 50770 exc10_2_a exc10_2_b 110 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_111 : block10 50770 exc10_2_a exc10_2_b 111 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_112 : block10 50770 exc10_2_a exc10_2_b 112 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_113 : block10 50770 exc10_2_a exc10_2_b 113 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_114 : block10 50770 exc10_2_a exc10_2_b 114 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_115 : block10 50770 exc10_2_a exc10_2_b 115 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_116 : block10 50770 exc10_2_a exc10_2_b 116 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_117 : block10 50770 exc10_2_a exc10_2_b 117 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_118 : block10 50770 exc10_2_a exc10_2_b 118 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_119 : block10 50770 exc10_2_a exc10_2_b 119 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_120 : block10 50770 exc10_2_a exc10_2_b 120 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_121 : block10 50770 exc10_2_a exc10_2_b 121 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_122 : block10 50770 exc10_2_a exc10_2_b 122 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_123 : block10 50770 exc10_2_a exc10_2_b 123 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_124 : block10 50770 exc10_2_a exc10_2_b 124 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_125 : block10 50770 exc10_2_a exc10_2_b 125 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_126 : block10 50770 exc10_2_a exc10_2_b 126 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_127 : block10 50770 exc10_2_a exc10_2_b 127 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_128 : block10 50770 exc10_2_a exc10_2_b 128 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_129 : block10 50770 exc10_2_a exc10_2_b 129 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_130 : block10 50770 exc10_2_a exc10_2_b 130 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_131 : block10 50770 exc10_2_a exc10_2_b 131 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_132 : block10 50770 exc10_2_a exc10_2_b 132 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_133 : block10 50770 exc10_2_a exc10_2_b 133 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_134 : block10 50770 exc10_2_a exc10_2_b 134 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_135 : block10 50770 exc10_2_a exc10_2_b 135 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_136 : block10 50770 exc10_2_a exc10_2_b 136 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_137 : block10 50770 exc10_2_a exc10_2_b 137 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_138 : block10 50770 exc10_2_a exc10_2_b 138 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_139 : block10 50770 exc10_2_a exc10_2_b 139 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_140 : block10 50770 exc10_2_a exc10_2_b 140 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_141 : block10 50770 exc10_2_a exc10_2_b 141 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_142 : block10 50770 exc10_2_a exc10_2_b 142 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_143 : block10 50770 exc10_2_a exc10_2_b 143 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_144 : block10 50770 exc10_2_a exc10_2_b 144 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_145 : block10 50770 exc10_2_a exc10_2_b 145 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_146 : block10 50770 exc10_2_a exc10_2_b 146 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_147 : block10 50770 exc10_2_a exc10_2_b 147 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_148 : block10 50770 exc10_2_a exc10_2_b 148 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_149 : block10 50770 exc10_2_a exc10_2_b 149 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_150 : block10 50770 exc10_2_a exc10_2_b 150 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_151 : block10 50770 exc10_2_a exc10_2_b 151 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_152 : block10 50770 exc10_2_a exc10_2_b 152 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_153 : block10 50770 exc10_2_a exc10_2_b 153 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_154 : block10 50770 exc10_2_a exc10_2_b 154 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_155 : block10 50770 exc10_2_a exc10_2_b 155 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_156 : block10 50770 exc10_2_a exc10_2_b 156 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_157 : block10 50770 exc10_2_a exc10_2_b 157 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_158 : block10 50770 exc10_2_a exc10_2_b 158 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_159 : block10 50770 exc10_2_a exc10_2_b 159 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_160 : block10 50770 exc10_2_a exc10_2_b 160 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_161 : block10 50770 exc10_2_a exc10_2_b 161 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_162 : block10 50770 exc10_2_a exc10_2_b 162 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_163 : block10 50770 exc10_2_a exc10_2_b 163 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_164 : block10 50770 exc10_2_a exc10_2_b 164 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_165 : block10 50770 exc10_2_a exc10_2_b 165 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_166 : block10 50770 exc10_2_a exc10_2_b 166 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_167 : block10 50770 exc10_2_a exc10_2_b 167 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_168 : block10 50770 exc10_2_a exc10_2_b 168 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_169 : block10 50770 exc10_2_a exc10_2_b 169 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_170 : block10 50770 exc10_2_a exc10_2_b 170 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_171 : block10 50770 exc10_2_a exc10_2_b 171 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_172 : block10 50770 exc10_2_a exc10_2_b 172 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_173 : block10 50770 exc10_2_a exc10_2_b 173 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_174 : block10 50770 exc10_2_a exc10_2_b 174 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_175 : block10 50770 exc10_2_a exc10_2_b 175 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_176 : block10 50770 exc10_2_a exc10_2_b 176 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_177 : block10 50770 exc10_2_a exc10_2_b 177 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_178 : block10 50770 exc10_2_a exc10_2_b 178 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_179 : block10 50770 exc10_2_a exc10_2_b 179 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_180 : block10 50770 exc10_2_a exc10_2_b 180 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_181 : block10 50770 exc10_2_a exc10_2_b 181 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_182 : block10 50770 exc10_2_a exc10_2_b 182 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_183 : block10 50770 exc10_2_a exc10_2_b 183 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_184 : block10 50770 exc10_2_a exc10_2_b 184 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_185 : block10 50770 exc10_2_a exc10_2_b 185 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_186 : block10 50770 exc10_2_a exc10_2_b 186 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_187 : block10 50770 exc10_2_a exc10_2_b 187 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_188 : block10 50770 exc10_2_a exc10_2_b 188 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_189 : block10 50770 exc10_2_a exc10_2_b 189 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_190 : block10 50770 exc10_2_a exc10_2_b 190 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_191 : block10 50770 exc10_2_a exc10_2_b 191 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_192 : block10 50770 exc10_2_a exc10_2_b 192 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_193 : block10 50770 exc10_2_a exc10_2_b 193 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_194 : block10 50770 exc10_2_a exc10_2_b 194 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_195 : block10 50770 exc10_2_a exc10_2_b 195 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_196 : block10 50770 exc10_2_a exc10_2_b 196 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_197 : block10 50770 exc10_2_a exc10_2_b 197 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_198 : block10 50770 exc10_2_a exc10_2_b 198 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_199 : block10 50770 exc10_2_a exc10_2_b 199 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_200 : block10 50770 exc10_2_a exc10_2_b 200 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_201 : block10 50770 exc10_2_a exc10_2_b 201 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_202 : block10 50770 exc10_2_a exc10_2_b 202 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_203 : block10 50770 exc10_2_a exc10_2_b 203 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_204 : block10 50770 exc10_2_a exc10_2_b 204 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_205 : block10 50770 exc10_2_a exc10_2_b 205 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_206 : block10 50770 exc10_2_a exc10_2_b 206 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_207 : block10 50770 exc10_2_a exc10_2_b 207 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_208 : block10 50770 exc10_2_a exc10_2_b 208 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_209 : block10 50770 exc10_2_a exc10_2_b 209 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_210 : block10 50770 exc10_2_a exc10_2_b 210 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_211 : block10 50770 exc10_2_a exc10_2_b 211 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_212 : block10 50770 exc10_2_a exc10_2_b 212 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_213 : block10 50770 exc10_2_a exc10_2_b 213 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_214 : block10 50770 exc10_2_a exc10_2_b 214 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_215 : block10 50770 exc10_2_a exc10_2_b 215 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_216 : block10 50770 exc10_2_a exc10_2_b 216 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_217 : block10 50770 exc10_2_a exc10_2_b 217 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel
private theorem b2_218 : block10 50770 exc10_2_a exc10_2_b 218 := by unfold block10 exc10_2_a exc10_2_b; decide +kernel

private theorem b2_g0 (b : ℕ) (hb1 : 0 ≤ b) (hb2 : b < 55) : block10 50770 exc10_2_a exc10_2_b b := by
  interval_cases b
  · exact b2_0
  · exact b2_1
  · exact b2_2
  · exact b2_3
  · exact b2_4
  · exact b2_5
  · exact b2_6
  · exact b2_7
  · exact b2_8
  · exact b2_9
  · exact b2_10
  · exact b2_11
  · exact b2_12
  · exact b2_13
  · exact b2_14
  · exact b2_15
  · exact b2_16
  · exact b2_17
  · exact b2_18
  · exact b2_19
  · exact b2_20
  · exact b2_21
  · exact b2_22
  · exact b2_23
  · exact b2_24
  · exact b2_25
  · exact b2_26
  · exact b2_27
  · exact b2_28
  · exact b2_29
  · exact b2_30
  · exact b2_31
  · exact b2_32
  · exact b2_33
  · exact b2_34
  · exact b2_35
  · exact b2_36
  · exact b2_37
  · exact b2_38
  · exact b2_39
  · exact b2_40
  · exact b2_41
  · exact b2_42
  · exact b2_43
  · exact b2_44
  · exact b2_45
  · exact b2_46
  · exact b2_47
  · exact b2_48
  · exact b2_49
  · exact b2_50
  · exact b2_51
  · exact b2_52
  · exact b2_53
  · exact b2_54

private theorem b2_g1 (b : ℕ) (hb1 : 55 ≤ b) (hb2 : b < 110) : block10 50770 exc10_2_a exc10_2_b b := by
  interval_cases b
  · exact b2_55
  · exact b2_56
  · exact b2_57
  · exact b2_58
  · exact b2_59
  · exact b2_60
  · exact b2_61
  · exact b2_62
  · exact b2_63
  · exact b2_64
  · exact b2_65
  · exact b2_66
  · exact b2_67
  · exact b2_68
  · exact b2_69
  · exact b2_70
  · exact b2_71
  · exact b2_72
  · exact b2_73
  · exact b2_74
  · exact b2_75
  · exact b2_76
  · exact b2_77
  · exact b2_78
  · exact b2_79
  · exact b2_80
  · exact b2_81
  · exact b2_82
  · exact b2_83
  · exact b2_84
  · exact b2_85
  · exact b2_86
  · exact b2_87
  · exact b2_88
  · exact b2_89
  · exact b2_90
  · exact b2_91
  · exact b2_92
  · exact b2_93
  · exact b2_94
  · exact b2_95
  · exact b2_96
  · exact b2_97
  · exact b2_98
  · exact b2_99
  · exact b2_100
  · exact b2_101
  · exact b2_102
  · exact b2_103
  · exact b2_104
  · exact b2_105
  · exact b2_106
  · exact b2_107
  · exact b2_108
  · exact b2_109

private theorem b2_g2 (b : ℕ) (hb1 : 110 ≤ b) (hb2 : b < 165) : block10 50770 exc10_2_a exc10_2_b b := by
  interval_cases b
  · exact b2_110
  · exact b2_111
  · exact b2_112
  · exact b2_113
  · exact b2_114
  · exact b2_115
  · exact b2_116
  · exact b2_117
  · exact b2_118
  · exact b2_119
  · exact b2_120
  · exact b2_121
  · exact b2_122
  · exact b2_123
  · exact b2_124
  · exact b2_125
  · exact b2_126
  · exact b2_127
  · exact b2_128
  · exact b2_129
  · exact b2_130
  · exact b2_131
  · exact b2_132
  · exact b2_133
  · exact b2_134
  · exact b2_135
  · exact b2_136
  · exact b2_137
  · exact b2_138
  · exact b2_139
  · exact b2_140
  · exact b2_141
  · exact b2_142
  · exact b2_143
  · exact b2_144
  · exact b2_145
  · exact b2_146
  · exact b2_147
  · exact b2_148
  · exact b2_149
  · exact b2_150
  · exact b2_151
  · exact b2_152
  · exact b2_153
  · exact b2_154
  · exact b2_155
  · exact b2_156
  · exact b2_157
  · exact b2_158
  · exact b2_159
  · exact b2_160
  · exact b2_161
  · exact b2_162
  · exact b2_163
  · exact b2_164

private theorem b2_g3 (b : ℕ) (hb1 : 165 ≤ b) (hb2 : b < 219) : block10 50770 exc10_2_a exc10_2_b b := by
  interval_cases b
  · exact b2_165
  · exact b2_166
  · exact b2_167
  · exact b2_168
  · exact b2_169
  · exact b2_170
  · exact b2_171
  · exact b2_172
  · exact b2_173
  · exact b2_174
  · exact b2_175
  · exact b2_176
  · exact b2_177
  · exact b2_178
  · exact b2_179
  · exact b2_180
  · exact b2_181
  · exact b2_182
  · exact b2_183
  · exact b2_184
  · exact b2_185
  · exact b2_186
  · exact b2_187
  · exact b2_188
  · exact b2_189
  · exact b2_190
  · exact b2_191
  · exact b2_192
  · exact b2_193
  · exact b2_194
  · exact b2_195
  · exact b2_196
  · exact b2_197
  · exact b2_198
  · exact b2_199
  · exact b2_200
  · exact b2_201
  · exact b2_202
  · exact b2_203
  · exact b2_204
  · exact b2_205
  · exact b2_206
  · exact b2_207
  · exact b2_208
  · exact b2_209
  · exact b2_210
  · exact b2_211
  · exact b2_212
  · exact b2_213
  · exact b2_214
  · exact b2_215
  · exact b2_216
  · exact b2_217
  · exact b2_218

private theorem all_b2 (w : ℕ) (hlo : 5000 < w) (hhi : w ≤ 19000) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_a ∨ w ∈ exc10_2_b := by
  have hb : (w - 5001) / 64 < 219 := by omega
  have hmem : w ∈ Finset.Icc (5001 + 64 * ((w - 5001) / 64)) (5001 + 64 * ((w - 5001) / 64) + 63) := by
    rw [Finset.mem_Icc]; omega
  set b := (w - 5001) / 64
  by_cases hg0 : b < 55
  · exact b2_g0 b (by omega) hg0 w hmem
  by_cases hg1 : b < 110
  · exact b2_g1 b (by omega) hg1 w hmem
  by_cases hg2 : b < 165
  · exact b2_g2 b (by omega) hg2 w hmem
  exact b2_g3 b (by omega) hb w hmem

private theorem b8_0 : block10 1585 exc10_8_a exc10_8_b 0 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_1 : block10 1585 exc10_8_a exc10_8_b 1 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_2 : block10 1585 exc10_8_a exc10_8_b 2 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_3 : block10 1585 exc10_8_a exc10_8_b 3 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_4 : block10 1585 exc10_8_a exc10_8_b 4 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_5 : block10 1585 exc10_8_a exc10_8_b 5 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_6 : block10 1585 exc10_8_a exc10_8_b 6 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_7 : block10 1585 exc10_8_a exc10_8_b 7 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_8 : block10 1585 exc10_8_a exc10_8_b 8 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_9 : block10 1585 exc10_8_a exc10_8_b 9 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_10 : block10 1585 exc10_8_a exc10_8_b 10 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_11 : block10 1585 exc10_8_a exc10_8_b 11 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_12 : block10 1585 exc10_8_a exc10_8_b 12 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_13 : block10 1585 exc10_8_a exc10_8_b 13 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_14 : block10 1585 exc10_8_a exc10_8_b 14 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_15 : block10 1585 exc10_8_a exc10_8_b 15 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_16 : block10 1585 exc10_8_a exc10_8_b 16 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_17 : block10 1585 exc10_8_a exc10_8_b 17 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_18 : block10 1585 exc10_8_a exc10_8_b 18 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_19 : block10 1585 exc10_8_a exc10_8_b 19 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_20 : block10 1585 exc10_8_a exc10_8_b 20 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_21 : block10 1585 exc10_8_a exc10_8_b 21 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_22 : block10 1585 exc10_8_a exc10_8_b 22 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_23 : block10 1585 exc10_8_a exc10_8_b 23 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_24 : block10 1585 exc10_8_a exc10_8_b 24 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_25 : block10 1585 exc10_8_a exc10_8_b 25 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_26 : block10 1585 exc10_8_a exc10_8_b 26 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_27 : block10 1585 exc10_8_a exc10_8_b 27 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_28 : block10 1585 exc10_8_a exc10_8_b 28 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_29 : block10 1585 exc10_8_a exc10_8_b 29 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_30 : block10 1585 exc10_8_a exc10_8_b 30 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_31 : block10 1585 exc10_8_a exc10_8_b 31 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_32 : block10 1585 exc10_8_a exc10_8_b 32 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_33 : block10 1585 exc10_8_a exc10_8_b 33 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_34 : block10 1585 exc10_8_a exc10_8_b 34 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_35 : block10 1585 exc10_8_a exc10_8_b 35 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_36 : block10 1585 exc10_8_a exc10_8_b 36 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_37 : block10 1585 exc10_8_a exc10_8_b 37 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_38 : block10 1585 exc10_8_a exc10_8_b 38 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_39 : block10 1585 exc10_8_a exc10_8_b 39 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_40 : block10 1585 exc10_8_a exc10_8_b 40 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_41 : block10 1585 exc10_8_a exc10_8_b 41 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_42 : block10 1585 exc10_8_a exc10_8_b 42 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_43 : block10 1585 exc10_8_a exc10_8_b 43 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_44 : block10 1585 exc10_8_a exc10_8_b 44 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_45 : block10 1585 exc10_8_a exc10_8_b 45 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_46 : block10 1585 exc10_8_a exc10_8_b 46 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_47 : block10 1585 exc10_8_a exc10_8_b 47 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_48 : block10 1585 exc10_8_a exc10_8_b 48 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_49 : block10 1585 exc10_8_a exc10_8_b 49 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_50 : block10 1585 exc10_8_a exc10_8_b 50 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_51 : block10 1585 exc10_8_a exc10_8_b 51 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_52 : block10 1585 exc10_8_a exc10_8_b 52 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_53 : block10 1585 exc10_8_a exc10_8_b 53 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_54 : block10 1585 exc10_8_a exc10_8_b 54 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_55 : block10 1585 exc10_8_a exc10_8_b 55 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_56 : block10 1585 exc10_8_a exc10_8_b 56 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_57 : block10 1585 exc10_8_a exc10_8_b 57 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_58 : block10 1585 exc10_8_a exc10_8_b 58 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_59 : block10 1585 exc10_8_a exc10_8_b 59 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_60 : block10 1585 exc10_8_a exc10_8_b 60 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_61 : block10 1585 exc10_8_a exc10_8_b 61 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_62 : block10 1585 exc10_8_a exc10_8_b 62 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_63 : block10 1585 exc10_8_a exc10_8_b 63 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_64 : block10 1585 exc10_8_a exc10_8_b 64 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_65 : block10 1585 exc10_8_a exc10_8_b 65 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_66 : block10 1585 exc10_8_a exc10_8_b 66 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_67 : block10 1585 exc10_8_a exc10_8_b 67 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_68 : block10 1585 exc10_8_a exc10_8_b 68 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_69 : block10 1585 exc10_8_a exc10_8_b 69 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_70 : block10 1585 exc10_8_a exc10_8_b 70 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_71 : block10 1585 exc10_8_a exc10_8_b 71 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_72 : block10 1585 exc10_8_a exc10_8_b 72 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_73 : block10 1585 exc10_8_a exc10_8_b 73 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_74 : block10 1585 exc10_8_a exc10_8_b 74 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_75 : block10 1585 exc10_8_a exc10_8_b 75 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_76 : block10 1585 exc10_8_a exc10_8_b 76 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_77 : block10 1585 exc10_8_a exc10_8_b 77 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_78 : block10 1585 exc10_8_a exc10_8_b 78 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_79 : block10 1585 exc10_8_a exc10_8_b 79 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_80 : block10 1585 exc10_8_a exc10_8_b 80 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_81 : block10 1585 exc10_8_a exc10_8_b 81 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_82 : block10 1585 exc10_8_a exc10_8_b 82 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_83 : block10 1585 exc10_8_a exc10_8_b 83 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_84 : block10 1585 exc10_8_a exc10_8_b 84 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_85 : block10 1585 exc10_8_a exc10_8_b 85 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_86 : block10 1585 exc10_8_a exc10_8_b 86 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_87 : block10 1585 exc10_8_a exc10_8_b 87 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_88 : block10 1585 exc10_8_a exc10_8_b 88 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_89 : block10 1585 exc10_8_a exc10_8_b 89 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_90 : block10 1585 exc10_8_a exc10_8_b 90 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_91 : block10 1585 exc10_8_a exc10_8_b 91 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_92 : block10 1585 exc10_8_a exc10_8_b 92 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_93 : block10 1585 exc10_8_a exc10_8_b 93 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_94 : block10 1585 exc10_8_a exc10_8_b 94 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_95 : block10 1585 exc10_8_a exc10_8_b 95 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_96 : block10 1585 exc10_8_a exc10_8_b 96 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_97 : block10 1585 exc10_8_a exc10_8_b 97 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_98 : block10 1585 exc10_8_a exc10_8_b 98 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_99 : block10 1585 exc10_8_a exc10_8_b 99 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_100 : block10 1585 exc10_8_a exc10_8_b 100 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_101 : block10 1585 exc10_8_a exc10_8_b 101 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_102 : block10 1585 exc10_8_a exc10_8_b 102 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_103 : block10 1585 exc10_8_a exc10_8_b 103 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_104 : block10 1585 exc10_8_a exc10_8_b 104 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_105 : block10 1585 exc10_8_a exc10_8_b 105 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_106 : block10 1585 exc10_8_a exc10_8_b 106 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_107 : block10 1585 exc10_8_a exc10_8_b 107 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_108 : block10 1585 exc10_8_a exc10_8_b 108 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_109 : block10 1585 exc10_8_a exc10_8_b 109 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_110 : block10 1585 exc10_8_a exc10_8_b 110 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_111 : block10 1585 exc10_8_a exc10_8_b 111 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_112 : block10 1585 exc10_8_a exc10_8_b 112 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_113 : block10 1585 exc10_8_a exc10_8_b 113 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_114 : block10 1585 exc10_8_a exc10_8_b 114 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_115 : block10 1585 exc10_8_a exc10_8_b 115 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_116 : block10 1585 exc10_8_a exc10_8_b 116 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_117 : block10 1585 exc10_8_a exc10_8_b 117 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_118 : block10 1585 exc10_8_a exc10_8_b 118 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_119 : block10 1585 exc10_8_a exc10_8_b 119 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_120 : block10 1585 exc10_8_a exc10_8_b 120 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_121 : block10 1585 exc10_8_a exc10_8_b 121 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_122 : block10 1585 exc10_8_a exc10_8_b 122 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_123 : block10 1585 exc10_8_a exc10_8_b 123 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_124 : block10 1585 exc10_8_a exc10_8_b 124 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_125 : block10 1585 exc10_8_a exc10_8_b 125 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_126 : block10 1585 exc10_8_a exc10_8_b 126 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_127 : block10 1585 exc10_8_a exc10_8_b 127 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_128 : block10 1585 exc10_8_a exc10_8_b 128 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_129 : block10 1585 exc10_8_a exc10_8_b 129 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_130 : block10 1585 exc10_8_a exc10_8_b 130 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_131 : block10 1585 exc10_8_a exc10_8_b 131 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_132 : block10 1585 exc10_8_a exc10_8_b 132 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_133 : block10 1585 exc10_8_a exc10_8_b 133 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_134 : block10 1585 exc10_8_a exc10_8_b 134 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_135 : block10 1585 exc10_8_a exc10_8_b 135 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_136 : block10 1585 exc10_8_a exc10_8_b 136 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_137 : block10 1585 exc10_8_a exc10_8_b 137 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_138 : block10 1585 exc10_8_a exc10_8_b 138 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_139 : block10 1585 exc10_8_a exc10_8_b 139 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_140 : block10 1585 exc10_8_a exc10_8_b 140 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_141 : block10 1585 exc10_8_a exc10_8_b 141 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_142 : block10 1585 exc10_8_a exc10_8_b 142 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_143 : block10 1585 exc10_8_a exc10_8_b 143 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_144 : block10 1585 exc10_8_a exc10_8_b 144 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_145 : block10 1585 exc10_8_a exc10_8_b 145 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_146 : block10 1585 exc10_8_a exc10_8_b 146 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_147 : block10 1585 exc10_8_a exc10_8_b 147 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_148 : block10 1585 exc10_8_a exc10_8_b 148 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_149 : block10 1585 exc10_8_a exc10_8_b 149 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_150 : block10 1585 exc10_8_a exc10_8_b 150 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_151 : block10 1585 exc10_8_a exc10_8_b 151 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_152 : block10 1585 exc10_8_a exc10_8_b 152 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_153 : block10 1585 exc10_8_a exc10_8_b 153 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_154 : block10 1585 exc10_8_a exc10_8_b 154 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_155 : block10 1585 exc10_8_a exc10_8_b 155 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_156 : block10 1585 exc10_8_a exc10_8_b 156 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_157 : block10 1585 exc10_8_a exc10_8_b 157 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_158 : block10 1585 exc10_8_a exc10_8_b 158 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_159 : block10 1585 exc10_8_a exc10_8_b 159 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_160 : block10 1585 exc10_8_a exc10_8_b 160 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_161 : block10 1585 exc10_8_a exc10_8_b 161 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_162 : block10 1585 exc10_8_a exc10_8_b 162 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_163 : block10 1585 exc10_8_a exc10_8_b 163 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_164 : block10 1585 exc10_8_a exc10_8_b 164 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_165 : block10 1585 exc10_8_a exc10_8_b 165 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_166 : block10 1585 exc10_8_a exc10_8_b 166 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_167 : block10 1585 exc10_8_a exc10_8_b 167 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_168 : block10 1585 exc10_8_a exc10_8_b 168 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_169 : block10 1585 exc10_8_a exc10_8_b 169 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_170 : block10 1585 exc10_8_a exc10_8_b 170 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_171 : block10 1585 exc10_8_a exc10_8_b 171 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_172 : block10 1585 exc10_8_a exc10_8_b 172 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_173 : block10 1585 exc10_8_a exc10_8_b 173 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_174 : block10 1585 exc10_8_a exc10_8_b 174 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_175 : block10 1585 exc10_8_a exc10_8_b 175 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_176 : block10 1585 exc10_8_a exc10_8_b 176 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_177 : block10 1585 exc10_8_a exc10_8_b 177 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_178 : block10 1585 exc10_8_a exc10_8_b 178 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_179 : block10 1585 exc10_8_a exc10_8_b 179 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_180 : block10 1585 exc10_8_a exc10_8_b 180 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_181 : block10 1585 exc10_8_a exc10_8_b 181 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_182 : block10 1585 exc10_8_a exc10_8_b 182 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_183 : block10 1585 exc10_8_a exc10_8_b 183 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_184 : block10 1585 exc10_8_a exc10_8_b 184 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_185 : block10 1585 exc10_8_a exc10_8_b 185 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_186 : block10 1585 exc10_8_a exc10_8_b 186 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_187 : block10 1585 exc10_8_a exc10_8_b 187 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_188 : block10 1585 exc10_8_a exc10_8_b 188 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_189 : block10 1585 exc10_8_a exc10_8_b 189 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_190 : block10 1585 exc10_8_a exc10_8_b 190 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_191 : block10 1585 exc10_8_a exc10_8_b 191 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_192 : block10 1585 exc10_8_a exc10_8_b 192 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_193 : block10 1585 exc10_8_a exc10_8_b 193 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_194 : block10 1585 exc10_8_a exc10_8_b 194 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_195 : block10 1585 exc10_8_a exc10_8_b 195 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_196 : block10 1585 exc10_8_a exc10_8_b 196 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_197 : block10 1585 exc10_8_a exc10_8_b 197 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_198 : block10 1585 exc10_8_a exc10_8_b 198 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_199 : block10 1585 exc10_8_a exc10_8_b 199 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_200 : block10 1585 exc10_8_a exc10_8_b 200 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_201 : block10 1585 exc10_8_a exc10_8_b 201 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_202 : block10 1585 exc10_8_a exc10_8_b 202 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_203 : block10 1585 exc10_8_a exc10_8_b 203 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_204 : block10 1585 exc10_8_a exc10_8_b 204 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_205 : block10 1585 exc10_8_a exc10_8_b 205 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_206 : block10 1585 exc10_8_a exc10_8_b 206 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_207 : block10 1585 exc10_8_a exc10_8_b 207 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_208 : block10 1585 exc10_8_a exc10_8_b 208 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_209 : block10 1585 exc10_8_a exc10_8_b 209 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_210 : block10 1585 exc10_8_a exc10_8_b 210 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_211 : block10 1585 exc10_8_a exc10_8_b 211 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_212 : block10 1585 exc10_8_a exc10_8_b 212 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_213 : block10 1585 exc10_8_a exc10_8_b 213 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_214 : block10 1585 exc10_8_a exc10_8_b 214 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_215 : block10 1585 exc10_8_a exc10_8_b 215 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_216 : block10 1585 exc10_8_a exc10_8_b 216 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_217 : block10 1585 exc10_8_a exc10_8_b 217 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel
private theorem b8_218 : block10 1585 exc10_8_a exc10_8_b 218 := by unfold block10 exc10_8_a exc10_8_b; decide +kernel

private theorem b8_g0 (b : ℕ) (hb1 : 0 ≤ b) (hb2 : b < 55) : block10 1585 exc10_8_a exc10_8_b b := by
  interval_cases b
  · exact b8_0
  · exact b8_1
  · exact b8_2
  · exact b8_3
  · exact b8_4
  · exact b8_5
  · exact b8_6
  · exact b8_7
  · exact b8_8
  · exact b8_9
  · exact b8_10
  · exact b8_11
  · exact b8_12
  · exact b8_13
  · exact b8_14
  · exact b8_15
  · exact b8_16
  · exact b8_17
  · exact b8_18
  · exact b8_19
  · exact b8_20
  · exact b8_21
  · exact b8_22
  · exact b8_23
  · exact b8_24
  · exact b8_25
  · exact b8_26
  · exact b8_27
  · exact b8_28
  · exact b8_29
  · exact b8_30
  · exact b8_31
  · exact b8_32
  · exact b8_33
  · exact b8_34
  · exact b8_35
  · exact b8_36
  · exact b8_37
  · exact b8_38
  · exact b8_39
  · exact b8_40
  · exact b8_41
  · exact b8_42
  · exact b8_43
  · exact b8_44
  · exact b8_45
  · exact b8_46
  · exact b8_47
  · exact b8_48
  · exact b8_49
  · exact b8_50
  · exact b8_51
  · exact b8_52
  · exact b8_53
  · exact b8_54

private theorem b8_g1 (b : ℕ) (hb1 : 55 ≤ b) (hb2 : b < 110) : block10 1585 exc10_8_a exc10_8_b b := by
  interval_cases b
  · exact b8_55
  · exact b8_56
  · exact b8_57
  · exact b8_58
  · exact b8_59
  · exact b8_60
  · exact b8_61
  · exact b8_62
  · exact b8_63
  · exact b8_64
  · exact b8_65
  · exact b8_66
  · exact b8_67
  · exact b8_68
  · exact b8_69
  · exact b8_70
  · exact b8_71
  · exact b8_72
  · exact b8_73
  · exact b8_74
  · exact b8_75
  · exact b8_76
  · exact b8_77
  · exact b8_78
  · exact b8_79
  · exact b8_80
  · exact b8_81
  · exact b8_82
  · exact b8_83
  · exact b8_84
  · exact b8_85
  · exact b8_86
  · exact b8_87
  · exact b8_88
  · exact b8_89
  · exact b8_90
  · exact b8_91
  · exact b8_92
  · exact b8_93
  · exact b8_94
  · exact b8_95
  · exact b8_96
  · exact b8_97
  · exact b8_98
  · exact b8_99
  · exact b8_100
  · exact b8_101
  · exact b8_102
  · exact b8_103
  · exact b8_104
  · exact b8_105
  · exact b8_106
  · exact b8_107
  · exact b8_108
  · exact b8_109

private theorem b8_g2 (b : ℕ) (hb1 : 110 ≤ b) (hb2 : b < 165) : block10 1585 exc10_8_a exc10_8_b b := by
  interval_cases b
  · exact b8_110
  · exact b8_111
  · exact b8_112
  · exact b8_113
  · exact b8_114
  · exact b8_115
  · exact b8_116
  · exact b8_117
  · exact b8_118
  · exact b8_119
  · exact b8_120
  · exact b8_121
  · exact b8_122
  · exact b8_123
  · exact b8_124
  · exact b8_125
  · exact b8_126
  · exact b8_127
  · exact b8_128
  · exact b8_129
  · exact b8_130
  · exact b8_131
  · exact b8_132
  · exact b8_133
  · exact b8_134
  · exact b8_135
  · exact b8_136
  · exact b8_137
  · exact b8_138
  · exact b8_139
  · exact b8_140
  · exact b8_141
  · exact b8_142
  · exact b8_143
  · exact b8_144
  · exact b8_145
  · exact b8_146
  · exact b8_147
  · exact b8_148
  · exact b8_149
  · exact b8_150
  · exact b8_151
  · exact b8_152
  · exact b8_153
  · exact b8_154
  · exact b8_155
  · exact b8_156
  · exact b8_157
  · exact b8_158
  · exact b8_159
  · exact b8_160
  · exact b8_161
  · exact b8_162
  · exact b8_163
  · exact b8_164

private theorem b8_g3 (b : ℕ) (hb1 : 165 ≤ b) (hb2 : b < 219) : block10 1585 exc10_8_a exc10_8_b b := by
  interval_cases b
  · exact b8_165
  · exact b8_166
  · exact b8_167
  · exact b8_168
  · exact b8_169
  · exact b8_170
  · exact b8_171
  · exact b8_172
  · exact b8_173
  · exact b8_174
  · exact b8_175
  · exact b8_176
  · exact b8_177
  · exact b8_178
  · exact b8_179
  · exact b8_180
  · exact b8_181
  · exact b8_182
  · exact b8_183
  · exact b8_184
  · exact b8_185
  · exact b8_186
  · exact b8_187
  · exact b8_188
  · exact b8_189
  · exact b8_190
  · exact b8_191
  · exact b8_192
  · exact b8_193
  · exact b8_194
  · exact b8_195
  · exact b8_196
  · exact b8_197
  · exact b8_198
  · exact b8_199
  · exact b8_200
  · exact b8_201
  · exact b8_202
  · exact b8_203
  · exact b8_204
  · exact b8_205
  · exact b8_206
  · exact b8_207
  · exact b8_208
  · exact b8_209
  · exact b8_210
  · exact b8_211
  · exact b8_212
  · exact b8_213
  · exact b8_214
  · exact b8_215
  · exact b8_216
  · exact b8_217
  · exact b8_218

private theorem all_b8 (w : ℕ) (hlo : 5000 < w) (hhi : w ≤ 19000) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_a ∨ w ∈ exc10_8_b := by
  have hb : (w - 5001) / 64 < 219 := by omega
  have hmem : w ∈ Finset.Icc (5001 + 64 * ((w - 5001) / 64)) (5001 + 64 * ((w - 5001) / 64) + 63) := by
    rw [Finset.mem_Icc]; omega
  set b := (w - 5001) / 64
  by_cases hg0 : b < 55
  · exact b8_g0 b (by omega) hg0 w hmem
  by_cases hg1 : b < 110
  · exact b8_g1 b (by omega) hg1 w hmem
  by_cases hg2 : b < 165
  · exact b8_g2 b (by omega) hg2 w hmem
  exact b8_g3 b (by omega) hb w hmem

private theorem exc15_2_a_ok : ∀ w ∈ exc10_2_a, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by
  unfold exc10_2_a exc15_2; decide +kernel
private theorem exc15_2_b_ok : ∀ w ∈ exc10_2_b, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by
  unfold exc10_2_b exc15_2; decide +kernel
private theorem exc20_2_a_ok : ∀ w ∈ exc10_2_a, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by
  unfold exc10_2_a exc20_2; decide +kernel
private theorem exc20_2_b_ok : ∀ w ∈ exc10_2_b, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by
  unfold exc10_2_b exc20_2; decide +kernel
private theorem exc25_2_a_ok : ∀ w ∈ exc10_2_a, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by
  unfold exc10_2_a; decide +kernel
private theorem exc25_2_b_ok : ∀ w ∈ exc10_2_b, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by
  unfold exc10_2_b; decide +kernel

private theorem exc15_8_a_ok : ∀ w ∈ exc10_8_a, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by
  unfold exc10_8_a exc15_8; decide +kernel
private theorem exc15_8_b_ok : ∀ w ∈ exc10_8_b, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by
  unfold exc10_8_b exc15_8; decide +kernel
private theorem exc20_8_a_ok : ∀ w ∈ exc10_8_a, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by
  unfold exc10_8_a exc20_8; decide +kernel
private theorem exc20_8_b_ok : ∀ w ∈ exc10_8_b, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by
  unfold exc10_8_b exc20_8; decide +kernel
private theorem exc25_8_a_ok : ∀ w ∈ exc10_8_a, hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by
  unfold exc10_8_a; decide +kernel
private theorem exc25_8_b_ok : ∀ w ∈ exc10_8_b, hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by
  unfold exc10_8_b; decide +kernel

private theorem dir2_9_a : exListOk 2 9 exc10_2_a := by unfold exListOk exc10_2_a; decide +kernel
private theorem dir2_9_b : exListOk 2 9 exc10_2_b := by unfold exListOk exc10_2_b; decide +kernel
private theorem dir2_10_a : exListOk 2 10 exc10_2_a := by unfold exListOk exc10_2_a; decide +kernel
private theorem dir2_10_b : exListOk 2 10 exc10_2_b := by unfold exListOk exc10_2_b; decide +kernel
private theorem dir2_11_a : exListOk 2 11 exc10_2_a := by unfold exListOk exc10_2_a; decide +kernel
private theorem dir2_11_b : exListOk 2 11 exc10_2_b := by unfold exListOk exc10_2_b; decide +kernel
private theorem dir2_12_a : exListOk 2 12 exc10_2_a := by unfold exListOk exc10_2_a; decide +kernel
private theorem dir2_12_b : exListOk 2 12 exc10_2_b := by unfold exListOk exc10_2_b; decide +kernel
private theorem dir2_13_a : exListOk 2 13 exc10_2_a := by unfold exListOk exc10_2_a; decide +kernel
private theorem dir2_13_b : exListOk 2 13 exc10_2_b := by unfold exListOk exc10_2_b; decide +kernel
private theorem dir2_14 : exListOk 2 14 exc15_2 := by unfold exListOk exc15_2; decide +kernel
private theorem dir2_15 : exListOk 2 15 exc15_2 := by unfold exListOk exc15_2; decide +kernel
private theorem dir2_16 : exListOk 2 16 exc15_2 := by unfold exListOk exc15_2; decide +kernel
private theorem dir2_17 : exListOk 2 17 exc15_2 := by unfold exListOk exc15_2; decide +kernel
private theorem dir2_18 : exListOk 2 18 exc15_2 := by unfold exListOk exc15_2; decide +kernel
private theorem dir2_19 : exListOk 2 19 exc20_2 := by unfold exListOk exc20_2; decide +kernel
private theorem dir2_20 : exListOk 2 20 exc20_2 := by unfold exListOk exc20_2; decide +kernel
private theorem dir2_21 : exListOk 2 21 exc20_2 := by unfold exListOk exc20_2; decide +kernel
private theorem dir2_22 : exListOk 2 22 exc20_2 := by unfold exListOk exc20_2; decide +kernel
private theorem dir2_23 : exListOk 2 23 exc20_2 := by unfold exListOk exc20_2; decide +kernel
private theorem dir8_9_a : exListOk 8 9 exc10_8_a := by unfold exListOk exc10_8_a; decide +kernel
private theorem dir8_9_b : exListOk 8 9 exc10_8_b := by unfold exListOk exc10_8_b; decide +kernel
private theorem dir8_10_a : exListOk 8 10 exc10_8_a := by unfold exListOk exc10_8_a; decide +kernel
private theorem dir8_10_b : exListOk 8 10 exc10_8_b := by unfold exListOk exc10_8_b; decide +kernel
private theorem dir8_11_a : exListOk 8 11 exc10_8_a := by unfold exListOk exc10_8_a; decide +kernel
private theorem dir8_11_b : exListOk 8 11 exc10_8_b := by unfold exListOk exc10_8_b; decide +kernel
private theorem dir8_12_a : exListOk 8 12 exc10_8_a := by unfold exListOk exc10_8_a; decide +kernel
private theorem dir8_12_b : exListOk 8 12 exc10_8_b := by unfold exListOk exc10_8_b; decide +kernel
private theorem dir8_13_a : exListOk 8 13 exc10_8_a := by unfold exListOk exc10_8_a; decide +kernel
private theorem dir8_13_b : exListOk 8 13 exc10_8_b := by unfold exListOk exc10_8_b; decide +kernel
private theorem dir8_14 : exListOk 8 14 exc15_8 := by unfold exListOk exc15_8; decide +kernel
private theorem dir8_15 : exListOk 8 15 exc15_8 := by unfold exListOk exc15_8; decide +kernel
private theorem dir8_16 : exListOk 8 16 exc15_8 := by unfold exListOk exc15_8; decide +kernel
private theorem dir8_17 : exListOk 8 17 exc15_8 := by unfold exListOk exc15_8; decide +kernel
private theorem dir8_18 : exListOk 8 18 exc15_8 := by unfold exListOk exc15_8; decide +kernel
private theorem dir8_19 : exListOk 8 19 exc20_8 := by unfold exListOk exc20_8; decide +kernel
private theorem dir8_20 : exListOk 8 20 exc20_8 := by unfold exListOk exc20_8; decide +kernel
private theorem dir8_21 : exListOk 8 21 exc20_8 := by unfold exListOk exc20_8; decide +kernel
private theorem dir8_22 : exListOk 8 22 exc20_8 := by unfold exListOk exc20_8; decide +kernel
private theorem dir8_23 : exListOk 8 23 exc20_8 := by unfold exListOk exc20_8; decide +kernel

private theorem solve_shift2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 5000 < w) (hhi : w ≤ 19000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  rcases all_b2 w hlo hhi with h0 | hok | hexc
  · exact False.elim (hw3 h0)
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok
    exact valDigit2_10 v w i hv hi hd
  · have hlt : w < 2 ^ 15 := by omega
    by_cases hv24 : 24 ≤ v
    · have h25 : hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by
        rcases hexc with ha | hb
        · exact exc25_2_a_ok w ha
        · exact exc25_2_b_ok w hb
      obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ h25
      exact valDigit2_25 v w i hv24 hi hd
    · by_cases hv19 : 19 ≤ v
      · have h20 : w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by
          rcases hexc with ha | hb
          · exact exc20_2_a_ok w ha
          · exact exc20_2_b_ok w hb
        rcases h20 with hexc20 | hok20
        · interval_cases v
          · exact exListOk_sound 2 19 exc20_2 dir2_19 w hexc20 hlt
          · exact exListOk_sound 2 20 exc20_2 dir2_20 w hexc20 hlt
          · exact exListOk_sound 2 21 exc20_2 dir2_21 w hexc20 hlt
          · exact exListOk_sound 2 22 exc20_2 dir2_22 w hexc20 hlt
          · exact exListOk_sound 2 23 exc20_2 dir2_23 w hexc20 hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ hok20
          exact valDigit2_20 v w i hv19 hi hd
      · by_cases hv14 : 14 ≤ v
        · have h15 : w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by
            rcases hexc with ha | hb
            · exact exc15_2_a_ok w ha
            · exact exc15_2_b_ok w hb
          rcases h15 with hexc15 | hok15
          · interval_cases v
            · exact exListOk_sound 2 14 exc15_2 dir2_14 w hexc15 hlt
            · exact exListOk_sound 2 15 exc15_2 dir2_15 w hexc15 hlt
            · exact exListOk_sound 2 16 exc15_2 dir2_16 w hexc15 hlt
            · exact exListOk_sound 2 17 exc15_2 dir2_17 w hexc15 hlt
            · exact exListOk_sound 2 18 exc15_2 dir2_18 w hexc15 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hok15
            exact valDigit2_15 v w i hv14 hi hd
        · rcases hexc with ha | hb
          · interval_cases v
            · exact exListOk_sound 2 9 exc10_2_a dir2_9_a w ha hlt
            · exact exListOk_sound 2 10 exc10_2_a dir2_10_a w ha hlt
            · exact exListOk_sound 2 11 exc10_2_a dir2_11_a w ha hlt
            · exact exListOk_sound 2 12 exc10_2_a dir2_12_a w ha hlt
            · exact exListOk_sound 2 13 exc10_2_a dir2_13_a w ha hlt
          · interval_cases v
            · exact exListOk_sound 2 9 exc10_2_b dir2_9_b w hb hlt
            · exact exListOk_sound 2 10 exc10_2_b dir2_10_b w hb hlt
            · exact exListOk_sound 2 11 exc10_2_b dir2_11_b w hb hlt
            · exact exListOk_sound 2 12 exc10_2_b dir2_12_b w hb hlt
            · exact exListOk_sound 2 13 exc10_2_b dir2_13_b w hb hlt

private theorem solve_shift8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 5000 < w) (hhi : w ≤ 19000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  rcases all_b8 w hlo hhi with h0 | hok | hexc
  · exact False.elim (hw3 h0)
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok
    exact valDigit8_10 v w i hv hi hd
  · have hlt : w < 2 ^ 15 := by omega
    by_cases hv24 : 24 ≤ v
    · have h25 : hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by
        rcases hexc with ha | hb
        · exact exc25_8_a_ok w ha
        · exact exc25_8_b_ok w hb
      obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ h25
      exact valDigit8_25 v w i hv24 hi hd
    · by_cases hv19 : 19 ≤ v
      · have h20 : w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by
          rcases hexc with ha | hb
          · exact exc20_8_a_ok w ha
          · exact exc20_8_b_ok w hb
        rcases h20 with hexc20 | hok20
        · interval_cases v
          · exact exListOk_sound 8 19 exc20_8 dir8_19 w hexc20 hlt
          · exact exListOk_sound 8 20 exc20_8 dir8_20 w hexc20 hlt
          · exact exListOk_sound 8 21 exc20_8 dir8_21 w hexc20 hlt
          · exact exListOk_sound 8 22 exc20_8 dir8_22 w hexc20 hlt
          · exact exListOk_sound 8 23 exc20_8 dir8_23 w hexc20 hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ hok20
          exact valDigit8_20 v w i hv19 hi hd
      · by_cases hv14 : 14 ≤ v
        · have h15 : w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by
            rcases hexc with ha | hb
            · exact exc15_8_a_ok w ha
            · exact exc15_8_b_ok w hb
          rcases h15 with hexc15 | hok15
          · interval_cases v
            · exact exListOk_sound 8 14 exc15_8 dir8_14 w hexc15 hlt
            · exact exListOk_sound 8 15 exc15_8 dir8_15 w hexc15 hlt
            · exact exListOk_sound 8 16 exc15_8 dir8_16 w hexc15 hlt
            · exact exListOk_sound 8 17 exc15_8 dir8_17 w hexc15 hlt
            · exact exListOk_sound 8 18 exc15_8 dir8_18 w hexc15 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hok15
            exact valDigit8_15 v w i hv14 hi hd
        · rcases hexc with ha | hb
          · interval_cases v
            · exact exListOk_sound 8 9 exc10_8_a dir8_9_a w ha hlt
            · exact exListOk_sound 8 10 exc10_8_a dir8_10_a w ha hlt
            · exact exListOk_sound 8 11 exc10_8_a dir8_11_a w ha hlt
            · exact exListOk_sound 8 12 exc10_8_a dir8_12_a w ha hlt
            · exact exListOk_sound 8 13 exc10_8_a dir8_13_a w ha hlt
          · interval_cases v
            · exact exListOk_sound 8 9 exc10_8_b dir8_9_b w hb hlt
            · exact exListOk_sound 8 10 exc10_8_b dir8_10_b w hb hlt
            · exact exListOk_sound 8 11 exc10_8_b dir8_11_b w hb hlt
            · exact exListOk_sound 8 12 exc10_8_b dir8_12_b w hb hlt
            · exact exListOk_sound 8 13 exc10_8_b dir8_13_b w hb hlt

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  exact ⟨solve_shift2 v w hv hlo hhi hw3, solve_shift8 v w hv hlo hhi hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2.main

