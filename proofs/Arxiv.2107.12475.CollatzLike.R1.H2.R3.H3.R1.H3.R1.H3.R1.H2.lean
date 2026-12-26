import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 0, 2, and 8 with v >= 9 and
5000 < w <= 19500 (w % 3 != 0):
* The 10-digit linear valuation filter eliminates all but ~128 values of w per shift
  in 227 blocks of 64.
* Remaining w are filtered successively at v >= 14 (15-digit), v >= 19 (20-digit),
  v >= 22 (23-digit), and v >= 29 (30-digit, zero exceptions).
* Finite valuation gaps (9..13, 14..18, 19..21, 22..28) on the surviving exception lists
  are checked directly modulo 3 ^ 44, 3 ^ 50, and 3 ^ 64.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
  (valDigit0_15 valDigit0_23 valDigit2_15 valDigit2_23 valDigit8_15 valDigit8_23)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
  (valDigit0_10 valDigit0_20 valDigit0_30
   valDigit2_10 valDigit2_20 valDigit2_30
   valDigit8_10 valDigit8_20 valDigit8_30)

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

private def memList (w : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => (w == a) || memList w l

private theorem memList_sound (w : ℕ) : ∀ l : List ℕ, memList w l = true → w ∈ l
  | [], h => by simp [memList] at h
  | a :: l, h => by
    simp only [memList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (memList_sound w l h)

private def checkBlock10 (c : ℕ) (exc : List ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let w := start + k
    (decide (19500 < w) || w % 3 == 0 || hasTwo 10 ((c * w) % 3 ^ 10) || memList w exc) &&
      checkBlock10 c exc start k

private theorem checkBlock10_sound (c : ℕ) (exc : List ℕ) (start : ℕ) :
    ∀ k w : ℕ, start ≤ w → w < start + k → w ≤ 19500 →
      checkBlock10 c exc start k = true →
      w % 3 = 0 ∨ hasTwo 10 ((c * w) % 3 ^ 10) = true ∨ w ∈ exc
  | 0, _, hlo, hhi, _, _ => by omega
  | k + 1, w, hlo, hhi, hle, hok => by
    simp only [checkBlock10, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    by_cases heq : w = start + k
    · subst heq
      rcases hok.1 with ((hgt | h3) | h2) | hm
      · omega
      · exact Or.inl h3
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (memList_sound _ exc hm))
    · exact checkBlock10_sound c exc start k w hlo (by omega) hle hok.2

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

private def exListOk (k s v : ℕ) (ws : List ℕ) : Bool :=
  let m := 3 ^ k
  let base := basePow m v
  ws.all (fun w => hasTwo k ((2 ^ s * powMod m base 15 w) % m))

private theorem exListOk_sound (k s v : ℕ) (ws : List ℕ) (hok : exListOk k s v ws = true)
    (w : ℕ) (hw : w ∈ ws) (hlt : w < 2 ^ 15) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  simp only [exListOk, List.all_eq_true] at hok
  have h := hok w hw
  let m : ℕ := 3 ^ k
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod m (basePow m v) 15 w) % m =
      2 ^ (s + 2 * (3 ^ v * w)) % m := by
    rw [powMod_eq m (basePow m v) 15 w hlt, basePow_eq m v, hpow]
    have hp : (4 ^ (3 ^ v) % m) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD m] :=
      (Nat.mod_modEq _ _).pow w
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  obtain ⟨i, hi, hdig⟩ := hasTwoSound k _ h
  apply digitTwo (i := i)
  rw [digitModPow _ k i hi, show (3 : ℕ) ^ k = m from rfl, ← hmod]
  exact hdig

private theorem exListOk_append_sound (k s v : ℕ) (ws1 ws2 : List ℕ)
    (h1 : exListOk k s v ws1 = true) (h2 : exListOk k s v ws2 = true)
    (w : ℕ) (hw : w ∈ ws1 ++ ws2) (hlt : w < 2 ^ 15) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  rcases List.mem_append.mp hw with hm | hm
  · exact exListOk_sound k s v ws1 h1 w hm hlt
  · exact exListOk_sound k s v ws2 h2 w hm hlt

private def exc10_0_a : List ℕ := [5110, 5125, 5146, 5215, 5524, 5692, 5731, 5827, 5920, 6055, 6097, 6118, 6187, 6325, 6538, 6658, 6739, 6907, 6997, 7402, 7432, 7576, 7636, 7783, 7981, 8239, 8320, 8419, 8440, 8485, 8647, 8755, 8791, 8860, 9079, 9148, 9454, 9565, 9700, 9763, 9832, 9958, 9970, 10021, 10060, 10156, 10228, 10303, 10363, 10426, 10642, 10930, 11047, 11077, 11236, 11281, 11401, 11671, 11884, 12085, 12112, 12145]
private def exc10_0_b : List ℕ := [12292, 12724, 12748, 12793, 12814, 12982, 13021, 13084, 13099, 13387, 13603, 13666, 13705, 13801, 13873, 13894, 14008, 14029, 14071, 14197, 14299, 14575, 14803, 14881, 15046, 15169, 15316, 15406, 15610, 15709, 15757, 15790, 16045, 16393, 16459, 16621, 16627, 16666, 16729, 16855, 17032, 17053, 17122, 17260, 17491, 17539, 17674, 17827, 17842, 17932, 17944, 18202, 18337, 18367, 18448, 18814, 18904, 19042, 19051, 19111, 19255, 19354, 19375]
private def exc10_0 : List ℕ := exc10_0_a ++ exc10_0_b
private def exc15_0 : List ℕ := [5215, 5827, 6118, 6538, 7402, 8647, 9970, 10363, 10426, 10642, 10930, 13705, 13894, 15790, 16045, 16729, 17053, 17674, 18202, 19042]
private def exc20_0 : List ℕ := [5215, 10363, 16045, 17053]
private def exc23_0 : List ℕ := [5215, 10363]
private theorem blk_0_0 : checkBlock10 42217 exc10_0 5001 64 = true := by decide +kernel
private theorem blk_0_1 : checkBlock10 42217 exc10_0 5065 64 = true := by decide +kernel
private theorem blk_0_2 : checkBlock10 42217 exc10_0 5129 64 = true := by decide +kernel
private theorem blk_0_3 : checkBlock10 42217 exc10_0 5193 64 = true := by decide +kernel
private theorem blk_0_4 : checkBlock10 42217 exc10_0 5257 64 = true := by decide +kernel
private theorem blk_0_5 : checkBlock10 42217 exc10_0 5321 64 = true := by decide +kernel
private theorem blk_0_6 : checkBlock10 42217 exc10_0 5385 64 = true := by decide +kernel
private theorem blk_0_7 : checkBlock10 42217 exc10_0 5449 64 = true := by decide +kernel
private theorem blk_0_8 : checkBlock10 42217 exc10_0 5513 64 = true := by decide +kernel
private theorem blk_0_9 : checkBlock10 42217 exc10_0 5577 64 = true := by decide +kernel
private theorem blk_0_10 : checkBlock10 42217 exc10_0 5641 64 = true := by decide +kernel
private theorem blk_0_11 : checkBlock10 42217 exc10_0 5705 64 = true := by decide +kernel
private theorem blk_0_12 : checkBlock10 42217 exc10_0 5769 64 = true := by decide +kernel
private theorem blk_0_13 : checkBlock10 42217 exc10_0 5833 64 = true := by decide +kernel
private theorem blk_0_14 : checkBlock10 42217 exc10_0 5897 64 = true := by decide +kernel
private theorem blk_0_15 : checkBlock10 42217 exc10_0 5961 64 = true := by decide +kernel
private theorem blk_0_16 : checkBlock10 42217 exc10_0 6025 64 = true := by decide +kernel
private theorem blk_0_17 : checkBlock10 42217 exc10_0 6089 64 = true := by decide +kernel
private theorem blk_0_18 : checkBlock10 42217 exc10_0 6153 64 = true := by decide +kernel
private theorem blk_0_19 : checkBlock10 42217 exc10_0 6217 64 = true := by decide +kernel
private theorem blk_0_20 : checkBlock10 42217 exc10_0 6281 64 = true := by decide +kernel
private theorem blk_0_21 : checkBlock10 42217 exc10_0 6345 64 = true := by decide +kernel
private theorem blk_0_22 : checkBlock10 42217 exc10_0 6409 64 = true := by decide +kernel
private theorem blk_0_23 : checkBlock10 42217 exc10_0 6473 64 = true := by decide +kernel
private theorem blk_0_24 : checkBlock10 42217 exc10_0 6537 64 = true := by decide +kernel
private theorem blk_0_25 : checkBlock10 42217 exc10_0 6601 64 = true := by decide +kernel
private theorem blk_0_26 : checkBlock10 42217 exc10_0 6665 64 = true := by decide +kernel
private theorem blk_0_27 : checkBlock10 42217 exc10_0 6729 64 = true := by decide +kernel
private theorem blk_0_28 : checkBlock10 42217 exc10_0 6793 64 = true := by decide +kernel
private theorem blk_0_29 : checkBlock10 42217 exc10_0 6857 64 = true := by decide +kernel
private theorem blk_0_30 : checkBlock10 42217 exc10_0 6921 64 = true := by decide +kernel
private theorem blk_0_31 : checkBlock10 42217 exc10_0 6985 64 = true := by decide +kernel
private theorem blk_0_32 : checkBlock10 42217 exc10_0 7049 64 = true := by decide +kernel
private theorem blk_0_33 : checkBlock10 42217 exc10_0 7113 64 = true := by decide +kernel
private theorem blk_0_34 : checkBlock10 42217 exc10_0 7177 64 = true := by decide +kernel
private theorem blk_0_35 : checkBlock10 42217 exc10_0 7241 64 = true := by decide +kernel
private theorem blk_0_36 : checkBlock10 42217 exc10_0 7305 64 = true := by decide +kernel
private theorem blk_0_37 : checkBlock10 42217 exc10_0 7369 64 = true := by decide +kernel
private theorem blk_0_38 : checkBlock10 42217 exc10_0 7433 64 = true := by decide +kernel
private theorem blk_0_39 : checkBlock10 42217 exc10_0 7497 64 = true := by decide +kernel
private theorem blk_0_40 : checkBlock10 42217 exc10_0 7561 64 = true := by decide +kernel
private theorem blk_0_41 : checkBlock10 42217 exc10_0 7625 64 = true := by decide +kernel
private theorem blk_0_42 : checkBlock10 42217 exc10_0 7689 64 = true := by decide +kernel
private theorem blk_0_43 : checkBlock10 42217 exc10_0 7753 64 = true := by decide +kernel
private theorem blk_0_44 : checkBlock10 42217 exc10_0 7817 64 = true := by decide +kernel
private theorem blk_0_45 : checkBlock10 42217 exc10_0 7881 64 = true := by decide +kernel
private theorem blk_0_46 : checkBlock10 42217 exc10_0 7945 64 = true := by decide +kernel
private theorem blk_0_47 : checkBlock10 42217 exc10_0 8009 64 = true := by decide +kernel
private theorem blk_0_48 : checkBlock10 42217 exc10_0 8073 64 = true := by decide +kernel
private theorem blk_0_49 : checkBlock10 42217 exc10_0 8137 64 = true := by decide +kernel
private theorem blk_0_50 : checkBlock10 42217 exc10_0 8201 64 = true := by decide +kernel
private theorem blk_0_51 : checkBlock10 42217 exc10_0 8265 64 = true := by decide +kernel
private theorem blk_0_52 : checkBlock10 42217 exc10_0 8329 64 = true := by decide +kernel
private theorem blk_0_53 : checkBlock10 42217 exc10_0 8393 64 = true := by decide +kernel
private theorem blk_0_54 : checkBlock10 42217 exc10_0 8457 64 = true := by decide +kernel
private theorem blk_0_55 : checkBlock10 42217 exc10_0 8521 64 = true := by decide +kernel
private theorem blk_0_56 : checkBlock10 42217 exc10_0 8585 64 = true := by decide +kernel
private theorem blk_0_57 : checkBlock10 42217 exc10_0 8649 64 = true := by decide +kernel
private theorem blk_0_58 : checkBlock10 42217 exc10_0 8713 64 = true := by decide +kernel
private theorem blk_0_59 : checkBlock10 42217 exc10_0 8777 64 = true := by decide +kernel
private theorem blk_0_60 : checkBlock10 42217 exc10_0 8841 64 = true := by decide +kernel
private theorem blk_0_61 : checkBlock10 42217 exc10_0 8905 64 = true := by decide +kernel
private theorem blk_0_62 : checkBlock10 42217 exc10_0 8969 64 = true := by decide +kernel
private theorem blk_0_63 : checkBlock10 42217 exc10_0 9033 64 = true := by decide +kernel
private theorem blk_0_64 : checkBlock10 42217 exc10_0 9097 64 = true := by decide +kernel
private theorem blk_0_65 : checkBlock10 42217 exc10_0 9161 64 = true := by decide +kernel
private theorem blk_0_66 : checkBlock10 42217 exc10_0 9225 64 = true := by decide +kernel
private theorem blk_0_67 : checkBlock10 42217 exc10_0 9289 64 = true := by decide +kernel
private theorem blk_0_68 : checkBlock10 42217 exc10_0 9353 64 = true := by decide +kernel
private theorem blk_0_69 : checkBlock10 42217 exc10_0 9417 64 = true := by decide +kernel
private theorem blk_0_70 : checkBlock10 42217 exc10_0 9481 64 = true := by decide +kernel
private theorem blk_0_71 : checkBlock10 42217 exc10_0 9545 64 = true := by decide +kernel
private theorem blk_0_72 : checkBlock10 42217 exc10_0 9609 64 = true := by decide +kernel
private theorem blk_0_73 : checkBlock10 42217 exc10_0 9673 64 = true := by decide +kernel
private theorem blk_0_74 : checkBlock10 42217 exc10_0 9737 64 = true := by decide +kernel
private theorem blk_0_75 : checkBlock10 42217 exc10_0 9801 64 = true := by decide +kernel
private theorem blk_0_76 : checkBlock10 42217 exc10_0 9865 64 = true := by decide +kernel
private theorem blk_0_77 : checkBlock10 42217 exc10_0 9929 64 = true := by decide +kernel
private theorem blk_0_78 : checkBlock10 42217 exc10_0 9993 64 = true := by decide +kernel
private theorem blk_0_79 : checkBlock10 42217 exc10_0 10057 64 = true := by decide +kernel
private theorem blk_0_80 : checkBlock10 42217 exc10_0 10121 64 = true := by decide +kernel
private theorem blk_0_81 : checkBlock10 42217 exc10_0 10185 64 = true := by decide +kernel
private theorem blk_0_82 : checkBlock10 42217 exc10_0 10249 64 = true := by decide +kernel
private theorem blk_0_83 : checkBlock10 42217 exc10_0 10313 64 = true := by decide +kernel
private theorem blk_0_84 : checkBlock10 42217 exc10_0 10377 64 = true := by decide +kernel
private theorem blk_0_85 : checkBlock10 42217 exc10_0 10441 64 = true := by decide +kernel
private theorem blk_0_86 : checkBlock10 42217 exc10_0 10505 64 = true := by decide +kernel
private theorem blk_0_87 : checkBlock10 42217 exc10_0 10569 64 = true := by decide +kernel
private theorem blk_0_88 : checkBlock10 42217 exc10_0 10633 64 = true := by decide +kernel
private theorem blk_0_89 : checkBlock10 42217 exc10_0 10697 64 = true := by decide +kernel
private theorem blk_0_90 : checkBlock10 42217 exc10_0 10761 64 = true := by decide +kernel
private theorem blk_0_91 : checkBlock10 42217 exc10_0 10825 64 = true := by decide +kernel
private theorem blk_0_92 : checkBlock10 42217 exc10_0 10889 64 = true := by decide +kernel
private theorem blk_0_93 : checkBlock10 42217 exc10_0 10953 64 = true := by decide +kernel
private theorem blk_0_94 : checkBlock10 42217 exc10_0 11017 64 = true := by decide +kernel
private theorem blk_0_95 : checkBlock10 42217 exc10_0 11081 64 = true := by decide +kernel
private theorem blk_0_96 : checkBlock10 42217 exc10_0 11145 64 = true := by decide +kernel
private theorem blk_0_97 : checkBlock10 42217 exc10_0 11209 64 = true := by decide +kernel
private theorem blk_0_98 : checkBlock10 42217 exc10_0 11273 64 = true := by decide +kernel
private theorem blk_0_99 : checkBlock10 42217 exc10_0 11337 64 = true := by decide +kernel
private theorem blk_0_100 : checkBlock10 42217 exc10_0 11401 64 = true := by decide +kernel
private theorem blk_0_101 : checkBlock10 42217 exc10_0 11465 64 = true := by decide +kernel
private theorem blk_0_102 : checkBlock10 42217 exc10_0 11529 64 = true := by decide +kernel
private theorem blk_0_103 : checkBlock10 42217 exc10_0 11593 64 = true := by decide +kernel
private theorem blk_0_104 : checkBlock10 42217 exc10_0 11657 64 = true := by decide +kernel
private theorem blk_0_105 : checkBlock10 42217 exc10_0 11721 64 = true := by decide +kernel
private theorem blk_0_106 : checkBlock10 42217 exc10_0 11785 64 = true := by decide +kernel
private theorem blk_0_107 : checkBlock10 42217 exc10_0 11849 64 = true := by decide +kernel
private theorem blk_0_108 : checkBlock10 42217 exc10_0 11913 64 = true := by decide +kernel
private theorem blk_0_109 : checkBlock10 42217 exc10_0 11977 64 = true := by decide +kernel
private theorem blk_0_110 : checkBlock10 42217 exc10_0 12041 64 = true := by decide +kernel
private theorem blk_0_111 : checkBlock10 42217 exc10_0 12105 64 = true := by decide +kernel
private theorem blk_0_112 : checkBlock10 42217 exc10_0 12169 64 = true := by decide +kernel
private theorem blk_0_113 : checkBlock10 42217 exc10_0 12233 64 = true := by decide +kernel
private theorem blk_0_114 : checkBlock10 42217 exc10_0 12297 64 = true := by decide +kernel
private theorem blk_0_115 : checkBlock10 42217 exc10_0 12361 64 = true := by decide +kernel
private theorem blk_0_116 : checkBlock10 42217 exc10_0 12425 64 = true := by decide +kernel
private theorem blk_0_117 : checkBlock10 42217 exc10_0 12489 64 = true := by decide +kernel
private theorem blk_0_118 : checkBlock10 42217 exc10_0 12553 64 = true := by decide +kernel
private theorem blk_0_119 : checkBlock10 42217 exc10_0 12617 64 = true := by decide +kernel
private theorem blk_0_120 : checkBlock10 42217 exc10_0 12681 64 = true := by decide +kernel
private theorem blk_0_121 : checkBlock10 42217 exc10_0 12745 64 = true := by decide +kernel
private theorem blk_0_122 : checkBlock10 42217 exc10_0 12809 64 = true := by decide +kernel
private theorem blk_0_123 : checkBlock10 42217 exc10_0 12873 64 = true := by decide +kernel
private theorem blk_0_124 : checkBlock10 42217 exc10_0 12937 64 = true := by decide +kernel
private theorem blk_0_125 : checkBlock10 42217 exc10_0 13001 64 = true := by decide +kernel
private theorem blk_0_126 : checkBlock10 42217 exc10_0 13065 64 = true := by decide +kernel
private theorem blk_0_127 : checkBlock10 42217 exc10_0 13129 64 = true := by decide +kernel
private theorem blk_0_128 : checkBlock10 42217 exc10_0 13193 64 = true := by decide +kernel
private theorem blk_0_129 : checkBlock10 42217 exc10_0 13257 64 = true := by decide +kernel
private theorem blk_0_130 : checkBlock10 42217 exc10_0 13321 64 = true := by decide +kernel
private theorem blk_0_131 : checkBlock10 42217 exc10_0 13385 64 = true := by decide +kernel
private theorem blk_0_132 : checkBlock10 42217 exc10_0 13449 64 = true := by decide +kernel
private theorem blk_0_133 : checkBlock10 42217 exc10_0 13513 64 = true := by decide +kernel
private theorem blk_0_134 : checkBlock10 42217 exc10_0 13577 64 = true := by decide +kernel
private theorem blk_0_135 : checkBlock10 42217 exc10_0 13641 64 = true := by decide +kernel
private theorem blk_0_136 : checkBlock10 42217 exc10_0 13705 64 = true := by decide +kernel
private theorem blk_0_137 : checkBlock10 42217 exc10_0 13769 64 = true := by decide +kernel
private theorem blk_0_138 : checkBlock10 42217 exc10_0 13833 64 = true := by decide +kernel
private theorem blk_0_139 : checkBlock10 42217 exc10_0 13897 64 = true := by decide +kernel
private theorem blk_0_140 : checkBlock10 42217 exc10_0 13961 64 = true := by decide +kernel
private theorem blk_0_141 : checkBlock10 42217 exc10_0 14025 64 = true := by decide +kernel
private theorem blk_0_142 : checkBlock10 42217 exc10_0 14089 64 = true := by decide +kernel
private theorem blk_0_143 : checkBlock10 42217 exc10_0 14153 64 = true := by decide +kernel
private theorem blk_0_144 : checkBlock10 42217 exc10_0 14217 64 = true := by decide +kernel
private theorem blk_0_145 : checkBlock10 42217 exc10_0 14281 64 = true := by decide +kernel
private theorem blk_0_146 : checkBlock10 42217 exc10_0 14345 64 = true := by decide +kernel
private theorem blk_0_147 : checkBlock10 42217 exc10_0 14409 64 = true := by decide +kernel
private theorem blk_0_148 : checkBlock10 42217 exc10_0 14473 64 = true := by decide +kernel
private theorem blk_0_149 : checkBlock10 42217 exc10_0 14537 64 = true := by decide +kernel
private theorem blk_0_150 : checkBlock10 42217 exc10_0 14601 64 = true := by decide +kernel
private theorem blk_0_151 : checkBlock10 42217 exc10_0 14665 64 = true := by decide +kernel
private theorem blk_0_152 : checkBlock10 42217 exc10_0 14729 64 = true := by decide +kernel
private theorem blk_0_153 : checkBlock10 42217 exc10_0 14793 64 = true := by decide +kernel
private theorem blk_0_154 : checkBlock10 42217 exc10_0 14857 64 = true := by decide +kernel
private theorem blk_0_155 : checkBlock10 42217 exc10_0 14921 64 = true := by decide +kernel
private theorem blk_0_156 : checkBlock10 42217 exc10_0 14985 64 = true := by decide +kernel
private theorem blk_0_157 : checkBlock10 42217 exc10_0 15049 64 = true := by decide +kernel
private theorem blk_0_158 : checkBlock10 42217 exc10_0 15113 64 = true := by decide +kernel
private theorem blk_0_159 : checkBlock10 42217 exc10_0 15177 64 = true := by decide +kernel
private theorem blk_0_160 : checkBlock10 42217 exc10_0 15241 64 = true := by decide +kernel
private theorem blk_0_161 : checkBlock10 42217 exc10_0 15305 64 = true := by decide +kernel
private theorem blk_0_162 : checkBlock10 42217 exc10_0 15369 64 = true := by decide +kernel
private theorem blk_0_163 : checkBlock10 42217 exc10_0 15433 64 = true := by decide +kernel
private theorem blk_0_164 : checkBlock10 42217 exc10_0 15497 64 = true := by decide +kernel
private theorem blk_0_165 : checkBlock10 42217 exc10_0 15561 64 = true := by decide +kernel
private theorem blk_0_166 : checkBlock10 42217 exc10_0 15625 64 = true := by decide +kernel
private theorem blk_0_167 : checkBlock10 42217 exc10_0 15689 64 = true := by decide +kernel
private theorem blk_0_168 : checkBlock10 42217 exc10_0 15753 64 = true := by decide +kernel
private theorem blk_0_169 : checkBlock10 42217 exc10_0 15817 64 = true := by decide +kernel
private theorem blk_0_170 : checkBlock10 42217 exc10_0 15881 64 = true := by decide +kernel
private theorem blk_0_171 : checkBlock10 42217 exc10_0 15945 64 = true := by decide +kernel
private theorem blk_0_172 : checkBlock10 42217 exc10_0 16009 64 = true := by decide +kernel
private theorem blk_0_173 : checkBlock10 42217 exc10_0 16073 64 = true := by decide +kernel
private theorem blk_0_174 : checkBlock10 42217 exc10_0 16137 64 = true := by decide +kernel
private theorem blk_0_175 : checkBlock10 42217 exc10_0 16201 64 = true := by decide +kernel
private theorem blk_0_176 : checkBlock10 42217 exc10_0 16265 64 = true := by decide +kernel
private theorem blk_0_177 : checkBlock10 42217 exc10_0 16329 64 = true := by decide +kernel
private theorem blk_0_178 : checkBlock10 42217 exc10_0 16393 64 = true := by decide +kernel
private theorem blk_0_179 : checkBlock10 42217 exc10_0 16457 64 = true := by decide +kernel
private theorem blk_0_180 : checkBlock10 42217 exc10_0 16521 64 = true := by decide +kernel
private theorem blk_0_181 : checkBlock10 42217 exc10_0 16585 64 = true := by decide +kernel
private theorem blk_0_182 : checkBlock10 42217 exc10_0 16649 64 = true := by decide +kernel
private theorem blk_0_183 : checkBlock10 42217 exc10_0 16713 64 = true := by decide +kernel
private theorem blk_0_184 : checkBlock10 42217 exc10_0 16777 64 = true := by decide +kernel
private theorem blk_0_185 : checkBlock10 42217 exc10_0 16841 64 = true := by decide +kernel
private theorem blk_0_186 : checkBlock10 42217 exc10_0 16905 64 = true := by decide +kernel
private theorem blk_0_187 : checkBlock10 42217 exc10_0 16969 64 = true := by decide +kernel
private theorem blk_0_188 : checkBlock10 42217 exc10_0 17033 64 = true := by decide +kernel
private theorem blk_0_189 : checkBlock10 42217 exc10_0 17097 64 = true := by decide +kernel
private theorem blk_0_190 : checkBlock10 42217 exc10_0 17161 64 = true := by decide +kernel
private theorem blk_0_191 : checkBlock10 42217 exc10_0 17225 64 = true := by decide +kernel
private theorem blk_0_192 : checkBlock10 42217 exc10_0 17289 64 = true := by decide +kernel
private theorem blk_0_193 : checkBlock10 42217 exc10_0 17353 64 = true := by decide +kernel
private theorem blk_0_194 : checkBlock10 42217 exc10_0 17417 64 = true := by decide +kernel
private theorem blk_0_195 : checkBlock10 42217 exc10_0 17481 64 = true := by decide +kernel
private theorem blk_0_196 : checkBlock10 42217 exc10_0 17545 64 = true := by decide +kernel
private theorem blk_0_197 : checkBlock10 42217 exc10_0 17609 64 = true := by decide +kernel
private theorem blk_0_198 : checkBlock10 42217 exc10_0 17673 64 = true := by decide +kernel
private theorem blk_0_199 : checkBlock10 42217 exc10_0 17737 64 = true := by decide +kernel
private theorem blk_0_200 : checkBlock10 42217 exc10_0 17801 64 = true := by decide +kernel
private theorem blk_0_201 : checkBlock10 42217 exc10_0 17865 64 = true := by decide +kernel
private theorem blk_0_202 : checkBlock10 42217 exc10_0 17929 64 = true := by decide +kernel
private theorem blk_0_203 : checkBlock10 42217 exc10_0 17993 64 = true := by decide +kernel
private theorem blk_0_204 : checkBlock10 42217 exc10_0 18057 64 = true := by decide +kernel
private theorem blk_0_205 : checkBlock10 42217 exc10_0 18121 64 = true := by decide +kernel
private theorem blk_0_206 : checkBlock10 42217 exc10_0 18185 64 = true := by decide +kernel
private theorem blk_0_207 : checkBlock10 42217 exc10_0 18249 64 = true := by decide +kernel
private theorem blk_0_208 : checkBlock10 42217 exc10_0 18313 64 = true := by decide +kernel
private theorem blk_0_209 : checkBlock10 42217 exc10_0 18377 64 = true := by decide +kernel
private theorem blk_0_210 : checkBlock10 42217 exc10_0 18441 64 = true := by decide +kernel
private theorem blk_0_211 : checkBlock10 42217 exc10_0 18505 64 = true := by decide +kernel
private theorem blk_0_212 : checkBlock10 42217 exc10_0 18569 64 = true := by decide +kernel
private theorem blk_0_213 : checkBlock10 42217 exc10_0 18633 64 = true := by decide +kernel
private theorem blk_0_214 : checkBlock10 42217 exc10_0 18697 64 = true := by decide +kernel
private theorem blk_0_215 : checkBlock10 42217 exc10_0 18761 64 = true := by decide +kernel
private theorem blk_0_216 : checkBlock10 42217 exc10_0 18825 64 = true := by decide +kernel
private theorem blk_0_217 : checkBlock10 42217 exc10_0 18889 64 = true := by decide +kernel
private theorem blk_0_218 : checkBlock10 42217 exc10_0 18953 64 = true := by decide +kernel
private theorem blk_0_219 : checkBlock10 42217 exc10_0 19017 64 = true := by decide +kernel
private theorem blk_0_220 : checkBlock10 42217 exc10_0 19081 64 = true := by decide +kernel
private theorem blk_0_221 : checkBlock10 42217 exc10_0 19145 64 = true := by decide +kernel
private theorem blk_0_222 : checkBlock10 42217 exc10_0 19209 64 = true := by decide +kernel
private theorem blk_0_223 : checkBlock10 42217 exc10_0 19273 64 = true := by decide +kernel
private theorem blk_0_224 : checkBlock10 42217 exc10_0 19337 64 = true := by decide +kernel
private theorem blk_0_225 : checkBlock10 42217 exc10_0 19401 64 = true := by decide +kernel
private theorem blk_0_226 : checkBlock10 42217 exc10_0 19465 64 = true := by decide +kernel
private theorem grp_0_0 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (5001 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_0
  · exact blk_0_1
  · exact blk_0_2
  · exact blk_0_3
  · exact blk_0_4
  · exact blk_0_5
  · exact blk_0_6
  · exact blk_0_7
  · exact blk_0_8
  · exact blk_0_9
  · exact blk_0_10
  · exact blk_0_11
  · exact blk_0_12
  · exact blk_0_13
  · exact blk_0_14
  · exact blk_0_15
private theorem grp_0_1 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (6025 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_16
  · exact blk_0_17
  · exact blk_0_18
  · exact blk_0_19
  · exact blk_0_20
  · exact blk_0_21
  · exact blk_0_22
  · exact blk_0_23
  · exact blk_0_24
  · exact blk_0_25
  · exact blk_0_26
  · exact blk_0_27
  · exact blk_0_28
  · exact blk_0_29
  · exact blk_0_30
  · exact blk_0_31
private theorem grp_0_2 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (7049 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_32
  · exact blk_0_33
  · exact blk_0_34
  · exact blk_0_35
  · exact blk_0_36
  · exact blk_0_37
  · exact blk_0_38
  · exact blk_0_39
  · exact blk_0_40
  · exact blk_0_41
  · exact blk_0_42
  · exact blk_0_43
  · exact blk_0_44
  · exact blk_0_45
  · exact blk_0_46
  · exact blk_0_47
private theorem grp_0_3 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (8073 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_48
  · exact blk_0_49
  · exact blk_0_50
  · exact blk_0_51
  · exact blk_0_52
  · exact blk_0_53
  · exact blk_0_54
  · exact blk_0_55
  · exact blk_0_56
  · exact blk_0_57
  · exact blk_0_58
  · exact blk_0_59
  · exact blk_0_60
  · exact blk_0_61
  · exact blk_0_62
  · exact blk_0_63
private theorem grp_0_4 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (9097 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_64
  · exact blk_0_65
  · exact blk_0_66
  · exact blk_0_67
  · exact blk_0_68
  · exact blk_0_69
  · exact blk_0_70
  · exact blk_0_71
  · exact blk_0_72
  · exact blk_0_73
  · exact blk_0_74
  · exact blk_0_75
  · exact blk_0_76
  · exact blk_0_77
  · exact blk_0_78
  · exact blk_0_79
private theorem grp_0_5 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (10121 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_80
  · exact blk_0_81
  · exact blk_0_82
  · exact blk_0_83
  · exact blk_0_84
  · exact blk_0_85
  · exact blk_0_86
  · exact blk_0_87
  · exact blk_0_88
  · exact blk_0_89
  · exact blk_0_90
  · exact blk_0_91
  · exact blk_0_92
  · exact blk_0_93
  · exact blk_0_94
  · exact blk_0_95
private theorem grp_0_6 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (11145 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_96
  · exact blk_0_97
  · exact blk_0_98
  · exact blk_0_99
  · exact blk_0_100
  · exact blk_0_101
  · exact blk_0_102
  · exact blk_0_103
  · exact blk_0_104
  · exact blk_0_105
  · exact blk_0_106
  · exact blk_0_107
  · exact blk_0_108
  · exact blk_0_109
  · exact blk_0_110
  · exact blk_0_111
private theorem grp_0_7 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (12169 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_112
  · exact blk_0_113
  · exact blk_0_114
  · exact blk_0_115
  · exact blk_0_116
  · exact blk_0_117
  · exact blk_0_118
  · exact blk_0_119
  · exact blk_0_120
  · exact blk_0_121
  · exact blk_0_122
  · exact blk_0_123
  · exact blk_0_124
  · exact blk_0_125
  · exact blk_0_126
  · exact blk_0_127
private theorem grp_0_8 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (13193 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_128
  · exact blk_0_129
  · exact blk_0_130
  · exact blk_0_131
  · exact blk_0_132
  · exact blk_0_133
  · exact blk_0_134
  · exact blk_0_135
  · exact blk_0_136
  · exact blk_0_137
  · exact blk_0_138
  · exact blk_0_139
  · exact blk_0_140
  · exact blk_0_141
  · exact blk_0_142
  · exact blk_0_143
private theorem grp_0_9 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (14217 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_144
  · exact blk_0_145
  · exact blk_0_146
  · exact blk_0_147
  · exact blk_0_148
  · exact blk_0_149
  · exact blk_0_150
  · exact blk_0_151
  · exact blk_0_152
  · exact blk_0_153
  · exact blk_0_154
  · exact blk_0_155
  · exact blk_0_156
  · exact blk_0_157
  · exact blk_0_158
  · exact blk_0_159
private theorem grp_0_10 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (15241 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_160
  · exact blk_0_161
  · exact blk_0_162
  · exact blk_0_163
  · exact blk_0_164
  · exact blk_0_165
  · exact blk_0_166
  · exact blk_0_167
  · exact blk_0_168
  · exact blk_0_169
  · exact blk_0_170
  · exact blk_0_171
  · exact blk_0_172
  · exact blk_0_173
  · exact blk_0_174
  · exact blk_0_175
private theorem grp_0_11 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (16265 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_176
  · exact blk_0_177
  · exact blk_0_178
  · exact blk_0_179
  · exact blk_0_180
  · exact blk_0_181
  · exact blk_0_182
  · exact blk_0_183
  · exact blk_0_184
  · exact blk_0_185
  · exact blk_0_186
  · exact blk_0_187
  · exact blk_0_188
  · exact blk_0_189
  · exact blk_0_190
  · exact blk_0_191
private theorem grp_0_12 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (17289 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_192
  · exact blk_0_193
  · exact blk_0_194
  · exact blk_0_195
  · exact blk_0_196
  · exact blk_0_197
  · exact blk_0_198
  · exact blk_0_199
  · exact blk_0_200
  · exact blk_0_201
  · exact blk_0_202
  · exact blk_0_203
  · exact blk_0_204
  · exact blk_0_205
  · exact blk_0_206
  · exact blk_0_207
private theorem grp_0_13 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0 (18313 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_208
  · exact blk_0_209
  · exact blk_0_210
  · exact blk_0_211
  · exact blk_0_212
  · exact blk_0_213
  · exact blk_0_214
  · exact blk_0_215
  · exact blk_0_216
  · exact blk_0_217
  · exact blk_0_218
  · exact blk_0_219
  · exact blk_0_220
  · exact blk_0_221
  · exact blk_0_222
  · exact blk_0_223
private theorem grp_0_14 (r : ℕ) (hr : r < 3) : checkBlock10 42217 exc10_0 (19337 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_0_224
  · exact blk_0_225
  · exact blk_0_226
private theorem all_blk_0 (b : ℕ) (hb : b < 227) : checkBlock10 42217 exc10_0 (5001 + 64 * b) 64 = true := by
  have hq : b / 16 < 15 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 5001 + 64 * r := by omega
    rw [heq]; exact grp_0_0 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 6025 + 64 * r := by omega
    rw [heq]; exact grp_0_1 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 7049 + 64 * r := by omega
    rw [heq]; exact grp_0_2 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 8073 + 64 * r := by omega
    rw [heq]; exact grp_0_3 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 9097 + 64 * r := by omega
    rw [heq]; exact grp_0_4 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 10121 + 64 * r := by omega
    rw [heq]; exact grp_0_5 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 11145 + 64 * r := by omega
    rw [heq]; exact grp_0_6 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 12169 + 64 * r := by omega
    rw [heq]; exact grp_0_7 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 13193 + 64 * r := by omega
    rw [heq]; exact grp_0_8 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 14217 + 64 * r := by omega
    rw [heq]; exact grp_0_9 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 15241 + 64 * r := by omega
    rw [heq]; exact grp_0_10 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 16265 + 64 * r := by omega
    rw [heq]; exact grp_0_11 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 17289 + 64 * r := by omega
    rw [heq]; exact grp_0_12 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 18313 + 64 * r := by omega
    rw [heq]; exact grp_0_13 r hr
  · have hr : r < 3 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 19337 + 64 * r := by omega
    rw [heq]; exact grp_0_14 r hr
private theorem filt15_0 : exc10_0.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem filt20_0 : exc15_0.all (fun w => memList w exc20_0 || hasTwo 20 ((235352482 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt23_0 : exc20_0.all (fun w => memList w exc23_0 || hasTwo 23 ((73457824903 * w) % 3 ^ 23)) = true := by decide +kernel
private theorem filt30_0 : exc23_0.all (fun w => hasTwo 30 ((28881270545965 * w) % 3 ^ 30)) = true := by decide +kernel
private theorem low_0_9_a : exListOk 44 0 9 exc10_0_a = true := by decide +kernel
private theorem low_0_9_b : exListOk 44 0 9 exc10_0_b = true := by decide +kernel
private theorem low_0_10_a : exListOk 44 0 10 exc10_0_a = true := by decide +kernel
private theorem low_0_10_b : exListOk 44 0 10 exc10_0_b = true := by decide +kernel
private theorem low_0_11_a : exListOk 44 0 11 exc10_0_a = true := by decide +kernel
private theorem low_0_11_b : exListOk 44 0 11 exc10_0_b = true := by decide +kernel
private theorem low_0_12_a : exListOk 44 0 12 exc10_0_a = true := by decide +kernel
private theorem low_0_12_b : exListOk 44 0 12 exc10_0_b = true := by decide +kernel
private theorem low_0_13_a : exListOk 44 0 13 exc10_0_a = true := by decide +kernel
private theorem low_0_13_b : exListOk 44 0 13 exc10_0_b = true := by decide +kernel
private theorem mid_0_14 : exListOk 44 0 14 exc15_0 = true := by decide +kernel
private theorem mid_0_15 : exListOk 44 0 15 exc15_0 = true := by decide +kernel
private theorem mid_0_16 : exListOk 44 0 16 exc15_0 = true := by decide +kernel
private theorem mid_0_17 : exListOk 44 0 17 exc15_0 = true := by decide +kernel
private theorem mid_0_18 : exListOk 44 0 18 exc15_0 = true := by decide +kernel
private theorem hi_0_19 : exListOk 50 0 19 exc20_0 = true := by decide +kernel
private theorem hi_0_20 : exListOk 50 0 20 exc20_0 = true := by decide +kernel
private theorem hi_0_21 : exListOk 50 0 21 exc20_0 = true := by decide +kernel
private theorem top_0_22 : exListOk 64 0 22 exc23_0 = true := by decide +kernel
private theorem top_0_23 : exListOk 64 0 23 exc23_0 = true := by decide +kernel
private theorem top_0_24 : exListOk 64 0 24 exc23_0 = true := by decide +kernel
private theorem top_0_25 : exListOk 64 0 25 exc23_0 = true := by decide +kernel
private theorem top_0_26 : exListOk 64 0 26 exc23_0 = true := by decide +kernel
private theorem top_0_27 : exListOk 64 0 27 exc23_0 = true := by decide +kernel
private theorem top_0_28 : exListOk 64 0 28 exc23_0 = true := by decide +kernel

private theorem solve_0 (v w : ℕ) (hv : 9 ≤ v) (hlo : 5000 < w) (hhi : w ≤ 19500) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 5001) / 64
  have hb : b < 227 := by dsimp only [b]; omega
  have h1 := checkBlock10_sound 42217 exc10_0 (5001 + 64 * b) 64 w
    (by dsimp only [b]; omega) (by dsimp only [b]; omega) hhi (all_blk_0 b hb)
  rcases h1 with h3 | h10 | hexc10
  · exact absurd h3 hw3
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit0_10 v w i hv hi hd
  · have hlt : w < 2 ^ 15 := by omega
    by_cases hv14 : 14 ≤ v
    · have hf15 := List.all_eq_true.mp filt15_0 w hexc10
      simp only [Bool.or_eq_true] at hf15
      rcases hf15 with hm15 | h15
      · have hexc15 : w ∈ exc15_0 := memList_sound w exc15_0 hm15
        by_cases hv19 : 19 ≤ v
        · have hf20 := List.all_eq_true.mp filt20_0 w hexc15
          simp only [Bool.or_eq_true] at hf20
          rcases hf20 with hm20 | h20
          · have hexc20 : w ∈ exc20_0 := memList_sound w exc20_0 hm20
            by_cases hv22 : 22 ≤ v
            · have hf23 := List.all_eq_true.mp filt23_0 w hexc20
              simp only [Bool.or_eq_true] at hf23
              rcases hf23 with hm23 | h23
              · have hexc23 : w ∈ exc23_0 := memList_sound w exc23_0 hm23
                by_cases hv29 : 29 ≤ v
                · have h30 := List.all_eq_true.mp filt30_0 w hexc23
                  obtain ⟨i, hi, hd⟩ := hasTwoSound 30 _ h30
                  exact valDigit0_30 v w i hv29 hi hd
                · have hvlt : v < 29 := by omega
                  interval_cases v
                  · simpa only [zero_add] using exListOk_sound 64 0 22 exc23_0 top_0_22 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 23 exc23_0 top_0_23 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 24 exc23_0 top_0_24 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 25 exc23_0 top_0_25 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 26 exc23_0 top_0_26 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 27 exc23_0 top_0_27 w hexc23 hlt
                  · simpa only [zero_add] using exListOk_sound 64 0 28 exc23_0 top_0_28 w hexc23 hlt
              · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ h23
                exact valDigit0_23 v w i hv22 hi hd
            · have hvlt : v < 22 := by omega
              interval_cases v
              · simpa only [zero_add] using exListOk_sound 50 0 19 exc20_0 hi_0_19 w hexc20 hlt
              · simpa only [zero_add] using exListOk_sound 50 0 20 exc20_0 hi_0_20 w hexc20 hlt
              · simpa only [zero_add] using exListOk_sound 50 0 21 exc20_0 hi_0_21 w hexc20 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
            exact valDigit0_20 v w i hv19 hi hd
        · have hvlt : v < 19 := by omega
          interval_cases v
          · simpa only [zero_add] using exListOk_sound 44 0 14 exc15_0 mid_0_14 w hexc15 hlt
          · simpa only [zero_add] using exListOk_sound 44 0 15 exc15_0 mid_0_15 w hexc15 hlt
          · simpa only [zero_add] using exListOk_sound 44 0 16 exc15_0 mid_0_16 w hexc15 hlt
          · simpa only [zero_add] using exListOk_sound 44 0 17 exc15_0 mid_0_17 w hexc15 hlt
          · simpa only [zero_add] using exListOk_sound 44 0 18 exc15_0 mid_0_18 w hexc15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit0_15 v w i hv14 hi hd
    · have hvlt : v < 14 := by omega
      interval_cases v
      · simpa only [zero_add] using exListOk_append_sound 44 0 9 exc10_0_a exc10_0_b low_0_9_a low_0_9_b w hexc10 hlt
      · simpa only [zero_add] using exListOk_append_sound 44 0 10 exc10_0_a exc10_0_b low_0_10_a low_0_10_b w hexc10 hlt
      · simpa only [zero_add] using exListOk_append_sound 44 0 11 exc10_0_a exc10_0_b low_0_11_a low_0_11_b w hexc10 hlt
      · simpa only [zero_add] using exListOk_append_sound 44 0 12 exc10_0_a exc10_0_b low_0_12_a low_0_12_b w hexc10 hlt
      · simpa only [zero_add] using exListOk_append_sound 44 0 13 exc10_0_a exc10_0_b low_0_13_a low_0_13_b w hexc10 hlt
private def exc10_2_a : List ℕ := [5125, 5239, 5284, 5341, 5368, 5503, 5689, 5755, 5770, 5941, 6097, 6160, 6202, 6418, 6445, 6454, 6502, 6526, 6697, 6754, 6832, 6889, 6916, 7132, 7174, 7645, 7771, 7831, 7942, 7957, 8371, 8428, 8470, 8641, 8713, 8848, 8986, 9019, 9076, 9100, 9184, 9229, 9505, 9742, 9832, 9928, 10063, 10147, 10261, 10306, 10363, 10399, 10777, 10819, 10876, 11047, 11119, 11173, 11287, 11476, 11602, 11929, 12250, 12331]
private def exc10_2_b : List ℕ := [12358, 12415, 12502, 12574, 12586, 12721, 12793, 12964, 13006, 13045, 13063, 13087, 13258, 13315, 13477, 13492, 13663, 13693, 13744, 14008, 14122, 14392, 14518, 14764, 14932, 14989, 15232, 15274, 15745, 15790, 15931, 16066, 16195, 16219, 16276, 16309, 16447, 16489, 16708, 16822, 16867, 16924, 16951, 16960, 17032, 17203, 17338, 17353, 17524, 17680, 18037, 18109, 18163, 18280, 18337, 18406, 18463, 18877, 18919, 18976, 19135, 19147, 19219, 19354]
private def exc10_2 : List ℕ := exc10_2_a ++ exc10_2_b
private def exc15_2 : List ℕ := [5503, 6832, 12331, 15745, 18976, 19147]
private def exc20_2 : List ℕ := [15745]
private def exc23_2 : List ℕ := []
private theorem blk_2_0 : checkBlock10 50770 exc10_2 5001 64 = true := by decide +kernel
private theorem blk_2_1 : checkBlock10 50770 exc10_2 5065 64 = true := by decide +kernel
private theorem blk_2_2 : checkBlock10 50770 exc10_2 5129 64 = true := by decide +kernel
private theorem blk_2_3 : checkBlock10 50770 exc10_2 5193 64 = true := by decide +kernel
private theorem blk_2_4 : checkBlock10 50770 exc10_2 5257 64 = true := by decide +kernel
private theorem blk_2_5 : checkBlock10 50770 exc10_2 5321 64 = true := by decide +kernel
private theorem blk_2_6 : checkBlock10 50770 exc10_2 5385 64 = true := by decide +kernel
private theorem blk_2_7 : checkBlock10 50770 exc10_2 5449 64 = true := by decide +kernel
private theorem blk_2_8 : checkBlock10 50770 exc10_2 5513 64 = true := by decide +kernel
private theorem blk_2_9 : checkBlock10 50770 exc10_2 5577 64 = true := by decide +kernel
private theorem blk_2_10 : checkBlock10 50770 exc10_2 5641 64 = true := by decide +kernel
private theorem blk_2_11 : checkBlock10 50770 exc10_2 5705 64 = true := by decide +kernel
private theorem blk_2_12 : checkBlock10 50770 exc10_2 5769 64 = true := by decide +kernel
private theorem blk_2_13 : checkBlock10 50770 exc10_2 5833 64 = true := by decide +kernel
private theorem blk_2_14 : checkBlock10 50770 exc10_2 5897 64 = true := by decide +kernel
private theorem blk_2_15 : checkBlock10 50770 exc10_2 5961 64 = true := by decide +kernel
private theorem blk_2_16 : checkBlock10 50770 exc10_2 6025 64 = true := by decide +kernel
private theorem blk_2_17 : checkBlock10 50770 exc10_2 6089 64 = true := by decide +kernel
private theorem blk_2_18 : checkBlock10 50770 exc10_2 6153 64 = true := by decide +kernel
private theorem blk_2_19 : checkBlock10 50770 exc10_2 6217 64 = true := by decide +kernel
private theorem blk_2_20 : checkBlock10 50770 exc10_2 6281 64 = true := by decide +kernel
private theorem blk_2_21 : checkBlock10 50770 exc10_2 6345 64 = true := by decide +kernel
private theorem blk_2_22 : checkBlock10 50770 exc10_2 6409 64 = true := by decide +kernel
private theorem blk_2_23 : checkBlock10 50770 exc10_2 6473 64 = true := by decide +kernel
private theorem blk_2_24 : checkBlock10 50770 exc10_2 6537 64 = true := by decide +kernel
private theorem blk_2_25 : checkBlock10 50770 exc10_2 6601 64 = true := by decide +kernel
private theorem blk_2_26 : checkBlock10 50770 exc10_2 6665 64 = true := by decide +kernel
private theorem blk_2_27 : checkBlock10 50770 exc10_2 6729 64 = true := by decide +kernel
private theorem blk_2_28 : checkBlock10 50770 exc10_2 6793 64 = true := by decide +kernel
private theorem blk_2_29 : checkBlock10 50770 exc10_2 6857 64 = true := by decide +kernel
private theorem blk_2_30 : checkBlock10 50770 exc10_2 6921 64 = true := by decide +kernel
private theorem blk_2_31 : checkBlock10 50770 exc10_2 6985 64 = true := by decide +kernel
private theorem blk_2_32 : checkBlock10 50770 exc10_2 7049 64 = true := by decide +kernel
private theorem blk_2_33 : checkBlock10 50770 exc10_2 7113 64 = true := by decide +kernel
private theorem blk_2_34 : checkBlock10 50770 exc10_2 7177 64 = true := by decide +kernel
private theorem blk_2_35 : checkBlock10 50770 exc10_2 7241 64 = true := by decide +kernel
private theorem blk_2_36 : checkBlock10 50770 exc10_2 7305 64 = true := by decide +kernel
private theorem blk_2_37 : checkBlock10 50770 exc10_2 7369 64 = true := by decide +kernel
private theorem blk_2_38 : checkBlock10 50770 exc10_2 7433 64 = true := by decide +kernel
private theorem blk_2_39 : checkBlock10 50770 exc10_2 7497 64 = true := by decide +kernel
private theorem blk_2_40 : checkBlock10 50770 exc10_2 7561 64 = true := by decide +kernel
private theorem blk_2_41 : checkBlock10 50770 exc10_2 7625 64 = true := by decide +kernel
private theorem blk_2_42 : checkBlock10 50770 exc10_2 7689 64 = true := by decide +kernel
private theorem blk_2_43 : checkBlock10 50770 exc10_2 7753 64 = true := by decide +kernel
private theorem blk_2_44 : checkBlock10 50770 exc10_2 7817 64 = true := by decide +kernel
private theorem blk_2_45 : checkBlock10 50770 exc10_2 7881 64 = true := by decide +kernel
private theorem blk_2_46 : checkBlock10 50770 exc10_2 7945 64 = true := by decide +kernel
private theorem blk_2_47 : checkBlock10 50770 exc10_2 8009 64 = true := by decide +kernel
private theorem blk_2_48 : checkBlock10 50770 exc10_2 8073 64 = true := by decide +kernel
private theorem blk_2_49 : checkBlock10 50770 exc10_2 8137 64 = true := by decide +kernel
private theorem blk_2_50 : checkBlock10 50770 exc10_2 8201 64 = true := by decide +kernel
private theorem blk_2_51 : checkBlock10 50770 exc10_2 8265 64 = true := by decide +kernel
private theorem blk_2_52 : checkBlock10 50770 exc10_2 8329 64 = true := by decide +kernel
private theorem blk_2_53 : checkBlock10 50770 exc10_2 8393 64 = true := by decide +kernel
private theorem blk_2_54 : checkBlock10 50770 exc10_2 8457 64 = true := by decide +kernel
private theorem blk_2_55 : checkBlock10 50770 exc10_2 8521 64 = true := by decide +kernel
private theorem blk_2_56 : checkBlock10 50770 exc10_2 8585 64 = true := by decide +kernel
private theorem blk_2_57 : checkBlock10 50770 exc10_2 8649 64 = true := by decide +kernel
private theorem blk_2_58 : checkBlock10 50770 exc10_2 8713 64 = true := by decide +kernel
private theorem blk_2_59 : checkBlock10 50770 exc10_2 8777 64 = true := by decide +kernel
private theorem blk_2_60 : checkBlock10 50770 exc10_2 8841 64 = true := by decide +kernel
private theorem blk_2_61 : checkBlock10 50770 exc10_2 8905 64 = true := by decide +kernel
private theorem blk_2_62 : checkBlock10 50770 exc10_2 8969 64 = true := by decide +kernel
private theorem blk_2_63 : checkBlock10 50770 exc10_2 9033 64 = true := by decide +kernel
private theorem blk_2_64 : checkBlock10 50770 exc10_2 9097 64 = true := by decide +kernel
private theorem blk_2_65 : checkBlock10 50770 exc10_2 9161 64 = true := by decide +kernel
private theorem blk_2_66 : checkBlock10 50770 exc10_2 9225 64 = true := by decide +kernel
private theorem blk_2_67 : checkBlock10 50770 exc10_2 9289 64 = true := by decide +kernel
private theorem blk_2_68 : checkBlock10 50770 exc10_2 9353 64 = true := by decide +kernel
private theorem blk_2_69 : checkBlock10 50770 exc10_2 9417 64 = true := by decide +kernel
private theorem blk_2_70 : checkBlock10 50770 exc10_2 9481 64 = true := by decide +kernel
private theorem blk_2_71 : checkBlock10 50770 exc10_2 9545 64 = true := by decide +kernel
private theorem blk_2_72 : checkBlock10 50770 exc10_2 9609 64 = true := by decide +kernel
private theorem blk_2_73 : checkBlock10 50770 exc10_2 9673 64 = true := by decide +kernel
private theorem blk_2_74 : checkBlock10 50770 exc10_2 9737 64 = true := by decide +kernel
private theorem blk_2_75 : checkBlock10 50770 exc10_2 9801 64 = true := by decide +kernel
private theorem blk_2_76 : checkBlock10 50770 exc10_2 9865 64 = true := by decide +kernel
private theorem blk_2_77 : checkBlock10 50770 exc10_2 9929 64 = true := by decide +kernel
private theorem blk_2_78 : checkBlock10 50770 exc10_2 9993 64 = true := by decide +kernel
private theorem blk_2_79 : checkBlock10 50770 exc10_2 10057 64 = true := by decide +kernel
private theorem blk_2_80 : checkBlock10 50770 exc10_2 10121 64 = true := by decide +kernel
private theorem blk_2_81 : checkBlock10 50770 exc10_2 10185 64 = true := by decide +kernel
private theorem blk_2_82 : checkBlock10 50770 exc10_2 10249 64 = true := by decide +kernel
private theorem blk_2_83 : checkBlock10 50770 exc10_2 10313 64 = true := by decide +kernel
private theorem blk_2_84 : checkBlock10 50770 exc10_2 10377 64 = true := by decide +kernel
private theorem blk_2_85 : checkBlock10 50770 exc10_2 10441 64 = true := by decide +kernel
private theorem blk_2_86 : checkBlock10 50770 exc10_2 10505 64 = true := by decide +kernel
private theorem blk_2_87 : checkBlock10 50770 exc10_2 10569 64 = true := by decide +kernel
private theorem blk_2_88 : checkBlock10 50770 exc10_2 10633 64 = true := by decide +kernel
private theorem blk_2_89 : checkBlock10 50770 exc10_2 10697 64 = true := by decide +kernel
private theorem blk_2_90 : checkBlock10 50770 exc10_2 10761 64 = true := by decide +kernel
private theorem blk_2_91 : checkBlock10 50770 exc10_2 10825 64 = true := by decide +kernel
private theorem blk_2_92 : checkBlock10 50770 exc10_2 10889 64 = true := by decide +kernel
private theorem blk_2_93 : checkBlock10 50770 exc10_2 10953 64 = true := by decide +kernel
private theorem blk_2_94 : checkBlock10 50770 exc10_2 11017 64 = true := by decide +kernel
private theorem blk_2_95 : checkBlock10 50770 exc10_2 11081 64 = true := by decide +kernel
private theorem blk_2_96 : checkBlock10 50770 exc10_2 11145 64 = true := by decide +kernel
private theorem blk_2_97 : checkBlock10 50770 exc10_2 11209 64 = true := by decide +kernel
private theorem blk_2_98 : checkBlock10 50770 exc10_2 11273 64 = true := by decide +kernel
private theorem blk_2_99 : checkBlock10 50770 exc10_2 11337 64 = true := by decide +kernel
private theorem blk_2_100 : checkBlock10 50770 exc10_2 11401 64 = true := by decide +kernel
private theorem blk_2_101 : checkBlock10 50770 exc10_2 11465 64 = true := by decide +kernel
private theorem blk_2_102 : checkBlock10 50770 exc10_2 11529 64 = true := by decide +kernel
private theorem blk_2_103 : checkBlock10 50770 exc10_2 11593 64 = true := by decide +kernel
private theorem blk_2_104 : checkBlock10 50770 exc10_2 11657 64 = true := by decide +kernel
private theorem blk_2_105 : checkBlock10 50770 exc10_2 11721 64 = true := by decide +kernel
private theorem blk_2_106 : checkBlock10 50770 exc10_2 11785 64 = true := by decide +kernel
private theorem blk_2_107 : checkBlock10 50770 exc10_2 11849 64 = true := by decide +kernel
private theorem blk_2_108 : checkBlock10 50770 exc10_2 11913 64 = true := by decide +kernel
private theorem blk_2_109 : checkBlock10 50770 exc10_2 11977 64 = true := by decide +kernel
private theorem blk_2_110 : checkBlock10 50770 exc10_2 12041 64 = true := by decide +kernel
private theorem blk_2_111 : checkBlock10 50770 exc10_2 12105 64 = true := by decide +kernel
private theorem blk_2_112 : checkBlock10 50770 exc10_2 12169 64 = true := by decide +kernel
private theorem blk_2_113 : checkBlock10 50770 exc10_2 12233 64 = true := by decide +kernel
private theorem blk_2_114 : checkBlock10 50770 exc10_2 12297 64 = true := by decide +kernel
private theorem blk_2_115 : checkBlock10 50770 exc10_2 12361 64 = true := by decide +kernel
private theorem blk_2_116 : checkBlock10 50770 exc10_2 12425 64 = true := by decide +kernel
private theorem blk_2_117 : checkBlock10 50770 exc10_2 12489 64 = true := by decide +kernel
private theorem blk_2_118 : checkBlock10 50770 exc10_2 12553 64 = true := by decide +kernel
private theorem blk_2_119 : checkBlock10 50770 exc10_2 12617 64 = true := by decide +kernel
private theorem blk_2_120 : checkBlock10 50770 exc10_2 12681 64 = true := by decide +kernel
private theorem blk_2_121 : checkBlock10 50770 exc10_2 12745 64 = true := by decide +kernel
private theorem blk_2_122 : checkBlock10 50770 exc10_2 12809 64 = true := by decide +kernel
private theorem blk_2_123 : checkBlock10 50770 exc10_2 12873 64 = true := by decide +kernel
private theorem blk_2_124 : checkBlock10 50770 exc10_2 12937 64 = true := by decide +kernel
private theorem blk_2_125 : checkBlock10 50770 exc10_2 13001 64 = true := by decide +kernel
private theorem blk_2_126 : checkBlock10 50770 exc10_2 13065 64 = true := by decide +kernel
private theorem blk_2_127 : checkBlock10 50770 exc10_2 13129 64 = true := by decide +kernel
private theorem blk_2_128 : checkBlock10 50770 exc10_2 13193 64 = true := by decide +kernel
private theorem blk_2_129 : checkBlock10 50770 exc10_2 13257 64 = true := by decide +kernel
private theorem blk_2_130 : checkBlock10 50770 exc10_2 13321 64 = true := by decide +kernel
private theorem blk_2_131 : checkBlock10 50770 exc10_2 13385 64 = true := by decide +kernel
private theorem blk_2_132 : checkBlock10 50770 exc10_2 13449 64 = true := by decide +kernel
private theorem blk_2_133 : checkBlock10 50770 exc10_2 13513 64 = true := by decide +kernel
private theorem blk_2_134 : checkBlock10 50770 exc10_2 13577 64 = true := by decide +kernel
private theorem blk_2_135 : checkBlock10 50770 exc10_2 13641 64 = true := by decide +kernel
private theorem blk_2_136 : checkBlock10 50770 exc10_2 13705 64 = true := by decide +kernel
private theorem blk_2_137 : checkBlock10 50770 exc10_2 13769 64 = true := by decide +kernel
private theorem blk_2_138 : checkBlock10 50770 exc10_2 13833 64 = true := by decide +kernel
private theorem blk_2_139 : checkBlock10 50770 exc10_2 13897 64 = true := by decide +kernel
private theorem blk_2_140 : checkBlock10 50770 exc10_2 13961 64 = true := by decide +kernel
private theorem blk_2_141 : checkBlock10 50770 exc10_2 14025 64 = true := by decide +kernel
private theorem blk_2_142 : checkBlock10 50770 exc10_2 14089 64 = true := by decide +kernel
private theorem blk_2_143 : checkBlock10 50770 exc10_2 14153 64 = true := by decide +kernel
private theorem blk_2_144 : checkBlock10 50770 exc10_2 14217 64 = true := by decide +kernel
private theorem blk_2_145 : checkBlock10 50770 exc10_2 14281 64 = true := by decide +kernel
private theorem blk_2_146 : checkBlock10 50770 exc10_2 14345 64 = true := by decide +kernel
private theorem blk_2_147 : checkBlock10 50770 exc10_2 14409 64 = true := by decide +kernel
private theorem blk_2_148 : checkBlock10 50770 exc10_2 14473 64 = true := by decide +kernel
private theorem blk_2_149 : checkBlock10 50770 exc10_2 14537 64 = true := by decide +kernel
private theorem blk_2_150 : checkBlock10 50770 exc10_2 14601 64 = true := by decide +kernel
private theorem blk_2_151 : checkBlock10 50770 exc10_2 14665 64 = true := by decide +kernel
private theorem blk_2_152 : checkBlock10 50770 exc10_2 14729 64 = true := by decide +kernel
private theorem blk_2_153 : checkBlock10 50770 exc10_2 14793 64 = true := by decide +kernel
private theorem blk_2_154 : checkBlock10 50770 exc10_2 14857 64 = true := by decide +kernel
private theorem blk_2_155 : checkBlock10 50770 exc10_2 14921 64 = true := by decide +kernel
private theorem blk_2_156 : checkBlock10 50770 exc10_2 14985 64 = true := by decide +kernel
private theorem blk_2_157 : checkBlock10 50770 exc10_2 15049 64 = true := by decide +kernel
private theorem blk_2_158 : checkBlock10 50770 exc10_2 15113 64 = true := by decide +kernel
private theorem blk_2_159 : checkBlock10 50770 exc10_2 15177 64 = true := by decide +kernel
private theorem blk_2_160 : checkBlock10 50770 exc10_2 15241 64 = true := by decide +kernel
private theorem blk_2_161 : checkBlock10 50770 exc10_2 15305 64 = true := by decide +kernel
private theorem blk_2_162 : checkBlock10 50770 exc10_2 15369 64 = true := by decide +kernel
private theorem blk_2_163 : checkBlock10 50770 exc10_2 15433 64 = true := by decide +kernel
private theorem blk_2_164 : checkBlock10 50770 exc10_2 15497 64 = true := by decide +kernel
private theorem blk_2_165 : checkBlock10 50770 exc10_2 15561 64 = true := by decide +kernel
private theorem blk_2_166 : checkBlock10 50770 exc10_2 15625 64 = true := by decide +kernel
private theorem blk_2_167 : checkBlock10 50770 exc10_2 15689 64 = true := by decide +kernel
private theorem blk_2_168 : checkBlock10 50770 exc10_2 15753 64 = true := by decide +kernel
private theorem blk_2_169 : checkBlock10 50770 exc10_2 15817 64 = true := by decide +kernel
private theorem blk_2_170 : checkBlock10 50770 exc10_2 15881 64 = true := by decide +kernel
private theorem blk_2_171 : checkBlock10 50770 exc10_2 15945 64 = true := by decide +kernel
private theorem blk_2_172 : checkBlock10 50770 exc10_2 16009 64 = true := by decide +kernel
private theorem blk_2_173 : checkBlock10 50770 exc10_2 16073 64 = true := by decide +kernel
private theorem blk_2_174 : checkBlock10 50770 exc10_2 16137 64 = true := by decide +kernel
private theorem blk_2_175 : checkBlock10 50770 exc10_2 16201 64 = true := by decide +kernel
private theorem blk_2_176 : checkBlock10 50770 exc10_2 16265 64 = true := by decide +kernel
private theorem blk_2_177 : checkBlock10 50770 exc10_2 16329 64 = true := by decide +kernel
private theorem blk_2_178 : checkBlock10 50770 exc10_2 16393 64 = true := by decide +kernel
private theorem blk_2_179 : checkBlock10 50770 exc10_2 16457 64 = true := by decide +kernel
private theorem blk_2_180 : checkBlock10 50770 exc10_2 16521 64 = true := by decide +kernel
private theorem blk_2_181 : checkBlock10 50770 exc10_2 16585 64 = true := by decide +kernel
private theorem blk_2_182 : checkBlock10 50770 exc10_2 16649 64 = true := by decide +kernel
private theorem blk_2_183 : checkBlock10 50770 exc10_2 16713 64 = true := by decide +kernel
private theorem blk_2_184 : checkBlock10 50770 exc10_2 16777 64 = true := by decide +kernel
private theorem blk_2_185 : checkBlock10 50770 exc10_2 16841 64 = true := by decide +kernel
private theorem blk_2_186 : checkBlock10 50770 exc10_2 16905 64 = true := by decide +kernel
private theorem blk_2_187 : checkBlock10 50770 exc10_2 16969 64 = true := by decide +kernel
private theorem blk_2_188 : checkBlock10 50770 exc10_2 17033 64 = true := by decide +kernel
private theorem blk_2_189 : checkBlock10 50770 exc10_2 17097 64 = true := by decide +kernel
private theorem blk_2_190 : checkBlock10 50770 exc10_2 17161 64 = true := by decide +kernel
private theorem blk_2_191 : checkBlock10 50770 exc10_2 17225 64 = true := by decide +kernel
private theorem blk_2_192 : checkBlock10 50770 exc10_2 17289 64 = true := by decide +kernel
private theorem blk_2_193 : checkBlock10 50770 exc10_2 17353 64 = true := by decide +kernel
private theorem blk_2_194 : checkBlock10 50770 exc10_2 17417 64 = true := by decide +kernel
private theorem blk_2_195 : checkBlock10 50770 exc10_2 17481 64 = true := by decide +kernel
private theorem blk_2_196 : checkBlock10 50770 exc10_2 17545 64 = true := by decide +kernel
private theorem blk_2_197 : checkBlock10 50770 exc10_2 17609 64 = true := by decide +kernel
private theorem blk_2_198 : checkBlock10 50770 exc10_2 17673 64 = true := by decide +kernel
private theorem blk_2_199 : checkBlock10 50770 exc10_2 17737 64 = true := by decide +kernel
private theorem blk_2_200 : checkBlock10 50770 exc10_2 17801 64 = true := by decide +kernel
private theorem blk_2_201 : checkBlock10 50770 exc10_2 17865 64 = true := by decide +kernel
private theorem blk_2_202 : checkBlock10 50770 exc10_2 17929 64 = true := by decide +kernel
private theorem blk_2_203 : checkBlock10 50770 exc10_2 17993 64 = true := by decide +kernel
private theorem blk_2_204 : checkBlock10 50770 exc10_2 18057 64 = true := by decide +kernel
private theorem blk_2_205 : checkBlock10 50770 exc10_2 18121 64 = true := by decide +kernel
private theorem blk_2_206 : checkBlock10 50770 exc10_2 18185 64 = true := by decide +kernel
private theorem blk_2_207 : checkBlock10 50770 exc10_2 18249 64 = true := by decide +kernel
private theorem blk_2_208 : checkBlock10 50770 exc10_2 18313 64 = true := by decide +kernel
private theorem blk_2_209 : checkBlock10 50770 exc10_2 18377 64 = true := by decide +kernel
private theorem blk_2_210 : checkBlock10 50770 exc10_2 18441 64 = true := by decide +kernel
private theorem blk_2_211 : checkBlock10 50770 exc10_2 18505 64 = true := by decide +kernel
private theorem blk_2_212 : checkBlock10 50770 exc10_2 18569 64 = true := by decide +kernel
private theorem blk_2_213 : checkBlock10 50770 exc10_2 18633 64 = true := by decide +kernel
private theorem blk_2_214 : checkBlock10 50770 exc10_2 18697 64 = true := by decide +kernel
private theorem blk_2_215 : checkBlock10 50770 exc10_2 18761 64 = true := by decide +kernel
private theorem blk_2_216 : checkBlock10 50770 exc10_2 18825 64 = true := by decide +kernel
private theorem blk_2_217 : checkBlock10 50770 exc10_2 18889 64 = true := by decide +kernel
private theorem blk_2_218 : checkBlock10 50770 exc10_2 18953 64 = true := by decide +kernel
private theorem blk_2_219 : checkBlock10 50770 exc10_2 19017 64 = true := by decide +kernel
private theorem blk_2_220 : checkBlock10 50770 exc10_2 19081 64 = true := by decide +kernel
private theorem blk_2_221 : checkBlock10 50770 exc10_2 19145 64 = true := by decide +kernel
private theorem blk_2_222 : checkBlock10 50770 exc10_2 19209 64 = true := by decide +kernel
private theorem blk_2_223 : checkBlock10 50770 exc10_2 19273 64 = true := by decide +kernel
private theorem blk_2_224 : checkBlock10 50770 exc10_2 19337 64 = true := by decide +kernel
private theorem blk_2_225 : checkBlock10 50770 exc10_2 19401 64 = true := by decide +kernel
private theorem blk_2_226 : checkBlock10 50770 exc10_2 19465 64 = true := by decide +kernel
private theorem grp_2_0 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (5001 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_0
  · exact blk_2_1
  · exact blk_2_2
  · exact blk_2_3
  · exact blk_2_4
  · exact blk_2_5
  · exact blk_2_6
  · exact blk_2_7
  · exact blk_2_8
  · exact blk_2_9
  · exact blk_2_10
  · exact blk_2_11
  · exact blk_2_12
  · exact blk_2_13
  · exact blk_2_14
  · exact blk_2_15
private theorem grp_2_1 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (6025 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_16
  · exact blk_2_17
  · exact blk_2_18
  · exact blk_2_19
  · exact blk_2_20
  · exact blk_2_21
  · exact blk_2_22
  · exact blk_2_23
  · exact blk_2_24
  · exact blk_2_25
  · exact blk_2_26
  · exact blk_2_27
  · exact blk_2_28
  · exact blk_2_29
  · exact blk_2_30
  · exact blk_2_31
private theorem grp_2_2 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (7049 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_32
  · exact blk_2_33
  · exact blk_2_34
  · exact blk_2_35
  · exact blk_2_36
  · exact blk_2_37
  · exact blk_2_38
  · exact blk_2_39
  · exact blk_2_40
  · exact blk_2_41
  · exact blk_2_42
  · exact blk_2_43
  · exact blk_2_44
  · exact blk_2_45
  · exact blk_2_46
  · exact blk_2_47
private theorem grp_2_3 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (8073 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_48
  · exact blk_2_49
  · exact blk_2_50
  · exact blk_2_51
  · exact blk_2_52
  · exact blk_2_53
  · exact blk_2_54
  · exact blk_2_55
  · exact blk_2_56
  · exact blk_2_57
  · exact blk_2_58
  · exact blk_2_59
  · exact blk_2_60
  · exact blk_2_61
  · exact blk_2_62
  · exact blk_2_63
private theorem grp_2_4 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (9097 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_64
  · exact blk_2_65
  · exact blk_2_66
  · exact blk_2_67
  · exact blk_2_68
  · exact blk_2_69
  · exact blk_2_70
  · exact blk_2_71
  · exact blk_2_72
  · exact blk_2_73
  · exact blk_2_74
  · exact blk_2_75
  · exact blk_2_76
  · exact blk_2_77
  · exact blk_2_78
  · exact blk_2_79
private theorem grp_2_5 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (10121 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_80
  · exact blk_2_81
  · exact blk_2_82
  · exact blk_2_83
  · exact blk_2_84
  · exact blk_2_85
  · exact blk_2_86
  · exact blk_2_87
  · exact blk_2_88
  · exact blk_2_89
  · exact blk_2_90
  · exact blk_2_91
  · exact blk_2_92
  · exact blk_2_93
  · exact blk_2_94
  · exact blk_2_95
private theorem grp_2_6 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (11145 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_96
  · exact blk_2_97
  · exact blk_2_98
  · exact blk_2_99
  · exact blk_2_100
  · exact blk_2_101
  · exact blk_2_102
  · exact blk_2_103
  · exact blk_2_104
  · exact blk_2_105
  · exact blk_2_106
  · exact blk_2_107
  · exact blk_2_108
  · exact blk_2_109
  · exact blk_2_110
  · exact blk_2_111
private theorem grp_2_7 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (12169 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_112
  · exact blk_2_113
  · exact blk_2_114
  · exact blk_2_115
  · exact blk_2_116
  · exact blk_2_117
  · exact blk_2_118
  · exact blk_2_119
  · exact blk_2_120
  · exact blk_2_121
  · exact blk_2_122
  · exact blk_2_123
  · exact blk_2_124
  · exact blk_2_125
  · exact blk_2_126
  · exact blk_2_127
private theorem grp_2_8 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (13193 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_128
  · exact blk_2_129
  · exact blk_2_130
  · exact blk_2_131
  · exact blk_2_132
  · exact blk_2_133
  · exact blk_2_134
  · exact blk_2_135
  · exact blk_2_136
  · exact blk_2_137
  · exact blk_2_138
  · exact blk_2_139
  · exact blk_2_140
  · exact blk_2_141
  · exact blk_2_142
  · exact blk_2_143
private theorem grp_2_9 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (14217 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_144
  · exact blk_2_145
  · exact blk_2_146
  · exact blk_2_147
  · exact blk_2_148
  · exact blk_2_149
  · exact blk_2_150
  · exact blk_2_151
  · exact blk_2_152
  · exact blk_2_153
  · exact blk_2_154
  · exact blk_2_155
  · exact blk_2_156
  · exact blk_2_157
  · exact blk_2_158
  · exact blk_2_159
private theorem grp_2_10 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (15241 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_160
  · exact blk_2_161
  · exact blk_2_162
  · exact blk_2_163
  · exact blk_2_164
  · exact blk_2_165
  · exact blk_2_166
  · exact blk_2_167
  · exact blk_2_168
  · exact blk_2_169
  · exact blk_2_170
  · exact blk_2_171
  · exact blk_2_172
  · exact blk_2_173
  · exact blk_2_174
  · exact blk_2_175
private theorem grp_2_11 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (16265 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_176
  · exact blk_2_177
  · exact blk_2_178
  · exact blk_2_179
  · exact blk_2_180
  · exact blk_2_181
  · exact blk_2_182
  · exact blk_2_183
  · exact blk_2_184
  · exact blk_2_185
  · exact blk_2_186
  · exact blk_2_187
  · exact blk_2_188
  · exact blk_2_189
  · exact blk_2_190
  · exact blk_2_191
private theorem grp_2_12 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (17289 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_192
  · exact blk_2_193
  · exact blk_2_194
  · exact blk_2_195
  · exact blk_2_196
  · exact blk_2_197
  · exact blk_2_198
  · exact blk_2_199
  · exact blk_2_200
  · exact blk_2_201
  · exact blk_2_202
  · exact blk_2_203
  · exact blk_2_204
  · exact blk_2_205
  · exact blk_2_206
  · exact blk_2_207
private theorem grp_2_13 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2 (18313 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_208
  · exact blk_2_209
  · exact blk_2_210
  · exact blk_2_211
  · exact blk_2_212
  · exact blk_2_213
  · exact blk_2_214
  · exact blk_2_215
  · exact blk_2_216
  · exact blk_2_217
  · exact blk_2_218
  · exact blk_2_219
  · exact blk_2_220
  · exact blk_2_221
  · exact blk_2_222
  · exact blk_2_223
private theorem grp_2_14 (r : ℕ) (hr : r < 3) : checkBlock10 50770 exc10_2 (19337 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_2_224
  · exact blk_2_225
  · exact blk_2_226
private theorem all_blk_2 (b : ℕ) (hb : b < 227) : checkBlock10 50770 exc10_2 (5001 + 64 * b) 64 = true := by
  have hq : b / 16 < 15 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 5001 + 64 * r := by omega
    rw [heq]; exact grp_2_0 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 6025 + 64 * r := by omega
    rw [heq]; exact grp_2_1 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 7049 + 64 * r := by omega
    rw [heq]; exact grp_2_2 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 8073 + 64 * r := by omega
    rw [heq]; exact grp_2_3 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 9097 + 64 * r := by omega
    rw [heq]; exact grp_2_4 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 10121 + 64 * r := by omega
    rw [heq]; exact grp_2_5 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 11145 + 64 * r := by omega
    rw [heq]; exact grp_2_6 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 12169 + 64 * r := by omega
    rw [heq]; exact grp_2_7 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 13193 + 64 * r := by omega
    rw [heq]; exact grp_2_8 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 14217 + 64 * r := by omega
    rw [heq]; exact grp_2_9 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 15241 + 64 * r := by omega
    rw [heq]; exact grp_2_10 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 16265 + 64 * r := by omega
    rw [heq]; exact grp_2_11 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 17289 + 64 * r := by omega
    rw [heq]; exact grp_2_12 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 18313 + 64 * r := by omega
    rw [heq]; exact grp_2_13 r hr
  · have hr : r < 3 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 19337 + 64 * r := by omega
    rw [heq]; exact grp_2_14 r hr
private theorem filt15_2 : exc10_2.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem filt20_2 : exc15_2.all (fun w => memList w exc20_2 || hasTwo 20 ((941409928 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt23_2 : exc20_2.all (fun w => memList w exc23_2 || hasTwo 23 ((11401763131 * w) % 3 ^ 23)) = true := by decide +kernel
private theorem low_2_9_a : exListOk 44 2 9 exc10_2_a = true := by decide +kernel
private theorem low_2_9_b : exListOk 44 2 9 exc10_2_b = true := by decide +kernel
private theorem low_2_10_a : exListOk 44 2 10 exc10_2_a = true := by decide +kernel
private theorem low_2_10_b : exListOk 44 2 10 exc10_2_b = true := by decide +kernel
private theorem low_2_11_a : exListOk 44 2 11 exc10_2_a = true := by decide +kernel
private theorem low_2_11_b : exListOk 44 2 11 exc10_2_b = true := by decide +kernel
private theorem low_2_12_a : exListOk 44 2 12 exc10_2_a = true := by decide +kernel
private theorem low_2_12_b : exListOk 44 2 12 exc10_2_b = true := by decide +kernel
private theorem low_2_13_a : exListOk 44 2 13 exc10_2_a = true := by decide +kernel
private theorem low_2_13_b : exListOk 44 2 13 exc10_2_b = true := by decide +kernel
private theorem mid_2_14 : exListOk 44 2 14 exc15_2 = true := by decide +kernel
private theorem mid_2_15 : exListOk 44 2 15 exc15_2 = true := by decide +kernel
private theorem mid_2_16 : exListOk 44 2 16 exc15_2 = true := by decide +kernel
private theorem mid_2_17 : exListOk 44 2 17 exc15_2 = true := by decide +kernel
private theorem mid_2_18 : exListOk 44 2 18 exc15_2 = true := by decide +kernel
private theorem hi_2_19 : exListOk 50 2 19 exc20_2 = true := by decide +kernel
private theorem hi_2_20 : exListOk 50 2 20 exc20_2 = true := by decide +kernel
private theorem hi_2_21 : exListOk 50 2 21 exc20_2 = true := by decide +kernel

private theorem solve_2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 5000 < w) (hhi : w ≤ 19500) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 5001) / 64
  have hb : b < 227 := by dsimp only [b]; omega
  have h1 := checkBlock10_sound 50770 exc10_2 (5001 + 64 * b) 64 w
    (by dsimp only [b]; omega) (by dsimp only [b]; omega) hhi (all_blk_2 b hb)
  rcases h1 with h3 | h10 | hexc10
  · exact absurd h3 hw3
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit2_10 v w i hv hi hd
  · have hlt : w < 2 ^ 15 := by omega
    by_cases hv14 : 14 ≤ v
    · have hf15 := List.all_eq_true.mp filt15_2 w hexc10
      simp only [Bool.or_eq_true] at hf15
      rcases hf15 with hm15 | h15
      · have hexc15 : w ∈ exc15_2 := memList_sound w exc15_2 hm15
        by_cases hv19 : 19 ≤ v
        · have hf20 := List.all_eq_true.mp filt20_2 w hexc15
          simp only [Bool.or_eq_true] at hf20
          rcases hf20 with hm20 | h20
          · have hexc20 : w ∈ exc20_2 := memList_sound w exc20_2 hm20
            by_cases hv22 : 22 ≤ v
            · have hf23 := List.all_eq_true.mp filt23_2 w hexc20
              simp only [Bool.or_eq_true] at hf23
              rcases hf23 with hm23 | h23
              · have hexc23 : w ∈ exc23_2 := memList_sound w exc23_2 hm23
                simp [exc23_2] at hexc23
              · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ h23
                exact valDigit2_23 v w i hv22 hi hd
            · have hvlt : v < 22 := by omega
              interval_cases v
              · exact exListOk_sound 50 2 19 exc20_2 hi_2_19 w hexc20 hlt
              · exact exListOk_sound 50 2 20 exc20_2 hi_2_20 w hexc20 hlt
              · exact exListOk_sound 50 2 21 exc20_2 hi_2_21 w hexc20 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
            exact valDigit2_20 v w i hv19 hi hd
        · have hvlt : v < 19 := by omega
          interval_cases v
          · exact exListOk_sound 44 2 14 exc15_2 mid_2_14 w hexc15 hlt
          · exact exListOk_sound 44 2 15 exc15_2 mid_2_15 w hexc15 hlt
          · exact exListOk_sound 44 2 16 exc15_2 mid_2_16 w hexc15 hlt
          · exact exListOk_sound 44 2 17 exc15_2 mid_2_17 w hexc15 hlt
          · exact exListOk_sound 44 2 18 exc15_2 mid_2_18 w hexc15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit2_15 v w i hv14 hi hd
    · have hvlt : v < 14 := by omega
      interval_cases v
      · exact exListOk_append_sound 44 2 9 exc10_2_a exc10_2_b low_2_9_a low_2_9_b w hexc10 hlt
      · exact exListOk_append_sound 44 2 10 exc10_2_a exc10_2_b low_2_10_a low_2_10_b w hexc10 hlt
      · exact exListOk_append_sound 44 2 11 exc10_2_a exc10_2_b low_2_11_a low_2_11_b w hexc10 hlt
      · exact exListOk_append_sound 44 2 12 exc10_2_a exc10_2_b low_2_12_a low_2_12_b w hexc10 hlt
      · exact exListOk_append_sound 44 2 13 exc10_2_a exc10_2_b low_2_13_a low_2_13_b w hexc10 hlt
private def exc10_8_a : List ℕ := [5035, 5197, 5230, 5329, 5419, 5626, 5743, 6016, 6223, 6259, 6385, 6412, 6607, 6745, 6799, 6868, 6931, 7084, 7120, 7195, 7204, 7246, 7465, 7600, 7606, 7687, 8014, 8065, 8176, 8308, 8326, 8461, 8794, 8842, 9055, 9256, 9328, 9514, 9703, 9742, 9874, 9985, 10036, 10138, 10189, 10363, 10432, 10444, 10597, 10846, 10891, 10930, 11029, 11119, 11251, 11305, 11326, 11377, 11443, 11791, 11890, 12034, 12187, 12307]
private def exc10_8_b : List ℕ := [12457, 12568, 12631, 12784, 12820, 12946, 13078, 13168, 13306, 13387, 13429, 13492, 13765, 13834, 14008, 14026, 14161, 14248, 14494, 14617, 14755, 14869, 14977, 15214, 15355, 15403, 15436, 15574, 15616, 15736, 15889, 16021, 16075, 16132, 16435, 16546, 16591, 16597, 16804, 16951, 16993, 17005, 17077, 17452, 17491, 17560, 17590, 17623, 17734, 17785, 17812, 17887, 17938, 18157, 18181, 18595, 18778, 18865, 18868, 19000, 19018, 19129, 19192, 19261]
private def exc10_8 : List ℕ := exc10_8_a ++ exc10_8_b
private def exc15_8 : List ℕ := [6223, 6799, 6931, 7246, 9703, 10138, 10930, 11251, 12034, 14617, 15214, 15436, 15616, 15889, 17005, 17452, 17887, 18868, 19000]
private def exc20_8 : List ℕ := [10930, 19000]
private def exc23_8 : List ℕ := [10930]
private theorem blk_8_0 : checkBlock10 1585 exc10_8 5001 64 = true := by decide +kernel
private theorem blk_8_1 : checkBlock10 1585 exc10_8 5065 64 = true := by decide +kernel
private theorem blk_8_2 : checkBlock10 1585 exc10_8 5129 64 = true := by decide +kernel
private theorem blk_8_3 : checkBlock10 1585 exc10_8 5193 64 = true := by decide +kernel
private theorem blk_8_4 : checkBlock10 1585 exc10_8 5257 64 = true := by decide +kernel
private theorem blk_8_5 : checkBlock10 1585 exc10_8 5321 64 = true := by decide +kernel
private theorem blk_8_6 : checkBlock10 1585 exc10_8 5385 64 = true := by decide +kernel
private theorem blk_8_7 : checkBlock10 1585 exc10_8 5449 64 = true := by decide +kernel
private theorem blk_8_8 : checkBlock10 1585 exc10_8 5513 64 = true := by decide +kernel
private theorem blk_8_9 : checkBlock10 1585 exc10_8 5577 64 = true := by decide +kernel
private theorem blk_8_10 : checkBlock10 1585 exc10_8 5641 64 = true := by decide +kernel
private theorem blk_8_11 : checkBlock10 1585 exc10_8 5705 64 = true := by decide +kernel
private theorem blk_8_12 : checkBlock10 1585 exc10_8 5769 64 = true := by decide +kernel
private theorem blk_8_13 : checkBlock10 1585 exc10_8 5833 64 = true := by decide +kernel
private theorem blk_8_14 : checkBlock10 1585 exc10_8 5897 64 = true := by decide +kernel
private theorem blk_8_15 : checkBlock10 1585 exc10_8 5961 64 = true := by decide +kernel
private theorem blk_8_16 : checkBlock10 1585 exc10_8 6025 64 = true := by decide +kernel
private theorem blk_8_17 : checkBlock10 1585 exc10_8 6089 64 = true := by decide +kernel
private theorem blk_8_18 : checkBlock10 1585 exc10_8 6153 64 = true := by decide +kernel
private theorem blk_8_19 : checkBlock10 1585 exc10_8 6217 64 = true := by decide +kernel
private theorem blk_8_20 : checkBlock10 1585 exc10_8 6281 64 = true := by decide +kernel
private theorem blk_8_21 : checkBlock10 1585 exc10_8 6345 64 = true := by decide +kernel
private theorem blk_8_22 : checkBlock10 1585 exc10_8 6409 64 = true := by decide +kernel
private theorem blk_8_23 : checkBlock10 1585 exc10_8 6473 64 = true := by decide +kernel
private theorem blk_8_24 : checkBlock10 1585 exc10_8 6537 64 = true := by decide +kernel
private theorem blk_8_25 : checkBlock10 1585 exc10_8 6601 64 = true := by decide +kernel
private theorem blk_8_26 : checkBlock10 1585 exc10_8 6665 64 = true := by decide +kernel
private theorem blk_8_27 : checkBlock10 1585 exc10_8 6729 64 = true := by decide +kernel
private theorem blk_8_28 : checkBlock10 1585 exc10_8 6793 64 = true := by decide +kernel
private theorem blk_8_29 : checkBlock10 1585 exc10_8 6857 64 = true := by decide +kernel
private theorem blk_8_30 : checkBlock10 1585 exc10_8 6921 64 = true := by decide +kernel
private theorem blk_8_31 : checkBlock10 1585 exc10_8 6985 64 = true := by decide +kernel
private theorem blk_8_32 : checkBlock10 1585 exc10_8 7049 64 = true := by decide +kernel
private theorem blk_8_33 : checkBlock10 1585 exc10_8 7113 64 = true := by decide +kernel
private theorem blk_8_34 : checkBlock10 1585 exc10_8 7177 64 = true := by decide +kernel
private theorem blk_8_35 : checkBlock10 1585 exc10_8 7241 64 = true := by decide +kernel
private theorem blk_8_36 : checkBlock10 1585 exc10_8 7305 64 = true := by decide +kernel
private theorem blk_8_37 : checkBlock10 1585 exc10_8 7369 64 = true := by decide +kernel
private theorem blk_8_38 : checkBlock10 1585 exc10_8 7433 64 = true := by decide +kernel
private theorem blk_8_39 : checkBlock10 1585 exc10_8 7497 64 = true := by decide +kernel
private theorem blk_8_40 : checkBlock10 1585 exc10_8 7561 64 = true := by decide +kernel
private theorem blk_8_41 : checkBlock10 1585 exc10_8 7625 64 = true := by decide +kernel
private theorem blk_8_42 : checkBlock10 1585 exc10_8 7689 64 = true := by decide +kernel
private theorem blk_8_43 : checkBlock10 1585 exc10_8 7753 64 = true := by decide +kernel
private theorem blk_8_44 : checkBlock10 1585 exc10_8 7817 64 = true := by decide +kernel
private theorem blk_8_45 : checkBlock10 1585 exc10_8 7881 64 = true := by decide +kernel
private theorem blk_8_46 : checkBlock10 1585 exc10_8 7945 64 = true := by decide +kernel
private theorem blk_8_47 : checkBlock10 1585 exc10_8 8009 64 = true := by decide +kernel
private theorem blk_8_48 : checkBlock10 1585 exc10_8 8073 64 = true := by decide +kernel
private theorem blk_8_49 : checkBlock10 1585 exc10_8 8137 64 = true := by decide +kernel
private theorem blk_8_50 : checkBlock10 1585 exc10_8 8201 64 = true := by decide +kernel
private theorem blk_8_51 : checkBlock10 1585 exc10_8 8265 64 = true := by decide +kernel
private theorem blk_8_52 : checkBlock10 1585 exc10_8 8329 64 = true := by decide +kernel
private theorem blk_8_53 : checkBlock10 1585 exc10_8 8393 64 = true := by decide +kernel
private theorem blk_8_54 : checkBlock10 1585 exc10_8 8457 64 = true := by decide +kernel
private theorem blk_8_55 : checkBlock10 1585 exc10_8 8521 64 = true := by decide +kernel
private theorem blk_8_56 : checkBlock10 1585 exc10_8 8585 64 = true := by decide +kernel
private theorem blk_8_57 : checkBlock10 1585 exc10_8 8649 64 = true := by decide +kernel
private theorem blk_8_58 : checkBlock10 1585 exc10_8 8713 64 = true := by decide +kernel
private theorem blk_8_59 : checkBlock10 1585 exc10_8 8777 64 = true := by decide +kernel
private theorem blk_8_60 : checkBlock10 1585 exc10_8 8841 64 = true := by decide +kernel
private theorem blk_8_61 : checkBlock10 1585 exc10_8 8905 64 = true := by decide +kernel
private theorem blk_8_62 : checkBlock10 1585 exc10_8 8969 64 = true := by decide +kernel
private theorem blk_8_63 : checkBlock10 1585 exc10_8 9033 64 = true := by decide +kernel
private theorem blk_8_64 : checkBlock10 1585 exc10_8 9097 64 = true := by decide +kernel
private theorem blk_8_65 : checkBlock10 1585 exc10_8 9161 64 = true := by decide +kernel
private theorem blk_8_66 : checkBlock10 1585 exc10_8 9225 64 = true := by decide +kernel
private theorem blk_8_67 : checkBlock10 1585 exc10_8 9289 64 = true := by decide +kernel
private theorem blk_8_68 : checkBlock10 1585 exc10_8 9353 64 = true := by decide +kernel
private theorem blk_8_69 : checkBlock10 1585 exc10_8 9417 64 = true := by decide +kernel
private theorem blk_8_70 : checkBlock10 1585 exc10_8 9481 64 = true := by decide +kernel
private theorem blk_8_71 : checkBlock10 1585 exc10_8 9545 64 = true := by decide +kernel
private theorem blk_8_72 : checkBlock10 1585 exc10_8 9609 64 = true := by decide +kernel
private theorem blk_8_73 : checkBlock10 1585 exc10_8 9673 64 = true := by decide +kernel
private theorem blk_8_74 : checkBlock10 1585 exc10_8 9737 64 = true := by decide +kernel
private theorem blk_8_75 : checkBlock10 1585 exc10_8 9801 64 = true := by decide +kernel
private theorem blk_8_76 : checkBlock10 1585 exc10_8 9865 64 = true := by decide +kernel
private theorem blk_8_77 : checkBlock10 1585 exc10_8 9929 64 = true := by decide +kernel
private theorem blk_8_78 : checkBlock10 1585 exc10_8 9993 64 = true := by decide +kernel
private theorem blk_8_79 : checkBlock10 1585 exc10_8 10057 64 = true := by decide +kernel
private theorem blk_8_80 : checkBlock10 1585 exc10_8 10121 64 = true := by decide +kernel
private theorem blk_8_81 : checkBlock10 1585 exc10_8 10185 64 = true := by decide +kernel
private theorem blk_8_82 : checkBlock10 1585 exc10_8 10249 64 = true := by decide +kernel
private theorem blk_8_83 : checkBlock10 1585 exc10_8 10313 64 = true := by decide +kernel
private theorem blk_8_84 : checkBlock10 1585 exc10_8 10377 64 = true := by decide +kernel
private theorem blk_8_85 : checkBlock10 1585 exc10_8 10441 64 = true := by decide +kernel
private theorem blk_8_86 : checkBlock10 1585 exc10_8 10505 64 = true := by decide +kernel
private theorem blk_8_87 : checkBlock10 1585 exc10_8 10569 64 = true := by decide +kernel
private theorem blk_8_88 : checkBlock10 1585 exc10_8 10633 64 = true := by decide +kernel
private theorem blk_8_89 : checkBlock10 1585 exc10_8 10697 64 = true := by decide +kernel
private theorem blk_8_90 : checkBlock10 1585 exc10_8 10761 64 = true := by decide +kernel
private theorem blk_8_91 : checkBlock10 1585 exc10_8 10825 64 = true := by decide +kernel
private theorem blk_8_92 : checkBlock10 1585 exc10_8 10889 64 = true := by decide +kernel
private theorem blk_8_93 : checkBlock10 1585 exc10_8 10953 64 = true := by decide +kernel
private theorem blk_8_94 : checkBlock10 1585 exc10_8 11017 64 = true := by decide +kernel
private theorem blk_8_95 : checkBlock10 1585 exc10_8 11081 64 = true := by decide +kernel
private theorem blk_8_96 : checkBlock10 1585 exc10_8 11145 64 = true := by decide +kernel
private theorem blk_8_97 : checkBlock10 1585 exc10_8 11209 64 = true := by decide +kernel
private theorem blk_8_98 : checkBlock10 1585 exc10_8 11273 64 = true := by decide +kernel
private theorem blk_8_99 : checkBlock10 1585 exc10_8 11337 64 = true := by decide +kernel
private theorem blk_8_100 : checkBlock10 1585 exc10_8 11401 64 = true := by decide +kernel
private theorem blk_8_101 : checkBlock10 1585 exc10_8 11465 64 = true := by decide +kernel
private theorem blk_8_102 : checkBlock10 1585 exc10_8 11529 64 = true := by decide +kernel
private theorem blk_8_103 : checkBlock10 1585 exc10_8 11593 64 = true := by decide +kernel
private theorem blk_8_104 : checkBlock10 1585 exc10_8 11657 64 = true := by decide +kernel
private theorem blk_8_105 : checkBlock10 1585 exc10_8 11721 64 = true := by decide +kernel
private theorem blk_8_106 : checkBlock10 1585 exc10_8 11785 64 = true := by decide +kernel
private theorem blk_8_107 : checkBlock10 1585 exc10_8 11849 64 = true := by decide +kernel
private theorem blk_8_108 : checkBlock10 1585 exc10_8 11913 64 = true := by decide +kernel
private theorem blk_8_109 : checkBlock10 1585 exc10_8 11977 64 = true := by decide +kernel
private theorem blk_8_110 : checkBlock10 1585 exc10_8 12041 64 = true := by decide +kernel
private theorem blk_8_111 : checkBlock10 1585 exc10_8 12105 64 = true := by decide +kernel
private theorem blk_8_112 : checkBlock10 1585 exc10_8 12169 64 = true := by decide +kernel
private theorem blk_8_113 : checkBlock10 1585 exc10_8 12233 64 = true := by decide +kernel
private theorem blk_8_114 : checkBlock10 1585 exc10_8 12297 64 = true := by decide +kernel
private theorem blk_8_115 : checkBlock10 1585 exc10_8 12361 64 = true := by decide +kernel
private theorem blk_8_116 : checkBlock10 1585 exc10_8 12425 64 = true := by decide +kernel
private theorem blk_8_117 : checkBlock10 1585 exc10_8 12489 64 = true := by decide +kernel
private theorem blk_8_118 : checkBlock10 1585 exc10_8 12553 64 = true := by decide +kernel
private theorem blk_8_119 : checkBlock10 1585 exc10_8 12617 64 = true := by decide +kernel
private theorem blk_8_120 : checkBlock10 1585 exc10_8 12681 64 = true := by decide +kernel
private theorem blk_8_121 : checkBlock10 1585 exc10_8 12745 64 = true := by decide +kernel
private theorem blk_8_122 : checkBlock10 1585 exc10_8 12809 64 = true := by decide +kernel
private theorem blk_8_123 : checkBlock10 1585 exc10_8 12873 64 = true := by decide +kernel
private theorem blk_8_124 : checkBlock10 1585 exc10_8 12937 64 = true := by decide +kernel
private theorem blk_8_125 : checkBlock10 1585 exc10_8 13001 64 = true := by decide +kernel
private theorem blk_8_126 : checkBlock10 1585 exc10_8 13065 64 = true := by decide +kernel
private theorem blk_8_127 : checkBlock10 1585 exc10_8 13129 64 = true := by decide +kernel
private theorem blk_8_128 : checkBlock10 1585 exc10_8 13193 64 = true := by decide +kernel
private theorem blk_8_129 : checkBlock10 1585 exc10_8 13257 64 = true := by decide +kernel
private theorem blk_8_130 : checkBlock10 1585 exc10_8 13321 64 = true := by decide +kernel
private theorem blk_8_131 : checkBlock10 1585 exc10_8 13385 64 = true := by decide +kernel
private theorem blk_8_132 : checkBlock10 1585 exc10_8 13449 64 = true := by decide +kernel
private theorem blk_8_133 : checkBlock10 1585 exc10_8 13513 64 = true := by decide +kernel
private theorem blk_8_134 : checkBlock10 1585 exc10_8 13577 64 = true := by decide +kernel
private theorem blk_8_135 : checkBlock10 1585 exc10_8 13641 64 = true := by decide +kernel
private theorem blk_8_136 : checkBlock10 1585 exc10_8 13705 64 = true := by decide +kernel
private theorem blk_8_137 : checkBlock10 1585 exc10_8 13769 64 = true := by decide +kernel
private theorem blk_8_138 : checkBlock10 1585 exc10_8 13833 64 = true := by decide +kernel
private theorem blk_8_139 : checkBlock10 1585 exc10_8 13897 64 = true := by decide +kernel
private theorem blk_8_140 : checkBlock10 1585 exc10_8 13961 64 = true := by decide +kernel
private theorem blk_8_141 : checkBlock10 1585 exc10_8 14025 64 = true := by decide +kernel
private theorem blk_8_142 : checkBlock10 1585 exc10_8 14089 64 = true := by decide +kernel
private theorem blk_8_143 : checkBlock10 1585 exc10_8 14153 64 = true := by decide +kernel
private theorem blk_8_144 : checkBlock10 1585 exc10_8 14217 64 = true := by decide +kernel
private theorem blk_8_145 : checkBlock10 1585 exc10_8 14281 64 = true := by decide +kernel
private theorem blk_8_146 : checkBlock10 1585 exc10_8 14345 64 = true := by decide +kernel
private theorem blk_8_147 : checkBlock10 1585 exc10_8 14409 64 = true := by decide +kernel
private theorem blk_8_148 : checkBlock10 1585 exc10_8 14473 64 = true := by decide +kernel
private theorem blk_8_149 : checkBlock10 1585 exc10_8 14537 64 = true := by decide +kernel
private theorem blk_8_150 : checkBlock10 1585 exc10_8 14601 64 = true := by decide +kernel
private theorem blk_8_151 : checkBlock10 1585 exc10_8 14665 64 = true := by decide +kernel
private theorem blk_8_152 : checkBlock10 1585 exc10_8 14729 64 = true := by decide +kernel
private theorem blk_8_153 : checkBlock10 1585 exc10_8 14793 64 = true := by decide +kernel
private theorem blk_8_154 : checkBlock10 1585 exc10_8 14857 64 = true := by decide +kernel
private theorem blk_8_155 : checkBlock10 1585 exc10_8 14921 64 = true := by decide +kernel
private theorem blk_8_156 : checkBlock10 1585 exc10_8 14985 64 = true := by decide +kernel
private theorem blk_8_157 : checkBlock10 1585 exc10_8 15049 64 = true := by decide +kernel
private theorem blk_8_158 : checkBlock10 1585 exc10_8 15113 64 = true := by decide +kernel
private theorem blk_8_159 : checkBlock10 1585 exc10_8 15177 64 = true := by decide +kernel
private theorem blk_8_160 : checkBlock10 1585 exc10_8 15241 64 = true := by decide +kernel
private theorem blk_8_161 : checkBlock10 1585 exc10_8 15305 64 = true := by decide +kernel
private theorem blk_8_162 : checkBlock10 1585 exc10_8 15369 64 = true := by decide +kernel
private theorem blk_8_163 : checkBlock10 1585 exc10_8 15433 64 = true := by decide +kernel
private theorem blk_8_164 : checkBlock10 1585 exc10_8 15497 64 = true := by decide +kernel
private theorem blk_8_165 : checkBlock10 1585 exc10_8 15561 64 = true := by decide +kernel
private theorem blk_8_166 : checkBlock10 1585 exc10_8 15625 64 = true := by decide +kernel
private theorem blk_8_167 : checkBlock10 1585 exc10_8 15689 64 = true := by decide +kernel
private theorem blk_8_168 : checkBlock10 1585 exc10_8 15753 64 = true := by decide +kernel
private theorem blk_8_169 : checkBlock10 1585 exc10_8 15817 64 = true := by decide +kernel
private theorem blk_8_170 : checkBlock10 1585 exc10_8 15881 64 = true := by decide +kernel
private theorem blk_8_171 : checkBlock10 1585 exc10_8 15945 64 = true := by decide +kernel
private theorem blk_8_172 : checkBlock10 1585 exc10_8 16009 64 = true := by decide +kernel
private theorem blk_8_173 : checkBlock10 1585 exc10_8 16073 64 = true := by decide +kernel
private theorem blk_8_174 : checkBlock10 1585 exc10_8 16137 64 = true := by decide +kernel
private theorem blk_8_175 : checkBlock10 1585 exc10_8 16201 64 = true := by decide +kernel
private theorem blk_8_176 : checkBlock10 1585 exc10_8 16265 64 = true := by decide +kernel
private theorem blk_8_177 : checkBlock10 1585 exc10_8 16329 64 = true := by decide +kernel
private theorem blk_8_178 : checkBlock10 1585 exc10_8 16393 64 = true := by decide +kernel
private theorem blk_8_179 : checkBlock10 1585 exc10_8 16457 64 = true := by decide +kernel
private theorem blk_8_180 : checkBlock10 1585 exc10_8 16521 64 = true := by decide +kernel
private theorem blk_8_181 : checkBlock10 1585 exc10_8 16585 64 = true := by decide +kernel
private theorem blk_8_182 : checkBlock10 1585 exc10_8 16649 64 = true := by decide +kernel
private theorem blk_8_183 : checkBlock10 1585 exc10_8 16713 64 = true := by decide +kernel
private theorem blk_8_184 : checkBlock10 1585 exc10_8 16777 64 = true := by decide +kernel
private theorem blk_8_185 : checkBlock10 1585 exc10_8 16841 64 = true := by decide +kernel
private theorem blk_8_186 : checkBlock10 1585 exc10_8 16905 64 = true := by decide +kernel
private theorem blk_8_187 : checkBlock10 1585 exc10_8 16969 64 = true := by decide +kernel
private theorem blk_8_188 : checkBlock10 1585 exc10_8 17033 64 = true := by decide +kernel
private theorem blk_8_189 : checkBlock10 1585 exc10_8 17097 64 = true := by decide +kernel
private theorem blk_8_190 : checkBlock10 1585 exc10_8 17161 64 = true := by decide +kernel
private theorem blk_8_191 : checkBlock10 1585 exc10_8 17225 64 = true := by decide +kernel
private theorem blk_8_192 : checkBlock10 1585 exc10_8 17289 64 = true := by decide +kernel
private theorem blk_8_193 : checkBlock10 1585 exc10_8 17353 64 = true := by decide +kernel
private theorem blk_8_194 : checkBlock10 1585 exc10_8 17417 64 = true := by decide +kernel
private theorem blk_8_195 : checkBlock10 1585 exc10_8 17481 64 = true := by decide +kernel
private theorem blk_8_196 : checkBlock10 1585 exc10_8 17545 64 = true := by decide +kernel
private theorem blk_8_197 : checkBlock10 1585 exc10_8 17609 64 = true := by decide +kernel
private theorem blk_8_198 : checkBlock10 1585 exc10_8 17673 64 = true := by decide +kernel
private theorem blk_8_199 : checkBlock10 1585 exc10_8 17737 64 = true := by decide +kernel
private theorem blk_8_200 : checkBlock10 1585 exc10_8 17801 64 = true := by decide +kernel
private theorem blk_8_201 : checkBlock10 1585 exc10_8 17865 64 = true := by decide +kernel
private theorem blk_8_202 : checkBlock10 1585 exc10_8 17929 64 = true := by decide +kernel
private theorem blk_8_203 : checkBlock10 1585 exc10_8 17993 64 = true := by decide +kernel
private theorem blk_8_204 : checkBlock10 1585 exc10_8 18057 64 = true := by decide +kernel
private theorem blk_8_205 : checkBlock10 1585 exc10_8 18121 64 = true := by decide +kernel
private theorem blk_8_206 : checkBlock10 1585 exc10_8 18185 64 = true := by decide +kernel
private theorem blk_8_207 : checkBlock10 1585 exc10_8 18249 64 = true := by decide +kernel
private theorem blk_8_208 : checkBlock10 1585 exc10_8 18313 64 = true := by decide +kernel
private theorem blk_8_209 : checkBlock10 1585 exc10_8 18377 64 = true := by decide +kernel
private theorem blk_8_210 : checkBlock10 1585 exc10_8 18441 64 = true := by decide +kernel
private theorem blk_8_211 : checkBlock10 1585 exc10_8 18505 64 = true := by decide +kernel
private theorem blk_8_212 : checkBlock10 1585 exc10_8 18569 64 = true := by decide +kernel
private theorem blk_8_213 : checkBlock10 1585 exc10_8 18633 64 = true := by decide +kernel
private theorem blk_8_214 : checkBlock10 1585 exc10_8 18697 64 = true := by decide +kernel
private theorem blk_8_215 : checkBlock10 1585 exc10_8 18761 64 = true := by decide +kernel
private theorem blk_8_216 : checkBlock10 1585 exc10_8 18825 64 = true := by decide +kernel
private theorem blk_8_217 : checkBlock10 1585 exc10_8 18889 64 = true := by decide +kernel
private theorem blk_8_218 : checkBlock10 1585 exc10_8 18953 64 = true := by decide +kernel
private theorem blk_8_219 : checkBlock10 1585 exc10_8 19017 64 = true := by decide +kernel
private theorem blk_8_220 : checkBlock10 1585 exc10_8 19081 64 = true := by decide +kernel
private theorem blk_8_221 : checkBlock10 1585 exc10_8 19145 64 = true := by decide +kernel
private theorem blk_8_222 : checkBlock10 1585 exc10_8 19209 64 = true := by decide +kernel
private theorem blk_8_223 : checkBlock10 1585 exc10_8 19273 64 = true := by decide +kernel
private theorem blk_8_224 : checkBlock10 1585 exc10_8 19337 64 = true := by decide +kernel
private theorem blk_8_225 : checkBlock10 1585 exc10_8 19401 64 = true := by decide +kernel
private theorem blk_8_226 : checkBlock10 1585 exc10_8 19465 64 = true := by decide +kernel
private theorem grp_8_0 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (5001 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_0
  · exact blk_8_1
  · exact blk_8_2
  · exact blk_8_3
  · exact blk_8_4
  · exact blk_8_5
  · exact blk_8_6
  · exact blk_8_7
  · exact blk_8_8
  · exact blk_8_9
  · exact blk_8_10
  · exact blk_8_11
  · exact blk_8_12
  · exact blk_8_13
  · exact blk_8_14
  · exact blk_8_15
private theorem grp_8_1 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (6025 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_16
  · exact blk_8_17
  · exact blk_8_18
  · exact blk_8_19
  · exact blk_8_20
  · exact blk_8_21
  · exact blk_8_22
  · exact blk_8_23
  · exact blk_8_24
  · exact blk_8_25
  · exact blk_8_26
  · exact blk_8_27
  · exact blk_8_28
  · exact blk_8_29
  · exact blk_8_30
  · exact blk_8_31
private theorem grp_8_2 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (7049 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_32
  · exact blk_8_33
  · exact blk_8_34
  · exact blk_8_35
  · exact blk_8_36
  · exact blk_8_37
  · exact blk_8_38
  · exact blk_8_39
  · exact blk_8_40
  · exact blk_8_41
  · exact blk_8_42
  · exact blk_8_43
  · exact blk_8_44
  · exact blk_8_45
  · exact blk_8_46
  · exact blk_8_47
private theorem grp_8_3 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (8073 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_48
  · exact blk_8_49
  · exact blk_8_50
  · exact blk_8_51
  · exact blk_8_52
  · exact blk_8_53
  · exact blk_8_54
  · exact blk_8_55
  · exact blk_8_56
  · exact blk_8_57
  · exact blk_8_58
  · exact blk_8_59
  · exact blk_8_60
  · exact blk_8_61
  · exact blk_8_62
  · exact blk_8_63
private theorem grp_8_4 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (9097 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_64
  · exact blk_8_65
  · exact blk_8_66
  · exact blk_8_67
  · exact blk_8_68
  · exact blk_8_69
  · exact blk_8_70
  · exact blk_8_71
  · exact blk_8_72
  · exact blk_8_73
  · exact blk_8_74
  · exact blk_8_75
  · exact blk_8_76
  · exact blk_8_77
  · exact blk_8_78
  · exact blk_8_79
private theorem grp_8_5 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (10121 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_80
  · exact blk_8_81
  · exact blk_8_82
  · exact blk_8_83
  · exact blk_8_84
  · exact blk_8_85
  · exact blk_8_86
  · exact blk_8_87
  · exact blk_8_88
  · exact blk_8_89
  · exact blk_8_90
  · exact blk_8_91
  · exact blk_8_92
  · exact blk_8_93
  · exact blk_8_94
  · exact blk_8_95
private theorem grp_8_6 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (11145 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_96
  · exact blk_8_97
  · exact blk_8_98
  · exact blk_8_99
  · exact blk_8_100
  · exact blk_8_101
  · exact blk_8_102
  · exact blk_8_103
  · exact blk_8_104
  · exact blk_8_105
  · exact blk_8_106
  · exact blk_8_107
  · exact blk_8_108
  · exact blk_8_109
  · exact blk_8_110
  · exact blk_8_111
private theorem grp_8_7 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (12169 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_112
  · exact blk_8_113
  · exact blk_8_114
  · exact blk_8_115
  · exact blk_8_116
  · exact blk_8_117
  · exact blk_8_118
  · exact blk_8_119
  · exact blk_8_120
  · exact blk_8_121
  · exact blk_8_122
  · exact blk_8_123
  · exact blk_8_124
  · exact blk_8_125
  · exact blk_8_126
  · exact blk_8_127
private theorem grp_8_8 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (13193 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_128
  · exact blk_8_129
  · exact blk_8_130
  · exact blk_8_131
  · exact blk_8_132
  · exact blk_8_133
  · exact blk_8_134
  · exact blk_8_135
  · exact blk_8_136
  · exact blk_8_137
  · exact blk_8_138
  · exact blk_8_139
  · exact blk_8_140
  · exact blk_8_141
  · exact blk_8_142
  · exact blk_8_143
private theorem grp_8_9 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (14217 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_144
  · exact blk_8_145
  · exact blk_8_146
  · exact blk_8_147
  · exact blk_8_148
  · exact blk_8_149
  · exact blk_8_150
  · exact blk_8_151
  · exact blk_8_152
  · exact blk_8_153
  · exact blk_8_154
  · exact blk_8_155
  · exact blk_8_156
  · exact blk_8_157
  · exact blk_8_158
  · exact blk_8_159
private theorem grp_8_10 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (15241 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_160
  · exact blk_8_161
  · exact blk_8_162
  · exact blk_8_163
  · exact blk_8_164
  · exact blk_8_165
  · exact blk_8_166
  · exact blk_8_167
  · exact blk_8_168
  · exact blk_8_169
  · exact blk_8_170
  · exact blk_8_171
  · exact blk_8_172
  · exact blk_8_173
  · exact blk_8_174
  · exact blk_8_175
private theorem grp_8_11 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (16265 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_176
  · exact blk_8_177
  · exact blk_8_178
  · exact blk_8_179
  · exact blk_8_180
  · exact blk_8_181
  · exact blk_8_182
  · exact blk_8_183
  · exact blk_8_184
  · exact blk_8_185
  · exact blk_8_186
  · exact blk_8_187
  · exact blk_8_188
  · exact blk_8_189
  · exact blk_8_190
  · exact blk_8_191
private theorem grp_8_12 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (17289 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_192
  · exact blk_8_193
  · exact blk_8_194
  · exact blk_8_195
  · exact blk_8_196
  · exact blk_8_197
  · exact blk_8_198
  · exact blk_8_199
  · exact blk_8_200
  · exact blk_8_201
  · exact blk_8_202
  · exact blk_8_203
  · exact blk_8_204
  · exact blk_8_205
  · exact blk_8_206
  · exact blk_8_207
private theorem grp_8_13 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8 (18313 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_208
  · exact blk_8_209
  · exact blk_8_210
  · exact blk_8_211
  · exact blk_8_212
  · exact blk_8_213
  · exact blk_8_214
  · exact blk_8_215
  · exact blk_8_216
  · exact blk_8_217
  · exact blk_8_218
  · exact blk_8_219
  · exact blk_8_220
  · exact blk_8_221
  · exact blk_8_222
  · exact blk_8_223
private theorem grp_8_14 (r : ℕ) (hr : r < 3) : checkBlock10 1585 exc10_8 (19337 + 64 * r) 64 = true := by
  interval_cases r
  · exact blk_8_224
  · exact blk_8_225
  · exact blk_8_226
private theorem all_blk_8 (b : ℕ) (hb : b < 227) : checkBlock10 1585 exc10_8 (5001 + 64 * b) 64 = true := by
  have hq : b / 16 < 15 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 5001 + 64 * r := by omega
    rw [heq]; exact grp_8_0 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 6025 + 64 * r := by omega
    rw [heq]; exact grp_8_1 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 7049 + 64 * r := by omega
    rw [heq]; exact grp_8_2 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 8073 + 64 * r := by omega
    rw [heq]; exact grp_8_3 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 9097 + 64 * r := by omega
    rw [heq]; exact grp_8_4 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 10121 + 64 * r := by omega
    rw [heq]; exact grp_8_5 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 11145 + 64 * r := by omega
    rw [heq]; exact grp_8_6 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 12169 + 64 * r := by omega
    rw [heq]; exact grp_8_7 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 13193 + 64 * r := by omega
    rw [heq]; exact grp_8_8 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 14217 + 64 * r := by omega
    rw [heq]; exact grp_8_9 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 15241 + 64 * r := by omega
    rw [heq]; exact grp_8_10 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 16265 + 64 * r := by omega
    rw [heq]; exact grp_8_11 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 17289 + 64 * r := by omega
    rw [heq]; exact grp_8_12 r hr
  · have hr : r < 16 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 18313 + 64 * r := by omega
    rw [heq]; exact grp_8_13 r hr
  · have hr : r < 3 := by dsimp only [r]; omega
    have heq : 5001 + 64 * b = 19337 + 64 * r := by omega
    rw [heq]; exact grp_8_14 r hr
private theorem filt15_8 : exc10_8.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem filt20_8 : exc15_8.all (fun w => memList w exc20_8 || hasTwo 20 ((974900575 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt23_8 : exc20_8.all (fun w => memList w exc23_8 || hasTwo 23 ((70710588595 * w) % 3 ^ 23)) = true := by decide +kernel
private theorem filt30_8 : exc23_8.all (fun w => hasTwo 30 ((187415636454325 * w) % 3 ^ 30)) = true := by decide +kernel
private theorem low_8_9_a : exListOk 44 8 9 exc10_8_a = true := by decide +kernel
private theorem low_8_9_b : exListOk 44 8 9 exc10_8_b = true := by decide +kernel
private theorem low_8_10_a : exListOk 44 8 10 exc10_8_a = true := by decide +kernel
private theorem low_8_10_b : exListOk 44 8 10 exc10_8_b = true := by decide +kernel
private theorem low_8_11_a : exListOk 44 8 11 exc10_8_a = true := by decide +kernel
private theorem low_8_11_b : exListOk 44 8 11 exc10_8_b = true := by decide +kernel
private theorem low_8_12_a : exListOk 44 8 12 exc10_8_a = true := by decide +kernel
private theorem low_8_12_b : exListOk 44 8 12 exc10_8_b = true := by decide +kernel
private theorem low_8_13_a : exListOk 44 8 13 exc10_8_a = true := by decide +kernel
private theorem low_8_13_b : exListOk 44 8 13 exc10_8_b = true := by decide +kernel
private theorem mid_8_14 : exListOk 44 8 14 exc15_8 = true := by decide +kernel
private theorem mid_8_15 : exListOk 44 8 15 exc15_8 = true := by decide +kernel
private theorem mid_8_16 : exListOk 44 8 16 exc15_8 = true := by decide +kernel
private theorem mid_8_17 : exListOk 44 8 17 exc15_8 = true := by decide +kernel
private theorem mid_8_18 : exListOk 44 8 18 exc15_8 = true := by decide +kernel
private theorem hi_8_19 : exListOk 50 8 19 exc20_8 = true := by decide +kernel
private theorem hi_8_20 : exListOk 50 8 20 exc20_8 = true := by decide +kernel
private theorem hi_8_21 : exListOk 50 8 21 exc20_8 = true := by decide +kernel
private theorem top_8_22 : exListOk 64 8 22 exc23_8 = true := by decide +kernel
private theorem top_8_23 : exListOk 64 8 23 exc23_8 = true := by decide +kernel
private theorem top_8_24 : exListOk 64 8 24 exc23_8 = true := by decide +kernel
private theorem top_8_25 : exListOk 64 8 25 exc23_8 = true := by decide +kernel
private theorem top_8_26 : exListOk 64 8 26 exc23_8 = true := by decide +kernel
private theorem top_8_27 : exListOk 64 8 27 exc23_8 = true := by decide +kernel
private theorem top_8_28 : exListOk 64 8 28 exc23_8 = true := by decide +kernel

private theorem solve_8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 5000 < w) (hhi : w ≤ 19500) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 5001) / 64
  have hb : b < 227 := by dsimp only [b]; omega
  have h1 := checkBlock10_sound 1585 exc10_8 (5001 + 64 * b) 64 w
    (by dsimp only [b]; omega) (by dsimp only [b]; omega) hhi (all_blk_8 b hb)
  rcases h1 with h3 | h10 | hexc10
  · exact absurd h3 hw3
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
    exact valDigit8_10 v w i hv hi hd
  · have hlt : w < 2 ^ 15 := by omega
    by_cases hv14 : 14 ≤ v
    · have hf15 := List.all_eq_true.mp filt15_8 w hexc10
      simp only [Bool.or_eq_true] at hf15
      rcases hf15 with hm15 | h15
      · have hexc15 : w ∈ exc15_8 := memList_sound w exc15_8 hm15
        by_cases hv19 : 19 ≤ v
        · have hf20 := List.all_eq_true.mp filt20_8 w hexc15
          simp only [Bool.or_eq_true] at hf20
          rcases hf20 with hm20 | h20
          · have hexc20 : w ∈ exc20_8 := memList_sound w exc20_8 hm20
            by_cases hv22 : 22 ≤ v
            · have hf23 := List.all_eq_true.mp filt23_8 w hexc20
              simp only [Bool.or_eq_true] at hf23
              rcases hf23 with hm23 | h23
              · have hexc23 : w ∈ exc23_8 := memList_sound w exc23_8 hm23
                by_cases hv29 : 29 ≤ v
                · have h30 := List.all_eq_true.mp filt30_8 w hexc23
                  obtain ⟨i, hi, hd⟩ := hasTwoSound 30 _ h30
                  exact valDigit8_30 v w i hv29 hi hd
                · have hvlt : v < 29 := by omega
                  interval_cases v
                  · exact exListOk_sound 64 8 22 exc23_8 top_8_22 w hexc23 hlt
                  · exact exListOk_sound 64 8 23 exc23_8 top_8_23 w hexc23 hlt
                  · exact exListOk_sound 64 8 24 exc23_8 top_8_24 w hexc23 hlt
                  · exact exListOk_sound 64 8 25 exc23_8 top_8_25 w hexc23 hlt
                  · exact exListOk_sound 64 8 26 exc23_8 top_8_26 w hexc23 hlt
                  · exact exListOk_sound 64 8 27 exc23_8 top_8_27 w hexc23 hlt
                  · exact exListOk_sound 64 8 28 exc23_8 top_8_28 w hexc23 hlt
              · obtain ⟨i, hi, hd⟩ := hasTwoSound 23 _ h23
                exact valDigit8_23 v w i hv22 hi hd
            · have hvlt : v < 22 := by omega
              interval_cases v
              · exact exListOk_sound 50 8 19 exc20_8 hi_8_19 w hexc20 hlt
              · exact exListOk_sound 50 8 20 exc20_8 hi_8_20 w hexc20 hlt
              · exact exListOk_sound 50 8 21 exc20_8 hi_8_21 w hexc20 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
            exact valDigit8_20 v w i hv19 hi hd
        · have hvlt : v < 19 := by omega
          interval_cases v
          · exact exListOk_sound 44 8 14 exc15_8 mid_8_14 w hexc15 hlt
          · exact exListOk_sound 44 8 15 exc15_8 mid_8_15 w hexc15 hlt
          · exact exListOk_sound 44 8 16 exc15_8 mid_8_16 w hexc15 hlt
          · exact exListOk_sound 44 8 17 exc15_8 mid_8_17 w hexc15 hlt
          · exact exListOk_sound 44 8 18 exc15_8 mid_8_18 w hexc15 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
        exact valDigit8_15 v w i hv14 hi hd
    · have hvlt : v < 14 := by omega
      interval_cases v
      · exact exListOk_append_sound 44 8 9 exc10_8_a exc10_8_b low_8_9_a low_8_9_b w hexc10 hlt
      · exact exListOk_append_sound 44 8 10 exc10_8_a exc10_8_b low_8_10_a low_8_10_b w hexc10 hlt
      · exact exListOk_append_sound 44 8 11 exc10_8_a exc10_8_b low_8_11_a low_8_11_b w hexc10 hlt
      · exact exListOk_append_sound 44 8 12 exc10_8_a exc10_8_b low_8_12_a low_8_12_b w hexc10 hlt
      · exact exListOk_append_sound 44 8 13 exc10_8_a exc10_8_b low_8_13_a low_8_13_b w hexc10 hlt

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  exact ⟨solve_0 v w hv hlo hhi hw3, solve_2 v w hv hlo hhi hw3, solve_8 v w hv hlo hhi hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H2.main
