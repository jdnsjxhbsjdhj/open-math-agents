import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 0, 2, and 8 with v >= 9 and
19500 < w <= 59000 (w % 3 != 0):
* The 10-digit linear valuation filter eliminates all but ~343 values of w per shift
  in 155 blocks of 256, partitioned into 10 per-group exception sublists.
* Remaining w are filtered successively at v >= 14 (15-digit), v >= 19 (20-digit),
  v >= 24 (25-digit, zero exceptions for shifts 0 and 2, one exception for shift 8),
  and v >= 29 (30-digit, zero exceptions for all shifts).
* Finite valuation gaps (9..13, 14..18, 19..23, 24..28) on the surviving exception lists
  are checked directly modulo 3 ^ k (k <= 60).
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
  (valDigit0_15 valDigit2_15 valDigit8_15)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1
  (valDigit0_10 valDigit0_20 valDigit0_30
   valDigit2_10 valDigit2_20 valDigit2_30
   valDigit8_10 valDigit8_20 valDigit8_30)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1
  (valDigit0_25 valDigit2_25 valDigit8_25)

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
    (decide (59000 < w) || w % 3 == 0 || hasTwo 10 ((c * w) % 3 ^ 10) || memList w exc) &&
      checkBlock10 c exc start k

private theorem checkBlock10_sound (c : ℕ) (exc : List ℕ) (start : ℕ) :
    ∀ k w : ℕ, start ≤ w → w < start + k → w ≤ 59000 →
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
  ws.all (fun w => hasTwo k ((2 ^ s * powMod m base 16 w) % m))

private theorem exListOk_sound (k s v : ℕ) (ws : List ℕ) (hok : exListOk k s v ws = true)
    (w : ℕ) (hw : w ∈ ws) (hlt : w < 2 ^ 16) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  simp only [exListOk, List.all_eq_true] at hok
  have h := hok w hw
  let m : ℕ := 3 ^ k
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod m (basePow m v) 16 w) % m =
      2 ^ (s + 2 * (3 ^ v * w)) % m := by
    rw [powMod_eq m (basePow m v) 16 w hlt, basePow_eq m v, hpow]
    have hp : (4 ^ (3 ^ v) % m) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD m] :=
      (Nat.mod_modEq _ _).pow w
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  obtain ⟨i, hi, hdig⟩ := hasTwoSound k _ h
  apply digitTwo (i := i)
  rw [digitModPow _ k i hi, show (3 : ℕ) ^ k = m from rfl, ← hmod]
  exact hdig

private def exc10_0_0 : List ℕ := [19582, 19645, 19690, 20119, 20149, 20266, 20500, 20554, 20698, 20767, 20905, 20956, 20995, 21136, 21163, 21361, 21364, 21472, 21577, 21847, 21865, 21982, 22012, 22135, 22171, 22549, 22606, 22687, 22756, 22777, 22945, 23020, 23080, 23143, 23227, 23290, 23350]
private def exc10_0_1 : List ℕ := [23683, 23764, 23794, 24019, 24199, 24388, 24457, 24601, 24640, 24808, 24829, 25006, 25009, 25234, 25465, 25510, 25672, 25738, 25780, 25801, 25816, 26008, 26104, 26251, 26341, 26422, 26590, 26725, 26788, 26995, 27016, 27085, 27328, 27556, 27664]
private def exc10_0_2 : List ℕ := [28033, 28102, 28123, 28330, 28426, 28474, 28528, 28696, 28762, 28879, 29110, 29137, 29317, 29338, 29383, 29446, 29653, 29749, 29839, 29977, 29986, 30046, 30109, 30580, 30661, 30730, 30919, 31054, 31084, 31201, 31324, 31354, 31489, 31768]
private def exc10_0_3 : List ℕ := [31828, 31975, 32071, 32173, 32299, 32341, 32362, 32407, 32431, 32569, 32782, 32983, 33070, 33271, 33484, 33622, 33646, 33691, 33712, 33754, 33880, 33982, 34078, 34225, 34285, 34564, 34699, 34729, 34852, 34969, 34999, 35134, 35323, 35392, 35473]
private def exc10_0_4 : List ℕ := [35944, 36007, 36067, 36076, 36214, 36304, 36400, 36607, 36670, 36715, 36736, 36916, 36943, 37174, 37291, 37357, 37525, 37579, 37627, 37723, 37930, 37951, 38020, 38389, 38497, 38725, 38968, 39037, 39058, 39265, 39328, 39463, 39631, 39712, 39802, 39949]
private def exc10_0_5 : List ℕ := [40045, 40237, 40252, 40273, 40315, 40381, 40543, 40588, 40819, 41044, 41047, 41224, 41245, 41413, 41452, 41596, 41665, 41854, 42034, 42259, 42289, 42370, 42703, 42763, 42826, 42910, 42973, 43033, 43108, 43276, 43297, 43366, 43447, 43504, 43882, 43918, 44041, 44071]
private def exc10_0_6 : List ℕ := [44188, 44206, 44476, 44581, 44689, 44692, 44890, 44917, 45058, 45097, 45148, 45286, 45355, 45499, 45553, 45787, 45904, 45934, 46363, 46408, 46471, 46678, 46699, 46798, 46942, 47002, 47011, 47149, 47239, 47605, 47686, 47716, 47851, 48109, 48121]
private def exc10_0_7 : List ℕ := [48211, 48226, 48379, 48514, 48562, 48793, 48931, 49000, 49021, 49198, 49324, 49387, 49426, 49432, 49594, 49660, 50008, 50263, 50296, 50344, 50443, 50647, 50737, 50884, 51007, 51172, 51250, 51478, 51754, 51856, 51982, 52024, 52045, 52159, 52180, 52252]
private def exc10_0_8 : List ℕ := [52348, 52387, 52450, 52666, 52954, 52969, 53032, 53071, 53239, 53260, 53305, 53329, 53761, 53908, 53941, 53968, 54169, 54382, 54652, 54772, 54817, 54976, 55006, 55123, 55411, 55627, 55690, 55750, 55825, 55897, 55993, 56032, 56083, 56095, 56221, 56290, 56353]
private def exc10_0_9 : List ℕ := [56488, 56599, 56905, 56974, 57193, 57262, 57298, 57406, 57568, 57613, 57634, 57733, 57814, 58072, 58270, 58417, 58477, 58621, 58651]
private def exc15_0 : List ℕ := [20266, 21865, 21982, 22012, 22171, 22549, 23350, 23683, 24019, 26590, 27328, 28102, 29338, 29653, 30661, 31354, 32431, 33622, 33754, 35134, 35323, 35473, 36607, 36943, 37174, 39631, 40543, 42259, 42826, 44890, 45355, 45499, 46363, 46678, 46798, 48121, 49198, 49324, 49387, 50647, 52450, 52666, 54382, 55123, 55690, 56974, 57406, 57814, 58270]
private def exc20_0 : List ℕ := [31354, 32431, 35473, 44890, 45499]
private theorem blk_0_0 : checkBlock10 42217 exc10_0_0 19501 256 = true := by decide +kernel
private theorem blk_0_1 : checkBlock10 42217 exc10_0_0 19757 256 = true := by decide +kernel
private theorem blk_0_2 : checkBlock10 42217 exc10_0_0 20013 256 = true := by decide +kernel
private theorem blk_0_3 : checkBlock10 42217 exc10_0_0 20269 256 = true := by decide +kernel
private theorem blk_0_4 : checkBlock10 42217 exc10_0_0 20525 256 = true := by decide +kernel
private theorem blk_0_5 : checkBlock10 42217 exc10_0_0 20781 256 = true := by decide +kernel
private theorem blk_0_6 : checkBlock10 42217 exc10_0_0 21037 256 = true := by decide +kernel
private theorem blk_0_7 : checkBlock10 42217 exc10_0_0 21293 256 = true := by decide +kernel
private theorem blk_0_8 : checkBlock10 42217 exc10_0_0 21549 256 = true := by decide +kernel
private theorem blk_0_9 : checkBlock10 42217 exc10_0_0 21805 256 = true := by decide +kernel
private theorem blk_0_10 : checkBlock10 42217 exc10_0_0 22061 256 = true := by decide +kernel
private theorem blk_0_11 : checkBlock10 42217 exc10_0_0 22317 256 = true := by decide +kernel
private theorem blk_0_12 : checkBlock10 42217 exc10_0_0 22573 256 = true := by decide +kernel
private theorem blk_0_13 : checkBlock10 42217 exc10_0_0 22829 256 = true := by decide +kernel
private theorem blk_0_14 : checkBlock10 42217 exc10_0_0 23085 256 = true := by decide +kernel
private theorem blk_0_15 : checkBlock10 42217 exc10_0_0 23341 256 = true := by decide +kernel
private theorem blk_0_16 : checkBlock10 42217 exc10_0_1 23597 256 = true := by decide +kernel
private theorem blk_0_17 : checkBlock10 42217 exc10_0_1 23853 256 = true := by decide +kernel
private theorem blk_0_18 : checkBlock10 42217 exc10_0_1 24109 256 = true := by decide +kernel
private theorem blk_0_19 : checkBlock10 42217 exc10_0_1 24365 256 = true := by decide +kernel
private theorem blk_0_20 : checkBlock10 42217 exc10_0_1 24621 256 = true := by decide +kernel
private theorem blk_0_21 : checkBlock10 42217 exc10_0_1 24877 256 = true := by decide +kernel
private theorem blk_0_22 : checkBlock10 42217 exc10_0_1 25133 256 = true := by decide +kernel
private theorem blk_0_23 : checkBlock10 42217 exc10_0_1 25389 256 = true := by decide +kernel
private theorem blk_0_24 : checkBlock10 42217 exc10_0_1 25645 256 = true := by decide +kernel
private theorem blk_0_25 : checkBlock10 42217 exc10_0_1 25901 256 = true := by decide +kernel
private theorem blk_0_26 : checkBlock10 42217 exc10_0_1 26157 256 = true := by decide +kernel
private theorem blk_0_27 : checkBlock10 42217 exc10_0_1 26413 256 = true := by decide +kernel
private theorem blk_0_28 : checkBlock10 42217 exc10_0_1 26669 256 = true := by decide +kernel
private theorem blk_0_29 : checkBlock10 42217 exc10_0_1 26925 256 = true := by decide +kernel
private theorem blk_0_30 : checkBlock10 42217 exc10_0_1 27181 256 = true := by decide +kernel
private theorem blk_0_31 : checkBlock10 42217 exc10_0_1 27437 256 = true := by decide +kernel
private theorem blk_0_32 : checkBlock10 42217 exc10_0_2 27693 256 = true := by decide +kernel
private theorem blk_0_33 : checkBlock10 42217 exc10_0_2 27949 256 = true := by decide +kernel
private theorem blk_0_34 : checkBlock10 42217 exc10_0_2 28205 256 = true := by decide +kernel
private theorem blk_0_35 : checkBlock10 42217 exc10_0_2 28461 256 = true := by decide +kernel
private theorem blk_0_36 : checkBlock10 42217 exc10_0_2 28717 256 = true := by decide +kernel
private theorem blk_0_37 : checkBlock10 42217 exc10_0_2 28973 256 = true := by decide +kernel
private theorem blk_0_38 : checkBlock10 42217 exc10_0_2 29229 256 = true := by decide +kernel
private theorem blk_0_39 : checkBlock10 42217 exc10_0_2 29485 256 = true := by decide +kernel
private theorem blk_0_40 : checkBlock10 42217 exc10_0_2 29741 256 = true := by decide +kernel
private theorem blk_0_41 : checkBlock10 42217 exc10_0_2 29997 256 = true := by decide +kernel
private theorem blk_0_42 : checkBlock10 42217 exc10_0_2 30253 256 = true := by decide +kernel
private theorem blk_0_43 : checkBlock10 42217 exc10_0_2 30509 256 = true := by decide +kernel
private theorem blk_0_44 : checkBlock10 42217 exc10_0_2 30765 256 = true := by decide +kernel
private theorem blk_0_45 : checkBlock10 42217 exc10_0_2 31021 256 = true := by decide +kernel
private theorem blk_0_46 : checkBlock10 42217 exc10_0_2 31277 256 = true := by decide +kernel
private theorem blk_0_47 : checkBlock10 42217 exc10_0_2 31533 256 = true := by decide +kernel
private theorem blk_0_48 : checkBlock10 42217 exc10_0_3 31789 256 = true := by decide +kernel
private theorem blk_0_49 : checkBlock10 42217 exc10_0_3 32045 256 = true := by decide +kernel
private theorem blk_0_50 : checkBlock10 42217 exc10_0_3 32301 256 = true := by decide +kernel
private theorem blk_0_51 : checkBlock10 42217 exc10_0_3 32557 256 = true := by decide +kernel
private theorem blk_0_52 : checkBlock10 42217 exc10_0_3 32813 256 = true := by decide +kernel
private theorem blk_0_53 : checkBlock10 42217 exc10_0_3 33069 256 = true := by decide +kernel
private theorem blk_0_54 : checkBlock10 42217 exc10_0_3 33325 256 = true := by decide +kernel
private theorem blk_0_55 : checkBlock10 42217 exc10_0_3 33581 256 = true := by decide +kernel
private theorem blk_0_56 : checkBlock10 42217 exc10_0_3 33837 256 = true := by decide +kernel
private theorem blk_0_57 : checkBlock10 42217 exc10_0_3 34093 256 = true := by decide +kernel
private theorem blk_0_58 : checkBlock10 42217 exc10_0_3 34349 256 = true := by decide +kernel
private theorem blk_0_59 : checkBlock10 42217 exc10_0_3 34605 256 = true := by decide +kernel
private theorem blk_0_60 : checkBlock10 42217 exc10_0_3 34861 256 = true := by decide +kernel
private theorem blk_0_61 : checkBlock10 42217 exc10_0_3 35117 256 = true := by decide +kernel
private theorem blk_0_62 : checkBlock10 42217 exc10_0_3 35373 256 = true := by decide +kernel
private theorem blk_0_63 : checkBlock10 42217 exc10_0_3 35629 256 = true := by decide +kernel
private theorem blk_0_64 : checkBlock10 42217 exc10_0_4 35885 256 = true := by decide +kernel
private theorem blk_0_65 : checkBlock10 42217 exc10_0_4 36141 256 = true := by decide +kernel
private theorem blk_0_66 : checkBlock10 42217 exc10_0_4 36397 256 = true := by decide +kernel
private theorem blk_0_67 : checkBlock10 42217 exc10_0_4 36653 256 = true := by decide +kernel
private theorem blk_0_68 : checkBlock10 42217 exc10_0_4 36909 256 = true := by decide +kernel
private theorem blk_0_69 : checkBlock10 42217 exc10_0_4 37165 256 = true := by decide +kernel
private theorem blk_0_70 : checkBlock10 42217 exc10_0_4 37421 256 = true := by decide +kernel
private theorem blk_0_71 : checkBlock10 42217 exc10_0_4 37677 256 = true := by decide +kernel
private theorem blk_0_72 : checkBlock10 42217 exc10_0_4 37933 256 = true := by decide +kernel
private theorem blk_0_73 : checkBlock10 42217 exc10_0_4 38189 256 = true := by decide +kernel
private theorem blk_0_74 : checkBlock10 42217 exc10_0_4 38445 256 = true := by decide +kernel
private theorem blk_0_75 : checkBlock10 42217 exc10_0_4 38701 256 = true := by decide +kernel
private theorem blk_0_76 : checkBlock10 42217 exc10_0_4 38957 256 = true := by decide +kernel
private theorem blk_0_77 : checkBlock10 42217 exc10_0_4 39213 256 = true := by decide +kernel
private theorem blk_0_78 : checkBlock10 42217 exc10_0_4 39469 256 = true := by decide +kernel
private theorem blk_0_79 : checkBlock10 42217 exc10_0_4 39725 256 = true := by decide +kernel
private theorem blk_0_80 : checkBlock10 42217 exc10_0_5 39981 256 = true := by decide +kernel
private theorem blk_0_81 : checkBlock10 42217 exc10_0_5 40237 256 = true := by decide +kernel
private theorem blk_0_82 : checkBlock10 42217 exc10_0_5 40493 256 = true := by decide +kernel
private theorem blk_0_83 : checkBlock10 42217 exc10_0_5 40749 256 = true := by decide +kernel
private theorem blk_0_84 : checkBlock10 42217 exc10_0_5 41005 256 = true := by decide +kernel
private theorem blk_0_85 : checkBlock10 42217 exc10_0_5 41261 256 = true := by decide +kernel
private theorem blk_0_86 : checkBlock10 42217 exc10_0_5 41517 256 = true := by decide +kernel
private theorem blk_0_87 : checkBlock10 42217 exc10_0_5 41773 256 = true := by decide +kernel
private theorem blk_0_88 : checkBlock10 42217 exc10_0_5 42029 256 = true := by decide +kernel
private theorem blk_0_89 : checkBlock10 42217 exc10_0_5 42285 256 = true := by decide +kernel
private theorem blk_0_90 : checkBlock10 42217 exc10_0_5 42541 256 = true := by decide +kernel
private theorem blk_0_91 : checkBlock10 42217 exc10_0_5 42797 256 = true := by decide +kernel
private theorem blk_0_92 : checkBlock10 42217 exc10_0_5 43053 256 = true := by decide +kernel
private theorem blk_0_93 : checkBlock10 42217 exc10_0_5 43309 256 = true := by decide +kernel
private theorem blk_0_94 : checkBlock10 42217 exc10_0_5 43565 256 = true := by decide +kernel
private theorem blk_0_95 : checkBlock10 42217 exc10_0_5 43821 256 = true := by decide +kernel
private theorem blk_0_96 : checkBlock10 42217 exc10_0_6 44077 256 = true := by decide +kernel
private theorem blk_0_97 : checkBlock10 42217 exc10_0_6 44333 256 = true := by decide +kernel
private theorem blk_0_98 : checkBlock10 42217 exc10_0_6 44589 256 = true := by decide +kernel
private theorem blk_0_99 : checkBlock10 42217 exc10_0_6 44845 256 = true := by decide +kernel
private theorem blk_0_100 : checkBlock10 42217 exc10_0_6 45101 256 = true := by decide +kernel
private theorem blk_0_101 : checkBlock10 42217 exc10_0_6 45357 256 = true := by decide +kernel
private theorem blk_0_102 : checkBlock10 42217 exc10_0_6 45613 256 = true := by decide +kernel
private theorem blk_0_103 : checkBlock10 42217 exc10_0_6 45869 256 = true := by decide +kernel
private theorem blk_0_104 : checkBlock10 42217 exc10_0_6 46125 256 = true := by decide +kernel
private theorem blk_0_105 : checkBlock10 42217 exc10_0_6 46381 256 = true := by decide +kernel
private theorem blk_0_106 : checkBlock10 42217 exc10_0_6 46637 256 = true := by decide +kernel
private theorem blk_0_107 : checkBlock10 42217 exc10_0_6 46893 256 = true := by decide +kernel
private theorem blk_0_108 : checkBlock10 42217 exc10_0_6 47149 256 = true := by decide +kernel
private theorem blk_0_109 : checkBlock10 42217 exc10_0_6 47405 256 = true := by decide +kernel
private theorem blk_0_110 : checkBlock10 42217 exc10_0_6 47661 256 = true := by decide +kernel
private theorem blk_0_111 : checkBlock10 42217 exc10_0_6 47917 256 = true := by decide +kernel
private theorem blk_0_112 : checkBlock10 42217 exc10_0_7 48173 256 = true := by decide +kernel
private theorem blk_0_113 : checkBlock10 42217 exc10_0_7 48429 256 = true := by decide +kernel
private theorem blk_0_114 : checkBlock10 42217 exc10_0_7 48685 256 = true := by decide +kernel
private theorem blk_0_115 : checkBlock10 42217 exc10_0_7 48941 256 = true := by decide +kernel
private theorem blk_0_116 : checkBlock10 42217 exc10_0_7 49197 256 = true := by decide +kernel
private theorem blk_0_117 : checkBlock10 42217 exc10_0_7 49453 256 = true := by decide +kernel
private theorem blk_0_118 : checkBlock10 42217 exc10_0_7 49709 256 = true := by decide +kernel
private theorem blk_0_119 : checkBlock10 42217 exc10_0_7 49965 256 = true := by decide +kernel
private theorem blk_0_120 : checkBlock10 42217 exc10_0_7 50221 256 = true := by decide +kernel
private theorem blk_0_121 : checkBlock10 42217 exc10_0_7 50477 256 = true := by decide +kernel
private theorem blk_0_122 : checkBlock10 42217 exc10_0_7 50733 256 = true := by decide +kernel
private theorem blk_0_123 : checkBlock10 42217 exc10_0_7 50989 256 = true := by decide +kernel
private theorem blk_0_124 : checkBlock10 42217 exc10_0_7 51245 256 = true := by decide +kernel
private theorem blk_0_125 : checkBlock10 42217 exc10_0_7 51501 256 = true := by decide +kernel
private theorem blk_0_126 : checkBlock10 42217 exc10_0_7 51757 256 = true := by decide +kernel
private theorem blk_0_127 : checkBlock10 42217 exc10_0_7 52013 256 = true := by decide +kernel
private theorem blk_0_128 : checkBlock10 42217 exc10_0_8 52269 256 = true := by decide +kernel
private theorem blk_0_129 : checkBlock10 42217 exc10_0_8 52525 256 = true := by decide +kernel
private theorem blk_0_130 : checkBlock10 42217 exc10_0_8 52781 256 = true := by decide +kernel
private theorem blk_0_131 : checkBlock10 42217 exc10_0_8 53037 256 = true := by decide +kernel
private theorem blk_0_132 : checkBlock10 42217 exc10_0_8 53293 256 = true := by decide +kernel
private theorem blk_0_133 : checkBlock10 42217 exc10_0_8 53549 256 = true := by decide +kernel
private theorem blk_0_134 : checkBlock10 42217 exc10_0_8 53805 256 = true := by decide +kernel
private theorem blk_0_135 : checkBlock10 42217 exc10_0_8 54061 256 = true := by decide +kernel
private theorem blk_0_136 : checkBlock10 42217 exc10_0_8 54317 256 = true := by decide +kernel
private theorem blk_0_137 : checkBlock10 42217 exc10_0_8 54573 256 = true := by decide +kernel
private theorem blk_0_138 : checkBlock10 42217 exc10_0_8 54829 256 = true := by decide +kernel
private theorem blk_0_139 : checkBlock10 42217 exc10_0_8 55085 256 = true := by decide +kernel
private theorem blk_0_140 : checkBlock10 42217 exc10_0_8 55341 256 = true := by decide +kernel
private theorem blk_0_141 : checkBlock10 42217 exc10_0_8 55597 256 = true := by decide +kernel
private theorem blk_0_142 : checkBlock10 42217 exc10_0_8 55853 256 = true := by decide +kernel
private theorem blk_0_143 : checkBlock10 42217 exc10_0_8 56109 256 = true := by decide +kernel
private theorem blk_0_144 : checkBlock10 42217 exc10_0_9 56365 256 = true := by decide +kernel
private theorem blk_0_145 : checkBlock10 42217 exc10_0_9 56621 256 = true := by decide +kernel
private theorem blk_0_146 : checkBlock10 42217 exc10_0_9 56877 256 = true := by decide +kernel
private theorem blk_0_147 : checkBlock10 42217 exc10_0_9 57133 256 = true := by decide +kernel
private theorem blk_0_148 : checkBlock10 42217 exc10_0_9 57389 256 = true := by decide +kernel
private theorem blk_0_149 : checkBlock10 42217 exc10_0_9 57645 256 = true := by decide +kernel
private theorem blk_0_150 : checkBlock10 42217 exc10_0_9 57901 256 = true := by decide +kernel
private theorem blk_0_151 : checkBlock10 42217 exc10_0_9 58157 256 = true := by decide +kernel
private theorem blk_0_152 : checkBlock10 42217 exc10_0_9 58413 256 = true := by decide +kernel
private theorem blk_0_153 : checkBlock10 42217 exc10_0_9 58669 256 = true := by decide +kernel
private theorem blk_0_154 : checkBlock10 42217 exc10_0_9 58925 256 = true := by decide +kernel
private theorem grp_0_0 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_0 (19501 + 256 * r) 256 = true := by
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
private theorem filt15_0_0 : exc10_0_0.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_0_9 : exListOk 44 0 9 exc10_0_0 = true := by decide +kernel
private theorem low_0_0_10 : exListOk 44 0 10 exc10_0_0 = true := by decide +kernel
private theorem low_0_0_11 : exListOk 44 0 11 exc10_0_0 = true := by decide +kernel
private theorem low_0_0_12 : exListOk 44 0 12 exc10_0_0 = true := by decide +kernel
private theorem low_0_0_13 : exListOk 44 0 13 exc10_0_0 = true := by decide +kernel
private theorem grp_0_1 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_1 (23597 + 256 * r) 256 = true := by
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
private theorem filt15_0_1 : exc10_0_1.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_1_9 : exListOk 44 0 9 exc10_0_1 = true := by decide +kernel
private theorem low_0_1_10 : exListOk 44 0 10 exc10_0_1 = true := by decide +kernel
private theorem low_0_1_11 : exListOk 44 0 11 exc10_0_1 = true := by decide +kernel
private theorem low_0_1_12 : exListOk 44 0 12 exc10_0_1 = true := by decide +kernel
private theorem low_0_1_13 : exListOk 44 0 13 exc10_0_1 = true := by decide +kernel
private theorem grp_0_2 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_2 (27693 + 256 * r) 256 = true := by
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
private theorem filt15_0_2 : exc10_0_2.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_2_9 : exListOk 44 0 9 exc10_0_2 = true := by decide +kernel
private theorem low_0_2_10 : exListOk 44 0 10 exc10_0_2 = true := by decide +kernel
private theorem low_0_2_11 : exListOk 44 0 11 exc10_0_2 = true := by decide +kernel
private theorem low_0_2_12 : exListOk 44 0 12 exc10_0_2 = true := by decide +kernel
private theorem low_0_2_13 : exListOk 44 0 13 exc10_0_2 = true := by decide +kernel
private theorem grp_0_3 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_3 (31789 + 256 * r) 256 = true := by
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
private theorem filt15_0_3 : exc10_0_3.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_3_9 : exListOk 44 0 9 exc10_0_3 = true := by decide +kernel
private theorem low_0_3_10 : exListOk 44 0 10 exc10_0_3 = true := by decide +kernel
private theorem low_0_3_11 : exListOk 44 0 11 exc10_0_3 = true := by decide +kernel
private theorem low_0_3_12 : exListOk 44 0 12 exc10_0_3 = true := by decide +kernel
private theorem low_0_3_13 : exListOk 44 0 13 exc10_0_3 = true := by decide +kernel
private theorem grp_0_4 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_4 (35885 + 256 * r) 256 = true := by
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
private theorem filt15_0_4 : exc10_0_4.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_4_9 : exListOk 44 0 9 exc10_0_4 = true := by decide +kernel
private theorem low_0_4_10 : exListOk 44 0 10 exc10_0_4 = true := by decide +kernel
private theorem low_0_4_11 : exListOk 44 0 11 exc10_0_4 = true := by decide +kernel
private theorem low_0_4_12 : exListOk 44 0 12 exc10_0_4 = true := by decide +kernel
private theorem low_0_4_13 : exListOk 44 0 13 exc10_0_4 = true := by decide +kernel
private theorem grp_0_5 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_5 (39981 + 256 * r) 256 = true := by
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
private theorem filt15_0_5 : exc10_0_5.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_5_9 : exListOk 44 0 9 exc10_0_5 = true := by decide +kernel
private theorem low_0_5_10 : exListOk 44 0 10 exc10_0_5 = true := by decide +kernel
private theorem low_0_5_11 : exListOk 44 0 11 exc10_0_5 = true := by decide +kernel
private theorem low_0_5_12 : exListOk 44 0 12 exc10_0_5 = true := by decide +kernel
private theorem low_0_5_13 : exListOk 44 0 13 exc10_0_5 = true := by decide +kernel
private theorem grp_0_6 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_6 (44077 + 256 * r) 256 = true := by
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
private theorem filt15_0_6 : exc10_0_6.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_6_9 : exListOk 44 0 9 exc10_0_6 = true := by decide +kernel
private theorem low_0_6_10 : exListOk 44 0 10 exc10_0_6 = true := by decide +kernel
private theorem low_0_6_11 : exListOk 44 0 11 exc10_0_6 = true := by decide +kernel
private theorem low_0_6_12 : exListOk 44 0 12 exc10_0_6 = true := by decide +kernel
private theorem low_0_6_13 : exListOk 44 0 13 exc10_0_6 = true := by decide +kernel
private theorem grp_0_7 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_7 (48173 + 256 * r) 256 = true := by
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
private theorem filt15_0_7 : exc10_0_7.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_7_9 : exListOk 44 0 9 exc10_0_7 = true := by decide +kernel
private theorem low_0_7_10 : exListOk 44 0 10 exc10_0_7 = true := by decide +kernel
private theorem low_0_7_11 : exListOk 44 0 11 exc10_0_7 = true := by decide +kernel
private theorem low_0_7_12 : exListOk 44 0 12 exc10_0_7 = true := by decide +kernel
private theorem low_0_7_13 : exListOk 44 0 13 exc10_0_7 = true := by decide +kernel
private theorem grp_0_8 (r : ℕ) (hr : r < 16) : checkBlock10 42217 exc10_0_8 (52269 + 256 * r) 256 = true := by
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
private theorem filt15_0_8 : exc10_0_8.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_8_9 : exListOk 44 0 9 exc10_0_8 = true := by decide +kernel
private theorem low_0_8_10 : exListOk 44 0 10 exc10_0_8 = true := by decide +kernel
private theorem low_0_8_11 : exListOk 44 0 11 exc10_0_8 = true := by decide +kernel
private theorem low_0_8_12 : exListOk 44 0 12 exc10_0_8 = true := by decide +kernel
private theorem low_0_8_13 : exListOk 44 0 13 exc10_0_8 = true := by decide +kernel
private theorem grp_0_9 (r : ℕ) (hr : r < 11) : checkBlock10 42217 exc10_0_9 (56365 + 256 * r) 256 = true := by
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
private theorem filt15_0_9 : exc10_0_9.all (fun w => memList w exc15_0 || hasTwo 15 ((5769970 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_0_9_9 : exListOk 44 0 9 exc10_0_9 = true := by decide +kernel
private theorem low_0_9_10 : exListOk 44 0 10 exc10_0_9 = true := by decide +kernel
private theorem low_0_9_11 : exListOk 44 0 11 exc10_0_9 = true := by decide +kernel
private theorem low_0_9_12 : exListOk 44 0 12 exc10_0_9 = true := by decide +kernel
private theorem low_0_9_13 : exListOk 44 0 13 exc10_0_9 = true := by decide +kernel
private theorem filt20_0 : exc15_0.all (fun w => memList w exc20_0 || hasTwo 20 ((235352482 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt25_0 : exc20_0.all (fun w => hasTwo 25 ((73457824903 * w) % 3 ^ 25)) = true := by decide +kernel
private theorem mid_0_14 : exListOk 48 0 14 exc15_0 = true := by decide +kernel
private theorem mid_0_15 : exListOk 48 0 15 exc15_0 = true := by decide +kernel
private theorem mid_0_16 : exListOk 48 0 16 exc15_0 = true := by decide +kernel
private theorem mid_0_17 : exListOk 48 0 17 exc15_0 = true := by decide +kernel
private theorem mid_0_18 : exListOk 48 0 18 exc15_0 = true := by decide +kernel
private theorem hi_0_19 : exListOk 52 0 19 exc20_0 = true := by decide +kernel
private theorem hi_0_20 : exListOk 52 0 20 exc20_0 = true := by decide +kernel
private theorem hi_0_21 : exListOk 52 0 21 exc20_0 = true := by decide +kernel
private theorem hi_0_22 : exListOk 52 0 22 exc20_0 = true := by decide +kernel
private theorem hi_0_23 : exListOk 52 0 23 exc20_0 = true := by decide +kernel
private theorem solve_exc15_0 (v w : ℕ) (hv14 : 14 ≤ v) (hexc15 : w ∈ exc15_0) (hlt : w < 2 ^ 16) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  by_cases hv19 : 19 ≤ v
  · have hf20 := List.all_eq_true.mp filt20_0 w hexc15
    simp only [Bool.or_eq_true] at hf20
    rcases hf20 with hm20 | h20
    · have hexc20 : w ∈ exc20_0 := memList_sound w exc20_0 hm20
      by_cases hv24 : 24 ≤ v
      · have h25 := List.all_eq_true.mp filt25_0 w hexc20
        obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ h25
        exact valDigit0_25 v w i hv24 hi hd
      · have hvlt : v < 24 := by omega
        interval_cases v
        · simpa using exListOk_sound 52 0 19 exc20_0 hi_0_19 w hexc20 hlt
        · simpa using exListOk_sound 52 0 20 exc20_0 hi_0_20 w hexc20 hlt
        · simpa using exListOk_sound 52 0 21 exc20_0 hi_0_21 w hexc20 hlt
        · simpa using exListOk_sound 52 0 22 exc20_0 hi_0_22 w hexc20 hlt
        · simpa using exListOk_sound 52 0 23 exc20_0 hi_0_23 w hexc20 hlt
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
      exact valDigit0_20 v w i hv19 hi hd
  · have hvlt : v < 19 := by omega
    interval_cases v
    · simpa using exListOk_sound 48 0 14 exc15_0 mid_0_14 w hexc15 hlt
    · simpa using exListOk_sound 48 0 15 exc15_0 mid_0_15 w hexc15 hlt
    · simpa using exListOk_sound 48 0 16 exc15_0 mid_0_16 w hexc15 hlt
    · simpa using exListOk_sound 48 0 17 exc15_0 mid_0_17 w hexc15 hlt
    · simpa using exListOk_sound 48 0 18 exc15_0 mid_0_18 w hexc15 hlt
private theorem solve_0 (v w : ℕ) (hv : 9 ≤ v) (hlo : 19500 < w) (hhi : w ≤ 59000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 19501) / 256
  have hb : b < 155 := by dsimp only [b]; omega
  have hlt : w < 2 ^ 16 := by omega
  have hq : b / 16 < 10 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_0 (19501 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_0 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_0 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_0 low_0_0_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_0 low_0_0_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_0 low_0_0_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_0 low_0_0_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_0 low_0_0_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_1 (23597 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_1 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_1 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_1 low_0_1_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_1 low_0_1_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_1 low_0_1_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_1 low_0_1_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_1 low_0_1_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_2 (27693 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_2 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_2 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_2 low_0_2_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_2 low_0_2_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_2 low_0_2_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_2 low_0_2_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_2 low_0_2_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_3 (31789 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_3 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_3 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_3 low_0_3_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_3 low_0_3_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_3 low_0_3_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_3 low_0_3_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_3 low_0_3_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_4 (35885 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_4 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_4 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_4 low_0_4_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_4 low_0_4_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_4 low_0_4_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_4 low_0_4_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_4 low_0_4_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_5 (39981 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_5 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_5 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_5 low_0_5_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_5 low_0_5_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_5 low_0_5_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_5 low_0_5_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_5 low_0_5_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_6 (44077 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_6 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_6 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_6 low_0_6_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_6 low_0_6_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_6 low_0_6_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_6 low_0_6_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_6 low_0_6_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_7 (48173 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_7 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_7 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_7 low_0_7_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_7 low_0_7_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_7 low_0_7_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_7 low_0_7_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_7 low_0_7_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_8 (52269 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_8 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_8 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_8 low_0_8_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_8 low_0_8_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_8 low_0_8_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_8 low_0_8_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_8 low_0_8_13 w hexc10 hlt
  · have hr : r < 11 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 42217 exc10_0_9 (56365 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_0_9 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit0_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_0_9 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_0 v w hv14 (memList_sound w exc15_0 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit0_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · simpa using exListOk_sound 44 0 9 exc10_0_9 low_0_9_9 w hexc10 hlt
        · simpa using exListOk_sound 44 0 10 exc10_0_9 low_0_9_10 w hexc10 hlt
        · simpa using exListOk_sound 44 0 11 exc10_0_9 low_0_9_11 w hexc10 hlt
        · simpa using exListOk_sound 44 0 12 exc10_0_9 low_0_9_12 w hexc10 hlt
        · simpa using exListOk_sound 44 0 13 exc10_0_9 low_0_9_13 w hexc10 hlt
private def exc10_2_0 : List ℕ := [19525, 19540, 19576, 19606, 19792, 19954, 20011, 20053, 20224, 20296, 20305, 20434, 20548, 20569, 20683, 20767, 20812, 21325, 21511, 21793, 21982, 22108, 22222, 22492, 22756, 22780, 22837, 22864, 22870, 23008, 23080, 23185, 23437, 23512, 23593]
private def exc10_2_1 : List ℕ := [23764, 23779, 23914, 23941, 23998, 24085, 24157, 24169, 24193, 24250, 24628, 24670, 24841, 24898, 24967, 25024, 25327, 25438, 25453, 25624, 25780, 26101, 26137, 26209, 26353, 26380, 26437, 26515, 26572, 26725, 26815, 26857, 26995, 27109, 27328, 27373, 27424, 27514]
private def exc10_2_2 : List ℕ := [27802, 27859, 28030, 28072, 28543, 28615, 28669, 28783, 28786, 28912, 29425, 29611, 29641, 29746, 29989, 29998, 30046, 30070, 30082, 30241, 30298, 30340, 30460, 30502, 30559, 30718, 30730, 30754, 30802, 30811, 31054, 31159, 31189, 31375]
private def exc10_2_3 : List ℕ := [31888, 32014, 32017, 32131, 32185, 32257, 32728, 32770, 32941, 32998, 33286, 33376, 33427, 33472, 33691, 33805, 33943, 33985, 34075, 34228, 34285, 34363, 34420, 34447, 34591, 34663, 34699, 35020, 35176, 35347, 35362, 35473, 35776, 35833]
private def exc10_2_4 : List ℕ := [35902, 35959, 36130, 36172, 36550, 36607, 36631, 36643, 36715, 36802, 36859, 36886, 37021, 37036, 37207, 37288, 37363, 37615, 37720, 37792, 37930, 37936, 37963, 38020, 38044, 38308, 38578, 38692, 38818, 39007, 39289, 39475]
private def exc10_2_5 : List ℕ := [39988, 40033, 40117, 40231, 40252, 40366, 40495, 40504, 40576, 40747, 40789, 40846, 41008, 41194, 41224, 41260, 41275, 41446, 41581, 41653, 41665, 41824, 41881, 41923, 42337, 42394, 42463, 42520, 42637, 42691, 42763, 43120, 43276, 43447, 43462, 43597, 43768, 43840, 43849, 43876, 43933, 43978]
private def exc10_2_6 : List ℕ := [44092, 44311, 44353, 44491, 44524, 44581, 44605, 44734, 44869, 45010, 45055, 45526, 45568, 45811, 45868, 46036, 46282, 46408, 46678, 46792, 47056, 47107, 47137, 47308, 47323, 47485, 47542, 47713, 47737, 47755, 47794, 47836, 48007, 48079]
private def exc10_2_7 : List ℕ := [48214, 48226, 48298, 48385, 48442, 48469, 48550, 48871, 49198, 49324, 49513, 49627, 49681, 49753, 49924, 49981, 50023, 50401, 50437, 50494, 50539, 50653, 50737, 50872, 50968, 51058, 51295, 51571, 51616, 51700, 51724, 51781, 51814, 51952, 52087, 52159]
private def exc10_2_8 : List ℕ := [52330, 52372, 52429, 52843, 52858, 52969, 53029, 53155, 53626, 53668, 53884, 53911, 53968, 54046, 54103, 54274, 54298, 54346, 54355, 54382, 54598, 54640, 54703, 54859, 55030, 55045, 55111, 55297, 55432, 55459, 55516, 55561, 55675, 56074, 56188, 56314, 56317]
private def exc10_2_9 : List ℕ := [56485, 56542, 56971, 57298, 57529, 57613, 57619, 57727, 57772, 57829, 57991, 58243, 58261, 58285, 58342, 58375, 58513, 58585, 58690, 58720, 58891, 58906, 58942]
private def exc15_2 : List ℕ := [20305, 23512, 24670, 24841, 27328, 28072, 30730, 35473, 36607, 36802, 37936, 40789, 41923, 48226, 49324, 49513, 50653, 51616, 53626, 53884, 55030, 55459, 57298, 57991, 58243, 58261, 58285, 58690]
private def exc20_2 : List ℕ := [27328, 35473, 37936]
private theorem blk_2_0 : checkBlock10 50770 exc10_2_0 19501 256 = true := by decide +kernel
private theorem blk_2_1 : checkBlock10 50770 exc10_2_0 19757 256 = true := by decide +kernel
private theorem blk_2_2 : checkBlock10 50770 exc10_2_0 20013 256 = true := by decide +kernel
private theorem blk_2_3 : checkBlock10 50770 exc10_2_0 20269 256 = true := by decide +kernel
private theorem blk_2_4 : checkBlock10 50770 exc10_2_0 20525 256 = true := by decide +kernel
private theorem blk_2_5 : checkBlock10 50770 exc10_2_0 20781 256 = true := by decide +kernel
private theorem blk_2_6 : checkBlock10 50770 exc10_2_0 21037 256 = true := by decide +kernel
private theorem blk_2_7 : checkBlock10 50770 exc10_2_0 21293 256 = true := by decide +kernel
private theorem blk_2_8 : checkBlock10 50770 exc10_2_0 21549 256 = true := by decide +kernel
private theorem blk_2_9 : checkBlock10 50770 exc10_2_0 21805 256 = true := by decide +kernel
private theorem blk_2_10 : checkBlock10 50770 exc10_2_0 22061 256 = true := by decide +kernel
private theorem blk_2_11 : checkBlock10 50770 exc10_2_0 22317 256 = true := by decide +kernel
private theorem blk_2_12 : checkBlock10 50770 exc10_2_0 22573 256 = true := by decide +kernel
private theorem blk_2_13 : checkBlock10 50770 exc10_2_0 22829 256 = true := by decide +kernel
private theorem blk_2_14 : checkBlock10 50770 exc10_2_0 23085 256 = true := by decide +kernel
private theorem blk_2_15 : checkBlock10 50770 exc10_2_0 23341 256 = true := by decide +kernel
private theorem blk_2_16 : checkBlock10 50770 exc10_2_1 23597 256 = true := by decide +kernel
private theorem blk_2_17 : checkBlock10 50770 exc10_2_1 23853 256 = true := by decide +kernel
private theorem blk_2_18 : checkBlock10 50770 exc10_2_1 24109 256 = true := by decide +kernel
private theorem blk_2_19 : checkBlock10 50770 exc10_2_1 24365 256 = true := by decide +kernel
private theorem blk_2_20 : checkBlock10 50770 exc10_2_1 24621 256 = true := by decide +kernel
private theorem blk_2_21 : checkBlock10 50770 exc10_2_1 24877 256 = true := by decide +kernel
private theorem blk_2_22 : checkBlock10 50770 exc10_2_1 25133 256 = true := by decide +kernel
private theorem blk_2_23 : checkBlock10 50770 exc10_2_1 25389 256 = true := by decide +kernel
private theorem blk_2_24 : checkBlock10 50770 exc10_2_1 25645 256 = true := by decide +kernel
private theorem blk_2_25 : checkBlock10 50770 exc10_2_1 25901 256 = true := by decide +kernel
private theorem blk_2_26 : checkBlock10 50770 exc10_2_1 26157 256 = true := by decide +kernel
private theorem blk_2_27 : checkBlock10 50770 exc10_2_1 26413 256 = true := by decide +kernel
private theorem blk_2_28 : checkBlock10 50770 exc10_2_1 26669 256 = true := by decide +kernel
private theorem blk_2_29 : checkBlock10 50770 exc10_2_1 26925 256 = true := by decide +kernel
private theorem blk_2_30 : checkBlock10 50770 exc10_2_1 27181 256 = true := by decide +kernel
private theorem blk_2_31 : checkBlock10 50770 exc10_2_1 27437 256 = true := by decide +kernel
private theorem blk_2_32 : checkBlock10 50770 exc10_2_2 27693 256 = true := by decide +kernel
private theorem blk_2_33 : checkBlock10 50770 exc10_2_2 27949 256 = true := by decide +kernel
private theorem blk_2_34 : checkBlock10 50770 exc10_2_2 28205 256 = true := by decide +kernel
private theorem blk_2_35 : checkBlock10 50770 exc10_2_2 28461 256 = true := by decide +kernel
private theorem blk_2_36 : checkBlock10 50770 exc10_2_2 28717 256 = true := by decide +kernel
private theorem blk_2_37 : checkBlock10 50770 exc10_2_2 28973 256 = true := by decide +kernel
private theorem blk_2_38 : checkBlock10 50770 exc10_2_2 29229 256 = true := by decide +kernel
private theorem blk_2_39 : checkBlock10 50770 exc10_2_2 29485 256 = true := by decide +kernel
private theorem blk_2_40 : checkBlock10 50770 exc10_2_2 29741 256 = true := by decide +kernel
private theorem blk_2_41 : checkBlock10 50770 exc10_2_2 29997 256 = true := by decide +kernel
private theorem blk_2_42 : checkBlock10 50770 exc10_2_2 30253 256 = true := by decide +kernel
private theorem blk_2_43 : checkBlock10 50770 exc10_2_2 30509 256 = true := by decide +kernel
private theorem blk_2_44 : checkBlock10 50770 exc10_2_2 30765 256 = true := by decide +kernel
private theorem blk_2_45 : checkBlock10 50770 exc10_2_2 31021 256 = true := by decide +kernel
private theorem blk_2_46 : checkBlock10 50770 exc10_2_2 31277 256 = true := by decide +kernel
private theorem blk_2_47 : checkBlock10 50770 exc10_2_2 31533 256 = true := by decide +kernel
private theorem blk_2_48 : checkBlock10 50770 exc10_2_3 31789 256 = true := by decide +kernel
private theorem blk_2_49 : checkBlock10 50770 exc10_2_3 32045 256 = true := by decide +kernel
private theorem blk_2_50 : checkBlock10 50770 exc10_2_3 32301 256 = true := by decide +kernel
private theorem blk_2_51 : checkBlock10 50770 exc10_2_3 32557 256 = true := by decide +kernel
private theorem blk_2_52 : checkBlock10 50770 exc10_2_3 32813 256 = true := by decide +kernel
private theorem blk_2_53 : checkBlock10 50770 exc10_2_3 33069 256 = true := by decide +kernel
private theorem blk_2_54 : checkBlock10 50770 exc10_2_3 33325 256 = true := by decide +kernel
private theorem blk_2_55 : checkBlock10 50770 exc10_2_3 33581 256 = true := by decide +kernel
private theorem blk_2_56 : checkBlock10 50770 exc10_2_3 33837 256 = true := by decide +kernel
private theorem blk_2_57 : checkBlock10 50770 exc10_2_3 34093 256 = true := by decide +kernel
private theorem blk_2_58 : checkBlock10 50770 exc10_2_3 34349 256 = true := by decide +kernel
private theorem blk_2_59 : checkBlock10 50770 exc10_2_3 34605 256 = true := by decide +kernel
private theorem blk_2_60 : checkBlock10 50770 exc10_2_3 34861 256 = true := by decide +kernel
private theorem blk_2_61 : checkBlock10 50770 exc10_2_3 35117 256 = true := by decide +kernel
private theorem blk_2_62 : checkBlock10 50770 exc10_2_3 35373 256 = true := by decide +kernel
private theorem blk_2_63 : checkBlock10 50770 exc10_2_3 35629 256 = true := by decide +kernel
private theorem blk_2_64 : checkBlock10 50770 exc10_2_4 35885 256 = true := by decide +kernel
private theorem blk_2_65 : checkBlock10 50770 exc10_2_4 36141 256 = true := by decide +kernel
private theorem blk_2_66 : checkBlock10 50770 exc10_2_4 36397 256 = true := by decide +kernel
private theorem blk_2_67 : checkBlock10 50770 exc10_2_4 36653 256 = true := by decide +kernel
private theorem blk_2_68 : checkBlock10 50770 exc10_2_4 36909 256 = true := by decide +kernel
private theorem blk_2_69 : checkBlock10 50770 exc10_2_4 37165 256 = true := by decide +kernel
private theorem blk_2_70 : checkBlock10 50770 exc10_2_4 37421 256 = true := by decide +kernel
private theorem blk_2_71 : checkBlock10 50770 exc10_2_4 37677 256 = true := by decide +kernel
private theorem blk_2_72 : checkBlock10 50770 exc10_2_4 37933 256 = true := by decide +kernel
private theorem blk_2_73 : checkBlock10 50770 exc10_2_4 38189 256 = true := by decide +kernel
private theorem blk_2_74 : checkBlock10 50770 exc10_2_4 38445 256 = true := by decide +kernel
private theorem blk_2_75 : checkBlock10 50770 exc10_2_4 38701 256 = true := by decide +kernel
private theorem blk_2_76 : checkBlock10 50770 exc10_2_4 38957 256 = true := by decide +kernel
private theorem blk_2_77 : checkBlock10 50770 exc10_2_4 39213 256 = true := by decide +kernel
private theorem blk_2_78 : checkBlock10 50770 exc10_2_4 39469 256 = true := by decide +kernel
private theorem blk_2_79 : checkBlock10 50770 exc10_2_4 39725 256 = true := by decide +kernel
private theorem blk_2_80 : checkBlock10 50770 exc10_2_5 39981 256 = true := by decide +kernel
private theorem blk_2_81 : checkBlock10 50770 exc10_2_5 40237 256 = true := by decide +kernel
private theorem blk_2_82 : checkBlock10 50770 exc10_2_5 40493 256 = true := by decide +kernel
private theorem blk_2_83 : checkBlock10 50770 exc10_2_5 40749 256 = true := by decide +kernel
private theorem blk_2_84 : checkBlock10 50770 exc10_2_5 41005 256 = true := by decide +kernel
private theorem blk_2_85 : checkBlock10 50770 exc10_2_5 41261 256 = true := by decide +kernel
private theorem blk_2_86 : checkBlock10 50770 exc10_2_5 41517 256 = true := by decide +kernel
private theorem blk_2_87 : checkBlock10 50770 exc10_2_5 41773 256 = true := by decide +kernel
private theorem blk_2_88 : checkBlock10 50770 exc10_2_5 42029 256 = true := by decide +kernel
private theorem blk_2_89 : checkBlock10 50770 exc10_2_5 42285 256 = true := by decide +kernel
private theorem blk_2_90 : checkBlock10 50770 exc10_2_5 42541 256 = true := by decide +kernel
private theorem blk_2_91 : checkBlock10 50770 exc10_2_5 42797 256 = true := by decide +kernel
private theorem blk_2_92 : checkBlock10 50770 exc10_2_5 43053 256 = true := by decide +kernel
private theorem blk_2_93 : checkBlock10 50770 exc10_2_5 43309 256 = true := by decide +kernel
private theorem blk_2_94 : checkBlock10 50770 exc10_2_5 43565 256 = true := by decide +kernel
private theorem blk_2_95 : checkBlock10 50770 exc10_2_5 43821 256 = true := by decide +kernel
private theorem blk_2_96 : checkBlock10 50770 exc10_2_6 44077 256 = true := by decide +kernel
private theorem blk_2_97 : checkBlock10 50770 exc10_2_6 44333 256 = true := by decide +kernel
private theorem blk_2_98 : checkBlock10 50770 exc10_2_6 44589 256 = true := by decide +kernel
private theorem blk_2_99 : checkBlock10 50770 exc10_2_6 44845 256 = true := by decide +kernel
private theorem blk_2_100 : checkBlock10 50770 exc10_2_6 45101 256 = true := by decide +kernel
private theorem blk_2_101 : checkBlock10 50770 exc10_2_6 45357 256 = true := by decide +kernel
private theorem blk_2_102 : checkBlock10 50770 exc10_2_6 45613 256 = true := by decide +kernel
private theorem blk_2_103 : checkBlock10 50770 exc10_2_6 45869 256 = true := by decide +kernel
private theorem blk_2_104 : checkBlock10 50770 exc10_2_6 46125 256 = true := by decide +kernel
private theorem blk_2_105 : checkBlock10 50770 exc10_2_6 46381 256 = true := by decide +kernel
private theorem blk_2_106 : checkBlock10 50770 exc10_2_6 46637 256 = true := by decide +kernel
private theorem blk_2_107 : checkBlock10 50770 exc10_2_6 46893 256 = true := by decide +kernel
private theorem blk_2_108 : checkBlock10 50770 exc10_2_6 47149 256 = true := by decide +kernel
private theorem blk_2_109 : checkBlock10 50770 exc10_2_6 47405 256 = true := by decide +kernel
private theorem blk_2_110 : checkBlock10 50770 exc10_2_6 47661 256 = true := by decide +kernel
private theorem blk_2_111 : checkBlock10 50770 exc10_2_6 47917 256 = true := by decide +kernel
private theorem blk_2_112 : checkBlock10 50770 exc10_2_7 48173 256 = true := by decide +kernel
private theorem blk_2_113 : checkBlock10 50770 exc10_2_7 48429 256 = true := by decide +kernel
private theorem blk_2_114 : checkBlock10 50770 exc10_2_7 48685 256 = true := by decide +kernel
private theorem blk_2_115 : checkBlock10 50770 exc10_2_7 48941 256 = true := by decide +kernel
private theorem blk_2_116 : checkBlock10 50770 exc10_2_7 49197 256 = true := by decide +kernel
private theorem blk_2_117 : checkBlock10 50770 exc10_2_7 49453 256 = true := by decide +kernel
private theorem blk_2_118 : checkBlock10 50770 exc10_2_7 49709 256 = true := by decide +kernel
private theorem blk_2_119 : checkBlock10 50770 exc10_2_7 49965 256 = true := by decide +kernel
private theorem blk_2_120 : checkBlock10 50770 exc10_2_7 50221 256 = true := by decide +kernel
private theorem blk_2_121 : checkBlock10 50770 exc10_2_7 50477 256 = true := by decide +kernel
private theorem blk_2_122 : checkBlock10 50770 exc10_2_7 50733 256 = true := by decide +kernel
private theorem blk_2_123 : checkBlock10 50770 exc10_2_7 50989 256 = true := by decide +kernel
private theorem blk_2_124 : checkBlock10 50770 exc10_2_7 51245 256 = true := by decide +kernel
private theorem blk_2_125 : checkBlock10 50770 exc10_2_7 51501 256 = true := by decide +kernel
private theorem blk_2_126 : checkBlock10 50770 exc10_2_7 51757 256 = true := by decide +kernel
private theorem blk_2_127 : checkBlock10 50770 exc10_2_7 52013 256 = true := by decide +kernel
private theorem blk_2_128 : checkBlock10 50770 exc10_2_8 52269 256 = true := by decide +kernel
private theorem blk_2_129 : checkBlock10 50770 exc10_2_8 52525 256 = true := by decide +kernel
private theorem blk_2_130 : checkBlock10 50770 exc10_2_8 52781 256 = true := by decide +kernel
private theorem blk_2_131 : checkBlock10 50770 exc10_2_8 53037 256 = true := by decide +kernel
private theorem blk_2_132 : checkBlock10 50770 exc10_2_8 53293 256 = true := by decide +kernel
private theorem blk_2_133 : checkBlock10 50770 exc10_2_8 53549 256 = true := by decide +kernel
private theorem blk_2_134 : checkBlock10 50770 exc10_2_8 53805 256 = true := by decide +kernel
private theorem blk_2_135 : checkBlock10 50770 exc10_2_8 54061 256 = true := by decide +kernel
private theorem blk_2_136 : checkBlock10 50770 exc10_2_8 54317 256 = true := by decide +kernel
private theorem blk_2_137 : checkBlock10 50770 exc10_2_8 54573 256 = true := by decide +kernel
private theorem blk_2_138 : checkBlock10 50770 exc10_2_8 54829 256 = true := by decide +kernel
private theorem blk_2_139 : checkBlock10 50770 exc10_2_8 55085 256 = true := by decide +kernel
private theorem blk_2_140 : checkBlock10 50770 exc10_2_8 55341 256 = true := by decide +kernel
private theorem blk_2_141 : checkBlock10 50770 exc10_2_8 55597 256 = true := by decide +kernel
private theorem blk_2_142 : checkBlock10 50770 exc10_2_8 55853 256 = true := by decide +kernel
private theorem blk_2_143 : checkBlock10 50770 exc10_2_8 56109 256 = true := by decide +kernel
private theorem blk_2_144 : checkBlock10 50770 exc10_2_9 56365 256 = true := by decide +kernel
private theorem blk_2_145 : checkBlock10 50770 exc10_2_9 56621 256 = true := by decide +kernel
private theorem blk_2_146 : checkBlock10 50770 exc10_2_9 56877 256 = true := by decide +kernel
private theorem blk_2_147 : checkBlock10 50770 exc10_2_9 57133 256 = true := by decide +kernel
private theorem blk_2_148 : checkBlock10 50770 exc10_2_9 57389 256 = true := by decide +kernel
private theorem blk_2_149 : checkBlock10 50770 exc10_2_9 57645 256 = true := by decide +kernel
private theorem blk_2_150 : checkBlock10 50770 exc10_2_9 57901 256 = true := by decide +kernel
private theorem blk_2_151 : checkBlock10 50770 exc10_2_9 58157 256 = true := by decide +kernel
private theorem blk_2_152 : checkBlock10 50770 exc10_2_9 58413 256 = true := by decide +kernel
private theorem blk_2_153 : checkBlock10 50770 exc10_2_9 58669 256 = true := by decide +kernel
private theorem blk_2_154 : checkBlock10 50770 exc10_2_9 58925 256 = true := by decide +kernel
private theorem grp_2_0 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_0 (19501 + 256 * r) 256 = true := by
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
private theorem filt15_2_0 : exc10_2_0.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_0_9 : exListOk 50 2 9 exc10_2_0 = true := by decide +kernel
private theorem low_2_0_10 : exListOk 50 2 10 exc10_2_0 = true := by decide +kernel
private theorem low_2_0_11 : exListOk 50 2 11 exc10_2_0 = true := by decide +kernel
private theorem low_2_0_12 : exListOk 50 2 12 exc10_2_0 = true := by decide +kernel
private theorem low_2_0_13 : exListOk 50 2 13 exc10_2_0 = true := by decide +kernel
private theorem grp_2_1 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_1 (23597 + 256 * r) 256 = true := by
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
private theorem filt15_2_1 : exc10_2_1.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_1_9 : exListOk 50 2 9 exc10_2_1 = true := by decide +kernel
private theorem low_2_1_10 : exListOk 50 2 10 exc10_2_1 = true := by decide +kernel
private theorem low_2_1_11 : exListOk 50 2 11 exc10_2_1 = true := by decide +kernel
private theorem low_2_1_12 : exListOk 50 2 12 exc10_2_1 = true := by decide +kernel
private theorem low_2_1_13 : exListOk 50 2 13 exc10_2_1 = true := by decide +kernel
private theorem grp_2_2 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_2 (27693 + 256 * r) 256 = true := by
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
private theorem filt15_2_2 : exc10_2_2.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_2_9 : exListOk 50 2 9 exc10_2_2 = true := by decide +kernel
private theorem low_2_2_10 : exListOk 50 2 10 exc10_2_2 = true := by decide +kernel
private theorem low_2_2_11 : exListOk 50 2 11 exc10_2_2 = true := by decide +kernel
private theorem low_2_2_12 : exListOk 50 2 12 exc10_2_2 = true := by decide +kernel
private theorem low_2_2_13 : exListOk 50 2 13 exc10_2_2 = true := by decide +kernel
private theorem grp_2_3 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_3 (31789 + 256 * r) 256 = true := by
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
private theorem filt15_2_3 : exc10_2_3.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_3_9 : exListOk 50 2 9 exc10_2_3 = true := by decide +kernel
private theorem low_2_3_10 : exListOk 50 2 10 exc10_2_3 = true := by decide +kernel
private theorem low_2_3_11 : exListOk 50 2 11 exc10_2_3 = true := by decide +kernel
private theorem low_2_3_12 : exListOk 50 2 12 exc10_2_3 = true := by decide +kernel
private theorem low_2_3_13 : exListOk 50 2 13 exc10_2_3 = true := by decide +kernel
private theorem grp_2_4 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_4 (35885 + 256 * r) 256 = true := by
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
private theorem filt15_2_4 : exc10_2_4.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_4_9 : exListOk 50 2 9 exc10_2_4 = true := by decide +kernel
private theorem low_2_4_10 : exListOk 50 2 10 exc10_2_4 = true := by decide +kernel
private theorem low_2_4_11 : exListOk 50 2 11 exc10_2_4 = true := by decide +kernel
private theorem low_2_4_12 : exListOk 50 2 12 exc10_2_4 = true := by decide +kernel
private theorem low_2_4_13 : exListOk 50 2 13 exc10_2_4 = true := by decide +kernel
private theorem grp_2_5 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_5 (39981 + 256 * r) 256 = true := by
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
private theorem filt15_2_5 : exc10_2_5.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_5_9 : exListOk 50 2 9 exc10_2_5 = true := by decide +kernel
private theorem low_2_5_10 : exListOk 50 2 10 exc10_2_5 = true := by decide +kernel
private theorem low_2_5_11 : exListOk 50 2 11 exc10_2_5 = true := by decide +kernel
private theorem low_2_5_12 : exListOk 50 2 12 exc10_2_5 = true := by decide +kernel
private theorem low_2_5_13 : exListOk 50 2 13 exc10_2_5 = true := by decide +kernel
private theorem grp_2_6 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_6 (44077 + 256 * r) 256 = true := by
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
private theorem filt15_2_6 : exc10_2_6.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_6_9 : exListOk 50 2 9 exc10_2_6 = true := by decide +kernel
private theorem low_2_6_10 : exListOk 50 2 10 exc10_2_6 = true := by decide +kernel
private theorem low_2_6_11 : exListOk 50 2 11 exc10_2_6 = true := by decide +kernel
private theorem low_2_6_12 : exListOk 50 2 12 exc10_2_6 = true := by decide +kernel
private theorem low_2_6_13 : exListOk 50 2 13 exc10_2_6 = true := by decide +kernel
private theorem grp_2_7 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_7 (48173 + 256 * r) 256 = true := by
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
private theorem filt15_2_7 : exc10_2_7.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_7_9 : exListOk 50 2 9 exc10_2_7 = true := by decide +kernel
private theorem low_2_7_10 : exListOk 50 2 10 exc10_2_7 = true := by decide +kernel
private theorem low_2_7_11 : exListOk 50 2 11 exc10_2_7 = true := by decide +kernel
private theorem low_2_7_12 : exListOk 50 2 12 exc10_2_7 = true := by decide +kernel
private theorem low_2_7_13 : exListOk 50 2 13 exc10_2_7 = true := by decide +kernel
private theorem grp_2_8 (r : ℕ) (hr : r < 16) : checkBlock10 50770 exc10_2_8 (52269 + 256 * r) 256 = true := by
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
private theorem filt15_2_8 : exc10_2_8.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_8_9 : exListOk 50 2 9 exc10_2_8 = true := by decide +kernel
private theorem low_2_8_10 : exListOk 50 2 10 exc10_2_8 = true := by decide +kernel
private theorem low_2_8_11 : exListOk 50 2 11 exc10_2_8 = true := by decide +kernel
private theorem low_2_8_12 : exListOk 50 2 12 exc10_2_8 = true := by decide +kernel
private theorem low_2_8_13 : exListOk 50 2 13 exc10_2_8 = true := by decide +kernel
private theorem grp_2_9 (r : ℕ) (hr : r < 11) : checkBlock10 50770 exc10_2_9 (56365 + 256 * r) 256 = true := by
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
private theorem filt15_2_9 : exc10_2_9.all (fun w => memList w exc15_2 || hasTwo 15 ((8730973 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_2_9_9 : exListOk 50 2 9 exc10_2_9 = true := by decide +kernel
private theorem low_2_9_10 : exListOk 50 2 10 exc10_2_9 = true := by decide +kernel
private theorem low_2_9_11 : exListOk 50 2 11 exc10_2_9 = true := by decide +kernel
private theorem low_2_9_12 : exListOk 50 2 12 exc10_2_9 = true := by decide +kernel
private theorem low_2_9_13 : exListOk 50 2 13 exc10_2_9 = true := by decide +kernel
private theorem filt20_2 : exc15_2.all (fun w => memList w exc20_2 || hasTwo 20 ((941409928 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt25_2 : exc20_2.all (fun w => hasTwo 25 ((293831299612 * w) % 3 ^ 25)) = true := by decide +kernel
private theorem mid_2_14 : exListOk 50 2 14 exc15_2 = true := by decide +kernel
private theorem mid_2_15 : exListOk 50 2 15 exc15_2 = true := by decide +kernel
private theorem mid_2_16 : exListOk 50 2 16 exc15_2 = true := by decide +kernel
private theorem mid_2_17 : exListOk 50 2 17 exc15_2 = true := by decide +kernel
private theorem mid_2_18 : exListOk 50 2 18 exc15_2 = true := by decide +kernel
private theorem hi_2_19 : exListOk 55 2 19 exc20_2 = true := by decide +kernel
private theorem hi_2_20 : exListOk 55 2 20 exc20_2 = true := by decide +kernel
private theorem hi_2_21 : exListOk 55 2 21 exc20_2 = true := by decide +kernel
private theorem hi_2_22 : exListOk 55 2 22 exc20_2 = true := by decide +kernel
private theorem hi_2_23 : exListOk 55 2 23 exc20_2 = true := by decide +kernel
private theorem solve_exc15_2 (v w : ℕ) (hv14 : 14 ≤ v) (hexc15 : w ∈ exc15_2) (hlt : w < 2 ^ 16) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  by_cases hv19 : 19 ≤ v
  · have hf20 := List.all_eq_true.mp filt20_2 w hexc15
    simp only [Bool.or_eq_true] at hf20
    rcases hf20 with hm20 | h20
    · have hexc20 : w ∈ exc20_2 := memList_sound w exc20_2 hm20
      by_cases hv24 : 24 ≤ v
      · have h25 := List.all_eq_true.mp filt25_2 w hexc20
        obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ h25
        exact valDigit2_25 v w i hv24 hi hd
      · have hvlt : v < 24 := by omega
        interval_cases v
        · exact exListOk_sound 55 2 19 exc20_2 hi_2_19 w hexc20 hlt
        · exact exListOk_sound 55 2 20 exc20_2 hi_2_20 w hexc20 hlt
        · exact exListOk_sound 55 2 21 exc20_2 hi_2_21 w hexc20 hlt
        · exact exListOk_sound 55 2 22 exc20_2 hi_2_22 w hexc20 hlt
        · exact exListOk_sound 55 2 23 exc20_2 hi_2_23 w hexc20 hlt
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
      exact valDigit2_20 v w i hv19 hi hd
  · have hvlt : v < 19 := by omega
    interval_cases v
    · exact exListOk_sound 50 2 14 exc15_2 mid_2_14 w hexc15 hlt
    · exact exListOk_sound 50 2 15 exc15_2 mid_2_15 w hexc15 hlt
    · exact exListOk_sound 50 2 16 exc15_2 mid_2_16 w hexc15 hlt
    · exact exListOk_sound 50 2 17 exc15_2 mid_2_17 w hexc15 hlt
    · exact exListOk_sound 50 2 18 exc15_2 mid_2_18 w hexc15 hlt
private theorem solve_2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 19500 < w) (hhi : w ≤ 59000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 19501) / 256
  have hb : b < 155 := by dsimp only [b]; omega
  have hlt : w < 2 ^ 16 := by omega
  have hq : b / 16 < 10 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_0 (19501 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_0 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_0 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_0 low_2_0_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_0 low_2_0_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_0 low_2_0_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_0 low_2_0_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_0 low_2_0_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_1 (23597 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_1 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_1 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_1 low_2_1_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_1 low_2_1_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_1 low_2_1_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_1 low_2_1_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_1 low_2_1_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_2 (27693 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_2 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_2 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_2 low_2_2_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_2 low_2_2_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_2 low_2_2_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_2 low_2_2_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_2 low_2_2_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_3 (31789 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_3 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_3 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_3 low_2_3_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_3 low_2_3_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_3 low_2_3_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_3 low_2_3_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_3 low_2_3_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_4 (35885 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_4 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_4 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_4 low_2_4_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_4 low_2_4_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_4 low_2_4_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_4 low_2_4_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_4 low_2_4_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_5 (39981 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_5 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_5 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_5 low_2_5_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_5 low_2_5_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_5 low_2_5_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_5 low_2_5_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_5 low_2_5_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_6 (44077 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_6 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_6 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_6 low_2_6_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_6 low_2_6_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_6 low_2_6_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_6 low_2_6_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_6 low_2_6_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_7 (48173 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_7 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_7 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_7 low_2_7_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_7 low_2_7_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_7 low_2_7_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_7 low_2_7_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_7 low_2_7_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_8 (52269 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_8 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_8 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_8 low_2_8_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_8 low_2_8_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_8 low_2_8_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_8 low_2_8_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_8 low_2_8_13 w hexc10 hlt
  · have hr : r < 11 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 50770 exc10_2_9 (56365 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_2_9 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit2_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_2_9 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_2 v w hv14 (memList_sound w exc15_2 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit2_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 50 2 9 exc10_2_9 low_2_9_9 w hexc10 hlt
        · exact exListOk_sound 50 2 10 exc10_2_9 low_2_9_10 w hexc10 hlt
        · exact exListOk_sound 50 2 11 exc10_2_9 low_2_9_11 w hexc10 hlt
        · exact exListOk_sound 50 2 12 exc10_2_9 low_2_9_12 w hexc10 hlt
        · exact exListOk_sound 50 2 13 exc10_2_9 low_2_9_13 w hexc10 hlt
private def exc10_8_0 : List ℕ := [19534, 19639, 19747, 19948, 20206, 20242, 20317, 20395, 20569, 20677, 20728, 21055, 21124, 21136, 21178, 21316, 21538, 21583, 21721, 21775, 21997, 22135, 22297, 22429, 22504, 22582, 22693, 22726, 23152, 23260, 23323, 23365, 23485, 23512]
private def exc10_8_1 : List ℕ := [23638, 23770, 23881, 23968, 24121, 24184, 24295, 24346, 24565, 24700, 24718, 24742, 24961, 25012, 25309, 25339, 25426, 25447, 25561, 25822, 25906, 25942, 26095, 26155, 26308, 26428, 26614, 26767, 26803, 26824, 26878, 27010, 27238, 27283, 27289, 27496, 27532, 27685]
private def exc10_8_2 : List ℕ := [27697, 27991, 28129, 28144, 28282, 28426, 28477, 28738, 28873, 28990, 29065, 29287, 29470, 29557, 29668, 29821, 29884, 29953, 30046, 30115, 30178, 30331, 30442, 30529, 30712, 30934, 31009, 31126, 31261, 31522, 31573, 31717]
private def exc10_8_3 : List ℕ := [31855, 31870, 32008, 32302, 32314, 32467, 32503, 32710, 32716, 32761, 32989, 33121, 33175, 33196, 33232, 33385, 33571, 33691, 33844, 33904, 34057, 34093, 34177, 34438, 34552, 34573, 34660, 34690, 34987, 35038, 35257, 35281, 35299, 35434, 35653, 35704, 35815, 35878]
private def exc10_8_4 : List ℕ := [36031, 36118, 36229, 36361, 36487, 36514, 36634, 36676, 36739, 36847, 37273, 37306, 37417, 37495, 37570, 37702, 37864, 38002, 38224, 38278, 38416, 38461, 38683, 38821, 38863, 38875, 38944, 39271, 39322, 39430, 39604, 39682, 39757, 39793]
private def exc10_8_5 : List ℕ := [40051, 40252, 40360, 40465, 40738, 40807, 40870, 40981, 40999, 41131, 41134, 41221, 41404, 41818, 41842, 42061, 42112, 42187, 42214, 42265, 42376, 42409, 42439, 42508, 42547, 42922, 42994, 43006, 43048, 43195, 43402, 43408, 43453, 43564, 43867, 43924, 43978]
private def exc10_8_6 : List ℕ := [44110, 44263, 44383, 44425, 44563, 44596, 44644, 44785, 45022, 45130, 45244, 45382, 45505, 45751, 45838, 45973, 45991, 46165, 46234, 46507, 46570, 46612, 46693, 46831, 46921, 47053, 47179, 47215, 47368, 47431, 47542, 47692, 47812, 47965, 48109]
private def exc10_8_7 : List ℕ := [48208, 48556, 48622, 48673, 48694, 48748, 48880, 48970, 49069, 49108, 49153, 49402, 49555, 49567, 49636, 49810, 49861, 49963, 50014, 50125, 50257, 50296, 50485, 50671, 50743, 50944, 51157, 51205, 51538, 51673, 51691, 51823, 51934, 51985]
private def exc10_8_8 : List ℕ := [52312, 52393, 52399, 52534, 52753, 52795, 52804, 52879, 52915, 53068, 53131, 53200, 53254, 53392, 53587, 53614, 53740, 53776, 53983, 54256, 54373, 54580, 54670, 54769, 54802, 54964, 55102, 55117, 55255, 55336, 55441, 55561, 55714, 55957, 55963, 56044, 56197]
private def exc10_8_9 : List ℕ := [56371, 56422, 56443, 56530, 56818, 56857, 56926, 57151, 57304, 57385, 57523, 57685, 57907, 58099, 58231, 58234, 58384, 58495, 58504, 58546, 58900, 58954]
private def exc15_8 : List ℕ := [19747, 20677, 21997, 23260, 23365, 23770, 24346, 24565, 25822, 25906, 26155, 27283, 27685, 27697, 28477, 28738, 30529, 31870, 32761, 32989, 33175, 34552, 34987, 35434, 36118, 36514, 36634, 38224, 38461, 40465, 40807, 40981, 40999, 41818, 42112, 43006, 43453, 45022, 45244, 45505, 46165, 51157, 51823, 52534, 53068, 53614, 55102, 56443, 56530, 58099, 58234, 58546]
private def exc20_8 : List ℕ := [21997, 24346, 38224, 42112, 45244, 55102, 58234, 58546]
private def exc25_8 : List ℕ := [58234]
private theorem blk_8_0 : checkBlock10 1585 exc10_8_0 19501 256 = true := by decide +kernel
private theorem blk_8_1 : checkBlock10 1585 exc10_8_0 19757 256 = true := by decide +kernel
private theorem blk_8_2 : checkBlock10 1585 exc10_8_0 20013 256 = true := by decide +kernel
private theorem blk_8_3 : checkBlock10 1585 exc10_8_0 20269 256 = true := by decide +kernel
private theorem blk_8_4 : checkBlock10 1585 exc10_8_0 20525 256 = true := by decide +kernel
private theorem blk_8_5 : checkBlock10 1585 exc10_8_0 20781 256 = true := by decide +kernel
private theorem blk_8_6 : checkBlock10 1585 exc10_8_0 21037 256 = true := by decide +kernel
private theorem blk_8_7 : checkBlock10 1585 exc10_8_0 21293 256 = true := by decide +kernel
private theorem blk_8_8 : checkBlock10 1585 exc10_8_0 21549 256 = true := by decide +kernel
private theorem blk_8_9 : checkBlock10 1585 exc10_8_0 21805 256 = true := by decide +kernel
private theorem blk_8_10 : checkBlock10 1585 exc10_8_0 22061 256 = true := by decide +kernel
private theorem blk_8_11 : checkBlock10 1585 exc10_8_0 22317 256 = true := by decide +kernel
private theorem blk_8_12 : checkBlock10 1585 exc10_8_0 22573 256 = true := by decide +kernel
private theorem blk_8_13 : checkBlock10 1585 exc10_8_0 22829 256 = true := by decide +kernel
private theorem blk_8_14 : checkBlock10 1585 exc10_8_0 23085 256 = true := by decide +kernel
private theorem blk_8_15 : checkBlock10 1585 exc10_8_0 23341 256 = true := by decide +kernel
private theorem blk_8_16 : checkBlock10 1585 exc10_8_1 23597 256 = true := by decide +kernel
private theorem blk_8_17 : checkBlock10 1585 exc10_8_1 23853 256 = true := by decide +kernel
private theorem blk_8_18 : checkBlock10 1585 exc10_8_1 24109 256 = true := by decide +kernel
private theorem blk_8_19 : checkBlock10 1585 exc10_8_1 24365 256 = true := by decide +kernel
private theorem blk_8_20 : checkBlock10 1585 exc10_8_1 24621 256 = true := by decide +kernel
private theorem blk_8_21 : checkBlock10 1585 exc10_8_1 24877 256 = true := by decide +kernel
private theorem blk_8_22 : checkBlock10 1585 exc10_8_1 25133 256 = true := by decide +kernel
private theorem blk_8_23 : checkBlock10 1585 exc10_8_1 25389 256 = true := by decide +kernel
private theorem blk_8_24 : checkBlock10 1585 exc10_8_1 25645 256 = true := by decide +kernel
private theorem blk_8_25 : checkBlock10 1585 exc10_8_1 25901 256 = true := by decide +kernel
private theorem blk_8_26 : checkBlock10 1585 exc10_8_1 26157 256 = true := by decide +kernel
private theorem blk_8_27 : checkBlock10 1585 exc10_8_1 26413 256 = true := by decide +kernel
private theorem blk_8_28 : checkBlock10 1585 exc10_8_1 26669 256 = true := by decide +kernel
private theorem blk_8_29 : checkBlock10 1585 exc10_8_1 26925 256 = true := by decide +kernel
private theorem blk_8_30 : checkBlock10 1585 exc10_8_1 27181 256 = true := by decide +kernel
private theorem blk_8_31 : checkBlock10 1585 exc10_8_1 27437 256 = true := by decide +kernel
private theorem blk_8_32 : checkBlock10 1585 exc10_8_2 27693 256 = true := by decide +kernel
private theorem blk_8_33 : checkBlock10 1585 exc10_8_2 27949 256 = true := by decide +kernel
private theorem blk_8_34 : checkBlock10 1585 exc10_8_2 28205 256 = true := by decide +kernel
private theorem blk_8_35 : checkBlock10 1585 exc10_8_2 28461 256 = true := by decide +kernel
private theorem blk_8_36 : checkBlock10 1585 exc10_8_2 28717 256 = true := by decide +kernel
private theorem blk_8_37 : checkBlock10 1585 exc10_8_2 28973 256 = true := by decide +kernel
private theorem blk_8_38 : checkBlock10 1585 exc10_8_2 29229 256 = true := by decide +kernel
private theorem blk_8_39 : checkBlock10 1585 exc10_8_2 29485 256 = true := by decide +kernel
private theorem blk_8_40 : checkBlock10 1585 exc10_8_2 29741 256 = true := by decide +kernel
private theorem blk_8_41 : checkBlock10 1585 exc10_8_2 29997 256 = true := by decide +kernel
private theorem blk_8_42 : checkBlock10 1585 exc10_8_2 30253 256 = true := by decide +kernel
private theorem blk_8_43 : checkBlock10 1585 exc10_8_2 30509 256 = true := by decide +kernel
private theorem blk_8_44 : checkBlock10 1585 exc10_8_2 30765 256 = true := by decide +kernel
private theorem blk_8_45 : checkBlock10 1585 exc10_8_2 31021 256 = true := by decide +kernel
private theorem blk_8_46 : checkBlock10 1585 exc10_8_2 31277 256 = true := by decide +kernel
private theorem blk_8_47 : checkBlock10 1585 exc10_8_2 31533 256 = true := by decide +kernel
private theorem blk_8_48 : checkBlock10 1585 exc10_8_3 31789 256 = true := by decide +kernel
private theorem blk_8_49 : checkBlock10 1585 exc10_8_3 32045 256 = true := by decide +kernel
private theorem blk_8_50 : checkBlock10 1585 exc10_8_3 32301 256 = true := by decide +kernel
private theorem blk_8_51 : checkBlock10 1585 exc10_8_3 32557 256 = true := by decide +kernel
private theorem blk_8_52 : checkBlock10 1585 exc10_8_3 32813 256 = true := by decide +kernel
private theorem blk_8_53 : checkBlock10 1585 exc10_8_3 33069 256 = true := by decide +kernel
private theorem blk_8_54 : checkBlock10 1585 exc10_8_3 33325 256 = true := by decide +kernel
private theorem blk_8_55 : checkBlock10 1585 exc10_8_3 33581 256 = true := by decide +kernel
private theorem blk_8_56 : checkBlock10 1585 exc10_8_3 33837 256 = true := by decide +kernel
private theorem blk_8_57 : checkBlock10 1585 exc10_8_3 34093 256 = true := by decide +kernel
private theorem blk_8_58 : checkBlock10 1585 exc10_8_3 34349 256 = true := by decide +kernel
private theorem blk_8_59 : checkBlock10 1585 exc10_8_3 34605 256 = true := by decide +kernel
private theorem blk_8_60 : checkBlock10 1585 exc10_8_3 34861 256 = true := by decide +kernel
private theorem blk_8_61 : checkBlock10 1585 exc10_8_3 35117 256 = true := by decide +kernel
private theorem blk_8_62 : checkBlock10 1585 exc10_8_3 35373 256 = true := by decide +kernel
private theorem blk_8_63 : checkBlock10 1585 exc10_8_3 35629 256 = true := by decide +kernel
private theorem blk_8_64 : checkBlock10 1585 exc10_8_4 35885 256 = true := by decide +kernel
private theorem blk_8_65 : checkBlock10 1585 exc10_8_4 36141 256 = true := by decide +kernel
private theorem blk_8_66 : checkBlock10 1585 exc10_8_4 36397 256 = true := by decide +kernel
private theorem blk_8_67 : checkBlock10 1585 exc10_8_4 36653 256 = true := by decide +kernel
private theorem blk_8_68 : checkBlock10 1585 exc10_8_4 36909 256 = true := by decide +kernel
private theorem blk_8_69 : checkBlock10 1585 exc10_8_4 37165 256 = true := by decide +kernel
private theorem blk_8_70 : checkBlock10 1585 exc10_8_4 37421 256 = true := by decide +kernel
private theorem blk_8_71 : checkBlock10 1585 exc10_8_4 37677 256 = true := by decide +kernel
private theorem blk_8_72 : checkBlock10 1585 exc10_8_4 37933 256 = true := by decide +kernel
private theorem blk_8_73 : checkBlock10 1585 exc10_8_4 38189 256 = true := by decide +kernel
private theorem blk_8_74 : checkBlock10 1585 exc10_8_4 38445 256 = true := by decide +kernel
private theorem blk_8_75 : checkBlock10 1585 exc10_8_4 38701 256 = true := by decide +kernel
private theorem blk_8_76 : checkBlock10 1585 exc10_8_4 38957 256 = true := by decide +kernel
private theorem blk_8_77 : checkBlock10 1585 exc10_8_4 39213 256 = true := by decide +kernel
private theorem blk_8_78 : checkBlock10 1585 exc10_8_4 39469 256 = true := by decide +kernel
private theorem blk_8_79 : checkBlock10 1585 exc10_8_4 39725 256 = true := by decide +kernel
private theorem blk_8_80 : checkBlock10 1585 exc10_8_5 39981 256 = true := by decide +kernel
private theorem blk_8_81 : checkBlock10 1585 exc10_8_5 40237 256 = true := by decide +kernel
private theorem blk_8_82 : checkBlock10 1585 exc10_8_5 40493 256 = true := by decide +kernel
private theorem blk_8_83 : checkBlock10 1585 exc10_8_5 40749 256 = true := by decide +kernel
private theorem blk_8_84 : checkBlock10 1585 exc10_8_5 41005 256 = true := by decide +kernel
private theorem blk_8_85 : checkBlock10 1585 exc10_8_5 41261 256 = true := by decide +kernel
private theorem blk_8_86 : checkBlock10 1585 exc10_8_5 41517 256 = true := by decide +kernel
private theorem blk_8_87 : checkBlock10 1585 exc10_8_5 41773 256 = true := by decide +kernel
private theorem blk_8_88 : checkBlock10 1585 exc10_8_5 42029 256 = true := by decide +kernel
private theorem blk_8_89 : checkBlock10 1585 exc10_8_5 42285 256 = true := by decide +kernel
private theorem blk_8_90 : checkBlock10 1585 exc10_8_5 42541 256 = true := by decide +kernel
private theorem blk_8_91 : checkBlock10 1585 exc10_8_5 42797 256 = true := by decide +kernel
private theorem blk_8_92 : checkBlock10 1585 exc10_8_5 43053 256 = true := by decide +kernel
private theorem blk_8_93 : checkBlock10 1585 exc10_8_5 43309 256 = true := by decide +kernel
private theorem blk_8_94 : checkBlock10 1585 exc10_8_5 43565 256 = true := by decide +kernel
private theorem blk_8_95 : checkBlock10 1585 exc10_8_5 43821 256 = true := by decide +kernel
private theorem blk_8_96 : checkBlock10 1585 exc10_8_6 44077 256 = true := by decide +kernel
private theorem blk_8_97 : checkBlock10 1585 exc10_8_6 44333 256 = true := by decide +kernel
private theorem blk_8_98 : checkBlock10 1585 exc10_8_6 44589 256 = true := by decide +kernel
private theorem blk_8_99 : checkBlock10 1585 exc10_8_6 44845 256 = true := by decide +kernel
private theorem blk_8_100 : checkBlock10 1585 exc10_8_6 45101 256 = true := by decide +kernel
private theorem blk_8_101 : checkBlock10 1585 exc10_8_6 45357 256 = true := by decide +kernel
private theorem blk_8_102 : checkBlock10 1585 exc10_8_6 45613 256 = true := by decide +kernel
private theorem blk_8_103 : checkBlock10 1585 exc10_8_6 45869 256 = true := by decide +kernel
private theorem blk_8_104 : checkBlock10 1585 exc10_8_6 46125 256 = true := by decide +kernel
private theorem blk_8_105 : checkBlock10 1585 exc10_8_6 46381 256 = true := by decide +kernel
private theorem blk_8_106 : checkBlock10 1585 exc10_8_6 46637 256 = true := by decide +kernel
private theorem blk_8_107 : checkBlock10 1585 exc10_8_6 46893 256 = true := by decide +kernel
private theorem blk_8_108 : checkBlock10 1585 exc10_8_6 47149 256 = true := by decide +kernel
private theorem blk_8_109 : checkBlock10 1585 exc10_8_6 47405 256 = true := by decide +kernel
private theorem blk_8_110 : checkBlock10 1585 exc10_8_6 47661 256 = true := by decide +kernel
private theorem blk_8_111 : checkBlock10 1585 exc10_8_6 47917 256 = true := by decide +kernel
private theorem blk_8_112 : checkBlock10 1585 exc10_8_7 48173 256 = true := by decide +kernel
private theorem blk_8_113 : checkBlock10 1585 exc10_8_7 48429 256 = true := by decide +kernel
private theorem blk_8_114 : checkBlock10 1585 exc10_8_7 48685 256 = true := by decide +kernel
private theorem blk_8_115 : checkBlock10 1585 exc10_8_7 48941 256 = true := by decide +kernel
private theorem blk_8_116 : checkBlock10 1585 exc10_8_7 49197 256 = true := by decide +kernel
private theorem blk_8_117 : checkBlock10 1585 exc10_8_7 49453 256 = true := by decide +kernel
private theorem blk_8_118 : checkBlock10 1585 exc10_8_7 49709 256 = true := by decide +kernel
private theorem blk_8_119 : checkBlock10 1585 exc10_8_7 49965 256 = true := by decide +kernel
private theorem blk_8_120 : checkBlock10 1585 exc10_8_7 50221 256 = true := by decide +kernel
private theorem blk_8_121 : checkBlock10 1585 exc10_8_7 50477 256 = true := by decide +kernel
private theorem blk_8_122 : checkBlock10 1585 exc10_8_7 50733 256 = true := by decide +kernel
private theorem blk_8_123 : checkBlock10 1585 exc10_8_7 50989 256 = true := by decide +kernel
private theorem blk_8_124 : checkBlock10 1585 exc10_8_7 51245 256 = true := by decide +kernel
private theorem blk_8_125 : checkBlock10 1585 exc10_8_7 51501 256 = true := by decide +kernel
private theorem blk_8_126 : checkBlock10 1585 exc10_8_7 51757 256 = true := by decide +kernel
private theorem blk_8_127 : checkBlock10 1585 exc10_8_7 52013 256 = true := by decide +kernel
private theorem blk_8_128 : checkBlock10 1585 exc10_8_8 52269 256 = true := by decide +kernel
private theorem blk_8_129 : checkBlock10 1585 exc10_8_8 52525 256 = true := by decide +kernel
private theorem blk_8_130 : checkBlock10 1585 exc10_8_8 52781 256 = true := by decide +kernel
private theorem blk_8_131 : checkBlock10 1585 exc10_8_8 53037 256 = true := by decide +kernel
private theorem blk_8_132 : checkBlock10 1585 exc10_8_8 53293 256 = true := by decide +kernel
private theorem blk_8_133 : checkBlock10 1585 exc10_8_8 53549 256 = true := by decide +kernel
private theorem blk_8_134 : checkBlock10 1585 exc10_8_8 53805 256 = true := by decide +kernel
private theorem blk_8_135 : checkBlock10 1585 exc10_8_8 54061 256 = true := by decide +kernel
private theorem blk_8_136 : checkBlock10 1585 exc10_8_8 54317 256 = true := by decide +kernel
private theorem blk_8_137 : checkBlock10 1585 exc10_8_8 54573 256 = true := by decide +kernel
private theorem blk_8_138 : checkBlock10 1585 exc10_8_8 54829 256 = true := by decide +kernel
private theorem blk_8_139 : checkBlock10 1585 exc10_8_8 55085 256 = true := by decide +kernel
private theorem blk_8_140 : checkBlock10 1585 exc10_8_8 55341 256 = true := by decide +kernel
private theorem blk_8_141 : checkBlock10 1585 exc10_8_8 55597 256 = true := by decide +kernel
private theorem blk_8_142 : checkBlock10 1585 exc10_8_8 55853 256 = true := by decide +kernel
private theorem blk_8_143 : checkBlock10 1585 exc10_8_8 56109 256 = true := by decide +kernel
private theorem blk_8_144 : checkBlock10 1585 exc10_8_9 56365 256 = true := by decide +kernel
private theorem blk_8_145 : checkBlock10 1585 exc10_8_9 56621 256 = true := by decide +kernel
private theorem blk_8_146 : checkBlock10 1585 exc10_8_9 56877 256 = true := by decide +kernel
private theorem blk_8_147 : checkBlock10 1585 exc10_8_9 57133 256 = true := by decide +kernel
private theorem blk_8_148 : checkBlock10 1585 exc10_8_9 57389 256 = true := by decide +kernel
private theorem blk_8_149 : checkBlock10 1585 exc10_8_9 57645 256 = true := by decide +kernel
private theorem blk_8_150 : checkBlock10 1585 exc10_8_9 57901 256 = true := by decide +kernel
private theorem blk_8_151 : checkBlock10 1585 exc10_8_9 58157 256 = true := by decide +kernel
private theorem blk_8_152 : checkBlock10 1585 exc10_8_9 58413 256 = true := by decide +kernel
private theorem blk_8_153 : checkBlock10 1585 exc10_8_9 58669 256 = true := by decide +kernel
private theorem blk_8_154 : checkBlock10 1585 exc10_8_9 58925 256 = true := by decide +kernel
private theorem grp_8_0 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_0 (19501 + 256 * r) 256 = true := by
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
private theorem filt15_8_0 : exc10_8_0.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_0_9 : exListOk 44 8 9 exc10_8_0 = true := by decide +kernel
private theorem low_8_0_10 : exListOk 44 8 10 exc10_8_0 = true := by decide +kernel
private theorem low_8_0_11 : exListOk 44 8 11 exc10_8_0 = true := by decide +kernel
private theorem low_8_0_12 : exListOk 44 8 12 exc10_8_0 = true := by decide +kernel
private theorem low_8_0_13 : exListOk 44 8 13 exc10_8_0 = true := by decide +kernel
private theorem grp_8_1 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_1 (23597 + 256 * r) 256 = true := by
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
private theorem filt15_8_1 : exc10_8_1.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_1_9 : exListOk 44 8 9 exc10_8_1 = true := by decide +kernel
private theorem low_8_1_10 : exListOk 44 8 10 exc10_8_1 = true := by decide +kernel
private theorem low_8_1_11 : exListOk 44 8 11 exc10_8_1 = true := by decide +kernel
private theorem low_8_1_12 : exListOk 44 8 12 exc10_8_1 = true := by decide +kernel
private theorem low_8_1_13 : exListOk 44 8 13 exc10_8_1 = true := by decide +kernel
private theorem grp_8_2 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_2 (27693 + 256 * r) 256 = true := by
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
private theorem filt15_8_2 : exc10_8_2.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_2_9 : exListOk 44 8 9 exc10_8_2 = true := by decide +kernel
private theorem low_8_2_10 : exListOk 44 8 10 exc10_8_2 = true := by decide +kernel
private theorem low_8_2_11 : exListOk 44 8 11 exc10_8_2 = true := by decide +kernel
private theorem low_8_2_12 : exListOk 44 8 12 exc10_8_2 = true := by decide +kernel
private theorem low_8_2_13 : exListOk 44 8 13 exc10_8_2 = true := by decide +kernel
private theorem grp_8_3 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_3 (31789 + 256 * r) 256 = true := by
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
private theorem filt15_8_3 : exc10_8_3.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_3_9 : exListOk 44 8 9 exc10_8_3 = true := by decide +kernel
private theorem low_8_3_10 : exListOk 44 8 10 exc10_8_3 = true := by decide +kernel
private theorem low_8_3_11 : exListOk 44 8 11 exc10_8_3 = true := by decide +kernel
private theorem low_8_3_12 : exListOk 44 8 12 exc10_8_3 = true := by decide +kernel
private theorem low_8_3_13 : exListOk 44 8 13 exc10_8_3 = true := by decide +kernel
private theorem grp_8_4 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_4 (35885 + 256 * r) 256 = true := by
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
private theorem filt15_8_4 : exc10_8_4.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_4_9 : exListOk 44 8 9 exc10_8_4 = true := by decide +kernel
private theorem low_8_4_10 : exListOk 44 8 10 exc10_8_4 = true := by decide +kernel
private theorem low_8_4_11 : exListOk 44 8 11 exc10_8_4 = true := by decide +kernel
private theorem low_8_4_12 : exListOk 44 8 12 exc10_8_4 = true := by decide +kernel
private theorem low_8_4_13 : exListOk 44 8 13 exc10_8_4 = true := by decide +kernel
private theorem grp_8_5 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_5 (39981 + 256 * r) 256 = true := by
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
private theorem filt15_8_5 : exc10_8_5.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_5_9 : exListOk 44 8 9 exc10_8_5 = true := by decide +kernel
private theorem low_8_5_10 : exListOk 44 8 10 exc10_8_5 = true := by decide +kernel
private theorem low_8_5_11 : exListOk 44 8 11 exc10_8_5 = true := by decide +kernel
private theorem low_8_5_12 : exListOk 44 8 12 exc10_8_5 = true := by decide +kernel
private theorem low_8_5_13 : exListOk 44 8 13 exc10_8_5 = true := by decide +kernel
private theorem grp_8_6 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_6 (44077 + 256 * r) 256 = true := by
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
private theorem filt15_8_6 : exc10_8_6.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_6_9 : exListOk 44 8 9 exc10_8_6 = true := by decide +kernel
private theorem low_8_6_10 : exListOk 44 8 10 exc10_8_6 = true := by decide +kernel
private theorem low_8_6_11 : exListOk 44 8 11 exc10_8_6 = true := by decide +kernel
private theorem low_8_6_12 : exListOk 44 8 12 exc10_8_6 = true := by decide +kernel
private theorem low_8_6_13 : exListOk 44 8 13 exc10_8_6 = true := by decide +kernel
private theorem grp_8_7 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_7 (48173 + 256 * r) 256 = true := by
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
private theorem filt15_8_7 : exc10_8_7.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_7_9 : exListOk 44 8 9 exc10_8_7 = true := by decide +kernel
private theorem low_8_7_10 : exListOk 44 8 10 exc10_8_7 = true := by decide +kernel
private theorem low_8_7_11 : exListOk 44 8 11 exc10_8_7 = true := by decide +kernel
private theorem low_8_7_12 : exListOk 44 8 12 exc10_8_7 = true := by decide +kernel
private theorem low_8_7_13 : exListOk 44 8 13 exc10_8_7 = true := by decide +kernel
private theorem grp_8_8 (r : ℕ) (hr : r < 16) : checkBlock10 1585 exc10_8_8 (52269 + 256 * r) 256 = true := by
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
private theorem filt15_8_8 : exc10_8_8.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_8_9 : exListOk 44 8 9 exc10_8_8 = true := by decide +kernel
private theorem low_8_8_10 : exListOk 44 8 10 exc10_8_8 = true := by decide +kernel
private theorem low_8_8_11 : exListOk 44 8 11 exc10_8_8 = true := by decide +kernel
private theorem low_8_8_12 : exListOk 44 8 12 exc10_8_8 = true := by decide +kernel
private theorem low_8_8_13 : exListOk 44 8 13 exc10_8_8 = true := by decide +kernel
private theorem grp_8_9 (r : ℕ) (hr : r < 11) : checkBlock10 1585 exc10_8_9 (56365 + 256 * r) 256 = true := by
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
private theorem filt15_8_9 : exc10_8_9.all (fun w => memList w exc15_8 || hasTwo 15 ((13523806 * w) % 3 ^ 15)) = true := by decide +kernel
private theorem low_8_9_9 : exListOk 44 8 9 exc10_8_9 = true := by decide +kernel
private theorem low_8_9_10 : exListOk 44 8 10 exc10_8_9 = true := by decide +kernel
private theorem low_8_9_11 : exListOk 44 8 11 exc10_8_9 = true := by decide +kernel
private theorem low_8_9_12 : exListOk 44 8 12 exc10_8_9 = true := by decide +kernel
private theorem low_8_9_13 : exListOk 44 8 13 exc10_8_9 = true := by decide +kernel
private theorem filt20_8 : exc15_8.all (fun w => memList w exc20_8 || hasTwo 20 ((974900575 * w) % 3 ^ 20)) = true := by decide +kernel
private theorem filt25_8 : exc20_8.all (fun w => memList w exc25_8 || hasTwo 25 ((164853767422 * w) % 3 ^ 25)) = true := by decide +kernel
private theorem filt30_8 : exc25_8.all (fun w => hasTwo 30 ((187415636454325 * w) % 3 ^ 30)) = true := by decide +kernel
private theorem mid_8_14 : exListOk 48 8 14 exc15_8 = true := by decide +kernel
private theorem mid_8_15 : exListOk 48 8 15 exc15_8 = true := by decide +kernel
private theorem mid_8_16 : exListOk 48 8 16 exc15_8 = true := by decide +kernel
private theorem mid_8_17 : exListOk 48 8 17 exc15_8 = true := by decide +kernel
private theorem mid_8_18 : exListOk 48 8 18 exc15_8 = true := by decide +kernel
private theorem hi_8_19 : exListOk 52 8 19 exc20_8 = true := by decide +kernel
private theorem hi_8_20 : exListOk 52 8 20 exc20_8 = true := by decide +kernel
private theorem hi_8_21 : exListOk 52 8 21 exc20_8 = true := by decide +kernel
private theorem hi_8_22 : exListOk 52 8 22 exc20_8 = true := by decide +kernel
private theorem hi_8_23 : exListOk 52 8 23 exc20_8 = true := by decide +kernel
private theorem top_8_24 : exListOk 60 8 24 exc25_8 = true := by decide +kernel
private theorem top_8_25 : exListOk 60 8 25 exc25_8 = true := by decide +kernel
private theorem top_8_26 : exListOk 60 8 26 exc25_8 = true := by decide +kernel
private theorem top_8_27 : exListOk 60 8 27 exc25_8 = true := by decide +kernel
private theorem top_8_28 : exListOk 60 8 28 exc25_8 = true := by decide +kernel
private theorem solve_exc15_8 (v w : ℕ) (hv14 : 14 ≤ v) (hexc15 : w ∈ exc15_8) (hlt : w < 2 ^ 16) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  by_cases hv19 : 19 ≤ v
  · have hf20 := List.all_eq_true.mp filt20_8 w hexc15
    simp only [Bool.or_eq_true] at hf20
    rcases hf20 with hm20 | h20
    · have hexc20 : w ∈ exc20_8 := memList_sound w exc20_8 hm20
      by_cases hv24 : 24 ≤ v
      · have hf25 := List.all_eq_true.mp filt25_8 w hexc20
        simp only [Bool.or_eq_true] at hf25
        rcases hf25 with hm25 | h25
        · have hexc25 : w ∈ exc25_8 := memList_sound w exc25_8 hm25
          by_cases hv29 : 29 ≤ v
          · have h30 := List.all_eq_true.mp filt30_8 w hexc25
            obtain ⟨i, hi, hd⟩ := hasTwoSound 30 _ h30
            exact valDigit8_30 v w i hv29 hi hd
          · have hvlt : v < 29 := by omega
            interval_cases v
            · exact exListOk_sound 60 8 24 exc25_8 top_8_24 w hexc25 hlt
            · exact exListOk_sound 60 8 25 exc25_8 top_8_25 w hexc25 hlt
            · exact exListOk_sound 60 8 26 exc25_8 top_8_26 w hexc25 hlt
            · exact exListOk_sound 60 8 27 exc25_8 top_8_27 w hexc25 hlt
            · exact exListOk_sound 60 8 28 exc25_8 top_8_28 w hexc25 hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ h25
          exact valDigit8_25 v w i hv24 hi hd
      · have hvlt : v < 24 := by omega
        interval_cases v
        · exact exListOk_sound 52 8 19 exc20_8 hi_8_19 w hexc20 hlt
        · exact exListOk_sound 52 8 20 exc20_8 hi_8_20 w hexc20 hlt
        · exact exListOk_sound 52 8 21 exc20_8 hi_8_21 w hexc20 hlt
        · exact exListOk_sound 52 8 22 exc20_8 hi_8_22 w hexc20 hlt
        · exact exListOk_sound 52 8 23 exc20_8 hi_8_23 w hexc20 hlt
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ h20
      exact valDigit8_20 v w i hv19 hi hd
  · have hvlt : v < 19 := by omega
    interval_cases v
    · exact exListOk_sound 48 8 14 exc15_8 mid_8_14 w hexc15 hlt
    · exact exListOk_sound 48 8 15 exc15_8 mid_8_15 w hexc15 hlt
    · exact exListOk_sound 48 8 16 exc15_8 mid_8_16 w hexc15 hlt
    · exact exListOk_sound 48 8 17 exc15_8 mid_8_17 w hexc15 hlt
    · exact exListOk_sound 48 8 18 exc15_8 mid_8_18 w hexc15 hlt
private theorem solve_8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 19500 < w) (hhi : w ≤ 59000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  let b : ℕ := (w - 19501) / 256
  have hb : b < 155 := by dsimp only [b]; omega
  have hlt : w < 2 ^ 16 := by omega
  have hq : b / 16 < 10 := by omega
  set q := b / 16
  set r := b % 16
  have hbr : b = 16 * q + r := by dsimp only [q, r]; omega
  interval_cases q
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_0 (19501 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_0 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_0 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_0 low_8_0_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_0 low_8_0_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_0 low_8_0_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_0 low_8_0_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_0 low_8_0_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_1 (23597 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_1 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_1 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_1 low_8_1_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_1 low_8_1_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_1 low_8_1_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_1 low_8_1_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_1 low_8_1_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_2 (27693 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_2 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_2 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_2 low_8_2_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_2 low_8_2_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_2 low_8_2_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_2 low_8_2_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_2 low_8_2_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_3 (31789 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_3 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_3 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_3 low_8_3_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_3 low_8_3_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_3 low_8_3_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_3 low_8_3_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_3 low_8_3_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_4 (35885 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_4 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_4 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_4 low_8_4_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_4 low_8_4_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_4 low_8_4_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_4 low_8_4_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_4 low_8_4_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_5 (39981 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_5 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_5 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_5 low_8_5_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_5 low_8_5_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_5 low_8_5_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_5 low_8_5_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_5 low_8_5_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_6 (44077 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_6 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_6 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_6 low_8_6_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_6 low_8_6_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_6 low_8_6_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_6 low_8_6_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_6 low_8_6_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_7 (48173 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_7 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_7 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_7 low_8_7_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_7 low_8_7_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_7 low_8_7_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_7 low_8_7_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_7 low_8_7_13 w hexc10 hlt
  · have hr : r < 16 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_8 (52269 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_8 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_8 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_8 low_8_8_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_8 low_8_8_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_8 low_8_8_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_8 low_8_8_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_8 low_8_8_13 w hexc10 hlt
  · have hr : r < 11 := by dsimp only [r]; omega
    have h1 := checkBlock10_sound 1585 exc10_8_9 (56365 + 256 * r) 256 w
      (by dsimp only [b, r] at *; omega) (by dsimp only [b, r] at *; omega) hhi (grp_8_9 r hr)
    rcases h1 with h3 | h10 | hexc10
    · exact absurd h3 hw3
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ h10
      exact valDigit8_10 v w i hv hi hd
    · by_cases hv14 : 14 ≤ v
      · have hf15 := List.all_eq_true.mp filt15_8_9 w hexc10
        simp only [Bool.or_eq_true] at hf15
        rcases hf15 with hm15 | h15
        · exact solve_exc15_8 v w hv14 (memList_sound w exc15_8 hm15) hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ h15
          exact valDigit8_15 v w i hv14 hi hd
      · have hvlt : v < 14 := by omega
        interval_cases v
        · exact exListOk_sound 44 8 9 exc10_8_9 low_8_9_9 w hexc10 hlt
        · exact exListOk_sound 44 8 10 exc10_8_9 low_8_9_10 w hexc10 hlt
        · exact exListOk_sound 44 8 11 exc10_8_9 low_8_9_11 w hexc10 hlt
        · exact exListOk_sound 44 8 12 exc10_8_9 low_8_9_12 w hexc10 hlt
        · exact exListOk_sound 44 8 13 exc10_8_9 low_8_9_13 w hexc10 hlt

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  exact ⟨solve_0 v w hv hlo hhi hw3, solve_2 v w hv hlo hhi hw3, solve_8 v w hv hlo hhi hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H2.main
