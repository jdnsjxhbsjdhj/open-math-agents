import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 2 and 8 with v >= 9 and
19000 < w <= 59000 (w % 3 != 0):
* The 10-digit linear valuation filter (valid for every v >= 9) partitions
  (19000, 59000] into 8 groups of 5000 (40 blocks of 125 each), leaving
  349 (shift 2) and 345 (shift 8) exceptions.
* For shift 2:
  - v >= 24 is discharged uniformly by the 25-digit filter (zero exceptions).
  - 19 <= v < 24 uses the 20-digit filter plus 3 direct checks mod 3 ^ 58.
  - 14 <= v < 19 uses the 15-digit filter plus 29 direct checks mod 3 ^ 58.
  - 9 <= v < 14 is checked directly mod 3 ^ 58 across the 8 exception groups.
* For shift 8:
  - v >= 29 is discharged uniformly by the 30-digit filter (zero exceptions).
  - 24 <= v < 29 uses the 25-digit filter plus 1 direct check mod 3 ^ 58.
  - 19 <= v < 24 uses the 20-digit filter plus 8 direct checks mod 3 ^ 58.
  - 14 <= v < 19 uses the 15-digit filter plus 52 direct checks mod 3 ^ 58.
  - 9 <= v < 14 is checked directly mod 3 ^ 58 across the 8 exception groups.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1
  (valDigit2_15 valDigit8_10 valDigit8_15)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1
  (valDigit2_10 valDigit2_20 valDigit8_20 valDigit8_30)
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

private def M58 : ℕ := 3 ^ 58

private def exListOk (s v : ℕ) (ws : List ℕ) : Prop :=
  let base := basePow M58 v
  ∀ w ∈ ws, hasTwo 58 ((2 ^ s * powMod M58 base 16 w) % M58) = true

private theorem exListOk_sound (s v : ℕ) (ws : List ℕ) (hok : exListOk s v ws)
    (w : ℕ) (hw : w ∈ ws) (hlt : w < 2 ^ 16) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have h := hok w hw
  have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
    rw [pow_add, pow_mul, pow_mul]; norm_num
  have hmod : (2 ^ s * powMod M58 (basePow M58 v) 16 w) % M58 =
      2 ^ (s + 2 * (3 ^ v * w)) % M58 := by
    rw [powMod_eq M58 (basePow M58 v) 16 w hlt, basePow_eq M58 v, hpow]
    have hp : (4 ^ (3 ^ v) % M58) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M58] :=
      (Nat.mod_modEq _ _).pow w
    exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
  obtain ⟨i, hi, hdig⟩ := hasTwoSound 58 _ h
  apply digitTwo (i := i)
  rw [digitModPow _ 58 i hi, show (3 : ℕ) ^ 58 = M58 from rfl, ← hmod]
  exact hdig

private def rangeOk (c : ℕ) (exc : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | w, len + 1 =>
    (w % 3 == 0 || hasTwo 10 ((c * w) % 3 ^ 10) || decide (w ∈ exc)) &&
      rangeOk c exc (w + 1) len

private theorem rangeOk_sound (c : ℕ) (exc : List ℕ) :
    ∀ (len start w : ℕ), rangeOk c exc start len = true →
      start ≤ w → w < start + len →
      w % 3 = 0 ∨ hasTwo 10 ((c * w) % 3 ^ 10) = true ∨ w ∈ exc
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, start, w, h, hlo, hhi => by
    simp only [rangeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    by_cases heq : w = start
    · subst heq
      rcases h.1 with (h3 | h2) | hmem
      · exact Or.inl h3
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr hmem)
    · exact rangeOk_sound c exc len (start + 1) w h.2 (by omega) (by omega)

private def exc10_2_0 : List ℕ := [19135, 19147, 19219, 19354, 19525, 19540, 19576, 19606, 19792, 19954, 20011, 20053, 20224, 20296, 20305, 20434, 20548, 20569, 20683, 20767, 20812, 21325, 21511, 21793, 21982, 22108, 22222, 22492, 22756, 22780, 22837, 22864, 22870, 23008, 23080, 23185, 23437, 23512, 23593, 23764, 23779, 23914, 23941, 23998]
private def exc10_2_1 : List ℕ := [24085, 24157, 24169, 24193, 24250, 24628, 24670, 24841, 24898, 24967, 25024, 25327, 25438, 25453, 25624, 25780, 26101, 26137, 26209, 26353, 26380, 26437, 26515, 26572, 26725, 26815, 26857, 26995, 27109, 27328, 27373, 27424, 27514, 27802, 27859, 28030, 28072, 28543, 28615, 28669, 28783, 28786, 28912]
private def exc10_2_2 : List ℕ := [29425, 29611, 29641, 29746, 29989, 29998, 30046, 30070, 30082, 30241, 30298, 30340, 30460, 30502, 30559, 30718, 30730, 30754, 30802, 30811, 31054, 31159, 31189, 31375, 31888, 32014, 32017, 32131, 32185, 32257, 32728, 32770, 32941, 32998, 33286, 33376, 33427, 33472, 33691, 33805, 33943, 33985]
private def exc10_2_3 : List ℕ := [34075, 34228, 34285, 34363, 34420, 34447, 34591, 34663, 34699, 35020, 35176, 35347, 35362, 35473, 35776, 35833, 35902, 35959, 36130, 36172, 36550, 36607, 36631, 36643, 36715, 36802, 36859, 36886, 37021, 37036, 37207, 37288, 37363, 37615, 37720, 37792, 37930, 37936, 37963, 38020, 38044, 38308, 38578, 38692, 38818]
private def exc10_2_4 : List ℕ := [39007, 39289, 39475, 39988, 40033, 40117, 40231, 40252, 40366, 40495, 40504, 40576, 40747, 40789, 40846, 41008, 41194, 41224, 41260, 41275, 41446, 41581, 41653, 41665, 41824, 41881, 41923, 42337, 42394, 42463, 42520, 42637, 42691, 42763, 43120, 43276, 43447, 43462, 43597, 43768, 43840, 43849, 43876, 43933, 43978]
private def exc10_2_5 : List ℕ := [44092, 44311, 44353, 44491, 44524, 44581, 44605, 44734, 44869, 45010, 45055, 45526, 45568, 45811, 45868, 46036, 46282, 46408, 46678, 46792, 47056, 47107, 47137, 47308, 47323, 47485, 47542, 47713, 47737, 47755, 47794, 47836, 48007, 48079, 48214, 48226, 48298, 48385, 48442, 48469, 48550, 48871]
private def exc10_2_6 : List ℕ := [49198, 49324, 49513, 49627, 49681, 49753, 49924, 49981, 50023, 50401, 50437, 50494, 50539, 50653, 50737, 50872, 50968, 51058, 51295, 51571, 51616, 51700, 51724, 51781, 51814, 51952, 52087, 52159, 52330, 52372, 52429, 52843, 52858, 52969, 53029, 53155, 53626, 53668, 53884, 53911, 53968]
private def exc10_2_7 : List ℕ := [54046, 54103, 54274, 54298, 54346, 54355, 54382, 54598, 54640, 54703, 54859, 55030, 55045, 55111, 55297, 55432, 55459, 55516, 55561, 55675, 56074, 56188, 56314, 56317, 56485, 56542, 56971, 57298, 57529, 57613, 57619, 57727, 57772, 57829, 57991, 58243, 58261, 58285, 58342, 58375, 58513, 58585, 58690, 58720, 58891, 58906, 58942]
private def exc15_2 : List ℕ := [19147, 20305, 23512, 24670, 24841, 27328, 28072, 30730, 35473, 36607, 36802, 37936, 40789, 41923, 48226, 49324, 49513, 50653, 51616, 53626, 53884, 55030, 55459, 57298, 57991, 58243, 58261, 58285, 58690]
private def exc20_2 : List ℕ := [27328, 35473, 37936]
private def exc10_8_0 : List ℕ := [19018, 19129, 19192, 19261, 19534, 19639, 19747, 19948, 20206, 20242, 20317, 20395, 20569, 20677, 20728, 21055, 21124, 21136, 21178, 21316, 21538, 21583, 21721, 21775, 21997, 22135, 22297, 22429, 22504, 22582, 22693, 22726, 23152, 23260, 23323, 23365, 23485, 23512, 23638, 23770, 23881, 23968]
private def exc10_8_1 : List ℕ := [24121, 24184, 24295, 24346, 24565, 24700, 24718, 24742, 24961, 25012, 25309, 25339, 25426, 25447, 25561, 25822, 25906, 25942, 26095, 26155, 26308, 26428, 26614, 26767, 26803, 26824, 26878, 27010, 27238, 27283, 27289, 27496, 27532, 27685, 27697, 27991, 28129, 28144, 28282, 28426, 28477, 28738, 28873, 28990]
private def exc10_8_2 : List ℕ := [29065, 29287, 29470, 29557, 29668, 29821, 29884, 29953, 30046, 30115, 30178, 30331, 30442, 30529, 30712, 30934, 31009, 31126, 31261, 31522, 31573, 31717, 31855, 31870, 32008, 32302, 32314, 32467, 32503, 32710, 32716, 32761, 32989, 33121, 33175, 33196, 33232, 33385, 33571, 33691, 33844, 33904]
private def exc10_8_3 : List ℕ := [34057, 34093, 34177, 34438, 34552, 34573, 34660, 34690, 34987, 35038, 35257, 35281, 35299, 35434, 35653, 35704, 35815, 35878, 36031, 36118, 36229, 36361, 36487, 36514, 36634, 36676, 36739, 36847, 37273, 37306, 37417, 37495, 37570, 37702, 37864, 38002, 38224, 38278, 38416, 38461, 38683, 38821, 38863, 38875, 38944]
private def exc10_8_4 : List ℕ := [39271, 39322, 39430, 39604, 39682, 39757, 39793, 40051, 40252, 40360, 40465, 40738, 40807, 40870, 40981, 40999, 41131, 41134, 41221, 41404, 41818, 41842, 42061, 42112, 42187, 42214, 42265, 42376, 42409, 42439, 42508, 42547, 42922, 42994, 43006, 43048, 43195, 43402, 43408, 43453, 43564, 43867, 43924, 43978]
private def exc10_8_5 : List ℕ := [44110, 44263, 44383, 44425, 44563, 44596, 44644, 44785, 45022, 45130, 45244, 45382, 45505, 45751, 45838, 45973, 45991, 46165, 46234, 46507, 46570, 46612, 46693, 46831, 46921, 47053, 47179, 47215, 47368, 47431, 47542, 47692, 47812, 47965, 48109, 48208, 48556, 48622, 48673, 48694, 48748, 48880, 48970]
private def exc10_8_6 : List ℕ := [49069, 49108, 49153, 49402, 49555, 49567, 49636, 49810, 49861, 49963, 50014, 50125, 50257, 50296, 50485, 50671, 50743, 50944, 51157, 51205, 51538, 51673, 51691, 51823, 51934, 51985, 52312, 52393, 52399, 52534, 52753, 52795, 52804, 52879, 52915, 53068, 53131, 53200, 53254, 53392, 53587, 53614, 53740, 53776, 53983]
private def exc10_8_7 : List ℕ := [54256, 54373, 54580, 54670, 54769, 54802, 54964, 55102, 55117, 55255, 55336, 55441, 55561, 55714, 55957, 55963, 56044, 56197, 56371, 56422, 56443, 56530, 56818, 56857, 56926, 57151, 57304, 57385, 57523, 57685, 57907, 58099, 58231, 58234, 58384, 58495, 58504, 58546, 58900, 58954]
private def exc15_8 : List ℕ := [19747, 20677, 21997, 23260, 23365, 23770, 24346, 24565, 25822, 25906, 26155, 27283, 27685, 27697, 28477, 28738, 30529, 31870, 32761, 32989, 33175, 34552, 34987, 35434, 36118, 36514, 36634, 38224, 38461, 40465, 40807, 40981, 40999, 41818, 42112, 43006, 43453, 45022, 45244, 45505, 46165, 51157, 51823, 52534, 53068, 53614, 55102, 56443, 56530, 58099, 58234, 58546]
private def exc20_8 : List ℕ := [21997, 24346, 38224, 42112, 45244, 55102, 58234, 58546]
private def exc25_8 : List ℕ := [58234]

private theorem b2_0_0 : rangeOk 50770 exc10_2_0 19001 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_1 : rangeOk 50770 exc10_2_0 19126 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_2 : rangeOk 50770 exc10_2_0 19251 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_3 : rangeOk 50770 exc10_2_0 19376 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_4 : rangeOk 50770 exc10_2_0 19501 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_5 : rangeOk 50770 exc10_2_0 19626 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_6 : rangeOk 50770 exc10_2_0 19751 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_7 : rangeOk 50770 exc10_2_0 19876 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_8 : rangeOk 50770 exc10_2_0 20001 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_9 : rangeOk 50770 exc10_2_0 20126 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_10 : rangeOk 50770 exc10_2_0 20251 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_11 : rangeOk 50770 exc10_2_0 20376 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_12 : rangeOk 50770 exc10_2_0 20501 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_13 : rangeOk 50770 exc10_2_0 20626 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_14 : rangeOk 50770 exc10_2_0 20751 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_15 : rangeOk 50770 exc10_2_0 20876 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_16 : rangeOk 50770 exc10_2_0 21001 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_17 : rangeOk 50770 exc10_2_0 21126 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_18 : rangeOk 50770 exc10_2_0 21251 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_19 : rangeOk 50770 exc10_2_0 21376 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_20 : rangeOk 50770 exc10_2_0 21501 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_21 : rangeOk 50770 exc10_2_0 21626 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_22 : rangeOk 50770 exc10_2_0 21751 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_23 : rangeOk 50770 exc10_2_0 21876 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_24 : rangeOk 50770 exc10_2_0 22001 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_25 : rangeOk 50770 exc10_2_0 22126 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_26 : rangeOk 50770 exc10_2_0 22251 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_27 : rangeOk 50770 exc10_2_0 22376 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_28 : rangeOk 50770 exc10_2_0 22501 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_29 : rangeOk 50770 exc10_2_0 22626 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_30 : rangeOk 50770 exc10_2_0 22751 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_31 : rangeOk 50770 exc10_2_0 22876 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_32 : rangeOk 50770 exc10_2_0 23001 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_33 : rangeOk 50770 exc10_2_0 23126 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_34 : rangeOk 50770 exc10_2_0 23251 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_35 : rangeOk 50770 exc10_2_0 23376 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_36 : rangeOk 50770 exc10_2_0 23501 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_37 : rangeOk 50770 exc10_2_0 23626 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_38 : rangeOk 50770 exc10_2_0 23751 125 = true := by unfold exc10_2_0; decide +kernel
private theorem b2_0_39 : rangeOk 50770 exc10_2_0 23876 125 = true := by unfold exc10_2_0; decide +kernel
private theorem grp2_0 (w : ℕ) (hlo : 19001 ≤ w) (hhi : w < 24001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_0 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 19001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_0 125 19001 w b2_0_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19126 w b2_0_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19251 w b2_0_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19376 w b2_0_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19501 w b2_0_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19626 w b2_0_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19751 w b2_0_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 19876 w b2_0_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20001 w b2_0_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20126 w b2_0_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20251 w b2_0_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20376 w b2_0_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20501 w b2_0_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20626 w b2_0_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20751 w b2_0_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 20876 w b2_0_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21001 w b2_0_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21126 w b2_0_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21251 w b2_0_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21376 w b2_0_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21501 w b2_0_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21626 w b2_0_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21751 w b2_0_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 21876 w b2_0_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22001 w b2_0_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22126 w b2_0_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22251 w b2_0_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22376 w b2_0_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22501 w b2_0_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22626 w b2_0_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22751 w b2_0_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 22876 w b2_0_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23001 w b2_0_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23126 w b2_0_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23251 w b2_0_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23376 w b2_0_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23501 w b2_0_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23626 w b2_0_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23751 w b2_0_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_0 125 23876 w b2_0_39 (by omega) (by omega)

private theorem b2_1_0 : rangeOk 50770 exc10_2_1 24001 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_1 : rangeOk 50770 exc10_2_1 24126 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_2 : rangeOk 50770 exc10_2_1 24251 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_3 : rangeOk 50770 exc10_2_1 24376 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_4 : rangeOk 50770 exc10_2_1 24501 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_5 : rangeOk 50770 exc10_2_1 24626 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_6 : rangeOk 50770 exc10_2_1 24751 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_7 : rangeOk 50770 exc10_2_1 24876 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_8 : rangeOk 50770 exc10_2_1 25001 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_9 : rangeOk 50770 exc10_2_1 25126 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_10 : rangeOk 50770 exc10_2_1 25251 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_11 : rangeOk 50770 exc10_2_1 25376 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_12 : rangeOk 50770 exc10_2_1 25501 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_13 : rangeOk 50770 exc10_2_1 25626 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_14 : rangeOk 50770 exc10_2_1 25751 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_15 : rangeOk 50770 exc10_2_1 25876 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_16 : rangeOk 50770 exc10_2_1 26001 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_17 : rangeOk 50770 exc10_2_1 26126 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_18 : rangeOk 50770 exc10_2_1 26251 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_19 : rangeOk 50770 exc10_2_1 26376 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_20 : rangeOk 50770 exc10_2_1 26501 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_21 : rangeOk 50770 exc10_2_1 26626 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_22 : rangeOk 50770 exc10_2_1 26751 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_23 : rangeOk 50770 exc10_2_1 26876 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_24 : rangeOk 50770 exc10_2_1 27001 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_25 : rangeOk 50770 exc10_2_1 27126 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_26 : rangeOk 50770 exc10_2_1 27251 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_27 : rangeOk 50770 exc10_2_1 27376 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_28 : rangeOk 50770 exc10_2_1 27501 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_29 : rangeOk 50770 exc10_2_1 27626 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_30 : rangeOk 50770 exc10_2_1 27751 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_31 : rangeOk 50770 exc10_2_1 27876 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_32 : rangeOk 50770 exc10_2_1 28001 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_33 : rangeOk 50770 exc10_2_1 28126 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_34 : rangeOk 50770 exc10_2_1 28251 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_35 : rangeOk 50770 exc10_2_1 28376 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_36 : rangeOk 50770 exc10_2_1 28501 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_37 : rangeOk 50770 exc10_2_1 28626 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_38 : rangeOk 50770 exc10_2_1 28751 125 = true := by unfold exc10_2_1; decide +kernel
private theorem b2_1_39 : rangeOk 50770 exc10_2_1 28876 125 = true := by unfold exc10_2_1; decide +kernel
private theorem grp2_1 (w : ℕ) (hlo : 24001 ≤ w) (hhi : w < 29001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_1 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 24001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_1 125 24001 w b2_1_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24126 w b2_1_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24251 w b2_1_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24376 w b2_1_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24501 w b2_1_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24626 w b2_1_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24751 w b2_1_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 24876 w b2_1_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25001 w b2_1_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25126 w b2_1_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25251 w b2_1_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25376 w b2_1_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25501 w b2_1_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25626 w b2_1_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25751 w b2_1_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 25876 w b2_1_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26001 w b2_1_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26126 w b2_1_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26251 w b2_1_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26376 w b2_1_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26501 w b2_1_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26626 w b2_1_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26751 w b2_1_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 26876 w b2_1_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27001 w b2_1_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27126 w b2_1_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27251 w b2_1_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27376 w b2_1_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27501 w b2_1_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27626 w b2_1_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27751 w b2_1_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 27876 w b2_1_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28001 w b2_1_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28126 w b2_1_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28251 w b2_1_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28376 w b2_1_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28501 w b2_1_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28626 w b2_1_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28751 w b2_1_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_1 125 28876 w b2_1_39 (by omega) (by omega)

private theorem b2_2_0 : rangeOk 50770 exc10_2_2 29001 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_1 : rangeOk 50770 exc10_2_2 29126 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_2 : rangeOk 50770 exc10_2_2 29251 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_3 : rangeOk 50770 exc10_2_2 29376 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_4 : rangeOk 50770 exc10_2_2 29501 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_5 : rangeOk 50770 exc10_2_2 29626 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_6 : rangeOk 50770 exc10_2_2 29751 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_7 : rangeOk 50770 exc10_2_2 29876 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_8 : rangeOk 50770 exc10_2_2 30001 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_9 : rangeOk 50770 exc10_2_2 30126 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_10 : rangeOk 50770 exc10_2_2 30251 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_11 : rangeOk 50770 exc10_2_2 30376 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_12 : rangeOk 50770 exc10_2_2 30501 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_13 : rangeOk 50770 exc10_2_2 30626 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_14 : rangeOk 50770 exc10_2_2 30751 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_15 : rangeOk 50770 exc10_2_2 30876 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_16 : rangeOk 50770 exc10_2_2 31001 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_17 : rangeOk 50770 exc10_2_2 31126 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_18 : rangeOk 50770 exc10_2_2 31251 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_19 : rangeOk 50770 exc10_2_2 31376 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_20 : rangeOk 50770 exc10_2_2 31501 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_21 : rangeOk 50770 exc10_2_2 31626 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_22 : rangeOk 50770 exc10_2_2 31751 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_23 : rangeOk 50770 exc10_2_2 31876 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_24 : rangeOk 50770 exc10_2_2 32001 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_25 : rangeOk 50770 exc10_2_2 32126 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_26 : rangeOk 50770 exc10_2_2 32251 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_27 : rangeOk 50770 exc10_2_2 32376 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_28 : rangeOk 50770 exc10_2_2 32501 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_29 : rangeOk 50770 exc10_2_2 32626 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_30 : rangeOk 50770 exc10_2_2 32751 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_31 : rangeOk 50770 exc10_2_2 32876 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_32 : rangeOk 50770 exc10_2_2 33001 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_33 : rangeOk 50770 exc10_2_2 33126 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_34 : rangeOk 50770 exc10_2_2 33251 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_35 : rangeOk 50770 exc10_2_2 33376 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_36 : rangeOk 50770 exc10_2_2 33501 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_37 : rangeOk 50770 exc10_2_2 33626 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_38 : rangeOk 50770 exc10_2_2 33751 125 = true := by unfold exc10_2_2; decide +kernel
private theorem b2_2_39 : rangeOk 50770 exc10_2_2 33876 125 = true := by unfold exc10_2_2; decide +kernel
private theorem grp2_2 (w : ℕ) (hlo : 29001 ≤ w) (hhi : w < 34001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_2 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 29001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_2 125 29001 w b2_2_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29126 w b2_2_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29251 w b2_2_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29376 w b2_2_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29501 w b2_2_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29626 w b2_2_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29751 w b2_2_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 29876 w b2_2_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30001 w b2_2_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30126 w b2_2_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30251 w b2_2_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30376 w b2_2_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30501 w b2_2_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30626 w b2_2_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30751 w b2_2_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 30876 w b2_2_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31001 w b2_2_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31126 w b2_2_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31251 w b2_2_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31376 w b2_2_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31501 w b2_2_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31626 w b2_2_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31751 w b2_2_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 31876 w b2_2_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32001 w b2_2_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32126 w b2_2_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32251 w b2_2_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32376 w b2_2_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32501 w b2_2_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32626 w b2_2_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32751 w b2_2_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 32876 w b2_2_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33001 w b2_2_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33126 w b2_2_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33251 w b2_2_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33376 w b2_2_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33501 w b2_2_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33626 w b2_2_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33751 w b2_2_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_2 125 33876 w b2_2_39 (by omega) (by omega)

private theorem b2_3_0 : rangeOk 50770 exc10_2_3 34001 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_1 : rangeOk 50770 exc10_2_3 34126 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_2 : rangeOk 50770 exc10_2_3 34251 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_3 : rangeOk 50770 exc10_2_3 34376 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_4 : rangeOk 50770 exc10_2_3 34501 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_5 : rangeOk 50770 exc10_2_3 34626 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_6 : rangeOk 50770 exc10_2_3 34751 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_7 : rangeOk 50770 exc10_2_3 34876 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_8 : rangeOk 50770 exc10_2_3 35001 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_9 : rangeOk 50770 exc10_2_3 35126 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_10 : rangeOk 50770 exc10_2_3 35251 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_11 : rangeOk 50770 exc10_2_3 35376 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_12 : rangeOk 50770 exc10_2_3 35501 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_13 : rangeOk 50770 exc10_2_3 35626 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_14 : rangeOk 50770 exc10_2_3 35751 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_15 : rangeOk 50770 exc10_2_3 35876 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_16 : rangeOk 50770 exc10_2_3 36001 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_17 : rangeOk 50770 exc10_2_3 36126 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_18 : rangeOk 50770 exc10_2_3 36251 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_19 : rangeOk 50770 exc10_2_3 36376 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_20 : rangeOk 50770 exc10_2_3 36501 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_21 : rangeOk 50770 exc10_2_3 36626 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_22 : rangeOk 50770 exc10_2_3 36751 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_23 : rangeOk 50770 exc10_2_3 36876 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_24 : rangeOk 50770 exc10_2_3 37001 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_25 : rangeOk 50770 exc10_2_3 37126 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_26 : rangeOk 50770 exc10_2_3 37251 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_27 : rangeOk 50770 exc10_2_3 37376 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_28 : rangeOk 50770 exc10_2_3 37501 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_29 : rangeOk 50770 exc10_2_3 37626 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_30 : rangeOk 50770 exc10_2_3 37751 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_31 : rangeOk 50770 exc10_2_3 37876 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_32 : rangeOk 50770 exc10_2_3 38001 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_33 : rangeOk 50770 exc10_2_3 38126 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_34 : rangeOk 50770 exc10_2_3 38251 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_35 : rangeOk 50770 exc10_2_3 38376 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_36 : rangeOk 50770 exc10_2_3 38501 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_37 : rangeOk 50770 exc10_2_3 38626 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_38 : rangeOk 50770 exc10_2_3 38751 125 = true := by unfold exc10_2_3; decide +kernel
private theorem b2_3_39 : rangeOk 50770 exc10_2_3 38876 125 = true := by unfold exc10_2_3; decide +kernel
private theorem grp2_3 (w : ℕ) (hlo : 34001 ≤ w) (hhi : w < 39001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_3 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 34001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_3 125 34001 w b2_3_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34126 w b2_3_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34251 w b2_3_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34376 w b2_3_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34501 w b2_3_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34626 w b2_3_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34751 w b2_3_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 34876 w b2_3_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35001 w b2_3_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35126 w b2_3_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35251 w b2_3_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35376 w b2_3_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35501 w b2_3_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35626 w b2_3_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35751 w b2_3_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 35876 w b2_3_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36001 w b2_3_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36126 w b2_3_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36251 w b2_3_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36376 w b2_3_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36501 w b2_3_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36626 w b2_3_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36751 w b2_3_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 36876 w b2_3_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37001 w b2_3_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37126 w b2_3_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37251 w b2_3_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37376 w b2_3_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37501 w b2_3_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37626 w b2_3_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37751 w b2_3_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 37876 w b2_3_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38001 w b2_3_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38126 w b2_3_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38251 w b2_3_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38376 w b2_3_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38501 w b2_3_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38626 w b2_3_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38751 w b2_3_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_3 125 38876 w b2_3_39 (by omega) (by omega)

private theorem b2_4_0 : rangeOk 50770 exc10_2_4 39001 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_1 : rangeOk 50770 exc10_2_4 39126 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_2 : rangeOk 50770 exc10_2_4 39251 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_3 : rangeOk 50770 exc10_2_4 39376 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_4 : rangeOk 50770 exc10_2_4 39501 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_5 : rangeOk 50770 exc10_2_4 39626 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_6 : rangeOk 50770 exc10_2_4 39751 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_7 : rangeOk 50770 exc10_2_4 39876 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_8 : rangeOk 50770 exc10_2_4 40001 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_9 : rangeOk 50770 exc10_2_4 40126 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_10 : rangeOk 50770 exc10_2_4 40251 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_11 : rangeOk 50770 exc10_2_4 40376 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_12 : rangeOk 50770 exc10_2_4 40501 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_13 : rangeOk 50770 exc10_2_4 40626 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_14 : rangeOk 50770 exc10_2_4 40751 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_15 : rangeOk 50770 exc10_2_4 40876 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_16 : rangeOk 50770 exc10_2_4 41001 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_17 : rangeOk 50770 exc10_2_4 41126 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_18 : rangeOk 50770 exc10_2_4 41251 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_19 : rangeOk 50770 exc10_2_4 41376 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_20 : rangeOk 50770 exc10_2_4 41501 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_21 : rangeOk 50770 exc10_2_4 41626 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_22 : rangeOk 50770 exc10_2_4 41751 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_23 : rangeOk 50770 exc10_2_4 41876 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_24 : rangeOk 50770 exc10_2_4 42001 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_25 : rangeOk 50770 exc10_2_4 42126 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_26 : rangeOk 50770 exc10_2_4 42251 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_27 : rangeOk 50770 exc10_2_4 42376 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_28 : rangeOk 50770 exc10_2_4 42501 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_29 : rangeOk 50770 exc10_2_4 42626 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_30 : rangeOk 50770 exc10_2_4 42751 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_31 : rangeOk 50770 exc10_2_4 42876 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_32 : rangeOk 50770 exc10_2_4 43001 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_33 : rangeOk 50770 exc10_2_4 43126 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_34 : rangeOk 50770 exc10_2_4 43251 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_35 : rangeOk 50770 exc10_2_4 43376 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_36 : rangeOk 50770 exc10_2_4 43501 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_37 : rangeOk 50770 exc10_2_4 43626 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_38 : rangeOk 50770 exc10_2_4 43751 125 = true := by unfold exc10_2_4; decide +kernel
private theorem b2_4_39 : rangeOk 50770 exc10_2_4 43876 125 = true := by unfold exc10_2_4; decide +kernel
private theorem grp2_4 (w : ℕ) (hlo : 39001 ≤ w) (hhi : w < 44001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_4 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 39001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_4 125 39001 w b2_4_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39126 w b2_4_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39251 w b2_4_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39376 w b2_4_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39501 w b2_4_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39626 w b2_4_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39751 w b2_4_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 39876 w b2_4_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40001 w b2_4_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40126 w b2_4_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40251 w b2_4_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40376 w b2_4_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40501 w b2_4_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40626 w b2_4_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40751 w b2_4_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 40876 w b2_4_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41001 w b2_4_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41126 w b2_4_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41251 w b2_4_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41376 w b2_4_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41501 w b2_4_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41626 w b2_4_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41751 w b2_4_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 41876 w b2_4_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42001 w b2_4_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42126 w b2_4_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42251 w b2_4_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42376 w b2_4_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42501 w b2_4_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42626 w b2_4_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42751 w b2_4_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 42876 w b2_4_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43001 w b2_4_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43126 w b2_4_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43251 w b2_4_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43376 w b2_4_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43501 w b2_4_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43626 w b2_4_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43751 w b2_4_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_4 125 43876 w b2_4_39 (by omega) (by omega)

private theorem b2_5_0 : rangeOk 50770 exc10_2_5 44001 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_1 : rangeOk 50770 exc10_2_5 44126 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_2 : rangeOk 50770 exc10_2_5 44251 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_3 : rangeOk 50770 exc10_2_5 44376 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_4 : rangeOk 50770 exc10_2_5 44501 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_5 : rangeOk 50770 exc10_2_5 44626 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_6 : rangeOk 50770 exc10_2_5 44751 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_7 : rangeOk 50770 exc10_2_5 44876 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_8 : rangeOk 50770 exc10_2_5 45001 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_9 : rangeOk 50770 exc10_2_5 45126 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_10 : rangeOk 50770 exc10_2_5 45251 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_11 : rangeOk 50770 exc10_2_5 45376 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_12 : rangeOk 50770 exc10_2_5 45501 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_13 : rangeOk 50770 exc10_2_5 45626 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_14 : rangeOk 50770 exc10_2_5 45751 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_15 : rangeOk 50770 exc10_2_5 45876 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_16 : rangeOk 50770 exc10_2_5 46001 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_17 : rangeOk 50770 exc10_2_5 46126 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_18 : rangeOk 50770 exc10_2_5 46251 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_19 : rangeOk 50770 exc10_2_5 46376 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_20 : rangeOk 50770 exc10_2_5 46501 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_21 : rangeOk 50770 exc10_2_5 46626 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_22 : rangeOk 50770 exc10_2_5 46751 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_23 : rangeOk 50770 exc10_2_5 46876 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_24 : rangeOk 50770 exc10_2_5 47001 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_25 : rangeOk 50770 exc10_2_5 47126 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_26 : rangeOk 50770 exc10_2_5 47251 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_27 : rangeOk 50770 exc10_2_5 47376 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_28 : rangeOk 50770 exc10_2_5 47501 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_29 : rangeOk 50770 exc10_2_5 47626 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_30 : rangeOk 50770 exc10_2_5 47751 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_31 : rangeOk 50770 exc10_2_5 47876 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_32 : rangeOk 50770 exc10_2_5 48001 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_33 : rangeOk 50770 exc10_2_5 48126 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_34 : rangeOk 50770 exc10_2_5 48251 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_35 : rangeOk 50770 exc10_2_5 48376 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_36 : rangeOk 50770 exc10_2_5 48501 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_37 : rangeOk 50770 exc10_2_5 48626 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_38 : rangeOk 50770 exc10_2_5 48751 125 = true := by unfold exc10_2_5; decide +kernel
private theorem b2_5_39 : rangeOk 50770 exc10_2_5 48876 125 = true := by unfold exc10_2_5; decide +kernel
private theorem grp2_5 (w : ℕ) (hlo : 44001 ≤ w) (hhi : w < 49001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_5 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 44001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_5 125 44001 w b2_5_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44126 w b2_5_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44251 w b2_5_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44376 w b2_5_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44501 w b2_5_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44626 w b2_5_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44751 w b2_5_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 44876 w b2_5_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45001 w b2_5_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45126 w b2_5_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45251 w b2_5_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45376 w b2_5_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45501 w b2_5_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45626 w b2_5_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45751 w b2_5_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 45876 w b2_5_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46001 w b2_5_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46126 w b2_5_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46251 w b2_5_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46376 w b2_5_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46501 w b2_5_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46626 w b2_5_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46751 w b2_5_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 46876 w b2_5_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47001 w b2_5_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47126 w b2_5_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47251 w b2_5_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47376 w b2_5_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47501 w b2_5_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47626 w b2_5_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47751 w b2_5_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 47876 w b2_5_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48001 w b2_5_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48126 w b2_5_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48251 w b2_5_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48376 w b2_5_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48501 w b2_5_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48626 w b2_5_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48751 w b2_5_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_5 125 48876 w b2_5_39 (by omega) (by omega)

private theorem b2_6_0 : rangeOk 50770 exc10_2_6 49001 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_1 : rangeOk 50770 exc10_2_6 49126 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_2 : rangeOk 50770 exc10_2_6 49251 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_3 : rangeOk 50770 exc10_2_6 49376 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_4 : rangeOk 50770 exc10_2_6 49501 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_5 : rangeOk 50770 exc10_2_6 49626 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_6 : rangeOk 50770 exc10_2_6 49751 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_7 : rangeOk 50770 exc10_2_6 49876 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_8 : rangeOk 50770 exc10_2_6 50001 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_9 : rangeOk 50770 exc10_2_6 50126 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_10 : rangeOk 50770 exc10_2_6 50251 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_11 : rangeOk 50770 exc10_2_6 50376 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_12 : rangeOk 50770 exc10_2_6 50501 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_13 : rangeOk 50770 exc10_2_6 50626 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_14 : rangeOk 50770 exc10_2_6 50751 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_15 : rangeOk 50770 exc10_2_6 50876 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_16 : rangeOk 50770 exc10_2_6 51001 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_17 : rangeOk 50770 exc10_2_6 51126 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_18 : rangeOk 50770 exc10_2_6 51251 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_19 : rangeOk 50770 exc10_2_6 51376 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_20 : rangeOk 50770 exc10_2_6 51501 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_21 : rangeOk 50770 exc10_2_6 51626 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_22 : rangeOk 50770 exc10_2_6 51751 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_23 : rangeOk 50770 exc10_2_6 51876 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_24 : rangeOk 50770 exc10_2_6 52001 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_25 : rangeOk 50770 exc10_2_6 52126 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_26 : rangeOk 50770 exc10_2_6 52251 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_27 : rangeOk 50770 exc10_2_6 52376 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_28 : rangeOk 50770 exc10_2_6 52501 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_29 : rangeOk 50770 exc10_2_6 52626 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_30 : rangeOk 50770 exc10_2_6 52751 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_31 : rangeOk 50770 exc10_2_6 52876 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_32 : rangeOk 50770 exc10_2_6 53001 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_33 : rangeOk 50770 exc10_2_6 53126 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_34 : rangeOk 50770 exc10_2_6 53251 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_35 : rangeOk 50770 exc10_2_6 53376 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_36 : rangeOk 50770 exc10_2_6 53501 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_37 : rangeOk 50770 exc10_2_6 53626 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_38 : rangeOk 50770 exc10_2_6 53751 125 = true := by unfold exc10_2_6; decide +kernel
private theorem b2_6_39 : rangeOk 50770 exc10_2_6 53876 125 = true := by unfold exc10_2_6; decide +kernel
private theorem grp2_6 (w : ℕ) (hlo : 49001 ≤ w) (hhi : w < 54001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_6 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 49001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_6 125 49001 w b2_6_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49126 w b2_6_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49251 w b2_6_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49376 w b2_6_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49501 w b2_6_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49626 w b2_6_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49751 w b2_6_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 49876 w b2_6_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50001 w b2_6_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50126 w b2_6_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50251 w b2_6_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50376 w b2_6_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50501 w b2_6_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50626 w b2_6_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50751 w b2_6_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 50876 w b2_6_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51001 w b2_6_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51126 w b2_6_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51251 w b2_6_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51376 w b2_6_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51501 w b2_6_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51626 w b2_6_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51751 w b2_6_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 51876 w b2_6_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52001 w b2_6_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52126 w b2_6_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52251 w b2_6_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52376 w b2_6_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52501 w b2_6_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52626 w b2_6_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52751 w b2_6_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 52876 w b2_6_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53001 w b2_6_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53126 w b2_6_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53251 w b2_6_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53376 w b2_6_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53501 w b2_6_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53626 w b2_6_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53751 w b2_6_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_6 125 53876 w b2_6_39 (by omega) (by omega)

private theorem b2_7_0 : rangeOk 50770 exc10_2_7 54001 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_1 : rangeOk 50770 exc10_2_7 54126 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_2 : rangeOk 50770 exc10_2_7 54251 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_3 : rangeOk 50770 exc10_2_7 54376 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_4 : rangeOk 50770 exc10_2_7 54501 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_5 : rangeOk 50770 exc10_2_7 54626 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_6 : rangeOk 50770 exc10_2_7 54751 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_7 : rangeOk 50770 exc10_2_7 54876 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_8 : rangeOk 50770 exc10_2_7 55001 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_9 : rangeOk 50770 exc10_2_7 55126 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_10 : rangeOk 50770 exc10_2_7 55251 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_11 : rangeOk 50770 exc10_2_7 55376 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_12 : rangeOk 50770 exc10_2_7 55501 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_13 : rangeOk 50770 exc10_2_7 55626 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_14 : rangeOk 50770 exc10_2_7 55751 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_15 : rangeOk 50770 exc10_2_7 55876 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_16 : rangeOk 50770 exc10_2_7 56001 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_17 : rangeOk 50770 exc10_2_7 56126 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_18 : rangeOk 50770 exc10_2_7 56251 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_19 : rangeOk 50770 exc10_2_7 56376 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_20 : rangeOk 50770 exc10_2_7 56501 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_21 : rangeOk 50770 exc10_2_7 56626 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_22 : rangeOk 50770 exc10_2_7 56751 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_23 : rangeOk 50770 exc10_2_7 56876 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_24 : rangeOk 50770 exc10_2_7 57001 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_25 : rangeOk 50770 exc10_2_7 57126 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_26 : rangeOk 50770 exc10_2_7 57251 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_27 : rangeOk 50770 exc10_2_7 57376 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_28 : rangeOk 50770 exc10_2_7 57501 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_29 : rangeOk 50770 exc10_2_7 57626 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_30 : rangeOk 50770 exc10_2_7 57751 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_31 : rangeOk 50770 exc10_2_7 57876 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_32 : rangeOk 50770 exc10_2_7 58001 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_33 : rangeOk 50770 exc10_2_7 58126 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_34 : rangeOk 50770 exc10_2_7 58251 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_35 : rangeOk 50770 exc10_2_7 58376 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_36 : rangeOk 50770 exc10_2_7 58501 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_37 : rangeOk 50770 exc10_2_7 58626 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_38 : rangeOk 50770 exc10_2_7 58751 125 = true := by unfold exc10_2_7; decide +kernel
private theorem b2_7_39 : rangeOk 50770 exc10_2_7 58876 125 = true := by unfold exc10_2_7; decide +kernel
private theorem grp2_7 (w : ℕ) (hlo : 54001 ≤ w) (hhi : w < 59001) :
    w % 3 = 0 ∨ hasTwo 10 ((50770 * w) % 3 ^ 10) = true ∨ w ∈ exc10_2_7 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 54001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 50770 exc10_2_7 125 54001 w b2_7_0 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54126 w b2_7_1 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54251 w b2_7_2 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54376 w b2_7_3 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54501 w b2_7_4 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54626 w b2_7_5 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54751 w b2_7_6 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 54876 w b2_7_7 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55001 w b2_7_8 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55126 w b2_7_9 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55251 w b2_7_10 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55376 w b2_7_11 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55501 w b2_7_12 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55626 w b2_7_13 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55751 w b2_7_14 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 55876 w b2_7_15 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56001 w b2_7_16 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56126 w b2_7_17 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56251 w b2_7_18 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56376 w b2_7_19 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56501 w b2_7_20 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56626 w b2_7_21 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56751 w b2_7_22 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 56876 w b2_7_23 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57001 w b2_7_24 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57126 w b2_7_25 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57251 w b2_7_26 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57376 w b2_7_27 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57501 w b2_7_28 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57626 w b2_7_29 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57751 w b2_7_30 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 57876 w b2_7_31 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58001 w b2_7_32 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58126 w b2_7_33 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58251 w b2_7_34 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58376 w b2_7_35 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58501 w b2_7_36 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58626 w b2_7_37 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58751 w b2_7_38 (by omega) (by omega)
  · exact rangeOk_sound 50770 exc10_2_7 125 58876 w b2_7_39 (by omega) (by omega)

private theorem b8_0_0 : rangeOk 1585 exc10_8_0 19001 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_1 : rangeOk 1585 exc10_8_0 19126 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_2 : rangeOk 1585 exc10_8_0 19251 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_3 : rangeOk 1585 exc10_8_0 19376 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_4 : rangeOk 1585 exc10_8_0 19501 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_5 : rangeOk 1585 exc10_8_0 19626 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_6 : rangeOk 1585 exc10_8_0 19751 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_7 : rangeOk 1585 exc10_8_0 19876 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_8 : rangeOk 1585 exc10_8_0 20001 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_9 : rangeOk 1585 exc10_8_0 20126 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_10 : rangeOk 1585 exc10_8_0 20251 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_11 : rangeOk 1585 exc10_8_0 20376 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_12 : rangeOk 1585 exc10_8_0 20501 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_13 : rangeOk 1585 exc10_8_0 20626 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_14 : rangeOk 1585 exc10_8_0 20751 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_15 : rangeOk 1585 exc10_8_0 20876 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_16 : rangeOk 1585 exc10_8_0 21001 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_17 : rangeOk 1585 exc10_8_0 21126 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_18 : rangeOk 1585 exc10_8_0 21251 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_19 : rangeOk 1585 exc10_8_0 21376 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_20 : rangeOk 1585 exc10_8_0 21501 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_21 : rangeOk 1585 exc10_8_0 21626 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_22 : rangeOk 1585 exc10_8_0 21751 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_23 : rangeOk 1585 exc10_8_0 21876 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_24 : rangeOk 1585 exc10_8_0 22001 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_25 : rangeOk 1585 exc10_8_0 22126 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_26 : rangeOk 1585 exc10_8_0 22251 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_27 : rangeOk 1585 exc10_8_0 22376 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_28 : rangeOk 1585 exc10_8_0 22501 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_29 : rangeOk 1585 exc10_8_0 22626 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_30 : rangeOk 1585 exc10_8_0 22751 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_31 : rangeOk 1585 exc10_8_0 22876 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_32 : rangeOk 1585 exc10_8_0 23001 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_33 : rangeOk 1585 exc10_8_0 23126 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_34 : rangeOk 1585 exc10_8_0 23251 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_35 : rangeOk 1585 exc10_8_0 23376 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_36 : rangeOk 1585 exc10_8_0 23501 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_37 : rangeOk 1585 exc10_8_0 23626 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_38 : rangeOk 1585 exc10_8_0 23751 125 = true := by unfold exc10_8_0; decide +kernel
private theorem b8_0_39 : rangeOk 1585 exc10_8_0 23876 125 = true := by unfold exc10_8_0; decide +kernel
private theorem grp8_0 (w : ℕ) (hlo : 19001 ≤ w) (hhi : w < 24001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_0 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 19001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_0 125 19001 w b8_0_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19126 w b8_0_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19251 w b8_0_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19376 w b8_0_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19501 w b8_0_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19626 w b8_0_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19751 w b8_0_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 19876 w b8_0_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20001 w b8_0_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20126 w b8_0_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20251 w b8_0_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20376 w b8_0_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20501 w b8_0_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20626 w b8_0_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20751 w b8_0_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 20876 w b8_0_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21001 w b8_0_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21126 w b8_0_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21251 w b8_0_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21376 w b8_0_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21501 w b8_0_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21626 w b8_0_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21751 w b8_0_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 21876 w b8_0_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22001 w b8_0_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22126 w b8_0_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22251 w b8_0_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22376 w b8_0_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22501 w b8_0_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22626 w b8_0_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22751 w b8_0_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 22876 w b8_0_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23001 w b8_0_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23126 w b8_0_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23251 w b8_0_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23376 w b8_0_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23501 w b8_0_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23626 w b8_0_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23751 w b8_0_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_0 125 23876 w b8_0_39 (by omega) (by omega)

private theorem b8_1_0 : rangeOk 1585 exc10_8_1 24001 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_1 : rangeOk 1585 exc10_8_1 24126 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_2 : rangeOk 1585 exc10_8_1 24251 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_3 : rangeOk 1585 exc10_8_1 24376 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_4 : rangeOk 1585 exc10_8_1 24501 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_5 : rangeOk 1585 exc10_8_1 24626 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_6 : rangeOk 1585 exc10_8_1 24751 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_7 : rangeOk 1585 exc10_8_1 24876 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_8 : rangeOk 1585 exc10_8_1 25001 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_9 : rangeOk 1585 exc10_8_1 25126 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_10 : rangeOk 1585 exc10_8_1 25251 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_11 : rangeOk 1585 exc10_8_1 25376 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_12 : rangeOk 1585 exc10_8_1 25501 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_13 : rangeOk 1585 exc10_8_1 25626 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_14 : rangeOk 1585 exc10_8_1 25751 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_15 : rangeOk 1585 exc10_8_1 25876 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_16 : rangeOk 1585 exc10_8_1 26001 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_17 : rangeOk 1585 exc10_8_1 26126 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_18 : rangeOk 1585 exc10_8_1 26251 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_19 : rangeOk 1585 exc10_8_1 26376 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_20 : rangeOk 1585 exc10_8_1 26501 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_21 : rangeOk 1585 exc10_8_1 26626 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_22 : rangeOk 1585 exc10_8_1 26751 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_23 : rangeOk 1585 exc10_8_1 26876 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_24 : rangeOk 1585 exc10_8_1 27001 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_25 : rangeOk 1585 exc10_8_1 27126 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_26 : rangeOk 1585 exc10_8_1 27251 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_27 : rangeOk 1585 exc10_8_1 27376 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_28 : rangeOk 1585 exc10_8_1 27501 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_29 : rangeOk 1585 exc10_8_1 27626 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_30 : rangeOk 1585 exc10_8_1 27751 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_31 : rangeOk 1585 exc10_8_1 27876 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_32 : rangeOk 1585 exc10_8_1 28001 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_33 : rangeOk 1585 exc10_8_1 28126 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_34 : rangeOk 1585 exc10_8_1 28251 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_35 : rangeOk 1585 exc10_8_1 28376 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_36 : rangeOk 1585 exc10_8_1 28501 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_37 : rangeOk 1585 exc10_8_1 28626 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_38 : rangeOk 1585 exc10_8_1 28751 125 = true := by unfold exc10_8_1; decide +kernel
private theorem b8_1_39 : rangeOk 1585 exc10_8_1 28876 125 = true := by unfold exc10_8_1; decide +kernel
private theorem grp8_1 (w : ℕ) (hlo : 24001 ≤ w) (hhi : w < 29001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_1 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 24001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_1 125 24001 w b8_1_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24126 w b8_1_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24251 w b8_1_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24376 w b8_1_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24501 w b8_1_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24626 w b8_1_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24751 w b8_1_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 24876 w b8_1_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25001 w b8_1_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25126 w b8_1_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25251 w b8_1_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25376 w b8_1_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25501 w b8_1_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25626 w b8_1_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25751 w b8_1_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 25876 w b8_1_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26001 w b8_1_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26126 w b8_1_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26251 w b8_1_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26376 w b8_1_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26501 w b8_1_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26626 w b8_1_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26751 w b8_1_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 26876 w b8_1_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27001 w b8_1_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27126 w b8_1_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27251 w b8_1_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27376 w b8_1_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27501 w b8_1_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27626 w b8_1_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27751 w b8_1_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 27876 w b8_1_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28001 w b8_1_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28126 w b8_1_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28251 w b8_1_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28376 w b8_1_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28501 w b8_1_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28626 w b8_1_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28751 w b8_1_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_1 125 28876 w b8_1_39 (by omega) (by omega)

private theorem b8_2_0 : rangeOk 1585 exc10_8_2 29001 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_1 : rangeOk 1585 exc10_8_2 29126 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_2 : rangeOk 1585 exc10_8_2 29251 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_3 : rangeOk 1585 exc10_8_2 29376 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_4 : rangeOk 1585 exc10_8_2 29501 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_5 : rangeOk 1585 exc10_8_2 29626 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_6 : rangeOk 1585 exc10_8_2 29751 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_7 : rangeOk 1585 exc10_8_2 29876 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_8 : rangeOk 1585 exc10_8_2 30001 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_9 : rangeOk 1585 exc10_8_2 30126 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_10 : rangeOk 1585 exc10_8_2 30251 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_11 : rangeOk 1585 exc10_8_2 30376 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_12 : rangeOk 1585 exc10_8_2 30501 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_13 : rangeOk 1585 exc10_8_2 30626 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_14 : rangeOk 1585 exc10_8_2 30751 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_15 : rangeOk 1585 exc10_8_2 30876 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_16 : rangeOk 1585 exc10_8_2 31001 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_17 : rangeOk 1585 exc10_8_2 31126 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_18 : rangeOk 1585 exc10_8_2 31251 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_19 : rangeOk 1585 exc10_8_2 31376 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_20 : rangeOk 1585 exc10_8_2 31501 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_21 : rangeOk 1585 exc10_8_2 31626 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_22 : rangeOk 1585 exc10_8_2 31751 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_23 : rangeOk 1585 exc10_8_2 31876 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_24 : rangeOk 1585 exc10_8_2 32001 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_25 : rangeOk 1585 exc10_8_2 32126 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_26 : rangeOk 1585 exc10_8_2 32251 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_27 : rangeOk 1585 exc10_8_2 32376 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_28 : rangeOk 1585 exc10_8_2 32501 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_29 : rangeOk 1585 exc10_8_2 32626 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_30 : rangeOk 1585 exc10_8_2 32751 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_31 : rangeOk 1585 exc10_8_2 32876 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_32 : rangeOk 1585 exc10_8_2 33001 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_33 : rangeOk 1585 exc10_8_2 33126 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_34 : rangeOk 1585 exc10_8_2 33251 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_35 : rangeOk 1585 exc10_8_2 33376 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_36 : rangeOk 1585 exc10_8_2 33501 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_37 : rangeOk 1585 exc10_8_2 33626 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_38 : rangeOk 1585 exc10_8_2 33751 125 = true := by unfold exc10_8_2; decide +kernel
private theorem b8_2_39 : rangeOk 1585 exc10_8_2 33876 125 = true := by unfold exc10_8_2; decide +kernel
private theorem grp8_2 (w : ℕ) (hlo : 29001 ≤ w) (hhi : w < 34001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_2 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 29001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_2 125 29001 w b8_2_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29126 w b8_2_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29251 w b8_2_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29376 w b8_2_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29501 w b8_2_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29626 w b8_2_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29751 w b8_2_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 29876 w b8_2_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30001 w b8_2_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30126 w b8_2_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30251 w b8_2_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30376 w b8_2_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30501 w b8_2_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30626 w b8_2_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30751 w b8_2_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 30876 w b8_2_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31001 w b8_2_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31126 w b8_2_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31251 w b8_2_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31376 w b8_2_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31501 w b8_2_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31626 w b8_2_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31751 w b8_2_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 31876 w b8_2_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32001 w b8_2_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32126 w b8_2_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32251 w b8_2_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32376 w b8_2_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32501 w b8_2_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32626 w b8_2_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32751 w b8_2_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 32876 w b8_2_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33001 w b8_2_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33126 w b8_2_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33251 w b8_2_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33376 w b8_2_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33501 w b8_2_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33626 w b8_2_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33751 w b8_2_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_2 125 33876 w b8_2_39 (by omega) (by omega)

private theorem b8_3_0 : rangeOk 1585 exc10_8_3 34001 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_1 : rangeOk 1585 exc10_8_3 34126 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_2 : rangeOk 1585 exc10_8_3 34251 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_3 : rangeOk 1585 exc10_8_3 34376 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_4 : rangeOk 1585 exc10_8_3 34501 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_5 : rangeOk 1585 exc10_8_3 34626 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_6 : rangeOk 1585 exc10_8_3 34751 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_7 : rangeOk 1585 exc10_8_3 34876 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_8 : rangeOk 1585 exc10_8_3 35001 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_9 : rangeOk 1585 exc10_8_3 35126 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_10 : rangeOk 1585 exc10_8_3 35251 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_11 : rangeOk 1585 exc10_8_3 35376 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_12 : rangeOk 1585 exc10_8_3 35501 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_13 : rangeOk 1585 exc10_8_3 35626 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_14 : rangeOk 1585 exc10_8_3 35751 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_15 : rangeOk 1585 exc10_8_3 35876 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_16 : rangeOk 1585 exc10_8_3 36001 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_17 : rangeOk 1585 exc10_8_3 36126 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_18 : rangeOk 1585 exc10_8_3 36251 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_19 : rangeOk 1585 exc10_8_3 36376 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_20 : rangeOk 1585 exc10_8_3 36501 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_21 : rangeOk 1585 exc10_8_3 36626 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_22 : rangeOk 1585 exc10_8_3 36751 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_23 : rangeOk 1585 exc10_8_3 36876 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_24 : rangeOk 1585 exc10_8_3 37001 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_25 : rangeOk 1585 exc10_8_3 37126 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_26 : rangeOk 1585 exc10_8_3 37251 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_27 : rangeOk 1585 exc10_8_3 37376 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_28 : rangeOk 1585 exc10_8_3 37501 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_29 : rangeOk 1585 exc10_8_3 37626 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_30 : rangeOk 1585 exc10_8_3 37751 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_31 : rangeOk 1585 exc10_8_3 37876 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_32 : rangeOk 1585 exc10_8_3 38001 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_33 : rangeOk 1585 exc10_8_3 38126 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_34 : rangeOk 1585 exc10_8_3 38251 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_35 : rangeOk 1585 exc10_8_3 38376 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_36 : rangeOk 1585 exc10_8_3 38501 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_37 : rangeOk 1585 exc10_8_3 38626 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_38 : rangeOk 1585 exc10_8_3 38751 125 = true := by unfold exc10_8_3; decide +kernel
private theorem b8_3_39 : rangeOk 1585 exc10_8_3 38876 125 = true := by unfold exc10_8_3; decide +kernel
private theorem grp8_3 (w : ℕ) (hlo : 34001 ≤ w) (hhi : w < 39001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_3 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 34001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_3 125 34001 w b8_3_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34126 w b8_3_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34251 w b8_3_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34376 w b8_3_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34501 w b8_3_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34626 w b8_3_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34751 w b8_3_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 34876 w b8_3_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35001 w b8_3_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35126 w b8_3_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35251 w b8_3_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35376 w b8_3_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35501 w b8_3_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35626 w b8_3_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35751 w b8_3_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 35876 w b8_3_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36001 w b8_3_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36126 w b8_3_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36251 w b8_3_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36376 w b8_3_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36501 w b8_3_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36626 w b8_3_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36751 w b8_3_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 36876 w b8_3_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37001 w b8_3_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37126 w b8_3_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37251 w b8_3_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37376 w b8_3_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37501 w b8_3_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37626 w b8_3_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37751 w b8_3_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 37876 w b8_3_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38001 w b8_3_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38126 w b8_3_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38251 w b8_3_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38376 w b8_3_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38501 w b8_3_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38626 w b8_3_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38751 w b8_3_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_3 125 38876 w b8_3_39 (by omega) (by omega)

private theorem b8_4_0 : rangeOk 1585 exc10_8_4 39001 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_1 : rangeOk 1585 exc10_8_4 39126 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_2 : rangeOk 1585 exc10_8_4 39251 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_3 : rangeOk 1585 exc10_8_4 39376 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_4 : rangeOk 1585 exc10_8_4 39501 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_5 : rangeOk 1585 exc10_8_4 39626 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_6 : rangeOk 1585 exc10_8_4 39751 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_7 : rangeOk 1585 exc10_8_4 39876 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_8 : rangeOk 1585 exc10_8_4 40001 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_9 : rangeOk 1585 exc10_8_4 40126 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_10 : rangeOk 1585 exc10_8_4 40251 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_11 : rangeOk 1585 exc10_8_4 40376 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_12 : rangeOk 1585 exc10_8_4 40501 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_13 : rangeOk 1585 exc10_8_4 40626 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_14 : rangeOk 1585 exc10_8_4 40751 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_15 : rangeOk 1585 exc10_8_4 40876 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_16 : rangeOk 1585 exc10_8_4 41001 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_17 : rangeOk 1585 exc10_8_4 41126 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_18 : rangeOk 1585 exc10_8_4 41251 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_19 : rangeOk 1585 exc10_8_4 41376 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_20 : rangeOk 1585 exc10_8_4 41501 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_21 : rangeOk 1585 exc10_8_4 41626 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_22 : rangeOk 1585 exc10_8_4 41751 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_23 : rangeOk 1585 exc10_8_4 41876 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_24 : rangeOk 1585 exc10_8_4 42001 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_25 : rangeOk 1585 exc10_8_4 42126 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_26 : rangeOk 1585 exc10_8_4 42251 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_27 : rangeOk 1585 exc10_8_4 42376 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_28 : rangeOk 1585 exc10_8_4 42501 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_29 : rangeOk 1585 exc10_8_4 42626 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_30 : rangeOk 1585 exc10_8_4 42751 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_31 : rangeOk 1585 exc10_8_4 42876 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_32 : rangeOk 1585 exc10_8_4 43001 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_33 : rangeOk 1585 exc10_8_4 43126 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_34 : rangeOk 1585 exc10_8_4 43251 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_35 : rangeOk 1585 exc10_8_4 43376 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_36 : rangeOk 1585 exc10_8_4 43501 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_37 : rangeOk 1585 exc10_8_4 43626 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_38 : rangeOk 1585 exc10_8_4 43751 125 = true := by unfold exc10_8_4; decide +kernel
private theorem b8_4_39 : rangeOk 1585 exc10_8_4 43876 125 = true := by unfold exc10_8_4; decide +kernel
private theorem grp8_4 (w : ℕ) (hlo : 39001 ≤ w) (hhi : w < 44001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_4 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 39001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_4 125 39001 w b8_4_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39126 w b8_4_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39251 w b8_4_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39376 w b8_4_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39501 w b8_4_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39626 w b8_4_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39751 w b8_4_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 39876 w b8_4_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40001 w b8_4_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40126 w b8_4_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40251 w b8_4_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40376 w b8_4_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40501 w b8_4_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40626 w b8_4_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40751 w b8_4_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 40876 w b8_4_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41001 w b8_4_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41126 w b8_4_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41251 w b8_4_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41376 w b8_4_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41501 w b8_4_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41626 w b8_4_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41751 w b8_4_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 41876 w b8_4_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42001 w b8_4_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42126 w b8_4_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42251 w b8_4_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42376 w b8_4_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42501 w b8_4_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42626 w b8_4_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42751 w b8_4_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 42876 w b8_4_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43001 w b8_4_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43126 w b8_4_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43251 w b8_4_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43376 w b8_4_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43501 w b8_4_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43626 w b8_4_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43751 w b8_4_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_4 125 43876 w b8_4_39 (by omega) (by omega)

private theorem b8_5_0 : rangeOk 1585 exc10_8_5 44001 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_1 : rangeOk 1585 exc10_8_5 44126 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_2 : rangeOk 1585 exc10_8_5 44251 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_3 : rangeOk 1585 exc10_8_5 44376 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_4 : rangeOk 1585 exc10_8_5 44501 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_5 : rangeOk 1585 exc10_8_5 44626 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_6 : rangeOk 1585 exc10_8_5 44751 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_7 : rangeOk 1585 exc10_8_5 44876 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_8 : rangeOk 1585 exc10_8_5 45001 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_9 : rangeOk 1585 exc10_8_5 45126 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_10 : rangeOk 1585 exc10_8_5 45251 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_11 : rangeOk 1585 exc10_8_5 45376 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_12 : rangeOk 1585 exc10_8_5 45501 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_13 : rangeOk 1585 exc10_8_5 45626 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_14 : rangeOk 1585 exc10_8_5 45751 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_15 : rangeOk 1585 exc10_8_5 45876 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_16 : rangeOk 1585 exc10_8_5 46001 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_17 : rangeOk 1585 exc10_8_5 46126 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_18 : rangeOk 1585 exc10_8_5 46251 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_19 : rangeOk 1585 exc10_8_5 46376 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_20 : rangeOk 1585 exc10_8_5 46501 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_21 : rangeOk 1585 exc10_8_5 46626 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_22 : rangeOk 1585 exc10_8_5 46751 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_23 : rangeOk 1585 exc10_8_5 46876 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_24 : rangeOk 1585 exc10_8_5 47001 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_25 : rangeOk 1585 exc10_8_5 47126 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_26 : rangeOk 1585 exc10_8_5 47251 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_27 : rangeOk 1585 exc10_8_5 47376 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_28 : rangeOk 1585 exc10_8_5 47501 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_29 : rangeOk 1585 exc10_8_5 47626 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_30 : rangeOk 1585 exc10_8_5 47751 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_31 : rangeOk 1585 exc10_8_5 47876 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_32 : rangeOk 1585 exc10_8_5 48001 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_33 : rangeOk 1585 exc10_8_5 48126 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_34 : rangeOk 1585 exc10_8_5 48251 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_35 : rangeOk 1585 exc10_8_5 48376 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_36 : rangeOk 1585 exc10_8_5 48501 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_37 : rangeOk 1585 exc10_8_5 48626 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_38 : rangeOk 1585 exc10_8_5 48751 125 = true := by unfold exc10_8_5; decide +kernel
private theorem b8_5_39 : rangeOk 1585 exc10_8_5 48876 125 = true := by unfold exc10_8_5; decide +kernel
private theorem grp8_5 (w : ℕ) (hlo : 44001 ≤ w) (hhi : w < 49001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_5 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 44001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_5 125 44001 w b8_5_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44126 w b8_5_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44251 w b8_5_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44376 w b8_5_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44501 w b8_5_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44626 w b8_5_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44751 w b8_5_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 44876 w b8_5_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45001 w b8_5_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45126 w b8_5_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45251 w b8_5_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45376 w b8_5_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45501 w b8_5_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45626 w b8_5_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45751 w b8_5_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 45876 w b8_5_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46001 w b8_5_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46126 w b8_5_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46251 w b8_5_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46376 w b8_5_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46501 w b8_5_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46626 w b8_5_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46751 w b8_5_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 46876 w b8_5_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47001 w b8_5_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47126 w b8_5_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47251 w b8_5_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47376 w b8_5_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47501 w b8_5_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47626 w b8_5_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47751 w b8_5_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 47876 w b8_5_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48001 w b8_5_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48126 w b8_5_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48251 w b8_5_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48376 w b8_5_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48501 w b8_5_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48626 w b8_5_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48751 w b8_5_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_5 125 48876 w b8_5_39 (by omega) (by omega)

private theorem b8_6_0 : rangeOk 1585 exc10_8_6 49001 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_1 : rangeOk 1585 exc10_8_6 49126 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_2 : rangeOk 1585 exc10_8_6 49251 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_3 : rangeOk 1585 exc10_8_6 49376 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_4 : rangeOk 1585 exc10_8_6 49501 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_5 : rangeOk 1585 exc10_8_6 49626 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_6 : rangeOk 1585 exc10_8_6 49751 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_7 : rangeOk 1585 exc10_8_6 49876 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_8 : rangeOk 1585 exc10_8_6 50001 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_9 : rangeOk 1585 exc10_8_6 50126 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_10 : rangeOk 1585 exc10_8_6 50251 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_11 : rangeOk 1585 exc10_8_6 50376 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_12 : rangeOk 1585 exc10_8_6 50501 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_13 : rangeOk 1585 exc10_8_6 50626 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_14 : rangeOk 1585 exc10_8_6 50751 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_15 : rangeOk 1585 exc10_8_6 50876 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_16 : rangeOk 1585 exc10_8_6 51001 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_17 : rangeOk 1585 exc10_8_6 51126 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_18 : rangeOk 1585 exc10_8_6 51251 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_19 : rangeOk 1585 exc10_8_6 51376 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_20 : rangeOk 1585 exc10_8_6 51501 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_21 : rangeOk 1585 exc10_8_6 51626 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_22 : rangeOk 1585 exc10_8_6 51751 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_23 : rangeOk 1585 exc10_8_6 51876 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_24 : rangeOk 1585 exc10_8_6 52001 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_25 : rangeOk 1585 exc10_8_6 52126 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_26 : rangeOk 1585 exc10_8_6 52251 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_27 : rangeOk 1585 exc10_8_6 52376 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_28 : rangeOk 1585 exc10_8_6 52501 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_29 : rangeOk 1585 exc10_8_6 52626 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_30 : rangeOk 1585 exc10_8_6 52751 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_31 : rangeOk 1585 exc10_8_6 52876 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_32 : rangeOk 1585 exc10_8_6 53001 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_33 : rangeOk 1585 exc10_8_6 53126 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_34 : rangeOk 1585 exc10_8_6 53251 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_35 : rangeOk 1585 exc10_8_6 53376 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_36 : rangeOk 1585 exc10_8_6 53501 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_37 : rangeOk 1585 exc10_8_6 53626 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_38 : rangeOk 1585 exc10_8_6 53751 125 = true := by unfold exc10_8_6; decide +kernel
private theorem b8_6_39 : rangeOk 1585 exc10_8_6 53876 125 = true := by unfold exc10_8_6; decide +kernel
private theorem grp8_6 (w : ℕ) (hlo : 49001 ≤ w) (hhi : w < 54001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_6 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 49001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_6 125 49001 w b8_6_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49126 w b8_6_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49251 w b8_6_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49376 w b8_6_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49501 w b8_6_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49626 w b8_6_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49751 w b8_6_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 49876 w b8_6_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50001 w b8_6_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50126 w b8_6_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50251 w b8_6_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50376 w b8_6_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50501 w b8_6_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50626 w b8_6_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50751 w b8_6_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 50876 w b8_6_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51001 w b8_6_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51126 w b8_6_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51251 w b8_6_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51376 w b8_6_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51501 w b8_6_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51626 w b8_6_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51751 w b8_6_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 51876 w b8_6_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52001 w b8_6_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52126 w b8_6_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52251 w b8_6_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52376 w b8_6_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52501 w b8_6_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52626 w b8_6_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52751 w b8_6_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 52876 w b8_6_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53001 w b8_6_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53126 w b8_6_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53251 w b8_6_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53376 w b8_6_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53501 w b8_6_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53626 w b8_6_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53751 w b8_6_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_6 125 53876 w b8_6_39 (by omega) (by omega)

private theorem b8_7_0 : rangeOk 1585 exc10_8_7 54001 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_1 : rangeOk 1585 exc10_8_7 54126 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_2 : rangeOk 1585 exc10_8_7 54251 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_3 : rangeOk 1585 exc10_8_7 54376 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_4 : rangeOk 1585 exc10_8_7 54501 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_5 : rangeOk 1585 exc10_8_7 54626 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_6 : rangeOk 1585 exc10_8_7 54751 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_7 : rangeOk 1585 exc10_8_7 54876 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_8 : rangeOk 1585 exc10_8_7 55001 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_9 : rangeOk 1585 exc10_8_7 55126 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_10 : rangeOk 1585 exc10_8_7 55251 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_11 : rangeOk 1585 exc10_8_7 55376 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_12 : rangeOk 1585 exc10_8_7 55501 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_13 : rangeOk 1585 exc10_8_7 55626 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_14 : rangeOk 1585 exc10_8_7 55751 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_15 : rangeOk 1585 exc10_8_7 55876 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_16 : rangeOk 1585 exc10_8_7 56001 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_17 : rangeOk 1585 exc10_8_7 56126 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_18 : rangeOk 1585 exc10_8_7 56251 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_19 : rangeOk 1585 exc10_8_7 56376 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_20 : rangeOk 1585 exc10_8_7 56501 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_21 : rangeOk 1585 exc10_8_7 56626 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_22 : rangeOk 1585 exc10_8_7 56751 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_23 : rangeOk 1585 exc10_8_7 56876 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_24 : rangeOk 1585 exc10_8_7 57001 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_25 : rangeOk 1585 exc10_8_7 57126 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_26 : rangeOk 1585 exc10_8_7 57251 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_27 : rangeOk 1585 exc10_8_7 57376 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_28 : rangeOk 1585 exc10_8_7 57501 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_29 : rangeOk 1585 exc10_8_7 57626 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_30 : rangeOk 1585 exc10_8_7 57751 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_31 : rangeOk 1585 exc10_8_7 57876 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_32 : rangeOk 1585 exc10_8_7 58001 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_33 : rangeOk 1585 exc10_8_7 58126 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_34 : rangeOk 1585 exc10_8_7 58251 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_35 : rangeOk 1585 exc10_8_7 58376 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_36 : rangeOk 1585 exc10_8_7 58501 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_37 : rangeOk 1585 exc10_8_7 58626 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_38 : rangeOk 1585 exc10_8_7 58751 125 = true := by unfold exc10_8_7; decide +kernel
private theorem b8_7_39 : rangeOk 1585 exc10_8_7 58876 125 = true := by unfold exc10_8_7; decide +kernel
private theorem grp8_7 (w : ℕ) (hlo : 54001 ≤ w) (hhi : w < 59001) :
    w % 3 = 0 ∨ hasTwo 10 ((1585 * w) % 3 ^ 10) = true ∨ w ∈ exc10_8_7 := by
  obtain ⟨j, hj_eq⟩ : ∃ j, (w - 54001) / 125 = j := ⟨_, rfl⟩
  have hj : j < 40 := by omega
  interval_cases j
  · exact rangeOk_sound 1585 exc10_8_7 125 54001 w b8_7_0 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54126 w b8_7_1 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54251 w b8_7_2 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54376 w b8_7_3 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54501 w b8_7_4 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54626 w b8_7_5 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54751 w b8_7_6 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 54876 w b8_7_7 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55001 w b8_7_8 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55126 w b8_7_9 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55251 w b8_7_10 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55376 w b8_7_11 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55501 w b8_7_12 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55626 w b8_7_13 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55751 w b8_7_14 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 55876 w b8_7_15 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56001 w b8_7_16 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56126 w b8_7_17 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56251 w b8_7_18 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56376 w b8_7_19 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56501 w b8_7_20 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56626 w b8_7_21 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56751 w b8_7_22 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 56876 w b8_7_23 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57001 w b8_7_24 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57126 w b8_7_25 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57251 w b8_7_26 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57376 w b8_7_27 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57501 w b8_7_28 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57626 w b8_7_29 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57751 w b8_7_30 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 57876 w b8_7_31 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58001 w b8_7_32 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58126 w b8_7_33 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58251 w b8_7_34 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58376 w b8_7_35 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58501 w b8_7_36 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58626 w b8_7_37 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58751 w b8_7_38 (by omega) (by omega)
  · exact rangeOk_sound 1585 exc10_8_7 125 58876 w b8_7_39 (by omega) (by omega)

private theorem exc15_2_0_ok : ∀ w ∈ exc10_2_0, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_0 exc15_2; decide +kernel
private theorem exc20_2_0_ok : ∀ w ∈ exc10_2_0, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_0 exc20_2; decide +kernel
private theorem exc25_2_0_ok : ∀ w ∈ exc10_2_0, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_0; decide +kernel
private theorem exc15_2_1_ok : ∀ w ∈ exc10_2_1, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_1 exc15_2; decide +kernel
private theorem exc20_2_1_ok : ∀ w ∈ exc10_2_1, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_1 exc20_2; decide +kernel
private theorem exc25_2_1_ok : ∀ w ∈ exc10_2_1, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_1; decide +kernel
private theorem exc15_2_2_ok : ∀ w ∈ exc10_2_2, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_2 exc15_2; decide +kernel
private theorem exc20_2_2_ok : ∀ w ∈ exc10_2_2, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_2 exc20_2; decide +kernel
private theorem exc25_2_2_ok : ∀ w ∈ exc10_2_2, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_2; decide +kernel
private theorem exc15_2_3_ok : ∀ w ∈ exc10_2_3, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_3 exc15_2; decide +kernel
private theorem exc20_2_3_ok : ∀ w ∈ exc10_2_3, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_3 exc20_2; decide +kernel
private theorem exc25_2_3_ok : ∀ w ∈ exc10_2_3, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_3; decide +kernel
private theorem exc15_2_4_ok : ∀ w ∈ exc10_2_4, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_4 exc15_2; decide +kernel
private theorem exc20_2_4_ok : ∀ w ∈ exc10_2_4, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_4 exc20_2; decide +kernel
private theorem exc25_2_4_ok : ∀ w ∈ exc10_2_4, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_4; decide +kernel
private theorem exc15_2_5_ok : ∀ w ∈ exc10_2_5, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_5 exc15_2; decide +kernel
private theorem exc20_2_5_ok : ∀ w ∈ exc10_2_5, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_5 exc20_2; decide +kernel
private theorem exc25_2_5_ok : ∀ w ∈ exc10_2_5, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_5; decide +kernel
private theorem exc15_2_6_ok : ∀ w ∈ exc10_2_6, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_6 exc15_2; decide +kernel
private theorem exc20_2_6_ok : ∀ w ∈ exc10_2_6, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_6 exc20_2; decide +kernel
private theorem exc25_2_6_ok : ∀ w ∈ exc10_2_6, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_6; decide +kernel
private theorem exc15_2_7_ok : ∀ w ∈ exc10_2_7, w ∈ exc15_2 ∨ hasTwo 15 ((8730973 * w) % 3 ^ 15) = true := by unfold exc10_2_7 exc15_2; decide +kernel
private theorem exc20_2_7_ok : ∀ w ∈ exc10_2_7, w ∈ exc20_2 ∨ hasTwo 20 ((941409928 * w) % 3 ^ 20) = true := by unfold exc10_2_7 exc20_2; decide +kernel
private theorem exc25_2_7_ok : ∀ w ∈ exc10_2_7, hasTwo 25 ((293831299612 * w) % 3 ^ 25) = true := by unfold exc10_2_7; decide +kernel

private theorem exc15_8_0_ok : ∀ w ∈ exc10_8_0, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_0 exc15_8; decide +kernel
private theorem exc20_8_0_ok : ∀ w ∈ exc10_8_0, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_0 exc20_8; decide +kernel
private theorem exc25_8_0_ok : ∀ w ∈ exc10_8_0, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_0 exc25_8; decide +kernel
private theorem exc30_8_0_ok : ∀ w ∈ exc10_8_0, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_0; decide +kernel
private theorem exc15_8_1_ok : ∀ w ∈ exc10_8_1, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_1 exc15_8; decide +kernel
private theorem exc20_8_1_ok : ∀ w ∈ exc10_8_1, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_1 exc20_8; decide +kernel
private theorem exc25_8_1_ok : ∀ w ∈ exc10_8_1, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_1 exc25_8; decide +kernel
private theorem exc30_8_1_ok : ∀ w ∈ exc10_8_1, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_1; decide +kernel
private theorem exc15_8_2_ok : ∀ w ∈ exc10_8_2, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_2 exc15_8; decide +kernel
private theorem exc20_8_2_ok : ∀ w ∈ exc10_8_2, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_2 exc20_8; decide +kernel
private theorem exc25_8_2_ok : ∀ w ∈ exc10_8_2, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_2 exc25_8; decide +kernel
private theorem exc30_8_2_ok : ∀ w ∈ exc10_8_2, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_2; decide +kernel
private theorem exc15_8_3_ok : ∀ w ∈ exc10_8_3, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_3 exc15_8; decide +kernel
private theorem exc20_8_3_ok : ∀ w ∈ exc10_8_3, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_3 exc20_8; decide +kernel
private theorem exc25_8_3_ok : ∀ w ∈ exc10_8_3, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_3 exc25_8; decide +kernel
private theorem exc30_8_3_ok : ∀ w ∈ exc10_8_3, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_3; decide +kernel
private theorem exc15_8_4_ok : ∀ w ∈ exc10_8_4, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_4 exc15_8; decide +kernel
private theorem exc20_8_4_ok : ∀ w ∈ exc10_8_4, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_4 exc20_8; decide +kernel
private theorem exc25_8_4_ok : ∀ w ∈ exc10_8_4, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_4 exc25_8; decide +kernel
private theorem exc30_8_4_ok : ∀ w ∈ exc10_8_4, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_4; decide +kernel
private theorem exc15_8_5_ok : ∀ w ∈ exc10_8_5, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_5 exc15_8; decide +kernel
private theorem exc20_8_5_ok : ∀ w ∈ exc10_8_5, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_5 exc20_8; decide +kernel
private theorem exc25_8_5_ok : ∀ w ∈ exc10_8_5, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_5 exc25_8; decide +kernel
private theorem exc30_8_5_ok : ∀ w ∈ exc10_8_5, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_5; decide +kernel
private theorem exc15_8_6_ok : ∀ w ∈ exc10_8_6, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_6 exc15_8; decide +kernel
private theorem exc20_8_6_ok : ∀ w ∈ exc10_8_6, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_6 exc20_8; decide +kernel
private theorem exc25_8_6_ok : ∀ w ∈ exc10_8_6, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_6 exc25_8; decide +kernel
private theorem exc30_8_6_ok : ∀ w ∈ exc10_8_6, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_6; decide +kernel
private theorem exc15_8_7_ok : ∀ w ∈ exc10_8_7, w ∈ exc15_8 ∨ hasTwo 15 ((13523806 * w) % 3 ^ 15) = true := by unfold exc10_8_7 exc15_8; decide +kernel
private theorem exc20_8_7_ok : ∀ w ∈ exc10_8_7, w ∈ exc20_8 ∨ hasTwo 20 ((974900575 * w) % 3 ^ 20) = true := by unfold exc10_8_7 exc20_8; decide +kernel
private theorem exc25_8_7_ok : ∀ w ∈ exc10_8_7, w ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * w) % 3 ^ 25) = true := by unfold exc10_8_7 exc25_8; decide +kernel
private theorem exc30_8_7_ok : ∀ w ∈ exc10_8_7, hasTwo 30 ((187415636454325 * w) % 3 ^ 30) = true := by unfold exc10_8_7; decide +kernel

private theorem dir2_9_0 : exListOk 2 9 exc10_2_0 := by unfold exListOk exc10_2_0; decide +kernel
private theorem dir2_9_1 : exListOk 2 9 exc10_2_1 := by unfold exListOk exc10_2_1; decide +kernel
private theorem dir2_9_2 : exListOk 2 9 exc10_2_2 := by unfold exListOk exc10_2_2; decide +kernel
private theorem dir2_9_3 : exListOk 2 9 exc10_2_3 := by unfold exListOk exc10_2_3; decide +kernel
private theorem dir2_9_4 : exListOk 2 9 exc10_2_4 := by unfold exListOk exc10_2_4; decide +kernel
private theorem dir2_9_5 : exListOk 2 9 exc10_2_5 := by unfold exListOk exc10_2_5; decide +kernel
private theorem dir2_9_6 : exListOk 2 9 exc10_2_6 := by unfold exListOk exc10_2_6; decide +kernel
private theorem dir2_9_7 : exListOk 2 9 exc10_2_7 := by unfold exListOk exc10_2_7; decide +kernel
private theorem dir2_10_0 : exListOk 2 10 exc10_2_0 := by unfold exListOk exc10_2_0; decide +kernel
private theorem dir2_10_1 : exListOk 2 10 exc10_2_1 := by unfold exListOk exc10_2_1; decide +kernel
private theorem dir2_10_2 : exListOk 2 10 exc10_2_2 := by unfold exListOk exc10_2_2; decide +kernel
private theorem dir2_10_3 : exListOk 2 10 exc10_2_3 := by unfold exListOk exc10_2_3; decide +kernel
private theorem dir2_10_4 : exListOk 2 10 exc10_2_4 := by unfold exListOk exc10_2_4; decide +kernel
private theorem dir2_10_5 : exListOk 2 10 exc10_2_5 := by unfold exListOk exc10_2_5; decide +kernel
private theorem dir2_10_6 : exListOk 2 10 exc10_2_6 := by unfold exListOk exc10_2_6; decide +kernel
private theorem dir2_10_7 : exListOk 2 10 exc10_2_7 := by unfold exListOk exc10_2_7; decide +kernel
private theorem dir2_11_0 : exListOk 2 11 exc10_2_0 := by unfold exListOk exc10_2_0; decide +kernel
private theorem dir2_11_1 : exListOk 2 11 exc10_2_1 := by unfold exListOk exc10_2_1; decide +kernel
private theorem dir2_11_2 : exListOk 2 11 exc10_2_2 := by unfold exListOk exc10_2_2; decide +kernel
private theorem dir2_11_3 : exListOk 2 11 exc10_2_3 := by unfold exListOk exc10_2_3; decide +kernel
private theorem dir2_11_4 : exListOk 2 11 exc10_2_4 := by unfold exListOk exc10_2_4; decide +kernel
private theorem dir2_11_5 : exListOk 2 11 exc10_2_5 := by unfold exListOk exc10_2_5; decide +kernel
private theorem dir2_11_6 : exListOk 2 11 exc10_2_6 := by unfold exListOk exc10_2_6; decide +kernel
private theorem dir2_11_7 : exListOk 2 11 exc10_2_7 := by unfold exListOk exc10_2_7; decide +kernel
private theorem dir2_12_0 : exListOk 2 12 exc10_2_0 := by unfold exListOk exc10_2_0; decide +kernel
private theorem dir2_12_1 : exListOk 2 12 exc10_2_1 := by unfold exListOk exc10_2_1; decide +kernel
private theorem dir2_12_2 : exListOk 2 12 exc10_2_2 := by unfold exListOk exc10_2_2; decide +kernel
private theorem dir2_12_3 : exListOk 2 12 exc10_2_3 := by unfold exListOk exc10_2_3; decide +kernel
private theorem dir2_12_4 : exListOk 2 12 exc10_2_4 := by unfold exListOk exc10_2_4; decide +kernel
private theorem dir2_12_5 : exListOk 2 12 exc10_2_5 := by unfold exListOk exc10_2_5; decide +kernel
private theorem dir2_12_6 : exListOk 2 12 exc10_2_6 := by unfold exListOk exc10_2_6; decide +kernel
private theorem dir2_12_7 : exListOk 2 12 exc10_2_7 := by unfold exListOk exc10_2_7; decide +kernel
private theorem dir2_13_0 : exListOk 2 13 exc10_2_0 := by unfold exListOk exc10_2_0; decide +kernel
private theorem dir2_13_1 : exListOk 2 13 exc10_2_1 := by unfold exListOk exc10_2_1; decide +kernel
private theorem dir2_13_2 : exListOk 2 13 exc10_2_2 := by unfold exListOk exc10_2_2; decide +kernel
private theorem dir2_13_3 : exListOk 2 13 exc10_2_3 := by unfold exListOk exc10_2_3; decide +kernel
private theorem dir2_13_4 : exListOk 2 13 exc10_2_4 := by unfold exListOk exc10_2_4; decide +kernel
private theorem dir2_13_5 : exListOk 2 13 exc10_2_5 := by unfold exListOk exc10_2_5; decide +kernel
private theorem dir2_13_6 : exListOk 2 13 exc10_2_6 := by unfold exListOk exc10_2_6; decide +kernel
private theorem dir2_13_7 : exListOk 2 13 exc10_2_7 := by unfold exListOk exc10_2_7; decide +kernel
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
private theorem dir8_9_0 : exListOk 8 9 exc10_8_0 := by unfold exListOk exc10_8_0; decide +kernel
private theorem dir8_9_1 : exListOk 8 9 exc10_8_1 := by unfold exListOk exc10_8_1; decide +kernel
private theorem dir8_9_2 : exListOk 8 9 exc10_8_2 := by unfold exListOk exc10_8_2; decide +kernel
private theorem dir8_9_3 : exListOk 8 9 exc10_8_3 := by unfold exListOk exc10_8_3; decide +kernel
private theorem dir8_9_4 : exListOk 8 9 exc10_8_4 := by unfold exListOk exc10_8_4; decide +kernel
private theorem dir8_9_5 : exListOk 8 9 exc10_8_5 := by unfold exListOk exc10_8_5; decide +kernel
private theorem dir8_9_6 : exListOk 8 9 exc10_8_6 := by unfold exListOk exc10_8_6; decide +kernel
private theorem dir8_9_7 : exListOk 8 9 exc10_8_7 := by unfold exListOk exc10_8_7; decide +kernel
private theorem dir8_10_0 : exListOk 8 10 exc10_8_0 := by unfold exListOk exc10_8_0; decide +kernel
private theorem dir8_10_1 : exListOk 8 10 exc10_8_1 := by unfold exListOk exc10_8_1; decide +kernel
private theorem dir8_10_2 : exListOk 8 10 exc10_8_2 := by unfold exListOk exc10_8_2; decide +kernel
private theorem dir8_10_3 : exListOk 8 10 exc10_8_3 := by unfold exListOk exc10_8_3; decide +kernel
private theorem dir8_10_4 : exListOk 8 10 exc10_8_4 := by unfold exListOk exc10_8_4; decide +kernel
private theorem dir8_10_5 : exListOk 8 10 exc10_8_5 := by unfold exListOk exc10_8_5; decide +kernel
private theorem dir8_10_6 : exListOk 8 10 exc10_8_6 := by unfold exListOk exc10_8_6; decide +kernel
private theorem dir8_10_7 : exListOk 8 10 exc10_8_7 := by unfold exListOk exc10_8_7; decide +kernel
private theorem dir8_11_0 : exListOk 8 11 exc10_8_0 := by unfold exListOk exc10_8_0; decide +kernel
private theorem dir8_11_1 : exListOk 8 11 exc10_8_1 := by unfold exListOk exc10_8_1; decide +kernel
private theorem dir8_11_2 : exListOk 8 11 exc10_8_2 := by unfold exListOk exc10_8_2; decide +kernel
private theorem dir8_11_3 : exListOk 8 11 exc10_8_3 := by unfold exListOk exc10_8_3; decide +kernel
private theorem dir8_11_4 : exListOk 8 11 exc10_8_4 := by unfold exListOk exc10_8_4; decide +kernel
private theorem dir8_11_5 : exListOk 8 11 exc10_8_5 := by unfold exListOk exc10_8_5; decide +kernel
private theorem dir8_11_6 : exListOk 8 11 exc10_8_6 := by unfold exListOk exc10_8_6; decide +kernel
private theorem dir8_11_7 : exListOk 8 11 exc10_8_7 := by unfold exListOk exc10_8_7; decide +kernel
private theorem dir8_12_0 : exListOk 8 12 exc10_8_0 := by unfold exListOk exc10_8_0; decide +kernel
private theorem dir8_12_1 : exListOk 8 12 exc10_8_1 := by unfold exListOk exc10_8_1; decide +kernel
private theorem dir8_12_2 : exListOk 8 12 exc10_8_2 := by unfold exListOk exc10_8_2; decide +kernel
private theorem dir8_12_3 : exListOk 8 12 exc10_8_3 := by unfold exListOk exc10_8_3; decide +kernel
private theorem dir8_12_4 : exListOk 8 12 exc10_8_4 := by unfold exListOk exc10_8_4; decide +kernel
private theorem dir8_12_5 : exListOk 8 12 exc10_8_5 := by unfold exListOk exc10_8_5; decide +kernel
private theorem dir8_12_6 : exListOk 8 12 exc10_8_6 := by unfold exListOk exc10_8_6; decide +kernel
private theorem dir8_12_7 : exListOk 8 12 exc10_8_7 := by unfold exListOk exc10_8_7; decide +kernel
private theorem dir8_13_0 : exListOk 8 13 exc10_8_0 := by unfold exListOk exc10_8_0; decide +kernel
private theorem dir8_13_1 : exListOk 8 13 exc10_8_1 := by unfold exListOk exc10_8_1; decide +kernel
private theorem dir8_13_2 : exListOk 8 13 exc10_8_2 := by unfold exListOk exc10_8_2; decide +kernel
private theorem dir8_13_3 : exListOk 8 13 exc10_8_3 := by unfold exListOk exc10_8_3; decide +kernel
private theorem dir8_13_4 : exListOk 8 13 exc10_8_4 := by unfold exListOk exc10_8_4; decide +kernel
private theorem dir8_13_5 : exListOk 8 13 exc10_8_5 := by unfold exListOk exc10_8_5; decide +kernel
private theorem dir8_13_6 : exListOk 8 13 exc10_8_6 := by unfold exListOk exc10_8_6; decide +kernel
private theorem dir8_13_7 : exListOk 8 13 exc10_8_7 := by unfold exListOk exc10_8_7; decide +kernel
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
private theorem dir8_24 : exListOk 8 24 exc25_8 := by unfold exListOk exc25_8; decide +kernel
private theorem dir8_25 : exListOk 8 25 exc25_8 := by unfold exListOk exc25_8; decide +kernel
private theorem dir8_26 : exListOk 8 26 exc25_8 := by unfold exListOk exc25_8; decide +kernel
private theorem dir8_27 : exListOk 8 27 exc25_8 := by unfold exListOk exc25_8; decide +kernel
private theorem dir8_28 : exListOk 8 28 exc25_8 := by unfold exListOk exc25_8; decide +kernel

private theorem solve_shift2_exc (v w : ℕ) (hv : 9 ≤ v) (hlt : w < 2 ^ 16)
    (ws : List ℕ) (hw : w ∈ ws)
    (h15 : ∀ x ∈ ws, x ∈ exc15_2 ∨ hasTwo 15 ((8730973 * x) % 3 ^ 15) = true)
    (h20 : ∀ x ∈ ws, x ∈ exc20_2 ∨ hasTwo 20 ((941409928 * x) % 3 ^ 20) = true)
    (h25 : ∀ x ∈ ws, hasTwo 25 ((293831299612 * x) % 3 ^ 25) = true)
    (d9 : exListOk 2 9 ws) (d10 : exListOk 2 10 ws) (d11 : exListOk 2 11 ws)
    (d12 : exListOk 2 12 ws) (d13 : exListOk 2 13 ws) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  by_cases hv24 : 24 ≤ v
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ (h25 w hw)
    exact valDigit2_25 v w i hv24 hi hd
  · by_cases hv19 : 19 ≤ v
    · rcases h20 w hw with hexc20 | hok20
      · interval_cases v
        · exact exListOk_sound 2 19 exc20_2 dir2_19 w hexc20 hlt
        · exact exListOk_sound 2 20 exc20_2 dir2_20 w hexc20 hlt
        · exact exListOk_sound 2 21 exc20_2 dir2_21 w hexc20 hlt
        · exact exListOk_sound 2 22 exc20_2 dir2_22 w hexc20 hlt
        · exact exListOk_sound 2 23 exc20_2 dir2_23 w hexc20 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ hok20
        exact valDigit2_20 v w i hv19 hi hd
    · by_cases hv14 : 14 ≤ v
      · rcases h15 w hw with hexc15 | hok15
        · interval_cases v
          · exact exListOk_sound 2 14 exc15_2 dir2_14 w hexc15 hlt
          · exact exListOk_sound 2 15 exc15_2 dir2_15 w hexc15 hlt
          · exact exListOk_sound 2 16 exc15_2 dir2_16 w hexc15 hlt
          · exact exListOk_sound 2 17 exc15_2 dir2_17 w hexc15 hlt
          · exact exListOk_sound 2 18 exc15_2 dir2_18 w hexc15 hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hok15
          exact valDigit2_15 v w i hv14 hi hd
      · interval_cases v
        · exact exListOk_sound 2 9 ws d9 w hw hlt
        · exact exListOk_sound 2 10 ws d10 w hw hlt
        · exact exListOk_sound 2 11 ws d11 w hw hlt
        · exact exListOk_sound 2 12 ws d12 w hw hlt
        · exact exListOk_sound 2 13 ws d13 w hw hlt

private theorem solve_shift8_exc (v w : ℕ) (hv : 9 ≤ v) (hlt : w < 2 ^ 16)
    (ws : List ℕ) (hw : w ∈ ws)
    (h15 : ∀ x ∈ ws, x ∈ exc15_8 ∨ hasTwo 15 ((13523806 * x) % 3 ^ 15) = true)
    (h20 : ∀ x ∈ ws, x ∈ exc20_8 ∨ hasTwo 20 ((974900575 * x) % 3 ^ 20) = true)
    (h25 : ∀ x ∈ ws, x ∈ exc25_8 ∨ hasTwo 25 ((164853767422 * x) % 3 ^ 25) = true)
    (h30 : ∀ x ∈ ws, hasTwo 30 ((187415636454325 * x) % 3 ^ 30) = true)
    (d9 : exListOk 8 9 ws) (d10 : exListOk 8 10 ws) (d11 : exListOk 8 11 ws)
    (d12 : exListOk 8 12 ws) (d13 : exListOk 8 13 ws) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  by_cases hv29 : 29 ≤ v
  · obtain ⟨i, hi, hd⟩ := hasTwoSound 30 _ (h30 w hw)
    exact valDigit8_30 v w i hv29 hi hd
  · by_cases hv24 : 24 ≤ v
    · rcases h25 w hw with hexc25 | hok25
      · interval_cases v
        · exact exListOk_sound 8 24 exc25_8 dir8_24 w hexc25 hlt
        · exact exListOk_sound 8 25 exc25_8 dir8_25 w hexc25 hlt
        · exact exListOk_sound 8 26 exc25_8 dir8_26 w hexc25 hlt
        · exact exListOk_sound 8 27 exc25_8 dir8_27 w hexc25 hlt
        · exact exListOk_sound 8 28 exc25_8 dir8_28 w hexc25 hlt
      · obtain ⟨i, hi, hd⟩ := hasTwoSound 25 _ hok25
        exact valDigit8_25 v w i hv24 hi hd
    · by_cases hv19 : 19 ≤ v
      · rcases h20 w hw with hexc20 | hok20
        · interval_cases v
          · exact exListOk_sound 8 19 exc20_8 dir8_19 w hexc20 hlt
          · exact exListOk_sound 8 20 exc20_8 dir8_20 w hexc20 hlt
          · exact exListOk_sound 8 21 exc20_8 dir8_21 w hexc20 hlt
          · exact exListOk_sound 8 22 exc20_8 dir8_22 w hexc20 hlt
          · exact exListOk_sound 8 23 exc20_8 dir8_23 w hexc20 hlt
        · obtain ⟨i, hi, hd⟩ := hasTwoSound 20 _ hok20
          exact valDigit8_20 v w i hv19 hi hd
      · by_cases hv14 : 14 ≤ v
        · rcases h15 w hw with hexc15 | hok15
          · interval_cases v
            · exact exListOk_sound 8 14 exc15_8 dir8_14 w hexc15 hlt
            · exact exListOk_sound 8 15 exc15_8 dir8_15 w hexc15 hlt
            · exact exListOk_sound 8 16 exc15_8 dir8_16 w hexc15 hlt
            · exact exListOk_sound 8 17 exc15_8 dir8_17 w hexc15 hlt
            · exact exListOk_sound 8 18 exc15_8 dir8_18 w hexc15 hlt
          · obtain ⟨i, hi, hd⟩ := hasTwoSound 15 _ hok15
            exact valDigit8_15 v w i hv14 hi hd
        · interval_cases v
          · exact exListOk_sound 8 9 ws d9 w hw hlt
          · exact exListOk_sound 8 10 ws d10 w hw hlt
          · exact exListOk_sound 8 11 ws d11 w hw hlt
          · exact exListOk_sound 8 12 ws d12 w hw hlt
          · exact exListOk_sound 8 13 ws d13 w hw hlt

private theorem solve_shift2 (v w : ℕ) (hv : 9 ≤ v) (hlo : 19000 < w) (hhi : w ≤ 59000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hlt : w < 2 ^ 16 := by omega
  obtain ⟨g, hg_eq⟩ : ∃ g, (w - 19001) / 5000 = g := ⟨_, rfl⟩
  have hg : g < 8 := by omega
  interval_cases g
  · rcases grp2_0 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_0 hexc exc15_2_0_ok exc20_2_0_ok exc25_2_0_ok dir2_9_0 dir2_10_0 dir2_11_0 dir2_12_0 dir2_13_0
  · rcases grp2_1 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_1 hexc exc15_2_1_ok exc20_2_1_ok exc25_2_1_ok dir2_9_1 dir2_10_1 dir2_11_1 dir2_12_1 dir2_13_1
  · rcases grp2_2 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_2 hexc exc15_2_2_ok exc20_2_2_ok exc25_2_2_ok dir2_9_2 dir2_10_2 dir2_11_2 dir2_12_2 dir2_13_2
  · rcases grp2_3 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_3 hexc exc15_2_3_ok exc20_2_3_ok exc25_2_3_ok dir2_9_3 dir2_10_3 dir2_11_3 dir2_12_3 dir2_13_3
  · rcases grp2_4 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_4 hexc exc15_2_4_ok exc20_2_4_ok exc25_2_4_ok dir2_9_4 dir2_10_4 dir2_11_4 dir2_12_4 dir2_13_4
  · rcases grp2_5 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_5 hexc exc15_2_5_ok exc20_2_5_ok exc25_2_5_ok dir2_9_5 dir2_10_5 dir2_11_5 dir2_12_5 dir2_13_5
  · rcases grp2_6 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_6 hexc exc15_2_6_ok exc20_2_6_ok exc25_2_6_ok dir2_9_6 dir2_10_6 dir2_11_6 dir2_12_6 dir2_13_6
  · rcases grp2_7 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit2_10 v w i hv hi hd
    · exact solve_shift2_exc v w hv hlt exc10_2_7 hexc exc15_2_7_ok exc20_2_7_ok exc25_2_7_ok dir2_9_7 dir2_10_7 dir2_11_7 dir2_12_7 dir2_13_7

private theorem solve_shift8 (v w : ℕ) (hv : 9 ≤ v) (hlo : 19000 < w) (hhi : w ≤ 59000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hlt : w < 2 ^ 16 := by omega
  obtain ⟨g, hg_eq⟩ : ∃ g, (w - 19001) / 5000 = g := ⟨_, rfl⟩
  have hg : g < 8 := by omega
  interval_cases g
  · rcases grp8_0 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_0 hexc exc15_8_0_ok exc20_8_0_ok exc25_8_0_ok exc30_8_0_ok dir8_9_0 dir8_10_0 dir8_11_0 dir8_12_0 dir8_13_0
  · rcases grp8_1 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_1 hexc exc15_8_1_ok exc20_8_1_ok exc25_8_1_ok exc30_8_1_ok dir8_9_1 dir8_10_1 dir8_11_1 dir8_12_1 dir8_13_1
  · rcases grp8_2 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_2 hexc exc15_8_2_ok exc20_8_2_ok exc25_8_2_ok exc30_8_2_ok dir8_9_2 dir8_10_2 dir8_11_2 dir8_12_2 dir8_13_2
  · rcases grp8_3 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_3 hexc exc15_8_3_ok exc20_8_3_ok exc25_8_3_ok exc30_8_3_ok dir8_9_3 dir8_10_3 dir8_11_3 dir8_12_3 dir8_13_3
  · rcases grp8_4 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_4 hexc exc15_8_4_ok exc20_8_4_ok exc25_8_4_ok exc30_8_4_ok dir8_9_4 dir8_10_4 dir8_11_4 dir8_12_4 dir8_13_4
  · rcases grp8_5 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_5 hexc exc15_8_5_ok exc20_8_5_ok exc25_8_5_ok exc30_8_5_ok dir8_9_5 dir8_10_5 dir8_11_5 dir8_12_5 dir8_13_5
  · rcases grp8_6 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_6 hexc exc15_8_6_ok exc20_8_6_ok exc25_8_6_ok exc30_8_6_ok dir8_9_6 dir8_10_6 dir8_11_6 dir8_12_6 dir8_13_6
  · rcases grp8_7 w (by omega) (by omega) with h0 | hok | hexc
    · exact False.elim (hw3 h0)
    · obtain ⟨i, hi, hd⟩ := hasTwoSound 10 _ hok; exact valDigit8_10 v w i hv hi hd
    · exact solve_shift8_exc v w hv hlt exc10_8_7 hexc exc15_8_7_ok exc20_8_7_ok exc25_8_7_ok exc30_8_7_ok dir8_9_7 dir8_10_7 dir8_11_7 dir8_12_7 dir8_13_7

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  exact ⟨solve_shift2 v w hv hlo hhi hw3, solve_shift8 v w hv hlo hhi hw3⟩

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H2.main
