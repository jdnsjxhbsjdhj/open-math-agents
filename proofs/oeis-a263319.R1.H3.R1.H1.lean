import OMAReductions.R_oeis_a263319_R1_H3_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Tactic

-- Step oeis-a263319.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a263319.R1.H3.R1
-- Credit: @ordinarybob

/-!
# Injectivity of `φ(n^2) * π(n^2)` for `1 ≤ m ≤ 300`

For `1 ≤ m ≤ 300`, `Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) ≤ 714734824`.
Using `Nat.totient (n ^ 2) = n * Nat.totient n`, the elementary lower bound
`n ≤ 2 * (Nat.totient n) ^ 2`, and `Nat.primeCounting (420 ^ 2) = 16030`,
every `n ≥ 421` satisfies `Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2) > 714734824`.
For `1 ≤ m, n ≤ 420`, exact values of `Nat.primeCounting (k ^ 2)` are certified via a
mod-30 wheel primorial GCD test against the product of primes in `[7, 419]`, and
injectivity on `[1, 420]` is certified in `O(420)` time via a strictly increasing sorted
value list and index map.
-/

namespace A263319H3R1H1

private def P7 : ℕ :=
  232987083563142826471202259881517969207312165008504209341428490466410252933709880845711872333377314071541158586206351780125484567378998248556793693179689877935594694053

private def primes7 : List ℕ :=
  [
    7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
    337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419
  ]

private def piSqList : List ℕ :=
  [
    0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44,
    48, 54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146,
    154, 162, 172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295,
    306, 319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487,
    503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722,
    739, 757, 779, 793, 811, 834, 847, 867, 886, 906, 923, 939, 960, 982, 1000,
    1018, 1038, 1058, 1077, 1100, 1121, 1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315,
    1336, 1357, 1381, 1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667,
    1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976, 2004, 2032, 2057,
    2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310, 2334, 2366, 2392, 2426, 2456, 2489,
    2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788, 2818, 2851, 2883, 2915, 2951,
    2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436,
    3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868, 3908, 3945, 3986,
    4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480, 4515, 4551,
    4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106, 5152,
    5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
    5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454,
    6495, 6542, 6595, 6636, 6684, 6735, 6783, 6823, 6869, 6910, 6960, 7007, 7057, 7108, 7161,
    7206, 7252, 7300, 7351, 7399, 7450, 7499, 7544, 7594, 7650, 7694, 7743, 7789, 7842, 7891,
    7950, 7999, 8053, 8103, 8152, 8198, 8251, 8303, 8354, 8405, 8452, 8506, 8555, 8600, 8657,
    8713, 8769, 8821, 8870, 8928, 8985, 9041, 9089, 9147, 9205, 9260, 9309, 9361, 9416, 9466,
    9525, 9580, 9631, 9685, 9745, 9805, 9855, 9907, 9964, 10022, 10077, 10127, 10191, 10238, 10298,
    10353, 10415, 10466, 10523, 10580, 10639, 10690, 10756, 10811, 10867, 10921, 10987, 11041, 11098, 11159,
    11214, 11274, 11335, 11399, 11460, 11522, 11578, 11641, 11701, 11762, 11823, 11882, 11936, 11998, 12064,
    12131, 12187, 12248, 12307, 12366, 12433, 12490, 12553, 12613, 12677, 12751, 12813, 12873, 12934, 12997,
    13062, 13129, 13196, 13255, 13314, 13372, 13435, 13499, 13566, 13631, 13692, 13756, 13829, 13895, 13960,
    14034, 14100, 14164, 14228, 14293, 14360, 14420, 14490, 14552, 14615, 14683, 14752, 14818, 14877, 14951,
    15018, 15084, 15146, 15209, 15283, 15346, 15406, 15473, 15548, 15613, 15687, 15758, 15823, 15894, 15953,
    16030
  ]

private def sortedVals : List ℕ :=
  [
    0, 4, 24, 48, 132, 180, 576, 630, 1000, 1188,
    1632, 3300, 3696, 5760, 6084, 6912, 7128, 12480, 16592, 20160,
    20240, 21420, 24624, 36960, 38064, 46032, 50094, 57000, 62694, 88064,
    90720, 103904, 118552, 119460, 138096, 150660, 155952, 160640, 168000, 224640,
    259600, 262656, 291708, 322828, 330480, 367000, 409212, 431320, 482880, 490464,
    511098, 598080, 616896, 711298, 734706, 769776, 784080, 937764, 954800, 989520,
    1098720, 1127204, 1155072, 1192320, 1245132, 1357824, 1484496, 1666514, 1803360, 1826496,
    1899540, 1923408, 1946076, 2071152, 2135040, 2198880, 2217000, 2692998, 2843760, 3354750,
    3391668, 3456640, 3508224, 3598980, 3704778, 3705480, 4158336, 4282784, 4677120, 4756400,
    4877460, 4916000, 4997382, 5021120, 5443200, 6009660, 6030116, 6348888, 6366800, 6474240,
    6564480, 6733440, 6800976, 7175520, 7479784, 7667640, 7832000, 8053248, 8382528, 10354624,
    10581120, 10829856, 11265224, 11756232, 12155520, 12645200, 12758760, 13133736, 13362240, 13594764,
    13621608, 14938560, 15090000, 15564800, 15663302, 15908640, 16132608, 16751556, 17377440, 18192108,
    18435072, 19043808, 19275088, 20232576, 20295360, 20848464, 22673140, 22762500, 22826650, 24365880,
    24804864, 25144704, 25220484, 26171136, 28235520, 28856320, 29161056, 29187648, 29956248, 30032640,
    30035754, 31901856, 33651280, 33977268, 34217600, 38291616, 38423840, 38717120, 39336000, 39639600,
    39891112, 40972120, 41236200, 42008580, 46102368, 46257120, 46392528, 46532304, 46999040, 48021504,
    49028760, 49699200, 52449120, 53367248, 54887428, 56819712, 57689550, 58691304, 58696000, 60589452,
    65119440, 66712128, 66838668, 67248000, 69336564, 69342000, 74235264, 74976192, 75216960, 76973490,
    77463540, 78726600, 80958960, 81912948, 84358046, 86274200, 87300288, 87612800, 89625600, 90155520,
    93209232, 93843360, 96439196, 97395840, 102942112, 107590212, 109235280, 109477832, 110788608, 111631520,
    112389552, 114420960, 115342056, 115486560, 120067680, 122411520, 131216064, 132356448, 140084640, 140157000,
    140362740, 140369720, 142470272, 143815392, 144188800, 145939200, 146185920, 147090552, 150852240, 154729152,
    155850912, 156875000, 157750120, 157884468, 164069928, 168105600, 171208620, 172689720, 176207040, 182135712,
    184095360, 189714420, 201297096, 202077816, 205022370, 206553816, 206814720, 207569880, 209112000, 210666456,
    211996800, 213093504, 214368256, 224031744, 232391380, 234936288, 242619640, 249388440, 251452608, 252777636,
    254156800, 254489952, 265588416, 266271040, 270566748, 273319200, 274525680, 275716336, 279647472, 280380672,
    288982512, 291336216, 297420984, 298497232, 313746160, 320302320, 326268000, 327954744, 329460544, 331622544,
    338073120, 340214880, 344472000, 344816640, 349124544, 350689824, 357003240, 362559744, 373929696, 379294400,
    383635200, 384183000, 390832128, 396580000, 399591300, 401612800, 407810376, 409750000, 419247360, 421087128,
    432054000, 433898240, 444287424, 457350300, 460999872, 463682544, 472255680, 473315314, 475281920, 482994768,
    483924000, 516250812, 525432960, 530628840, 534827124, 537290240, 537522000, 541122120, 548560800, 554690640,
    569852768, 570042408, 574650720, 576753888, 578454880, 580246380, 586597520, 609219240, 625838652, 640812416,
    644900928, 646329600, 648176256, 655621120, 657702000, 665146188, 669990912, 670652460, 670938288, 679373280,
    680914080, 683348952, 685238400, 714734824, 719810712, 731715840, 744478592, 756898344, 764560552, 777740480,
    786006000, 786302352, 794274816, 798079680, 816918784, 818141184, 825196512, 853219224, 853838838, 870423400,
    877797648, 897480690, 908316736, 919528896, 926891136, 932784384, 935099592, 939712000, 940913160, 964756532,
    979650000, 979757420, 982837020, 1006697600, 1019484672, 1028849472, 1035121920, 1103762632, 1119144516, 1122675120,
    1123970100, 1137630450, 1146755808, 1175206200, 1195864560, 1208040800, 1217923392, 1258622976, 1259579160, 1265140800,
    1289921220, 1300474704, 1306956960, 1313774640, 1348659396, 1360902770, 1391839920, 1453817040, 1453919456, 1483130376,
    1504631394, 1550489408, 1671563712, 1686144066, 1722267552, 1769726400, 1794670104, 1821100716, 1907390268, 1940611200,
    1984787196, 2107010720, 2135314440, 2158355160, 2219191920, 2234620752, 2278001880, 2366220800, 2550304776, 2794040326
  ]

private def invIdx : List ℕ :=
  [
    0, 0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 14, 12,
    13, 15, 18, 16, 22, 17, 21, 20, 26, 19, 27, 24, 28, 25, 32,
    23, 35, 29, 33, 31, 38, 30, 42, 36, 39, 37, 47, 34, 50, 40,
    44, 43, 53, 41, 54, 45, 52, 49, 61, 46, 58, 51, 57, 55, 67,
    48, 70, 59, 64, 62, 68, 56, 77, 65, 72, 60, 79, 63, 85, 71,
    76, 73, 83, 66, 92, 74, 84, 78, 96, 69, 93, 80, 88, 81, 106,
    75, 102, 87, 95, 89, 105, 82, 111, 90, 103, 91, 115, 86, 119, 100,
    101, 104, 124, 94, 127, 98, 113, 107, 132, 97, 125, 109, 120, 112, 131,
    99, 138, 116, 128, 118, 137, 108, 150, 123, 135, 114, 152, 110, 147, 129,
    134, 130, 160, 117, 163, 121, 146, 136, 159, 126, 156, 141, 148, 143, 174,
    122, 176, 144, 155, 139, 171, 133, 182, 153, 164, 145, 179, 142, 189, 157,
    158, 161, 194, 140, 193, 154, 177, 166, 202, 151, 185, 168, 184, 173, 207,
    149, 211, 167, 191, 178, 203, 162, 209, 180, 190, 172, 221, 169, 226, 186,
    188, 181, 233, 170, 234, 183, 210, 195, 227, 175, 224, 200, 215, 199, 236,
    165, 244, 204, 220, 205, 237, 187, 241, 212, 230, 197, 251, 192, 259, 208,
    219, 217, 264, 196, 268, 206, 228, 222, 273, 201, 256, 229, 249, 216, 278,
    198, 281, 232, 255, 238, 257, 214, 277, 240, 261, 231, 293, 213, 286, 245,
    250, 252, 301, 223, 288, 235, 272, 254, 307, 225, 290, 242, 279, 258, 311,
    218, 313, 260, 270, 267, 297, 239, 323, 271, 291, 246, 327, 243, 328, 274,
    276, 266, 319, 253, 329, 263, 304, 284, 343, 247, 324, 287, 303, 289, 341,
    248, 335, 294, 316, 292, 334, 262, 358, 280, 325, 282, 361, 269, 363, 305,
    300, 306, 369, 275, 359, 295, 337, 299, 364, 285, 350, 314, 344, 315, 366,
    265, 381, 320, 347, 326, 368, 283, 386, 321, 356, 308, 380, 296, 378, 330,
    340, 338, 395, 302, 396, 310, 360, 333, 398, 309, 383, 346, 355, 348, 401,
    298, 400, 353, 372, 332, 392, 318, 403, 354, 379, 339, 399, 322, 406, 349,
    370, 362, 402, 317, 408, 345, 390, 371, 410, 336, 389, 374, 394, 376, 411,
    312, 409, 365, 397, 377, 405, 342, 416, 382, 388, 367, 417, 351, 413, 385,
    393, 375, 414, 352, 418, 373, 404, 391, 415, 357, 412, 387, 407, 384, 419,
    331
  ]

private lemma primes7_prod : primes7.prod = P7 := by
  decide +kernel

private lemma primes7_mem_props : ∀ p ∈ primes7, p.Prime ∧ p ≤ 419 := by
  decide +kernel

private def checkPrimes7Complete : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if Nat.Prime n && decide (7 ≤ n) then primes7.contains n else true) &&
      checkPrimes7Complete n

private lemma checkPrimes7Complete_sound : ∀ N : ℕ, checkPrimes7Complete N = true →
    ∀ p : ℕ, p < N → p.Prime → 7 ≤ p → p ∈ primes7 := by
  intro N
  induction N with
  | zero => intro _ p hp; omega
  | succ N ih =>
    intro h p hp hpr h7
    simp only [checkPrimes7Complete, Bool.and_eq_true] at h
    by_cases hlt : p < N
    · exact ih h.2 p hlt hpr h7
    · have hpN : p = N := by omega
      subst hpN
      have h1 := h.1
      rw [if_pos ⟨decide_eq_true hpr, decide_eq_true h7⟩] at h1
      exact List.mem_of_elem_eq_true h1

private lemma primes7_complete_chk : checkPrimes7Complete 420 = true := by
  decide +kernel

private lemma primes7_complete {p : ℕ} (hlt : p < 420) (hp : p.Prime) (h7 : 7 ≤ p) :
    p ∈ primes7 :=
  checkPrimes7Complete_sound 420 primes7_complete_chk p hlt hp h7

private def isPrimeWheel (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && Nat.gcd x P7 == 1

private lemma isPrimeWheel_iff {x : ℕ} (hlo : 420 ≤ x) (hhi : x ≤ 176400) :
    isPrimeWheel x = true ↔ x.Prime := by
  unfold isPrimeWheel
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h2, h3⟩, h5⟩, hgcd⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq_pr : x.minFac.Prime := Nat.minFac_prime hx1
    have hq_dvd : x.minFac ∣ x := Nat.minFac_dvd x
    have hq_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hq_le : x.minFac ≤ 420 := by nlinarith
    have hq_ne420 : x.minFac ≠ 420 := by
      intro he
      rw [he] at hq_pr
      exact absurd hq_pr (by norm_num)
    have hq_lt : x.minFac < 420 := by omega
    have hq_ne2 : x.minFac ≠ 2 := by
      intro he; rw [he] at hq_dvd; exact h2 (Nat.mod_eq_zero_of_dvd hq_dvd)
    have hq_ne3 : x.minFac ≠ 3 := by
      intro he; rw [he] at hq_dvd; exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)
    have hq_ne5 : x.minFac ≠ 5 := by
      intro he; rw [he] at hq_dvd; exact h5 (Nat.mod_eq_zero_of_dvd hq_dvd)
    have hq_ge7 : 7 ≤ x.minFac := by
      have h2le := hq_pr.two_le
      have hne4 : x.minFac ≠ 4 := fun h => by rw [h] at hq_pr; exact absurd hq_pr (by decide)
      have hne6 : x.minFac ≠ 6 := fun h => by rw [h] at hq_pr; exact absurd hq_pr (by decide)
      omega
    have hmem : x.minFac ∈ primes7 := primes7_complete hq_lt hq_pr hq_ge7
    have hdvdP : x.minFac ∣ P7 := by
      rw [← primes7_prod]
      exact List.dvd_prod hmem
    have hdvd1 : x.minFac ∣ 1 := hgcd ▸ Nat.dvd_gcd hq_dvd hdvdP
    exact hq_pr.not_dvd_one hdvd1
  · intro hxp
    have hnd2 : x % 2 ≠ 0 := by
      intro h0
      have hd : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
      rcases hxp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have hnd3 : x % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
      rcases hxp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hnd5 : x % 5 ≠ 0 := by
      intro h0
      have hd : 5 ∣ x := Nat.dvd_of_mod_eq_zero h0
      rcases hxp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
    refine ⟨⟨⟨hnd2, hnd3⟩, hnd5⟩, ?_⟩
    rw [← primes7_prod]
    change x.Coprime primes7.prod
    have hcop : ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ p ≤ 419) → x.Coprime l.prod := by
      intro l
      induction l with
      | nil => intro _; exact Nat.coprime_one_right x
      | cons a tl ih =>
        intro hall
        rw [List.prod_cons]
        have ha := hall a (by simp)
        have hxa : x.Coprime a := (Nat.coprime_primes hxp ha.1).mpr (by omega)
        exact hxa.mul_right (ih (fun p hp => hall p (by simp [hp])))
    exact hcop primes7 primes7_mem_props

private def countBlock30 (b : ℕ) : ℕ :=
  let base := 30 * b
  (if Nat.gcd (base + 1) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 7) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 11) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 13) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 17) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 19) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 23) P7 == 1 then 1 else 0) +
  (if Nat.gcd (base + 29) P7 == 1 then 1 else 0)

private lemma count_succ_wheel {x : ℕ} (hlo : 420 ≤ x) (hhi : x ≤ 176400) :
    Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + if isPrimeWheel x then 1 else 0 := by
  rw [Nat.count_succ]
  by_cases hp : x.Prime
  · rw [if_pos hp, if_pos ((isPrimeWheel_iff hlo hhi).mpr hp)]
  · have hwf : isPrimeWheel x = false := by
      cases h : isPrimeWheel x
      · rfl
      · exact absurd ((isPrimeWheel_iff hlo hhi).mp h) hp
    rw [if_neg hp, hwf]
    simp

private lemma isPrimeWheel_mod30_false {b r : ℕ}
    (hr : r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0) :
    isPrimeWheel (30 * b + r) = false := by
  unfold isPrimeWheel
  rcases hr with h | h | h
  · have : (30 * b + r) % 2 = 0 := by omega
    simp [this]
  · have : (30 * b + r) % 3 = 0 := by omega
    simp [this]
  · have : (30 * b + r) % 5 = 0 := by omega
    simp [this]

private lemma isPrimeWheel_mod30_cop {b r : ℕ}
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    isPrimeWheel (30 * b + r) = (Nat.gcd (30 * b + r) P7 == 1) := by
  unfold isPrimeWheel
  have c2 : ((30 * b + r) % 2 != 0) = true := by simp; omega
  have c3 : ((30 * b + r) % 3 != 0) = true := by simp; omega
  have c5 : ((30 * b + r) % 5 != 0) = true := by simp; omega
  rw [c2, c3, c5]
  simp

private lemma count_block30_step {b : ℕ} (hlo : 14 ≤ b) (hhi : b < 5880) :
    Nat.count Nat.Prime (30 * (b + 1)) = Nat.count Nat.Prime (30 * b) + countBlock30 b := by
  have step : ∀ r : ℕ, r < 30 →
      Nat.count Nat.Prime (30 * b + (r + 1)) =
        Nat.count Nat.Prime (30 * b + r) + if isPrimeWheel (30 * b + r) then 1 else 0 := by
    intro r hr
    have hadd : 30 * b + (r + 1) = (30 * b + r) + 1 := by omega
    rw [hadd]
    exact count_succ_wheel (by omega) (by omega)
  have h30 : 30 * (b + 1) = 30 * b + 30 := by omega
  rw [h30]
  rw [step 29 (by omega), step 28 (by omega), step 27 (by omega), step 26 (by omega),
      step 25 (by omega), step 24 (by omega), step 23 (by omega), step 22 (by omega),
      step 21 (by omega), step 20 (by omega), step 19 (by omega), step 18 (by omega),
      step 17 (by omega), step 16 (by omega), step 15 (by omega), step 14 (by omega),
      step 13 (by omega), step 12 (by omega), step 11 (by omega), step 10 (by omega),
      step 9 (by omega), step 8 (by omega), step 7 (by omega), step 6 (by omega),
      step 5 (by omega), step 4 (by omega), step 3 (by omega), step 2 (by omega),
      step 1 (by omega), step 0 (by omega)]
  have f0 : isPrimeWheel (30 * b) = false := by
    simpa using isPrimeWheel_mod30_false (b := b) (r := 0) (by omega)
  have f2 : isPrimeWheel (30 * b + 2) = false := isPrimeWheel_mod30_false (by omega)
  have f3 : isPrimeWheel (30 * b + 3) = false := isPrimeWheel_mod30_false (by omega)
  have f4 : isPrimeWheel (30 * b + 4) = false := isPrimeWheel_mod30_false (by omega)
  have f5 : isPrimeWheel (30 * b + 5) = false := isPrimeWheel_mod30_false (by omega)
  have f6 : isPrimeWheel (30 * b + 6) = false := isPrimeWheel_mod30_false (by omega)
  have f8 : isPrimeWheel (30 * b + 8) = false := isPrimeWheel_mod30_false (by omega)
  have f9 : isPrimeWheel (30 * b + 9) = false := isPrimeWheel_mod30_false (by omega)
  have f10 : isPrimeWheel (30 * b + 10) = false := isPrimeWheel_mod30_false (by omega)
  have f12 : isPrimeWheel (30 * b + 12) = false := isPrimeWheel_mod30_false (by omega)
  have f14 : isPrimeWheel (30 * b + 14) = false := isPrimeWheel_mod30_false (by omega)
  have f15 : isPrimeWheel (30 * b + 15) = false := isPrimeWheel_mod30_false (by omega)
  have f16 : isPrimeWheel (30 * b + 16) = false := isPrimeWheel_mod30_false (by omega)
  have f18 : isPrimeWheel (30 * b + 18) = false := isPrimeWheel_mod30_false (by omega)
  have f20 : isPrimeWheel (30 * b + 20) = false := isPrimeWheel_mod30_false (by omega)
  have f21 : isPrimeWheel (30 * b + 21) = false := isPrimeWheel_mod30_false (by omega)
  have f22 : isPrimeWheel (30 * b + 22) = false := isPrimeWheel_mod30_false (by omega)
  have f24 : isPrimeWheel (30 * b + 24) = false := isPrimeWheel_mod30_false (by omega)
  have f25 : isPrimeWheel (30 * b + 25) = false := isPrimeWheel_mod30_false (by omega)
  have f26 : isPrimeWheel (30 * b + 26) = false := isPrimeWheel_mod30_false (by omega)
  have f27 : isPrimeWheel (30 * b + 27) = false := isPrimeWheel_mod30_false (by omega)
  have f28 : isPrimeWheel (30 * b + 28) = false := isPrimeWheel_mod30_false (by omega)
  have t1 : isPrimeWheel (30 * b + 1) = (Nat.gcd (30 * b + 1) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t7 : isPrimeWheel (30 * b + 7) = (Nat.gcd (30 * b + 7) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t11 : isPrimeWheel (30 * b + 11) = (Nat.gcd (30 * b + 11) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t13 : isPrimeWheel (30 * b + 13) = (Nat.gcd (30 * b + 13) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t17 : isPrimeWheel (30 * b + 17) = (Nat.gcd (30 * b + 17) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t19 : isPrimeWheel (30 * b + 19) = (Nat.gcd (30 * b + 19) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t23 : isPrimeWheel (30 * b + 23) = (Nat.gcd (30 * b + 23) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  have t29 : isPrimeWheel (30 * b + 29) = (Nat.gcd (30 * b + 29) P7 == 1) :=
    isPrimeWheel_mod30_cop (by decide) (by decide) (by decide)
  simp only [add_zero, f0, f2, f3, f4, f5, f6, f8, f9, f10, f12, f14, f15, f16, f18, f20, f21, f22,
    f24, f25, f26, f27, f28, t1, t7, t11, t13, t17, t19, t23, t29, Bool.false_eq_true,
    ite_false, countBlock30]
  omega

private def countSmall (a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => countSmall (a + 1) n (acc + if isPrimeWheel a then 1 else 0)

private lemma countSmall_eq (a n acc : ℕ) (hlo : 420 ≤ a) (hhi : a + n ≤ 176401) :
    countSmall a n acc + Nat.count Nat.Prime a = acc + Nat.count Nat.Prime (a + n) := by
  induction n generalizing a acc with
  | zero => simp [countSmall]
  | succ n ih =>
    simp only [countSmall]
    have hstep := count_succ_wheel (x := a) hlo (by omega)
    have hrec := ih (a + 1) (acc + if isPrimeWheel a then 1 else 0) (by omega) (by omega)
    rw [show a + 1 + n = a + (n + 1) by omega] at hrec
    omega

private def countBlocks (b : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => countBlocks (b + 1) n (acc + countBlock30 b)

private lemma countBlocks_eq (b n acc : ℕ) (hlo : 14 ≤ b) (hhi : b + n ≤ 5880) :
    countBlocks b n acc + Nat.count Nat.Prime (30 * b) =
      acc + Nat.count Nat.Prime (30 * (b + n)) := by
  induction n generalizing b acc with
  | zero => simp [countBlocks]
  | succ n ih =>
    simp only [countBlocks]
    have hstep := count_block30_step (b := b) hlo (by omega)
    have hrec := ih (b + 1) (acc + countBlock30 b) (by omega) (by omega)
    rw [show b + 1 + n = b + (n + 1) by omega] at hrec
    omega

private def countFast (a b : ℕ) : ℕ :=
  if b ≤ a then 0
  else
    let q1 := (a + 29) / 30
    let q2 := b / 30
    if q2 ≤ q1 then countSmall a (b - a) 0
    else
      let c1 := countSmall a (30 * q1 - a) 0
      let c2 := countBlocks q1 (q2 - q1) c1
      countSmall (30 * q2) (b - 30 * q2) c2

private lemma countFast_eq (a b : ℕ) (hlo : 420 ≤ a) (hab : a ≤ b) (hhi : b ≤ 176401) :
    Nat.count Nat.Prime a + countFast a b = Nat.count Nat.Prime b := by
  unfold countFast
  by_cases hba : b ≤ a
  · have rfl_ab : a = b := by omega
    subst rfl_ab
    simp
  · rw [if_neg hba]
    dsimp only
    set q1 := (a + 29) / 30
    set q2 := b / 30
    have hq1_lo : 14 ≤ q1 := by omega
    have hq1_ge : a ≤ 30 * q1 := by omega
    have hq2_le : 30 * q2 ≤ b := by omega
    by_cases hq : q2 ≤ q1
    · rw [if_pos hq]
      have h1 := countSmall_eq a (b - a) 0 hlo (by omega)
      rw [show a + (b - a) = b by omega] at h1
      omega
    · rw [if_neg hq]
      have hq2_hi : q2 ≤ 5880 := by omega
      have h1 := countSmall_eq a (30 * q1 - a) 0 hlo (by omega)
      rw [show a + (30 * q1 - a) = 30 * q1 by omega] at h1
      have h2 := countBlocks_eq q1 (q2 - q1) (countSmall a (30 * q1 - a) 0) hq1_lo (by omega)
      rw [show q1 + (q2 - q1) = q2 by omega] at h2
      have h3 := countSmall_eq (30 * q2) (b - 30 * q2)
        (countBlocks q1 (q2 - q1) (countSmall a (30 * q1 - a) 0)) (by omega) (by omega)
      rw [show 30 * q2 + (b - 30 * q2) = b by omega] at h3
      omega

private def checkPiRange (k0 : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let k := k0 + n
    (piSqList.getD k 0 + countFast (k ^ 2 + 1) ((k + 1) ^ 2 + 1) == piSqList.getD (k + 1) 0) &&
      checkPiRange k0 n

private lemma checkPiRange_sound (k0 n : ℕ) (hk0 : 21 ≤ k0) (hhi : k0 + n ≤ 420)
    (hbase : Nat.primeCounting (k0 ^ 2) = piSqList.getD k0 0)
    (hchk : checkPiRange k0 n = true) :
    ∀ k : ℕ, k0 ≤ k → k ≤ k0 + n → Nat.primeCounting (k ^ 2) = piSqList.getD k 0 := by
  induction n with
  | zero =>
    intro k h1 h2
    have : k = k0 := by omega
    subst this
    exact hbase
  | succ n ih =>
    simp only [checkPiRange, Bool.and_eq_true, beq_iff_eq] at hchk
    have ih' := ih (by omega) hchk.2
    intro k h1 h2
    by_cases hlt : k ≤ k0 + n
    · exact ih' k h1 hlt
    · have hk : k = k0 + n + 1 := by omega
      subst hk
      have hprev := ih' (k0 + n) (by omega) le_rfl
      rw [Nat.primeCounting, Nat.primeCounting'] at hprev ⊢
      have hcf := countFast_eq ((k0 + n) ^ 2 + 1) ((k0 + n + 1) ^ 2 + 1)
        (le_trans (by decide : 420 ≤ 21 ^ 2 + 1) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1))
        (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1)
        (le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1) (by decide : 420 ^ 2 + 1 ≤ 176401))
      omega

set_option maxRecDepth 4000 in
private lemma pi_small : ∀ k : Fin 22, Nat.primeCounting (k.val ^ 2) = piSqList.getD k.val 0 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_1 : checkPiRange 21 100 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_2 : checkPiRange 121 100 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_3 : checkPiRange 221 100 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_4 : checkPiRange 321 99 = true := by decide +kernel

private lemma pi_sq_eq (k : ℕ) (hk : k ≤ 420) :
    Nat.primeCounting (k ^ 2) = piSqList.getD k 0 := by
  by_cases h1 : k ≤ 21
  · exact pi_small ⟨k, by omega⟩
  have h21 : Nat.primeCounting (21 ^ 2) = piSqList.getD 21 0 := pi_small ⟨21, by omega⟩
  have r1 := checkPiRange_sound 21 100 (by omega) (by omega) h21 pi_chk_1
  by_cases h2 : k ≤ 121
  · exact r1 k (by omega) h2
  have r2 := checkPiRange_sound 121 100 (by omega) (by omega) (r1 121 (by omega) le_rfl) pi_chk_2
  by_cases h3 : k ≤ 221
  · exact r2 k (by omega) h3
  have r3 := checkPiRange_sound 221 100 (by omega) (by omega) (r2 221 (by omega) le_rfl) pi_chk_3
  by_cases h4 : k ≤ 321
  · exact r3 k (by omega) h4
  have r4 := checkPiRange_sound 321 99 (by omega) (by omega) (r3 321 (by omega) le_rfl) pi_chk_4
  exact r4 k (by omega) hk

-- Fast verified totient for 1 ≤ n ≤ 1600 using primes ≤ 37 (since 41^2 = 1681 > 1600)
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel

private lemma smallPrimes_complete : ∀ p : Fin 41, p.val.Prime → p.val ∈ smallPrimes := by
  decide +kernel

private def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (1, m)
  | fuel + 1, m =>
    if m % p = 0 then
      let r := stripPow p fuel (m / p)
      (p * r.1, r.2)
    else (1, m)

private lemma stripPow_spec (p : ℕ) (hp : 2 ≤ p) : ∀ (fuel m : ℕ), 0 < m → m < 2 ^ fuel →
    let r := stripPow p fuel m
    0 < r.1 ∧ 0 < r.2 ∧ r.1 * r.2 = m ∧ ¬ p ∣ r.2 ∧
      (∃ e : ℕ, r.1 = p ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm hlt
    omega
  | succ fuel ih =>
    intro m hm hlt
    unfold stripPow
    by_cases hd : m % p = 0
    · rw [if_pos hd]
      have hdiv : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega)
      have hlt' : m / p < 2 ^ fuel := by
        have h2m : 2 * (m / p) ≤ m := by
          calc 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp
            _ = m := Nat.mul_div_cancel' hdiv
        have hp2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨hr1, hr2, hmul, hnd, e, he⟩ := ih (m / p) hm' hlt'
      refine ⟨by positivity, hr2, ?_, hnd, e + 1, ?_⟩
      · dsimp only
        rw [mul_assoc, hmul, Nat.mul_div_cancel' hdiv]
      · dsimp only
        rw [he, pow_succ']
    · rw [if_neg hd]
      refine ⟨by omega, hm, one_mul m, fun h => hd (Nat.mod_eq_zero_of_dvd h), 0, rfl⟩

private def fastPhiAux : List ℕ → ℕ → ℕ → ℕ
  | [], m, acc => if m ≤ 1 then acc else acc * (m - 1)
  | p :: ps, m, acc =>
    if m % p = 0 then
      let r := stripPow p 12 m
      fastPhiAux ps r.2 (acc * (p - 1) * (r.1 / p))
    else
      fastPhiAux ps m acc

private def fastPhi (n : ℕ) : ℕ := fastPhiAux smallPrimes n 1

private lemma fastPhiAux_eq : ∀ (ps : List ℕ) (m acc : ℕ),
    0 < m → m ≤ 1600 →
    (∀ p ∈ ps, p.Prime) →
    (∀ q : ℕ, q.Prime → q ∣ m → q < 41 → q ∈ ps) →
    fastPhiAux ps m acc = acc * Nat.totient m := by
  intro ps
  induction ps with
  | nil =>
    intro m acc hm hle _ hall
    unfold fastPhiAux
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this
      simp
    · rw [if_neg hm1]
      have hpr : m.Prime := by
        by_contra hnp
        have hq_pr : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
        have hq_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm hnp
        have hq_lt : m.minFac < 41 := by nlinarith
        exact List.not_mem_nil (hall m.minFac hq_pr hq_dvd hq_lt)
      rw [Nat.totient_prime hpr]
  | cons p ps ih =>
    intro m acc hm hle hps hall
    unfold fastPhiAux
    have hp : p.Prime := hps p (by simp)
    by_cases hd : m % p = 0
    · rw [if_pos hd]
      have hdiv : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨hr1, hr2, hmul, hnd, e, he⟩ := stripPow_spec p hp.two_le 12 m hm (by omega)
      set r := stripPow p 12 m
      have he_pos : 0 < e := by
        by_contra he0
        have : e = 0 := by omega
        rw [this, pow_zero] at he
        rw [he, one_mul] at hmul
        exact hnd (hmul ▸ hdiv)
      have hcop : Nat.Coprime r.1 r.2 := by
        rw [he]
        exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
      have htot : Nat.totient m = Nat.totient r.1 * Nat.totient r.2 := by
        rw [← hmul, Nat.totient_mul hcop]
      have htr1 : Nat.totient r.1 = (p - 1) * (r.1 / p) := by
        rw [he, Nat.totient_prime_pow hp he_pos]
        have hdivp : p ^ e / p = p ^ (e - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
          rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
          simp
        rw [hdivp, mul_comm]
      have hr2_le : r.2 ≤ 1600 := by
        have : r.2 ≤ r.1 * r.2 := Nat.le_mul_of_pos_left _ hr1
        omega
      have hall' : ∀ q : ℕ, q.Prime → q ∣ r.2 → q < 41 → q ∈ ps := by
        intro q hqp hqd hql
        have hqm : q ∣ m := hmul ▸ dvd_mul_of_dvd_right hqd r.1
        rcases List.mem_cons.mp (hall q hqp hqm hql) with rfl | hmem
        · exact absurd hqd hnd
        · exact hmem
      rw [ih r.2 (acc * (p - 1) * (r.1 / p)) hr2 hr2_le (fun q hq => hps q (by simp [hq])) hall',
        htot, htr1]
      ring
    · rw [if_neg hd]
      have hall' : ∀ q : ℕ, q.Prime → q ∣ m → q < 41 → q ∈ ps := by
        intro q hqp hqd hql
        rcases List.mem_cons.mp (hall q hqp hqd hql) with rfl | hmem
        · exact absurd (Nat.mod_eq_zero_of_dvd hqd) hd
        · exact hmem
      exact ih m acc hm hle (fun q hq => hps q (by simp [hq])) hall'

private lemma fastPhi_eq {n : ℕ} (hn1 : 0 < n) (hn2 : n ≤ 1600) :
    fastPhi n = Nat.totient n := by
  unfold fastPhi
  rw [fastPhiAux_eq smallPrimes n 1 hn1 hn2 smallPrimes_prime
    (fun q hq _ hlt => smallPrimes_complete ⟨q, hlt⟩ hq), one_mul]

private lemma totient_mul_of_prime_dvd : ∀ a b : ℕ, 0 < a → 0 < b →
    (∀ p : ℕ, p.Prime → p ∣ a → p ∣ b) → Nat.totient (a * b) = a * Nat.totient b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hb hall
    by_cases ha1 : a = 1
    · subst ha1; simp
    · let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hpa : p ∣ a := Nat.minFac_dvd a
      obtain ⟨a', ha'⟩ := hpa
      have ha'_pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with rfl | h
        · simp at ha'; omega
        · exact h
      have ha'_lt : a' < a := by
        have := hp.two_le
        nlinarith
      have hpb : p ∣ b := hall p hp (ha' ▸ dvd_mul_right p a')
      have hpab : p ∣ a' * b := dvd_mul_of_dvd_right hpb a'
      rw [ha', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp hpab]
      rw [ih a' ha'_lt b ha'_pos hb (fun q hqp hqa' => hall q hqp (ha' ▸ dvd_mul_of_dvd_right hqa' p))]
      ring

private lemma totient_sq_eq (n : ℕ) (hn : 0 < n) : Nat.totient (n ^ 2) = n * Nat.totient n := by
  rw [sq]
  exact totient_mul_of_prime_dvd n n hn hn (fun _ _ h => h)

private lemma totient_sq_lower_both : ∀ n : ℕ,
    (Odd n → n ≤ (Nat.totient n) ^ 2) ∧ n ≤ 2 * (Nat.totient n) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    by_cases hn1 : n = 1
    · subst hn1; simp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    let e := n.factorization p
    have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' hpn
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ e
    have hm_mul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, mul_zero] at hm_mul; omega
      · exact hpos
    have hm_lt : m < n := by
      have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
      nlinarith
    have hnd_pm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
    have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hnd_pm).pow_left e
    have htot : Nat.totient n = Nat.totient (p ^ e) * Nat.totient m := by
      rw [← hm_mul, Nat.totient_mul hcop]
    have htp : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he
    have ihm := ih m hm_lt
    by_cases hp2 : p = 2
    · constructor
      · intro hodd
        exfalso
        rw [hp2] at hpn
        have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hpn
        have h1 : n % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      · by_cases he1 : e = 1
        · have hm_odd : Odd m := by
            rw [Nat.odd_iff]
            rw [hp2] at hnd_pm
            omega
          have hmb := ihm.1 hm_odd
          have htp1 : Nat.totient (p ^ e) = 1 := by rw [htp, hp2, he1]; rfl
          rw [htot, htp1, one_mul, ← hm_mul, hp2, he1, pow_one]
          exact Nat.mul_le_mul_left 2 hmb
        · have he2 : 2 ≤ e := by omega
          have hpe_le : p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
            rw [htp, hp2]
            simp only [Nat.reduceSub, mul_one, ← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          rw [htot, ← hm_mul, mul_pow]
          have h2 := ihm.2
          nlinarith
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpe_le : p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
        rw [htp, mul_pow, ← pow_mul]
        have h1 : p ≤ (p - 1) ^ 2 := by
          obtain ⟨q, hq⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
          rw [hq]
          have : q + 3 - 1 = q + 2 := by omega
          rw [this]
          nlinarith
        have h2 : p ^ (e - 1) ≤ p ^ ((e - 1) * 2) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        have hpe_eq : p ^ e = p ^ (e - 1) * p := by
          obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
          rw [hk]
          simp [pow_succ]
        rw [hpe_eq]
        exact Nat.mul_le_mul h2 h1
      constructor
      · intro hodd
        have hm_odd : Odd m := by
          rw [← hm_mul] at hodd
          exact (Nat.odd_mul.mp hodd).2
        rw [htot, ← hm_mul, mul_pow]
        exact Nat.mul_le_mul hpe_le (ihm.1 hm_odd)
      · rw [htot, ← hm_mul, mul_pow]
        have h2 := ihm.2
        nlinarith

-- O(420) certificate for injectivity and upper bound on [1, 420]
private def checkSorted : ℕ → Bool
  | 0 => true
  | i + 1 => (sortedVals.getD i 0 < sortedVals.getD (i + 1) 0) && checkSorted i

private lemma checkSorted_sound : ∀ n : ℕ, checkSorted n = true →
    ∀ i j : ℕ, i < j → j ≤ n → sortedVals.getD i 0 < sortedVals.getD j 0 := by
  intro n
  induction n with
  | zero => intro _ i j hij hj; omega
  | succ n ih =>
    intro h i j hij hj
    simp only [checkSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hjn : j ≤ n
    · exact ih h.2 i j hij hjn
    · have hj_eq : j = n + 1 := by omega
      subst hj_eq
      by_cases hin : i = n
      · subst hin; exact h.1
      · exact (ih h.2 i n (by omega) le_rfl).trans h.1

private lemma sortedVals_strict : checkSorted 419 = true := by decide +kernel

private lemma sortedVals_inj {i j : ℕ} (hi : i < 420) (hj : j < 420)
    (heq : sortedVals.getD i 0 = sortedVals.getD j 0) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (Nat.ne_of_lt (checkSorted_sound 419 sortedVals_strict i j h (by omega)))
  · exact h
  · exact absurd heq.symm (Nat.ne_of_lt (checkSorted_sound 419 sortedVals_strict j i h (by omega)))

-- Check for k in [1, 420]: invIdx[k] < 420, sortedVals[invIdx[k]] == f3(k), and k <= 300 -> f3(k) <= 714734824
private def checkBox : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let v := (k + 1) * fastPhi (k + 1) * piSqList.getD (k + 1) 0
    let idx := invIdx.getD (k + 1) 0
    (decide (idx < 420) && (sortedVals.getD idx 0 == v) &&
      (if k + 1 ≤ 300 then decide (v ≤ 714734824) else true)) && checkBox k

private lemma checkBox_sound : ∀ N : ℕ, checkBox N = true →
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      invIdx.getD k 0 < 420 ∧
      sortedVals.getD (invIdx.getD k 0) 0 = k * fastPhi k * piSqList.getD k 0 ∧
      (k ≤ 300 → k * fastPhi k * piSqList.getD k 0 ≤ 714734824) := by
  intro N
  induction N with
  | zero => intro _ k hk1 hk0; omega
  | succ N ih =>
    intro h k hk1 hkN
    simp only [checkBox, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_cases hlt : k ≤ N
    · exact ih h.2 k hk1 hlt
    · have hk : k = N + 1 := by omega
      subst hk
      refine ⟨h.1.1.1, h.1.1.2, fun h300 => ?_⟩
      have h3 := h.1.2
      rw [if_pos h300] at h3
      exact of_decide_eq_true h3

-- Check that invIdx is injective on [1, 420]: just verify a reverse map sortedKeys[invIdx[k]] == k!
private def sortedKeys : List ℕ :=
  [
    1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11, 14, 15, 13,
    16, 18, 20, 17, 24, 22, 21, 19, 30, 26, 28, 23, 25, 27, 32,
    36, 34, 29, 33, 42, 31, 38, 40, 35, 39, 44, 48, 37, 46, 45,
    50, 54, 41, 60, 52, 43, 56, 51, 47, 49, 58, 66, 57, 55, 62,
    70, 53, 64, 72, 63, 68, 78, 59, 65, 84, 61, 74, 69, 76, 80,
    90, 75, 67, 82, 71, 86, 88, 96, 77, 81, 73, 102, 92, 87, 94,
    98, 100, 79, 85, 108, 93, 83, 114, 110, 120, 104, 105, 91, 99, 106,
    95, 89, 112, 126, 116, 132, 97, 118, 111, 130, 101, 122, 138, 124, 103,
    117, 140, 150, 128, 107, 115, 144, 109, 123, 134, 136, 119, 113, 156, 135,
    129, 142, 125, 121, 154, 168, 146, 162, 148, 152, 160, 141, 133, 147, 180,
    127, 174, 131, 158, 170, 153, 145, 164, 165, 143, 137, 166, 186, 139, 159,
    210, 172, 182, 176, 192, 198, 155, 190, 178, 149, 204, 151, 171, 184, 161,
    188, 196, 157, 200, 177, 175, 194, 216, 195, 163, 189, 183, 222, 169, 167,
    202, 228, 220, 240, 208, 206, 234, 173, 185, 212, 214, 230, 179, 224, 187,
    201, 181, 218, 252, 246, 207, 238, 226, 270, 225, 213, 191, 232, 258, 205,
    264, 193, 203, 231, 236, 219, 250, 242, 197, 199, 260, 209, 215, 244, 276,
    248, 217, 266, 282, 211, 254, 280, 294, 300, 237, 255, 221, 256, 288, 262,
    243, 235, 245, 268, 223, 272, 249, 306, 290, 227, 330, 286, 274, 229, 312,
    273, 278, 261, 233, 284, 318, 285, 247, 239, 267, 308, 241, 310, 336, 292,
    324, 253, 296, 259, 298, 265, 279, 304, 251, 302, 320, 342, 275, 360, 322,
    315, 257, 348, 297, 291, 314, 316, 263, 340, 354, 350, 269, 390, 271, 326,
    328, 303, 378, 366, 287, 332, 338, 372, 277, 295, 309, 334, 281, 283, 289,
    344, 420, 364, 352, 305, 301, 384, 321, 346, 370, 345, 299, 396, 293, 327,
    380, 356, 333, 358, 374, 325, 402, 408, 362, 368, 357, 339, 414, 307, 319,
    351, 311, 376, 313, 323, 392, 329, 400, 335, 317, 375, 382, 363, 410, 386,
    406, 388, 394, 343, 369, 341, 331, 398, 355, 418, 404, 337, 416, 399, 385,
    381, 412, 365, 405, 387, 347, 349, 393, 353, 371, 361, 359, 377, 367, 411,
    395, 373, 417, 379, 391, 383, 389, 415, 403, 407, 413, 397, 401, 409, 419
  ]

private def checkInv : ℕ → Bool
  | 0 => true
  | k + 1 => (sortedKeys.getD (invIdx.getD (k + 1) 0) 0 == k + 1) && checkInv k

private lemma checkInv_sound : ∀ N : ℕ, checkInv N = true →
    ∀ k : ℕ, 1 ≤ k → k ≤ N → sortedKeys.getD (invIdx.getD k 0) 0 = k := by
  intro N
  induction N with
  | zero => intro _ k hk1 hk0; omega
  | succ N ih =>
    intro h k hk1 hkN
    simp only [checkInv, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hlt : k ≤ N
    · exact ih h.2 k hk1 hlt
    · have hk : k = N + 1 := by omega
      subst hk
      exact h.1

-- Check 54000 ≤ n * fastPhi n for 421 ≤ n < 1600
private def checkMidPhi (n0 : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => decide (54000 ≤ (n0 + len) * fastPhi (n0 + len)) && checkMidPhi n0 len

private lemma checkMidPhi_sound (n0 : ℕ) : ∀ len : ℕ, checkMidPhi n0 len = true →
    ∀ n : ℕ, n0 ≤ n → n < n0 + len → 54000 ≤ n * fastPhi n := by
  intro len
  induction len with
  | zero => intro _ n h1 h2; omega
  | succ len ih =>
    intro h n h1 h2
    simp only [checkMidPhi, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hlt : n < n0 + len
    · exact ih h.2 n h1 hlt
    · have hn : n = n0 + len := by omega
      subst hn
      exact h.1

private lemma box_ok : checkBox 420 = true := by decide +kernel
private lemma inv_ok : checkInv 420 = true := by decide +kernel
private lemma mid_ok_1 : checkMidPhi 421 400 = true := by decide +kernel
private lemma mid_ok_2 : checkMidPhi 821 400 = true := by decide +kernel
private lemma mid_ok_3 : checkMidPhi 1221 379 = true := by decide +kernel

end A263319H3R1H1

open A263319H3R1H1 in
theorem OMA.solution : OMA.R_oeis_a263319_R1_H3_R1.H1 := by
  intro m n hm300 hm0 hn0 heq
  rw [totient_sq_eq m hm0, totient_sq_eq n hn0] at heq
  have hpi_m : Nat.primeCounting (m ^ 2) = piSqList.getD m 0 := pi_sq_eq m (by omega)
  have hphi_m : Nat.totient m = fastPhi m := (fastPhi_eq hm0 (by omega)).symm
  have hbm := checkBox_sound 420 box_ok m hm0 (by omega)
  by_cases hn420 : n ≤ 420
  · have hpi_n : Nat.primeCounting (n ^ 2) = piSqList.getD n 0 := pi_sq_eq n hn420
    have hphi_n : Nat.totient n = fastPhi n := (fastPhi_eq hn0 (by omega)).symm
    have hbn := checkBox_sound 420 box_ok n hn0 hn420
    rw [hpi_m, hphi_m, hpi_n, hphi_n] at heq
    have hidx : invIdx.getD m 0 = invIdx.getD n 0 :=
      sortedVals_inj hbm.1 hbn.1 (hbm.2.1.trans (heq.trans hbn.2.1.symm))
    have hkm := checkInv_sound 420 inv_ok m hm0 (by omega)
    have hkn := checkInv_sound 420 inv_ok n hn0 hn420
    rw [← hkm, ← hkn, hidx]
  · exfalso
    have hfm_le : m * Nat.totient m * Nat.primeCounting (m ^ 2) ≤ 714734824 := by
      rw [hpi_m, hphi_m]
      exact hbm.2.2 hm300
    have hpi_420 : Nat.primeCounting (420 ^ 2) = 16030 := by
      rw [pi_sq_eq 420 le_rfl]
      decide +kernel
    have hpi_n_ge : 16030 ≤ Nat.primeCounting (n ^ 2) := by
      rw [← hpi_420]
      exact Nat.monotone_primeCounting (Nat.pow_le_pow_left (by omega) 2)
    have hphi_n_ge : 45255 ≤ n * Nat.totient n := by
      by_cases hn1600 : n < 1600
      · rw [← fastPhi_eq hn0 (by omega)]
        have h54 : 54000 ≤ n * fastPhi n := by
          by_cases h1 : n < 821
          · exact checkMidPhi_sound 421 400 mid_ok_1 n (by omega) h1
          · by_cases h2 : n < 1221
            · exact checkMidPhi_sound 821 400 mid_ok_2 n (by omega) h2
            · exact checkMidPhi_sound 1221 379 mid_ok_3 n (by omega) hn1600
        omega
      · have hsq := (totient_sq_lower_both n).2
        have hn3 : n ^ 3 ≤ 2 * (n * Nat.totient n) ^ 2 := by
          have : n ^ 3 = n ^ 2 * n := by ring
          rw [this, mul_pow]
          nlinarith
        have h1600 : 1600 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith
    have hfn_gt : 714734824 < n * Nat.totient n * Nat.primeCounting (n ^ 2) := by
      have : 45255 * 16030 ≤ n * Nat.totient n * Nat.primeCounting (n ^ 2) :=
        Nat.mul_le_mul hphi_n_ge hpi_n_ge
      omega
    omega
