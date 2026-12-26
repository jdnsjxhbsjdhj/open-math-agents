import OMAReductions.R_oeis_a263319_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Tactic

-- Step oeis-a263319.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a263319.R1.H2.R1
-- Credit: @ordinarybob

/-!
# Injectivity of `φ(n) * π(n * (n - 1))` for `1 ≤ m ≤ 300`

For `1 ≤ m ≤ 300`, `Nat.totient m * Nat.primeCounting (m * (m - 1)) ≤ 2431192`.
Using `Nat.primeCounting (475 * 474) = 20032`, `16 * n ≤ 77 * Nat.totient n` for
`0 < n < 30030`, and `n ≤ 2 * (Nat.totient n) ^ 2` for `n ≥ 30030`, every `n ≥ 476`
satisfies `Nat.totient n * Nat.primeCounting (n * (n - 1)) > 2431192`.
For `1 ≤ m, n ≤ 475`, exact values of `Nat.primeCounting (k * (k - 1))` are certified
via a mod-30 wheel primorial GCD test against the product of primes in `[7, 479]`, and
injectivity on `[1, 475]` is certified in `O(475)` time via a strictly increasing sorted
value list and index map.
-/

namespace A263319H2R1H1

private def P7 : ℕ :=
  34877408286398998249967978755431743770648088184061236912803273651895156794275479939891947390412239699768733727562550195396860454046190754279641390673819093791691815199958378837339509809306002533061

private def primes7 : List ℕ :=
  [
    7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
    337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
    433, 439, 443, 449, 457, 461, 463, 467, 479
  ]

private def piProdList : List ℕ :=
  [
    0, 0, 1, 3, 5, 8, 10, 13, 16, 20, 24, 29, 32, 36, 42,
    46, 52, 58, 62, 68, 75, 81, 89, 96, 101, 109, 118, 126, 133, 141,
    150, 158, 167, 177, 187, 195, 205, 217, 222, 234, 246, 259, 268, 279, 290,
    299, 312, 326, 335, 349, 363, 373, 383, 402, 416, 428, 440, 452, 464, 480,
    495, 511, 526, 539, 557, 573, 589, 601, 617, 634, 649, 665, 683, 697, 712,
    732, 750, 769, 783, 802, 822, 840, 856, 876, 896, 914, 932, 947, 971, 990,
    1008, 1027, 1048, 1066, 1090, 1110, 1130, 1152, 1177, 1197, 1220, 1240, 1263, 1285, 1306,
    1327, 1348, 1370, 1392, 1409, 1438, 1459, 1483, 1512, 1532, 1560, 1585, 1605, 1632, 1656,
    1675, 1700, 1729, 1754, 1779, 1810, 1837, 1863, 1889, 1912, 1938, 1964, 1987, 2018, 2043,
    2073, 2103, 2129, 2150, 2175, 2206, 2234, 2264, 2293, 2321, 2348, 2380, 2406, 2440, 2471,
    2502, 2530, 2560, 2593, 2620, 2654, 2691, 2717, 2743, 2773, 2804, 2836, 2866, 2900, 2935,
    2966, 2993, 3022, 3060, 3088, 3130, 3161, 3196, 3225, 3254, 3288, 3319, 3355, 3389, 3423,
    3456, 3497, 3531, 3565, 3607, 3642, 3676, 3715, 3749, 3783, 3814, 3850, 3887, 3929, 3963,
    4000, 4034, 4068, 4107, 4148, 4183, 4223, 4256, 4291, 4333, 4372, 4416, 4456, 4500, 4531,
    4567, 4612, 4649, 4687, 4724, 4761, 4798, 4843, 4878, 4922, 4960, 5001, 5043, 5086, 5129,
    5172, 5208, 5248, 5295, 5338, 5376, 5421, 5459, 5505, 5548, 5590, 5630, 5678, 5718, 5766,
    5816, 5860, 5905, 5948, 5995, 6043, 6082, 6125, 6164, 6213, 6256, 6297, 6338, 6393, 6434,
    6474, 6521, 6572, 6613, 6659, 6707, 6759, 6800, 6848, 6892, 6933, 6985, 7034, 7087, 7137,
    7181, 7232, 7279, 7325, 7376, 7424, 7474, 7520, 7568, 7621, 7670, 7718, 7766, 7814, 7870,
    7922, 7971, 8028, 8080, 8126, 8175, 8224, 8274, 8326, 8374, 8429, 8479, 8535, 8577, 8631,
    8688, 8745, 8793, 8848, 8896, 8957, 9016, 9064, 9119, 9173, 9232, 9284, 9340, 9391, 9437,
    9495, 9550, 9604, 9658, 9714, 9777, 9834, 9879, 9934, 9989, 10045, 10100, 10157, 10219, 10267,
    10326, 10386, 10445, 10492, 10553, 10611, 10666, 10732, 10780, 10834, 10894, 10960, 11012, 11070, 11135,
    11187, 11246, 11306, 11364, 11430, 11491, 11551, 11611, 11671, 11730, 11791, 11853, 11907, 11970, 12035,
    12097, 12157, 12223, 12275, 12336, 12402, 12464, 12523, 12582, 12651, 12717, 12780, 12842, 12907, 12968,
    13029, 13097, 13162, 13223, 13282, 13344, 13406, 13467, 13534, 13595, 13665, 13722, 13795, 13862, 13927,
    14000, 14065, 14128, 14191, 14260, 14327, 14388, 14453, 14522, 14585, 14648, 14716, 14785, 14852, 14915,
    14981, 15053, 15111, 15178, 15246, 15316, 15375, 15440, 15509, 15584, 15651, 15723, 15785, 15860, 15927,
    15989, 16073, 16132, 16202, 16277, 16355, 16418, 16482, 16561, 16636, 16700, 16775, 16855, 16920, 16996,
    17062, 17139, 17204, 17273, 17352, 17428, 17502, 17568, 17640, 17711, 17785, 17862, 17930, 18005, 18073,
    18152, 18221, 18290, 18363, 18442, 18517, 18588, 18669, 18743, 18828, 18902, 18980, 19044, 19118, 19202,
    19267, 19337, 19416, 19488, 19566, 19650, 19724, 19802, 19880, 19955, 20032
  ]

private def sortedVals : List ℕ :=
  [
    0, 1, 6, 10, 20, 32, 64, 78, 96, 120,
    128, 252, 290, 368, 372, 416, 432, 600, 808, 890,
    928, 972, 1200, 1224, 1416, 1596, 2112, 2180, 2268, 2460,
    2672, 2992, 3216, 3540, 3936, 3948, 3996, 4680, 4740, 5360,
    5616, 5800, 6864, 7176, 7260, 7488, 7812, 7920, 9192, 10360,
    10560, 11718, 11780, 11936, 12992, 14658, 14996, 15576, 15780, 16272,
    16392, 17120, 17824, 18792, 19404, 19744, 20904, 21504, 24192, 25632,
    26304, 27000, 27504, 27840, 27896, 29280, 30660, 34240, 36160, 38840,
    39144, 39666, 40416, 45360, 46112, 46140, 46550, 48800, 49434, 50112,
    50140, 50184, 53032, 53600, 55152, 57520, 58496, 62556, 62688, 63696,
    63960, 66132, 70096, 71184, 71820, 71832, 73944, 79480, 79920, 87120,
    88760, 93024, 94600, 94656, 100080, 103740, 105048, 105888, 106740, 110592,
    111408, 115560, 120896, 124000, 129168, 131070, 134592, 134838, 137280, 140320,
    145220, 146880, 149256, 152172, 154764, 157200, 158480, 158976, 160608, 165888,
    169344, 171360, 175680, 179456, 181000, 182224, 184320, 187000, 200320, 202104,
    205528, 213954, 217944, 219216, 220560, 234738, 234800, 237280, 245426, 246420,
    248768, 248928, 254232, 255320, 262976, 265520, 268464, 274608, 275160, 277312,
    288392, 289544, 298232, 300150, 317416, 318480, 334640, 338856, 341388, 344908,
    345456, 363096, 365708, 372224, 374352, 379500, 380448, 381240, 384000, 389180,
    394560, 396800, 399456, 408564, 423852, 425600, 427800, 432000, 450432, 456336,
    469800, 473088, 481728, 483496, 486560, 492384, 500744, 501652, 517032, 524448,
    526824, 548928, 551360, 554700, 555492, 557436, 583296, 588192, 594400, 609294,
    611408, 620640, 625600, 629460, 643872, 649550, 650520, 653080, 656180, 657712,
    695040, 699520, 703416, 708768, 714472, 719400, 720888, 731500, 736320, 739680,
    754368, 754380, 775680, 797328, 799848, 810684, 815580, 821304, 826080, 828672,
    834688, 865536, 871740, 884000, 885768, 896640, 915600, 931712, 935484, 956520,
    960192, 963576, 968520, 1003136, 1004432, 1015224, 1018932, 1023936, 1028560, 1044384,
    1054800, 1078812, 1094280, 1101800, 1107840, 1129092, 1135512, 1140768, 1161312, 1186048,
    1189296, 1191456, 1217064, 1220976, 1237984, 1251456, 1269396, 1272768, 1277160, 1281024,
    1304028, 1318950, 1323000, 1344000, 1360680, 1367280, 1371780, 1372308, 1378920, 1394432,
    1406400, 1406460, 1428084, 1438344, 1442064, 1472172, 1484800, 1489800, 1495680, 1534944,
    1536300, 1541040, 1574250, 1579008, 1635040, 1636200, 1681680, 1682432, 1712980, 1726560,
    1740160, 1751798, 1769600, 1776384, 1794176, 1831248, 1857760, 1870680, 1871292, 1912716,
    1921536, 1926720, 1934312, 1942784, 1951620, 1952640, 1955528, 1968912, 2057088, 2074880,
    2075520, 2084808, 2086128, 2130660, 2149680, 2161040, 2178240, 2193912, 2200140, 2203548,
    2203740, 2210272, 2214432, 2266272, 2278584, 2285280, 2286144, 2298520, 2343680, 2373504,
    2409848, 2410800, 2426816, 2427120, 2431192, 2450560, 2487312, 2495016, 2528904, 2550384,
    2558730, 2605800, 2634624, 2661504, 2676672, 2700500, 2719920, 2773584, 2788480, 2794960,
    2801304, 2805600, 2806272, 2833692, 2854800, 2860992, 2875356, 2878040, 2929992, 2983000,
    3018816, 3034864, 3036240, 3059280, 3112980, 3149760, 3150360, 3235896, 3254580, 3279600,
    3288000, 3301480, 3326752, 3373056, 3378312, 3385616, 3387720, 3427380, 3456960, 3476340,
    3510932, 3571776, 3605952, 3615600, 3689660, 3702024, 3821888, 3911876, 3965364, 3977640,
    3987360, 3992640, 4096960, 4108192, 4157694, 4167892, 4182000, 4273404, 4301248, 4308530,
    4356660, 4410504, 4422432, 4470024, 4471752, 4486184, 4583418, 4594064, 4624080, 4801404,
    4950880, 5020596, 5133528, 5169988, 5233600, 5307280, 5332896, 5346720, 5397132, 5403676,
    5422464, 5439960, 5508900, 5723388, 5886400, 5933520, 6153888, 6220368, 6260320, 6657486,
    6750660, 6812784, 7211520, 7213250, 7288400, 7309440, 7600176, 7748136, 7796880, 8096704,
    8349600, 8513064, 8730800, 8832516, 9047856
  ]

private def sortedKeys : List ℕ :=
  [
    1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 14, 11, 15, 18,
    16, 13, 20, 24, 22, 17, 21, 30, 19, 26, 28, 23, 25, 27, 36,
    32, 34, 42, 33, 40, 29, 38, 35, 31, 48, 39, 44, 46, 45, 50,
    54, 37, 60, 52, 41, 56, 43, 66, 51, 58, 49, 47, 70, 62, 57,
    72, 55, 64, 78, 63, 68, 53, 84, 90, 74, 80, 76, 65, 59, 69,
    75, 61, 82, 96, 88, 86, 67, 102, 81, 92, 77, 71, 100, 98, 108,
    94, 73, 87, 120, 114, 110, 85, 79, 104, 105, 93, 126, 106, 112, 99,
    83, 91, 132, 95, 89, 116, 130, 138, 118, 150, 122, 111, 140, 124, 97,
    144, 117, 128, 101, 156, 103, 136, 134, 115, 123, 107, 168, 135, 109, 162,
    154, 142, 119, 129, 180, 113, 146, 148, 160, 125, 174, 152, 121, 170, 147,
    141, 158, 133, 210, 186, 127, 164, 165, 166, 198, 192, 153, 182, 131, 145,
    176, 172, 190, 143, 204, 159, 137, 178, 139, 184, 155, 200, 196, 171, 188,
    216, 222, 149, 240, 161, 151, 194, 228, 195, 177, 175, 220, 234, 189, 157,
    202, 183, 208, 206, 252, 163, 230, 169, 212, 246, 224, 214, 167, 270, 185,
    218, 238, 264, 173, 258, 201, 226, 207, 187, 179, 232, 225, 250, 181, 260,
    242, 231, 236, 213, 276, 300, 205, 294, 219, 282, 244, 203, 191, 280, 248,
    193, 266, 288, 197, 215, 254, 209, 199, 330, 255, 256, 306, 217, 262, 237,
    312, 290, 272, 268, 286, 221, 243, 211, 274, 318, 245, 249, 336, 235, 278,
    273, 324, 308, 284, 310, 223, 261, 285, 360, 227, 342, 292, 229, 296, 267,
    320, 298, 348, 233, 304, 322, 302, 247, 390, 354, 315, 279, 239, 350, 340,
    241, 253, 378, 259, 265, 314, 275, 316, 366, 420, 297, 372, 251, 291, 328,
    326, 338, 257, 332, 396, 384, 334, 303, 364, 263, 370, 352, 344, 309, 269,
    380, 287, 346, 408, 402, 271, 295, 345, 414, 374, 277, 321, 356, 358, 305,
    281, 450, 327, 362, 283, 301, 289, 368, 333, 299, 462, 357, 426, 400, 392,
    376, 325, 339, 432, 293, 410, 438, 351, 406, 444, 382, 375, 386, 388, 456,
    363, 319, 307, 440, 394, 335, 430, 468, 329, 418, 323, 398, 311, 313, 404,
    416, 317, 369, 434, 474, 412, 399, 405, 343, 385, 341, 355, 460, 442, 381,
    424, 422, 331, 448, 387, 428, 365, 337, 470, 393, 436, 435, 347, 446, 349,
    371, 429, 452, 353, 361, 454, 411, 458, 464, 359, 417, 441, 377, 395, 423,
    466, 367, 472, 465, 373, 391, 379, 415, 383, 425, 447, 455, 403, 413, 389,
    459, 407, 453, 397, 401, 427, 471, 409, 445, 419, 421, 437, 475, 431, 451,
    433, 439, 469, 443, 449, 473, 457, 461, 463, 467
  ]

private def invIdx : List ℕ :=
  [
    0, 0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 12, 10, 16, 11,
    13, 15, 20, 14, 23, 17, 21, 19, 26, 18, 27, 24, 28, 25, 35,
    22, 38, 30, 33, 31, 37, 29, 46, 36, 40, 34, 49, 32, 51, 41,
    43, 42, 56, 39, 55, 44, 53, 48, 66, 45, 61, 50, 59, 54, 73,
    47, 76, 58, 64, 62, 72, 52, 81, 65, 74, 57, 86, 60, 91, 69,
    75, 71, 85, 63, 97, 70, 83, 77, 105, 67, 96, 80, 92, 79, 109,
    68, 106, 84, 100, 90, 108, 78, 119, 88, 104, 87, 123, 82, 125, 98,
    99, 102, 130, 89, 133, 95, 116, 103, 140, 94, 128, 110, 121, 113, 137,
    93, 147, 115, 129, 118, 144, 101, 155, 122, 138, 111, 163, 107, 152, 127,
    132, 126, 171, 112, 173, 117, 150, 136, 168, 120, 164, 141, 149, 142, 182,
    114, 185, 146, 161, 135, 175, 124, 194, 151, 170, 143, 184, 134, 200, 156,
    157, 158, 207, 131, 202, 148, 178, 166, 213, 145, 190, 165, 189, 172, 219,
    139, 223, 162, 196, 174, 209, 154, 218, 179, 193, 167, 237, 160, 240, 186,
    188, 177, 243, 159, 247, 176, 215, 195, 236, 169, 231, 198, 217, 197, 246,
    153, 262, 203, 228, 206, 244, 180, 252, 210, 233, 191, 260, 181, 275, 205,
    221, 216, 279, 187, 282, 201, 226, 220, 288, 192, 268, 227, 254, 211, 297,
    183, 300, 225, 261, 235, 265, 204, 292, 239, 266, 222, 312, 199, 301, 245,
    249, 250, 317, 214, 303, 224, 276, 253, 324, 212, 304, 241, 284, 258, 329,
    208, 335, 257, 270, 263, 306, 229, 340, 269, 296, 238, 345, 234, 349, 273,
    277, 259, 331, 242, 351, 256, 313, 281, 364, 232, 336, 283, 310, 286, 354,
    230, 350, 291, 322, 289, 344, 251, 377, 272, 328, 274, 387, 255, 388, 305,
    295, 307, 391, 264, 376, 285, 341, 290, 385, 271, 361, 315, 347, 314, 383,
    248, 407, 318, 353, 321, 380, 267, 412, 316, 362, 299, 400, 280, 398, 327,
    337, 332, 417, 287, 419, 298, 367, 326, 423, 294, 401, 342, 356, 343, 429,
    278, 424, 348, 375, 323, 411, 308, 436, 352, 392, 325, 420, 311, 439, 339,
    371, 360, 432, 302, 441, 330, 404, 370, 443, 320, 399, 372, 409, 373, 449,
    293, 440, 359, 414, 379, 433, 319, 453, 386, 396, 358, 454, 334, 447, 389,
    397, 368, 451, 333, 457, 365, 426, 395, 448, 338, 442, 390, 430, 384, 459,
    309, 460, 406, 434, 405, 444, 357, 455, 410, 421, 381, 463, 363, 465, 393,
    416, 415, 461, 366, 466, 378, 431, 403, 468, 369, 458, 418, 445, 408, 469,
    346, 464, 422, 452, 425, 446, 374, 471, 427, 450, 402, 472, 355, 473, 428,
    438, 435, 474, 382, 467, 413, 456, 437, 470, 394, 462
  ]

private lemma primes7_prod : primes7.prod = P7 := by
  decide +kernel

private lemma primes7_mem_props : ∀ p ∈ primes7, p.Prime ∧ p ≤ 479 := by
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

private lemma primes7_complete_chk : checkPrimes7Complete 480 = true := by
  decide +kernel

private lemma primes7_complete {p : ℕ} (hlt : p < 480) (hp : p.Prime) (h7 : 7 ≤ p) :
    p ∈ primes7 :=
  checkPrimes7Complete_sound 480 primes7_complete_chk p hlt hp h7

private def isPrimeWheel (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && Nat.gcd x P7 == 1

private lemma isPrimeWheel_iff {x : ℕ} (hlo : 480 ≤ x) (hhi : x ≤ 225150) :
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
    have hq_lt : x.minFac < 480 := by nlinarith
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
    have hcop : ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ p ≤ 479) → x.Coprime l.prod := by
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

private lemma count_succ_wheel {x : ℕ} (hlo : 480 ≤ x) (hhi : x ≤ 225150) :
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

private lemma count_block30_step {b : ℕ} (hlo : 16 ≤ b) (hhi : b < 7505) :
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

private lemma countSmall_eq (a n acc : ℕ) (hlo : 480 ≤ a) (hhi : a + n ≤ 225151) :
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

private lemma countBlocks_eq (b n acc : ℕ) (hlo : 16 ≤ b) (hhi : b + n ≤ 7505) :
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

private lemma countFast_eq (a b : ℕ) (hlo : 480 ≤ a) (hab : a ≤ b) (hhi : b ≤ 225151) :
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
    have hq1_lo : 16 ≤ q1 := by omega
    have hq1_ge : a ≤ 30 * q1 := by omega
    have hq2_le : 30 * q2 ≤ b := by omega
    by_cases hq : q2 ≤ q1
    · rw [if_pos hq]
      have h1 := countSmall_eq a (b - a) 0 hlo (by omega)
      rw [show a + (b - a) = b by omega] at h1
      omega
    · rw [if_neg hq]
      have hq2_hi : q2 ≤ 7505 := by omega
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
    (piProdList.getD k 0 + countFast (k * (k - 1) + 1) ((k + 1) * k + 1) ==
      piProdList.getD (k + 1) 0) && checkPiRange k0 n

private lemma checkPiRange_sound (k0 n : ℕ) (hk0 : 23 ≤ k0) (hhi : k0 + n ≤ 475)
    (hbase : Nat.primeCounting (k0 * (k0 - 1)) = piProdList.getD k0 0)
    (hchk : checkPiRange k0 n = true) :
    ∀ k : ℕ, k0 ≤ k → k ≤ k0 + n → Nat.primeCounting (k * (k - 1)) = piProdList.getD k 0 := by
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
      have hsub : k0 + n + 1 - 1 = k0 + n := by omega
      rw [hsub]
      have hlo_a : 480 ≤ (k0 + n) * (k0 + n - 1) + 1 := by
        have h1 : 23 ≤ k0 + n := by omega
        have h2 : 22 ≤ k0 + n - 1 := by omega
        have h3 : 23 * 22 ≤ (k0 + n) * (k0 + n - 1) := Nat.mul_le_mul h1 h2
        omega
      have hab : (k0 + n) * (k0 + n - 1) + 1 ≤ (k0 + n + 1) * (k0 + n) + 1 := by
        have h1 : (k0 + n) * (k0 + n - 1) ≤ (k0 + n) * (k0 + n + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [mul_comm (k0 + n + 1) (k0 + n)]
        omega
      have hhi_b : (k0 + n + 1) * (k0 + n) + 1 ≤ 225151 := by
        have h1 : k0 + n + 1 ≤ 475 := by omega
        have h2 : k0 + n ≤ 474 := by omega
        have h3 : (k0 + n + 1) * (k0 + n) ≤ 475 * 474 := Nat.mul_le_mul h1 h2
        omega
      have hcf := countFast_eq ((k0 + n) * (k0 + n - 1) + 1) ((k0 + n + 1) * (k0 + n) + 1)
        hlo_a hab hhi_b
      omega

set_option maxRecDepth 4000 in
private lemma pi_small :
    ∀ k : Fin 24, Nat.primeCounting (k.val * (k.val - 1)) = piProdList.getD k.val 0 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_1 : checkPiRange 23 90 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_2 : checkPiRange 113 90 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_3 : checkPiRange 203 90 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_4 : checkPiRange 293 90 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma pi_chk_5 : checkPiRange 383 92 = true := by decide +kernel

private lemma pi_prod_eq (k : ℕ) (hk : k ≤ 475) :
    Nat.primeCounting (k * (k - 1)) = piProdList.getD k 0 := by
  by_cases h1 : k ≤ 23
  · exact pi_small ⟨k, by omega⟩
  have h23 : Nat.primeCounting (23 * (23 - 1)) = piProdList.getD 23 0 := pi_small ⟨23, by omega⟩
  have r1 := checkPiRange_sound 23 90 (by omega) (by omega) h23 pi_chk_1
  by_cases h2 : k ≤ 113
  · exact r1 k (by omega) h2
  have r2 := checkPiRange_sound 113 90 (by omega) (by omega) (r1 113 (by omega) le_rfl) pi_chk_2
  by_cases h3 : k ≤ 203
  · exact r2 k (by omega) h3
  have r3 := checkPiRange_sound 203 90 (by omega) (by omega) (r2 203 (by omega) le_rfl) pi_chk_3
  by_cases h4 : k ≤ 293
  · exact r3 k (by omega) h4
  have r4 := checkPiRange_sound 293 90 (by omega) (by omega) (r3 293 (by omega) le_rfl) pi_chk_4
  by_cases h5 : k ≤ 383
  · exact r4 k (by omega) h5
  have r5 := checkPiRange_sound 383 92 (by omega) (by omega) (r4 383 (by omega) le_rfl) pi_chk_5
  exact r5 k (by omega) hk

-- Fast verified totient for 1 ≤ n ≤ 600 using primes ≤ 23 (since 29^2 = 841 > 600)
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel

private lemma smallPrimes_complete : ∀ p : Fin 29, p.val.Prime → p.val ∈ smallPrimes := by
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
      let r := stripPow p 10 m
      fastPhiAux ps r.2 (acc * (p - 1) * (r.1 / p))
    else
      fastPhiAux ps m acc

private def fastPhi (n : ℕ) : ℕ := fastPhiAux smallPrimes n 1

private lemma fastPhiAux_eq : ∀ (ps : List ℕ) (m acc : ℕ),
    0 < m → m ≤ 600 →
    (∀ p ∈ ps, p.Prime) →
    (∀ q : ℕ, q.Prime → q ∣ m → q < 29 → q ∈ ps) →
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
        have hq_lt : m.minFac < 29 := by nlinarith
        exact List.not_mem_nil (hall m.minFac hq_pr hq_dvd hq_lt)
      rw [Nat.totient_prime hpr]
  | cons p ps ih =>
    intro m acc hm hle hps hall
    unfold fastPhiAux
    have hp : p.Prime := hps p (by simp)
    by_cases hd : m % p = 0
    · rw [if_pos hd]
      have hdiv : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨hr1, hr2, hmul, hnd, e, he⟩ := stripPow_spec p hp.two_le 10 m hm (by omega)
      set r := stripPow p 10 m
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
      have hr2_le : r.2 ≤ 600 := by
        have : r.2 ≤ r.1 * r.2 := Nat.le_mul_of_pos_left _ hr1
        omega
      have hall' : ∀ q : ℕ, q.Prime → q ∣ r.2 → q < 29 → q ∈ ps := by
        intro q hqp hqd hql
        have hqm : q ∣ m := hmul ▸ dvd_mul_of_dvd_right hqd r.1
        rcases List.mem_cons.mp (hall q hqp hqm hql) with rfl | hmem
        · exact absurd hqd hnd
        · exact hmem
      rw [ih r.2 (acc * (p - 1) * (r.1 / p)) hr2 hr2_le (fun q hq => hps q (by simp [hq])) hall',
        htot, htr1]
      ring
    · rw [if_neg hd]
      have hall' : ∀ q : ℕ, q.Prime → q ∣ m → q < 29 → q ∈ ps := by
        intro q hqp hqd hql
        rcases List.mem_cons.mp (hall q hqp hqd hql) with rfl | hmem
        · exact absurd (Nat.mod_eq_zero_of_dvd hqd) hd
        · exact hmem
      exact ih m acc hm hle (fun q hq => hps q (by simp [hq])) hall'

private lemma fastPhi_eq {n : ℕ} (hn1 : 0 < n) (hn2 : n ≤ 600) :
    fastPhi n = Nat.totient n := by
  unfold fastPhi
  rw [fastPhiAux_eq smallPrimes n 1 hn1 hn2 smallPrimes_prime
    (fun q hq _ hlt => smallPrimes_complete ⟨q, hlt⟩ hq), one_mul]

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

-- Elementary proof of 16 * n ≤ 77 * Nat.totient n for 0 < n < 30030
private lemma totient_mul_prod_pf : ∀ n : ℕ, 0 < n →
    Nat.totient n * (∏ p ∈ n.primeFactors, p) = n * (∏ p ∈ n.primeFactors, (p - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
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
    have htp : Nat.totient (p ^ e) * p = p ^ e * (p - 1) := by
      rw [Nat.totient_prime_pow hp he]
      obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [hk]
      simp [pow_succ]
      ring
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      rw [← hm_mul, Nat.primeFactors_mul (pow_pos hp.pos e).ne' hm_pos.ne',
        Nat.primeFactors_pow p he.ne', hp.primeFactors]
      ext q
      simp
    have hp_notmem : p ∉ m.primeFactors := by
      intro hmem
      exact hnd_pm (Nat.dvd_of_mem_primeFactors hmem)
    rw [hpf_eq, Finset.prod_insert hp_notmem, Finset.prod_insert hp_notmem, htot]
    have ihm := ih m hm_lt hm_pos
    calc
      (Nat.totient (p ^ e) * Nat.totient m) * (p * ∏ q ∈ m.primeFactors, q)
          = (Nat.totient (p ^ e) * p) * (Nat.totient m * ∏ q ∈ m.primeFactors, q) := by ring
      _ = (p ^ e * (p - 1)) * (m * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [htp, ihm]
      _ = (p ^ e * m) * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) := by ring
      _ = n * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [hm_mul]

private lemma primeFactors_card_le_five {n : ℕ} (hn0 : 0 < n) (hn : n < 30030) :
    n.primeFactors.card ≤ 5 := by
  by_contra hgt
  push Not at hgt
  let S := n.primeFactors
  have hScard : 5 < S.card := hgt
  let T : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hTcard : T.card = 6 := by decide
  have hTprod : ∏ q ∈ T, q = 30030 := by decide
  have hST_le : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hT_le : ∏ q ∈ T \ S, q ≤ 13 ^ (T \ S).card := by
    apply Finset.prod_le_pow_card
    intro q hq
    have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
    omega
  have hS_ge : 13 ^ (S \ T).card ≤ ∏ p ∈ S \ T, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpT : p ∉ T := (Finset.mem_sdiff.mp hp).2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 13 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hpT
      exact ⟨hpT.1, hpT.2.1, hpT.2.2.1, hpT.2.2.2.1, hpT.2.2.2.2.1, hpT.2.2.2.2.2⟩
    by_contra hlt
    have h13 : p < 13 := by omega
    interval_cases p <;> first | omega | exact absurd hpr (by decide)
  have hpow : 13 ^ (T \ S).card ≤ 13 ^ (S \ T).card := Nat.pow_le_pow_right (by decide) hST_le
  have hprod_le : 30030 ≤ ∏ p ∈ S, p := by
    rw [← hTprod, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)),
      ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := S))]
    have hsd1 : T \ (T ∩ S) = T \ S := by ext x; simp
    have hsd2 : S \ (T ∩ S) = S \ T := by ext x; simp
    rw [hsd1, hsd2]
    exact Nat.mul_le_mul_right _ (hT_le.trans (hpow.trans hS_ge))
  have hdvd : (∏ p ∈ S, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hle : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hn0 hdvd
  omega

private lemma totient_linear_small {n : ℕ} (hn0 : 0 < n) (hn : n < 30030) :
    16 * n ≤ 77 * Nat.totient n := by
  let S := n.primeFactors
  have hScard : S.card ≤ 5 := primeFactors_card_le_five hn0 hn
  let T : Finset ℕ := {2, 3, 5, 7, 11}
  have hTcard : T.card = 5 := by decide
  have hTprod : ∏ q ∈ T, q = 2310 := by decide
  have hTpred : ∏ q ∈ T, (q - 1) = 480 := by decide
  have ha_le_b : (S \ T).card ≤ (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hS_bound : 10 ^ (S \ T).card * ∏ p ∈ S \ T, p ≤
      11 ^ (S \ T).card * ∏ p ∈ S \ T, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpT : p ∉ T := (Finset.mem_sdiff.mp hp).2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hpT
      exact ⟨hpT.1, hpT.2.1, hpT.2.2.1, hpT.2.2.2.1, hpT.2.2.2.2⟩
    have hp11 : 11 ≤ p := by
      by_contra hlt
      have h11 : p < 11 := by omega
      interval_cases p <;> first | omega | exact absurd hpr (by decide)
    omega
  have hT_bound : 11 ^ (T \ S).card * ∏ q ∈ T \ S, (q - 1) ≤
      10 ^ (T \ S).card * ∏ q ∈ T \ S, q := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
    rcases hqT with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcross : (∏ p ∈ S \ T, p) * (∏ q ∈ T \ S, (q - 1)) ≤
      (∏ p ∈ S \ T, (p - 1)) * (∏ q ∈ T \ S, q) := by
    have hpow_le : 10 ^ (T \ S).card * 11 ^ (S \ T).card ≤
        10 ^ (S \ T).card * 11 ^ (T \ S).card := by
      obtain ⟨d, hd⟩ : ∃ d, (T \ S).card = (S \ T).card + d := ⟨(T \ S).card - (S \ T).card, by omega⟩
      rw [hd, pow_add, pow_add]
      have h1011 : 10 ^ d ≤ 11 ^ d := Nat.pow_le_pow_left (by decide) d
      calc
        10 ^ (S \ T).card * 10 ^ d * 11 ^ (S \ T).card
            = 10 ^ (S \ T).card * 11 ^ (S \ T).card * 10 ^ d := by ring
        _ ≤ 10 ^ (S \ T).card * 11 ^ (S \ T).card * 11 ^ d := Nat.mul_le_mul_left _ h1011
        _ = 10 ^ (S \ T).card * (11 ^ (S \ T).card * 11 ^ d) := by ring
    have hmul := Nat.mul_le_mul hS_bound hT_bound
    have hpos : 0 < 10 ^ (T \ S).card * 11 ^ (S \ T).card := by positivity
    have hstep : (10 ^ (T \ S).card * 11 ^ (S \ T).card) *
        ((∏ p ∈ S \ T, p) * (∏ q ∈ T \ S, (q - 1))) ≤
        (10 ^ (T \ S).card * 11 ^ (S \ T).card) *
        ((∏ p ∈ S \ T, (p - 1)) * (∏ q ∈ T \ S, q)) := by
      calc
        (10 ^ (T \ S).card * 11 ^ (S \ T).card) *
            ((∏ p ∈ S \ T, p) * (∏ q ∈ T \ S, (q - 1)))
            ≤ (10 ^ (S \ T).card * 11 ^ (T \ S).card) *
              ((∏ p ∈ S \ T, p) * (∏ q ∈ T \ S, (q - 1))) := Nat.mul_le_mul_right _ hpow_le
        _ = (10 ^ (S \ T).card * ∏ p ∈ S \ T, p) *
            (11 ^ (T \ S).card * ∏ q ∈ T \ S, (q - 1)) := by ring
        _ ≤ (11 ^ (S \ T).card * ∏ p ∈ S \ T, (p - 1)) *
            (10 ^ (T \ S).card * ∏ q ∈ T \ S, q) := hmul
        _ = (10 ^ (T \ S).card * 11 ^ (S \ T).card) *
            ((∏ p ∈ S \ T, (p - 1)) * (∏ q ∈ T \ S, q)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hpos
  have hfull : 480 * (∏ p ∈ S, p) ≤ 2310 * (∏ p ∈ S, (p - 1)) := by
    rw [← hTpred, ← hTprod,
      ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)),
      ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)),
      ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)),
      ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T))]
    have hsd1 : S \ (S ∩ T) = S \ T := by ext x; simp
    have hsd2 : T \ (S ∩ T) = T \ S := by ext x; simp
    rw [hsd1, hsd2]
    have hmul := Nat.mul_le_mul_left
      ((∏ p ∈ S ∩ T, p) * (∏ p ∈ S ∩ T, (p - 1))) hcross
    linarith only [hmul]
  have h16 : 16 * (∏ p ∈ S, p) ≤ 77 * (∏ p ∈ S, (p - 1)) := by omega
  have hpred_pos : 0 < ∏ p ∈ S, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hid := totient_mul_prod_pf n hn0
  have hmul_tot := Nat.mul_le_mul_left (Nat.totient n) h16
  have hstep : 16 * n * (∏ p ∈ S, (p - 1)) ≤ 77 * Nat.totient n * (∏ p ∈ S, (p - 1)) := by
    calc
      16 * n * (∏ p ∈ S, (p - 1)) = 16 * (n * ∏ p ∈ S, (p - 1)) := by ring
      _ = 16 * (Nat.totient n * ∏ p ∈ S, p) := by rw [← hid]
      _ = Nat.totient n * (16 * ∏ p ∈ S, p) := by ring
      _ ≤ Nat.totient n * (77 * ∏ p ∈ S, (p - 1)) := hmul_tot
      _ = 77 * Nat.totient n * (∏ p ∈ S, (p - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hstep hpred_pos

-- O(475) certificate for injectivity and upper bound on [1, 475]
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

private lemma sortedVals_strict : checkSorted 474 = true := by decide +kernel

private lemma sortedVals_inj {i j : ℕ} (hi : i < 475) (hj : j < 475)
    (heq : sortedVals.getD i 0 = sortedVals.getD j 0) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (Nat.ne_of_lt (checkSorted_sound 474 sortedVals_strict i j h (by omega)))
  · exact h
  · exact absurd heq.symm (Nat.ne_of_lt (checkSorted_sound 474 sortedVals_strict j i h (by omega)))

private def checkBox : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let v := fastPhi (k + 1) * piProdList.getD (k + 1) 0
    let idx := invIdx.getD (k + 1) 0
    (decide (idx < 475) && (sortedVals.getD idx 0 == v) &&
      (if k + 1 ≤ 300 then decide (v ≤ 2431192) else true)) && checkBox k

private lemma checkBox_sound : ∀ N : ℕ, checkBox N = true →
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      invIdx.getD k 0 < 475 ∧
      sortedVals.getD (invIdx.getD k 0) 0 = fastPhi k * piProdList.getD k 0 ∧
      (k ≤ 300 → fastPhi k * piProdList.getD k 0 ≤ 2431192) := by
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

private def checkMidPhi (n0 : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => decide (128 ≤ fastPhi (n0 + len)) && checkMidPhi n0 len

private lemma checkMidPhi_sound (n0 : ℕ) : ∀ len : ℕ, checkMidPhi n0 len = true →
    ∀ n : ℕ, n0 ≤ n → n < n0 + len → 128 ≤ fastPhi n := by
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

private lemma box_ok : checkBox 475 = true := by decide +kernel
private lemma inv_ok : checkInv 475 = true := by decide +kernel
private lemma mid_ok : checkMidPhi 476 125 = true := by decide +kernel

end A263319H2R1H1

open A263319H2R1H1 in
theorem OMA.solution : OMA.R_oeis_a263319_R1_H2_R1.H1 := by
  intro m n hm300 hm0 hn0 heq
  have hpi_m : Nat.primeCounting (m * (m - 1)) = piProdList.getD m 0 := pi_prod_eq m (by omega)
  have hphi_m : Nat.totient m = fastPhi m := (fastPhi_eq hm0 (by omega)).symm
  have hbm := checkBox_sound 475 box_ok m hm0 (by omega)
  by_cases hn475 : n ≤ 475
  · have hpi_n : Nat.primeCounting (n * (n - 1)) = piProdList.getD n 0 := pi_prod_eq n hn475
    have hphi_n : Nat.totient n = fastPhi n := (fastPhi_eq hn0 (by omega)).symm
    have hbn := checkBox_sound 475 box_ok n hn0 hn475
    rw [hpi_m, hphi_m, hpi_n, hphi_n] at heq
    have hidx : invIdx.getD m 0 = invIdx.getD n 0 :=
      sortedVals_inj hbm.1 hbn.1 (hbm.2.1.trans (heq.trans hbn.2.1.symm))
    have hkm := checkInv_sound 475 inv_ok m hm0 (by omega)
    have hkn := checkInv_sound 475 inv_ok n hn0 hn475
    rw [← hkm, ← hkn, hidx]
  · exfalso
    have hfm_le : Nat.totient m * Nat.primeCounting (m * (m - 1)) ≤ 2431192 := by
      rw [hpi_m, hphi_m]
      exact hbm.2.2 hm300
    have hpi_475 : Nat.primeCounting (475 * (475 - 1)) = 20032 := by
      rw [pi_prod_eq 475 le_rfl]
      decide +kernel
    have hpi_n_ge : 20032 ≤ Nat.primeCounting (n * (n - 1)) := by
      rw [← hpi_475]
      exact Nat.monotone_primeCounting (Nat.mul_le_mul (by omega) (by omega))
    have hphi_n_ge : 123 ≤ Nat.totient n := by
      by_cases hn600 : n ≤ 600
      · rw [← fastPhi_eq hn0 hn600]
        have h128 := checkMidPhi_sound 476 125 mid_ok n (by omega) (by omega)
        omega
      · by_cases hn30k : n < 30030
        · have hlin := totient_linear_small hn0 hn30k
          omega
        · have hsq := (totient_sq_lower_both n).2
          nlinarith
    have hfn_gt : 2431192 < Nat.totient n * Nat.primeCounting (n * (n - 1)) := by
      have : 123 * 20032 ≤ Nat.totient n * Nat.primeCounting (n * (n - 1)) :=
        Nat.mul_le_mul hphi_n_ge hpi_n_ge
      omega
    omega
