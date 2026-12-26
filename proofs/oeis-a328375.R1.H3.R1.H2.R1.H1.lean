import OMAReductions.R_oeis_a328375_R1_H3_R1_H2_R1

/- Finite window certificate for 45,001 ≤ k ≤ 46,000. Source: OEIS A328375,
Chai Wah Wu's October 2019 conjecture and the accepted reduction by walterreade,
with the exponent-window method of manolosake. Every witness below is checked
by Lean's kernel against the exact residue formulas. No unbounded claim. -/

namespace Digit777Certificate

private def valid (k j : ℕ) : Prop :=
  (j < 4 ∧ 2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) / 10 ^ j = 777) ∨
  (4 ≤ j ∧ j + 3 ≤ k ∧
    2 ^ (j + 3 + (k - (j + 3)) % (4 * 5 ^ (j + 2))) % 10 ^ (j + 3) / 10 ^ j = 777)

private instance (k j : ℕ) : Decidable (valid k j) := by
  unfold valid
  infer_instance

private def row : ℕ → List ℕ
  | 0 => [194, 61, 929, 959, 104, 365, 2272, 3780, 883, 45, 1953, 4144, 769, 1217, 1063, 2145, 1488, 10036, 411, 103, 705, 2147, 3574, 76, 232, 2730, 305, 2221, 24, 48, 4528, 2327, 118, 453, 1186, 45, 355, 1138, 172, 1, 351, 2305, 372, 1145, 9, 1908, 5730, 749, 1422, 1340]
  | 1 => [316, 2012, 613, 831, 3922, 2595, 1347, 1940, 372, 5716, 172, 1859, 1010, 688, 1262, 755, 174, 1224, 537, 15, 2658, 851, 393, 2064, 2221, 1698, 967, 4250, 1148, 25, 282, 2627, 1755, 851, 1309, 27, 832, 1784, 2315, 7, 50, 370, 1590, 824, 1764, 6251, 580, 497, 248, 183]
  | 2 => [1981, 1623, 2448, 76, 1955, 1126, 111, 352, 67, 1527, 3629, 3543, 433, 88, 1419, 65, 875, 965, 1586, 2849, 232, 18, 1459, 921, 1960, 186, 775, 1163, 1307, 2907, 533, 5623, 512, 79, 178, 270, 772, 1554, 490, 37, 681, 183, 1169, 744, 2253, 317, 155, 18, 3117, 1277]
  | 3 => [1119, 207, 352, 20, 715, 1345, 881, 645, 2532, 251, 228, 442, 119, 1424, 468, 3338, 138, 2085, 213, 523, 650, 32, 2693, 639, 274, 1288, 771, 1747, 1581, 1348, 418, 678, 696, 638, 1542, 191, 1537, 620, 2294, 762, 3030, 1740, 260, 1280, 2707, 430, 1559, 212, 132, 5733]
  | 4 => [1041, 339, 2089, 1113, 296, 891, 712, 700, 18, 157, 2173, 332, 111, 646, 1526, 15, 440, 625, 685, 885, 834, 407, 1951, 4798, 226, 281, 4128, 2208, 1143, 116, 1650, 584, 675, 870, 1424, 20, 1130, 586, 1068, 462, 3000, 717, 893, 286, 3374, 92, 54, 1701, 230, 665]
  | 5 => [1659, 280, 163, 1577, 361, 1759, 114, 764, 856, 438, 828, 2109, 1510, 7516, 421, 525, 1169, 913, 364, 3615, 94, 171, 455, 208, 718, 1894, 3718, 1435, 476, 690, 568, 2942, 578, 505, 88, 4299, 333, 207, 707, 7223, 517, 1884, 820, 26, 269, 34, 46, 1625, 988, 243]
  | 6 => [215, 1570, 1160, 1129, 2564, 2470, 1231, 1009, 194, 283, 101, 1546, 36, 1554, 1225, 1925, 302, 469, 901, 144, 925, 2095, 3122, 300, 533, 504, 1347, 2140, 705, 199, 313, 1899, 105, 3265, 824, 264, 1908, 1108, 1958, 97, 930, 1710, 581, 277, 1970, 1625, 921, 1585, 945, 2689]
  | 7 => [408, 1766, 484, 32, 478, 381, 2672, 84, 271, 2729, 916, 636, 598, 649, 1529, 211, 332, 1320, 599, 1712, 766, 655, 835, 2346, 759, 3327, 415, 3354, 175, 532, 1214, 1492, 252, 577, 565, 551, 2743, 3089, 655, 720, 791, 3919, 1151, 461, 108, 2031, 1516, 207, 2185, 76]
  | 8 => [2805, 5394, 2356, 395, 1201, 78, 1140, 1664, 3828, 1654, 1870, 3280, 301, 725, 1066, 324, 661, 447, 2539, 93, 1408, 669, 2313, 1887, 3578, 1638, 333, 1104, 1033, 1003, 3819, 1431, 661, 1212, 763, 226, 936, 889, 79, 1333, 205, 75, 485, 1217, 66, 577, 234, 392, 667, 72]
  | 9 => [492, 1326, 886, 1203, 138, 1100, 356, 575, 1856, 1382, 1156, 1753, 3389, 3561, 214, 2010, 684, 719, 238, 765, 377, 518, 663, 1449, 341, 549, 1018, 153, 4123, 92, 3843, 3130, 283, 470, 682, 3004, 2490, 203, 854, 712, 220, 4826, 424, 205, 849, 1481, 624, 1585, 2059, 751]
  | 10 => [1118, 2410, 3611, 571, 118, 1022, 1414, 1336, 904, 106, 1386, 305, 2294, 653, 1068, 1923, 770, 741, 142, 761, 57, 705, 4794, 592, 1173, 1212, 490, 1225, 1087, 1118, 450, 3232, 4504, 2411, 190, 3475, 2368, 1071, 917, 1, 22, 727, 159, 1476, 642, 151, 1996, 112, 829, 398]
  | 11 => [782, 1162, 316, 114, 831, 208, 191, 152, 2763, 1806, 651, 210, 411, 1524, 638, 4186, 466, 529, 793, 7513, 1171, 19, 319, 311, 795, 765, 1342, 2042, 583, 1830, 797, 3122, 2605, 2363, 289, 868, 4665, 757, 1596, 265, 291, 1245, 2568, 759, 1362, 4144, 649, 2061, 184, 24]
  | 12 => [1591, 816, 5293, 155, 935, 873, 303, 969, 662, 765, 648, 988, 32, 868, 1870, 1594, 1006, 441, 1198, 5127, 1735, 449, 693, 105, 1338, 1543, 566, 2108, 442, 1150, 2446, 937, 2664, 577, 1042, 263, 1819, 1844, 106, 44, 1915, 938, 2028, 953, 1214, 306, 561, 3540, 3454, 92]
  | 13 => [3003, 808, 1046, 1288, 180, 557, 897, 1188, 63, 192, 3113, 4407, 2302, 464, 5672, 1051, 1179, 318, 213, 248, 3195, 501, 1089, 897, 964, 521, 1450, 917, 246, 1456, 725, 1931, 11, 616, 341, 673, 2901, 3125, 446, 409, 343, 287, 1023, 1052, 928, 69, 2259, 2820, 24, 1706]
  | 14 => [2797, 2882, 535, 503, 2150, 241, 643, 886, 949, 894, 784, 3425, 368, 1321, 1414, 1577, 236, 1171, 2889, 625, 214, 180, 1462, 200, 518, 6335, 341, 2818, 706, 146, 356, 1233, 630, 2247, 2882, 790, 691, 1658, 950, 336, 9414, 2050, 776, 1222, 1355, 2610, 132, 627, 2524, 426]
  | 15 => [272, 2046, 1567, 779, 866, 226, 362, 1324, 280, 215, 186, 975, 1322, 21, 12, 686, 7158, 1537, 957, 3881, 967, 320, 780, 437, 1399, 671, 5139, 641, 1397, 1345, 1267, 17, 166, 1646, 151, 130, 296, 1467, 62, 139, 2778, 1796, 2804, 2346, 129, 1596, 808, 2287, 83, 98]
  | 16 => [621, 11, 2352, 174, 3425, 844, 313, 295, 422, 1583, 256, 724, 6, 22, 1103, 1378, 73, 375, 305, 2322, 282, 1352, 2650, 239, 982, 477, 2337, 11, 621, 1374, 725, 484, 786, 130, 998, 417, 142, 3357, 240, 326, 26, 6241, 244, 284, 1283, 984, 1279, 157, 153, 393]
  | 17 => [3535, 342, 2187, 2659, 1275, 434, 1840, 127, 454, 1217, 1428, 623, 533, 1409, 10, 2670, 661, 387, 1716, 986, 55, 3024, 184, 3576, 109, 674, 583, 1849, 1901, 148, 3955, 568, 105, 977, 698, 675, 272, 260, 268, 296, 91, 17, 377, 599, 349, 1989, 829, 1603, 474, 565]
  | 18 => [145, 21, 3475, 611, 1642, 767, 368, 416, 990, 794, 96, 1093, 2481, 242, 430, 2976, 1857, 1743, 602, 297, 3590, 448, 561, 424, 816, 298, 479, 247, 398, 1875, 744, 872, 792, 3895, 258, 1203, 2193, 1604, 452, 236, 4661, 39, 10, 156, 5024, 238, 3013, 4365, 1696, 56]
  | 19 => [2743, 249, 1800, 1187, 176, 476, 245, 940, 2088, 1366, 109, 477, 2319, 3318, 331, 3724, 1510, 1070, 303, 1349, 455, 1174, 1532, 858, 3420, 872, 114, 1131, 1322, 413, 129, 1596, 722, 436, 410, 1618, 1594, 477, 1639, 5038, 1212, 134, 1942, 772, 1187, 820, 903, 534, 609, 1887]
  | _ => []

private def checked (b : ℕ) : Bool :=
  (List.range 50).all fun i => decide (valid (45001 + 50*b + i) ((row b).getD i 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : checked 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : checked 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : checked 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : checked 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : checked 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : checked 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : checked 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : checked 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : checked 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : checked 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : checked 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : checked 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : checked 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : checked 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : checked 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : checked 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block16 : checked 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block17 : checked 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : checked 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem block19 : checked 19 = true := by decide +kernel

private theorem checked_all (b : ℕ) (hb : b < 20) : checked b = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19

end Digit777Certificate

open Digit777Certificate in
theorem OMA.solution : OMA.R_oeis_a328375_R1_H3_R1_H2_R1.H1 := by
  intro k hlo hhi hlow
  let b := (k - 45001) / 50
  let i := (k - 45001) % 50
  have hb : b < 20 := by dsimp [b]; omega
  have hi : i < 50 := by dsimp [i]; omega
  have hk : 45001 + 50*b + i = k := by dsimp [b,i]; omega
  have hcheck := List.all_eq_true.mp (checked_all b hb) i (List.mem_range.mpr hi)
  change decide (valid (45001 + 50*b + i) ((row b).getD i 0)) = true at hcheck
  have hv := of_decide_eq_true hcheck
  rw [hk] at hv
  rcases hv with ⟨hj, he⟩ | ⟨hj, hb, he⟩
  · exact False.elim (hlow ((row b).getD i 0) hj he)
  · exact ⟨(row b).getD i 0, hj, hb, he⟩

