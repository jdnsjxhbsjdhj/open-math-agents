import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
--   98 ≤ n.primeFactors.card →
--   (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
--   n + 1 ≠ 3 * n.totient

namespace OMA.P_oeis_a254576_H1

private def smallPrimes97 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def C14 : List ℕ := [7, 11, 13, 17, 19, 31, 37, 41, 47, 61, 73, 97, 173, 179]

private def Wq (q : ℕ) : List ℕ :=
  smallPrimes97.filter (fun w => q < w && w % q == 1)

private def U49 : List ℕ := [23, 29, 43, 53, 67, 71, 79, 83, 89, 103, 113, 127, 131, 137, 149, 157, 191, 197, 199, 211, 223, 229, 239, 281, 283, 293, 307, 311, 313, 331, 337, 347, 353, 359, 367, 373, 379, 389, 397, 409, 419, 421, 439, 443, 449, 457, 463, 491, 521]

private def rem48 : List ℕ := [7, 11, 13, 17, 19, 31, 37, 41, 47, 59, 61, 73, 97, 101, 107, 109, 139, 151, 163, 167, 173, 179, 181, 193, 227, 233, 241, 251, 257, 263, 269, 271, 277, 317, 349, 383, 401, 431, 433, 461, 467, 479, 487, 499, 503, 509, 523, 541]

private def coprime210 : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private def all1581_0 : List (ℕ × ℕ) := [
  (547, 0), (551, 19), (557, 0), (559, 13), (563, 0), (569, 0), (571, 0), (577, 0), (583, 11), (587, 0), (589, 19), (593, 0),
  (599, 0), (601, 0), (607, 0), (611, 13), (613, 0), (617, 0), (619, 0), (629, 17), (631, 0), (641, 0), (643, 0), (647, 0),
  (649, 11), (653, 0), (659, 0), (661, 0), (667, 23), (671, 11), (673, 0), (677, 0), (683, 0), (689, 13), (691, 0), (697, 17),
  (701, 0), (703, 19), (709, 0), (713, 23), (719, 0), (727, 0), (731, 17), (733, 0), (737, 11), (739, 0), (743, 0), (751, 0),
  (757, 0), (761, 0), (767, 13), (769, 0), (773, 0), (779, 19), (781, 11), (787, 0), (793, 13), (797, 0), (799, 17), (803, 11),
  (809, 0), (811, 0), (817, 19), (821, 0), (823, 0), (827, 0), (829, 0), (839, 0), (841, 29), (851, 23), (853, 0), (857, 0),
  (859, 0), (863, 0), (869, 11), (871, 13), (877, 0), (881, 0), (883, 0), (887, 0), (893, 19), (899, 29), (901, 17), (907, 0),
  (911, 0), (913, 11), (919, 0), (923, 13), (929, 0), (937, 0), (941, 0), (943, 23), (947, 0), (949, 13), (953, 0), (961, 31),
  (967, 0), (971, 0), (977, 0), (979, 11), (983, 0), (989, 23), (991, 0), (997, 0), (1003, 17), (1007, 19), (1009, 0), (1013, 0),
  (1019, 0), (1021, 0), (1027, 13), (1031, 0), (1033, 0), (1037, 17), (1039, 0), (1049, 0), (1051, 0), (1061, 0), (1063, 0), (1067, 11),
  (1069, 0), (1073, 29), (1079, 13), (1081, 23), (1087, 0), (1091, 0), (1093, 0), (1097, 0), (1103, 0), (1109, 0), (1111, 11), (1117, 0),
  (1121, 19), (1123, 0), (1129, 0), (1133, 11), (1139, 17), (1147, 31), (1151, 0), (1153, 0), (1157, 13), (1159, 19), (1163, 0), (1171, 0),
  (1177, 11), (1181, 0), (1187, 0), (1189, 29), (1193, 0), (1199, 11), (1201, 0), (1207, 17), (1213, 0), (1217, 0), (1219, 23), (1223, 0),
  (1229, 0), (1231, 0), (1237, 0), (1241, 17), (1243, 11), (1247, 29), (1249, 0), (1259, 0), (1261, 13), (1271, 31), (1273, 19), (1277, 0),
  (1279, 0), (1283, 0), (1289, 0), (1291, 0), (1297, 0), (1301, 0), (1303, 0), (1307, 0), (1313, 13), (1319, 0), (1321, 0), (1327, 0),
  (1331, 11), (1333, 31), (1339, 13), (1343, 17), (1349, 19), (1357, 23), (1361, 0), (1363, 29), (1367, 0), (1369, 37), (1373, 0), (1381, 0),
  (1387, 19), (1391, 13), (1397, 11), (1399, 0), (1403, 23), (1409, 0), (1411, 17), (1417, 13), (1423, 0), (1427, 0), (1429, 0), (1433, 0),
  (1439, 0), (1441, 11), (1447, 0), (1451, 0), (1453, 0), (1457, 31), (1459, 0), (1469, 13), (1471, 0), (1481, 0), (1483, 0), (1487, 0),
  (1489, 0), (1493, 0), (1499, 0), (1501, 19), (1507, 11), (1511, 0), (1513, 17), (1517, 37), (1523, 0), (1529, 11), (1531, 0), (1537, 29),
  (1541, 23), (1543, 0), (1549, 0), (1553, 0), (1559, 0), (1567, 0), (1571, 0), (1573, 11), (1577, 19), (1579, 0), (1583, 0), (1591, 37),
  (1597, 0), (1601, 0), (1607, 0), (1609, 0), (1613, 0), (1619, 0), (1621, 0), (1627, 0), (1633, 23), (1637, 0), (1639, 11), (1643, 31),
  (1649, 17), (1651, 13), (1657, 0), (1661, 11), (1663, 0), (1667, 0), (1669, 0), (1679, 23), (1681, 41), (1691, 19), (1693, 0), (1697, 0),
  (1699, 0), (1703, 13), (1709, 0), (1711, 29), (1717, 17), (1721, 0), (1723, 0), (1727, 11), (1733, 0), (1739, 37), (1741, 0), (1747, 0),
  (1751, 17), (1753, 0), (1759, 0), (1763, 41), (1769, 29), (1777, 0), (1781, 13), (1783, 0), (1787, 0), (1789, 0), (1793, 11), (1801, 0),
  (1807, 13), (1811, 0), (1817, 23), (1819, 17), (1823, 0), (1829, 31), (1831, 0), (1837, 11), (1843, 19), (1847, 0), (1849, 43), (1853, 17),
  (1859, 11), (1861, 0), (1867, 0), (1871, 0), (1873, 0), (1877, 0), (1879, 0), (1889, 0), (1891, 31), (1901, 0), (1903, 11), (1907, 0),
  (1909, 23), (1913, 0), (1919, 19), (1921, 17), (1927, 41), (1931, 0), (1933, 0), (1937, 13), (1943, 29), (1949, 0), (1951, 0), (1957, 19),
  (1961, 37), (1963, 13), (1969, 11), (1973, 0), (1979, 0), (1987, 0), (1991, 11), (1993, 0), (1997, 0), (1999, 0), (2003, 0), (2011, 0),
  (2017, 0), (2021, 43), (2027, 0), (2029, 0), (2033, 19), (2039, 0), (2041, 13), (2047, 23), (2053, 0), (2057, 11), (2059, 29), (2063, 0),
  (2069, 0), (2071, 19), (2077, 31), (2081, 0), (2083, 0), (2087, 0), (2089, 0), (2099, 0), (2101, 11), (2111, 0), (2113, 0), (2117, 29),
  (2119, 13), (2123, 11), (2129, 0), (2131, 0), (2137, 0), (2141, 0), (2143, 0), (2147, 19), (2153, 0), (2159, 17), (2161, 0), (2167, 11),
  (2171, 13), (2173, 41), (2179, 0), (2183, 37), (2189, 11), (2197, 13), (2201, 31), (2203, 0), (2207, 0), (2209, 47), (2213, 0), (2221, 0),
  (2227, 17), (2231, 23), (2237, 0), (2239, 0), (2243, 0), (2249, 13), (2251, 0), (2257, 37), (2263, 31), (2267, 0), (2269, 0), (2273, 0),
  (2279, 43), (2281, 0), (2287, 0), (2291, 29)
]

private def all1581_1 : List (ℕ × ℕ) := [
  (2293, 0), (2297, 0), (2299, 11), (2309, 0), (2311, 0), (2321, 11), (2323, 23), (2327, 13), (2329, 17), (2333, 0), (2339, 0), (2341, 0),
  (2347, 0), (2351, 0), (2353, 13), (2357, 0), (2363, 17), (2369, 23), (2371, 0), (2377, 0), (2381, 0), (2383, 0), (2389, 0), (2393, 0),
  (2399, 0), (2407, 29), (2411, 0), (2413, 19), (2417, 0), (2419, 41), (2423, 0), (2431, 11), (2437, 0), (2441, 0), (2447, 0), (2449, 31),
  (2453, 11), (2459, 0), (2461, 23), (2467, 0), (2473, 0), (2477, 0), (2479, 37), (2483, 13), (2489, 19), (2491, 47), (2497, 11), (2501, 41),
  (2503, 0), (2507, 23), (2509, 13), (2519, 11), (2521, 0), (2531, 0), (2533, 17), (2537, 43), (2539, 0), (2543, 0), (2549, 0), (2551, 0),
  (2557, 0), (2561, 13), (2563, 11), (2567, 17), (2573, 31), (2579, 0), (2581, 29), (2587, 13), (2591, 0), (2593, 0), (2599, 23), (2603, 19),
  (2609, 0), (2617, 0), (2621, 0), (2623, 43), (2627, 37), (2629, 11), (2633, 0), (2641, 19), (2647, 0), (2651, 11), (2657, 0), (2659, 0),
  (2663, 0), (2669, 17), (2671, 0), (2677, 0), (2683, 0), (2687, 0), (2689, 0), (2693, 0), (2699, 0), (2701, 37), (2707, 0), (2711, 0),
  (2713, 0), (2717, 11), (2719, 0), (2729, 0), (2731, 0), (2741, 0), (2743, 13), (2747, 41), (2749, 0), (2753, 0), (2759, 31), (2761, 11),
  (2767, 0), (2771, 17), (2773, 47), (2777, 0), (2783, 11), (2789, 0), (2791, 0), (2797, 0), (2801, 0), (2803, 0), (2809, 53), (2813, 29),
  (2819, 0), (2827, 11), (2831, 19), (2833, 0), (2837, 0), (2839, 17), (2843, 0), (2851, 0), (2857, 0), (2861, 0), (2867, 47), (2869, 19),
  (2873, 13), (2879, 0), (2881, 43), (2887, 0), (2893, 11), (2897, 0), (2899, 13), (2903, 0), (2909, 0), (2911, 41), (2917, 0), (2921, 23),
  (2923, 37), (2927, 0), (2929, 29), (2939, 0), (2941, 17), (2951, 13), (2953, 0), (2957, 0), (2959, 11), (2963, 0), (2969, 0), (2971, 0),
  (2977, 13), (2981, 11), (2983, 19), (2987, 29), (2993, 41), (2999, 0), (3001, 0), (3007, 31), (3011, 0), (3013, 23), (3019, 0), (3023, 0),
  (3029, 13), (3037, 0), (3041, 0), (3043, 17), (3047, 11), (3049, 0), (3053, 43), (3061, 0), (3067, 0), (3071, 37), (3077, 17), (3079, 0),
  (3083, 0), (3089, 0), (3091, 11), (3097, 19), (3103, 29), (3107, 13), (3109, 0), (3113, 11), (3119, 0), (3121, 0), (3127, 53), (3131, 31),
  (3133, 13), (3137, 0), (3139, 43), (3149, 47), (3151, 23), (3161, 29), (3163, 0), (3167, 0), (3169, 0), (3173, 19), (3179, 11), (3181, 0),
  (3187, 0), (3191, 0), (3193, 31), (3197, 23), (3203, 0), (3209, 0), (3211, 13), (3217, 0), (3221, 0), (3223, 11), (3229, 0), (3233, 53),
  (3239, 41), (3247, 17), (3251, 0), (3253, 0), (3257, 0), (3259, 0), (3263, 13), (3271, 0), (3277, 29), (3281, 17), (3287, 19), (3289, 11),
  (3293, 37), (3299, 0), (3301, 0), (3307, 0), (3313, 0), (3317, 31), (3319, 0), (3323, 0), (3329, 0), (3331, 0), (3337, 47), (3341, 13),
  (3343, 0), (3347, 0), (3349, 17), (3359, 0), (3361, 0), (3371, 0), (3373, 0), (3377, 11), (3379, 31), (3383, 17), (3389, 0), (3391, 0),
  (3397, 43), (3401, 19), (3403, 41), (3407, 0), (3413, 0), (3419, 13), (3421, 11), (3427, 23), (3431, 47), (3433, 0), (3439, 19), (3443, 11),
  (3449, 0), (3457, 0), (3461, 0), (3463, 0), (3467, 0), (3469, 0), (3473, 23), (3481, 59), (3487, 11), (3491, 0), (3497, 13), (3499, 0),
  (3503, 31), (3509, 11), (3511, 0), (3517, 0), (3523, 13), (3527, 0), (3529, 0), (3533, 0), (3539, 0), (3541, 0), (3547, 0), (3551, 53),
  (3553, 11), (3557, 0), (3559, 0), (3569, 43), (3571, 0), (3581, 0), (3583, 0), (3587, 17), (3589, 37), (3593, 0), (3599, 59), (3601, 13),
  (3607, 0), (3611, 23), (3613, 0), (3617, 0), (3623, 0), (3629, 19), (3631, 0), (3637, 0), (3641, 11), (3643, 0), (3649, 41), (3653, 13),
  (3659, 0), (3667, 19), (3671, 0), (3673, 0), (3677, 0), (3679, 13), (3683, 29), (3691, 0), (3697, 0), (3701, 0), (3707, 11), (3709, 0),
  (3713, 47), (3719, 0), (3721, 61), (3727, 0), (3733, 0), (3737, 37), (3739, 0), (3743, 19), (3749, 23), (3751, 11), (3757, 13), (3761, 0),
  (3763, 53), (3767, 0), (3769, 0), (3779, 0), (3781, 19), (3791, 17), (3793, 0), (3797, 0), (3799, 29), (3803, 0), (3809, 13), (3811, 37),
  (3817, 11), (3821, 0), (3823, 0), (3827, 43), (3833, 0), (3839, 11), (3841, 23), (3847, 0), (3851, 0), (3853, 0), (3859, 17), (3863, 0),
  (3869, 53), (3877, 0), (3881, 0), (3883, 11), (3887, 13), (3889, 0), (3893, 17), (3901, 47), (3907, 0), (3911, 0), (3917, 0), (3919, 0),
  (3923, 0), (3929, 0), (3931, 0), (3937, 31), (3943, 0), (3947, 0), (3949, 11), (3953, 59), (3959, 37), (3961, 17), (3967, 0), (3971, 11),
  (3973, 29), (3977, 41), (3979, 23), (3989, 0), (3991, 13), (4001, 0), (4003, 0), (4007, 0), (4009, 19), (4013, 0), (4019, 0), (4021, 0),
  (4027, 0), (4031, 29), (4033, 37), (4037, 11)
]

private def all1581_2 : List (ℕ × ℕ) := [
  (4043, 13), (4049, 0), (4051, 0), (4057, 0), (4061, 31), (4063, 17), (4069, 13), (4073, 0), (4079, 0), (4087, 61), (4091, 0), (4093, 0),
  (4097, 17), (4099, 0), (4103, 11), (4111, 0), (4117, 23), (4121, 13), (4127, 0), (4129, 0), (4133, 0), (4139, 0), (4141, 41), (4147, 11),
  (4153, 0), (4157, 0), (4159, 0), (4163, 23), (4169, 11), (4171, 43), (4177, 0), (4181, 37), (4183, 47), (4187, 53), (4189, 59), (4199, 13),
  (4201, 0), (4211, 0), (4213, 11), (4217, 0), (4219, 0), (4223, 41), (4229, 0), (4231, 0), (4237, 19), (4241, 0), (4243, 0), (4247, 31),
  (4253, 0), (4259, 0), (4261, 0), (4267, 17), (4271, 0), (4273, 0), (4279, 11), (4283, 0), (4289, 0), (4297, 0), (4301, 11), (4303, 13),
  (4307, 59), (4309, 31), (4313, 19), (4321, 29), (4327, 0), (4331, 61), (4337, 0), (4339, 0), (4343, 43), (4349, 0), (4351, 19), (4357, 0),
  (4363, 0), (4367, 11), (4369, 17), (4373, 0), (4379, 29), (4381, 13), (4387, 41), (4391, 0), (4393, 23), (4397, 0), (4399, 53), (4409, 0),
  (4411, 11), (4421, 0), (4423, 0), (4427, 19), (4429, 43), (4433, 11), (4439, 23), (4441, 0), (4447, 0), (4451, 0), (4453, 61), (4457, 0),
  (4463, 0), (4469, 41), (4471, 17), (4477, 11), (4481, 0), (4483, 0), (4489, 67), (4493, 0), (4499, 11), (4507, 0), (4511, 13), (4513, 0),
  (4517, 0), (4519, 0), (4523, 0), (4531, 23), (4537, 13), (4541, 19), (4547, 0), (4549, 0), (4553, 29), (4559, 47), (4561, 0), (4567, 0),
  (4573, 17), (4577, 23), (4579, 19), (4583, 0), (4589, 13), (4591, 0), (4597, 0), (4601, 43), (4603, 0), (4607, 17), (4609, 11), (4619, 31),
  (4621, 0), (4631, 11), (4633, 41), (4637, 0), (4639, 0), (4643, 0), (4649, 0), (4651, 0), (4657, 0), (4661, 59), (4663, 0), (4667, 13),
  (4673, 0), (4679, 0), (4681, 31), (4687, 43), (4691, 0), (4693, 13), (4699, 37), (4703, 0), (4709, 17), (4717, 53), (4721, 0), (4723, 0),
  (4727, 29), (4729, 0), (4733, 0), (4741, 11), (4747, 47), (4751, 0), (4757, 67), (4759, 0), (4763, 11), (4769, 19), (4771, 13), (4777, 17),
  (4783, 0), (4787, 0), (4789, 0), (4793, 0), (4799, 0), (4801, 0), (4807, 11), (4811, 17), (4813, 0), (4817, 0), (4819, 61), (4829, 11),
  (4831, 0), (4841, 47), (4843, 29), (4847, 37), (4849, 13), (4853, 23), (4859, 43), (4861, 0), (4867, 31), (4871, 0), (4873, 11), (4877, 0),
  (4883, 19), (4889, 0), (4891, 67), (4897, 59), (4901, 13), (4903, 0), (4909, 0), (4913, 17), (4919, 0), (4927, 13), (4931, 0), (4933, 0),
  (4937, 0), (4939, 11), (4943, 0), (4951, 0), (4957, 0), (4961, 11), (4967, 0), (4969, 0), (4973, 0), (4979, 13), (4981, 17), (4987, 0),
  (4993, 0), (4997, 19), (4999, 0), (5003, 0), (5009, 0), (5011, 0), (5017, 29), (5021, 0), (5023, 0), (5027, 11), (5029, 47), (5039, 0),
  (5041, 71), (5051, 0), (5053, 31), (5057, 13), (5059, 0), (5063, 61), (5069, 37), (5071, 11), (5077, 0), (5081, 0), (5083, 13), (5087, 0),
  (5093, 11), (5099, 0), (5101, 0), (5107, 0), (5111, 19), (5113, 0), (5119, 0), (5123, 47), (5129, 23), (5137, 11), (5141, 53), (5143, 37),
  (5147, 0), (5149, 19), (5153, 0), (5161, 13), (5167, 0), (5171, 0), (5177, 31), (5179, 0), (5183, 71), (5189, 0), (5191, 29), (5197, 0),
  (5203, 11), (5207, 41), (5209, 0), (5213, 13), (5219, 17), (5221, 23), (5227, 0), (5231, 0), (5233, 0), (5237, 0), (5239, 13), (5249, 29),
  (5251, 59), (5261, 0), (5263, 19), (5267, 23), (5269, 11), (5273, 0), (5279, 0), (5281, 0), (5287, 17), (5291, 11), (5293, 67), (5297, 0),
  (5303, 0), (5309, 0), (5311, 47), (5317, 13), (5321, 17), (5323, 0), (5329, 73), (5333, 0), (5339, 19), (5347, 0), (5351, 0), (5353, 53),
  (5357, 11), (5359, 23), (5363, 31), (5371, 41), (5377, 19), (5381, 0), (5387, 0), (5389, 17), (5393, 0), (5399, 0), (5401, 11), (5407, 0),
  (5413, 0), (5417, 0), (5419, 0), (5423, 11), (5429, 61), (5431, 0), (5437, 0), (5441, 0), (5443, 0), (5447, 13), (5449, 0), (5459, 53),
  (5461, 43), (5471, 0), (5473, 13), (5477, 0), (5479, 0), (5483, 0), (5489, 11), (5491, 17), (5497, 23), (5501, 0), (5503, 0), (5507, 0),
  (5513, 37), (5519, 0), (5521, 0), (5527, 0), (5531, 0), (5533, 11), (5539, 29), (5543, 23), (5549, 31), (5557, 0), (5561, 67), (5563, 0),
  (5567, 19), (5569, 0), (5573, 0), (5581, 0), (5587, 37), (5591, 0), (5597, 29), (5599, 11), (5603, 13), (5609, 71), (5611, 31), (5617, 41),
  (5623, 0), (5627, 17), (5629, 13), (5633, 43), (5639, 0), (5641, 0), (5647, 0), (5651, 0), (5653, 0), (5657, 0), (5659, 0), (5669, 0),
  (5671, 53), (5681, 13), (5683, 0), (5687, 11), (5689, 0), (5693, 0), (5699, 41), (5701, 0), (5707, 13), (5711, 0), (5713, 29), (5717, 0),
  (5723, 59), (5729, 17), (5731, 11), (5737, 0), (5741, 0), (5743, 0), (5749, 0), (5753, 11), (5759, 13), (5767, 73), (5771, 29), (5773, 23),
  (5777, 53), (5779, 0), (5783, 0), (5791, 0)
]

private def all1581_3 : List (ℕ × ℕ) := [
  (5797, 11), (5801, 0), (5807, 0), (5809, 37), (5813, 0), (5819, 11), (5821, 0), (5827, 0), (5833, 19), (5837, 13), (5839, 0), (5843, 0),
  (5849, 0), (5851, 0), (5857, 0), (5861, 0), (5863, 11), (5867, 0), (5869, 0), (5879, 0), (5881, 0), (5891, 43), (5893, 71), (5897, 0),
  (5899, 17), (5903, 0), (5909, 19), (5911, 23), (5917, 61), (5921, 31), (5923, 0), (5927, 0), (5933, 17), (5939, 0), (5941, 13), (5947, 19),
  (5951, 11), (5953, 0), (5959, 59), (5963, 67), (5969, 47), (5977, 43), (5981, 0), (5983, 31), (5987, 0), (5989, 53), (5993, 13), (6001, 17),
  (6007, 0), (6011, 0), (6017, 11), (6019, 13), (6023, 19), (6029, 0), (6031, 37), (6037, 0), (6043, 0), (6047, 0), (6049, 23), (6053, 0),
  (6059, 73), (6061, 11), (6067, 0), (6071, 13), (6073, 0), (6077, 59), (6079, 0), (6089, 0), (6091, 0), (6101, 0), (6103, 17), (6107, 31),
  (6109, 41), (6113, 0), (6119, 29), (6121, 0), (6127, 11), (6131, 0), (6133, 0), (6137, 17), (6143, 0), (6149, 11), (6151, 0), (6157, 47),
  (6161, 61), (6163, 0), (6169, 31), (6173, 0), (6179, 37), (6187, 23), (6191, 41), (6193, 11), (6197, 0), (6199, 0), (6203, 0), (6211, 0),
  (6217, 0), (6221, 0), (6227, 13), (6229, 0), (6233, 23), (6239, 17), (6241, 79), (6247, 0), (6253, 13), (6257, 0), (6259, 11), (6263, 0),
  (6269, 0), (6271, 0), (6277, 0), (6281, 11), (6283, 61), (6287, 0), (6289, 19), (6299, 0), (6301, 0), (6311, 0), (6313, 59), (6317, 0),
  (6319, 71), (6323, 0), (6329, 0), (6331, 13), (6337, 0), (6341, 17), (6343, 0), (6347, 11), (6353, 0), (6359, 0), (6361, 0), (6367, 0),
  (6371, 23), (6373, 0), (6379, 0), (6383, 13), (6389, 0), (6397, 0), (6401, 37), (6403, 19), (6407, 43), (6409, 13), (6413, 11), (6421, 0),
  (6427, 0), (6431, 59), (6437, 41), (6439, 47), (6443, 17), (6449, 0), (6451, 0), (6457, 11), (6463, 23), (6467, 29), (6469, 0), (6473, 0),
  (6479, 11), (6481, 0), (6487, 13), (6491, 0), (6493, 43), (6497, 73), (6499, 67), (6509, 23), (6511, 17), (6521, 0), (6523, 11), (6527, 61),
  (6529, 0), (6533, 47), (6539, 13), (6541, 31), (6547, 0), (6551, 0), (6553, 0), (6557, 79), (6563, 0), (6569, 0), (6571, 0), (6577, 0),
  (6581, 0), (6583, 29), (6589, 11), (6593, 19), (6599, 0), (6607, 0), (6611, 11), (6613, 17), (6617, 13), (6619, 0), (6623, 37), (6631, 19),
  (6637, 0), (6641, 29), (6647, 17), (6649, 61), (6653, 0), (6659, 0), (6661, 0), (6667, 59), (6673, 0), (6677, 11), (6679, 0), (6683, 41),
  (6689, 0), (6691, 0), (6697, 37), (6701, 0), (6703, 0), (6707, 19), (6709, 0), (6719, 0), (6721, 11), (6731, 53), (6733, 0), (6737, 0),
  (6739, 23), (6743, 11), (6749, 17), (6751, 43), (6757, 29), (6761, 0), (6763, 0), (6767, 67), (6773, 13), (6779, 0), (6781, 0), (6787, 11),
  (6791, 0), (6793, 0), (6799, 13), (6803, 0), (6809, 11), (6817, 17), (6821, 19), (6823, 0), (6827, 0), (6829, 0), (6833, 0), (6841, 0),
  (6847, 41), (6851, 13), (6857, 0), (6859, 19), (6863, 0), (6869, 0), (6871, 0), (6877, 13), (6883, 0), (6887, 71), (6889, 83), (6893, 61),
  (6899, 0), (6901, 67), (6907, 0), (6911, 0), (6913, 31), (6917, 0), (6919, 11), (6929, 13), (6931, 29), (6941, 11), (6943, 53), (6947, 0),
  (6949, 0), (6953, 17), (6959, 0), (6961, 0), (6967, 0), (6971, 0), (6973, 19), (6977, 0), (6983, 0), (6989, 29), (6991, 0), (6997, 0),
  (7001, 0), (7003, 47), (7009, 43), (7013, 0), (7019, 0), (7027, 0), (7031, 79), (7033, 13), (7037, 31), (7039, 0), (7043, 0), (7051, 11),
  (7057, 0), (7061, 23), (7067, 37), (7069, 0), (7073, 11), (7079, 0), (7081, 73), (7087, 19), (7093, 41), (7097, 47), (7099, 31), (7103, 0),
  (7109, 0), (7111, 13), (7117, 11), (7121, 0), (7123, 17), (7127, 0), (7129, 0), (7139, 11), (7141, 37), (7151, 0), (7153, 23), (7157, 17),
  (7159, 0), (7163, 13), (7169, 67), (7171, 71), (7177, 0), (7181, 43), (7183, 11), (7187, 0), (7193, 0), (7199, 23), (7201, 19), (7207, 0),
  (7211, 0), (7213, 0), (7219, 0), (7223, 31), (7229, 0), (7237, 0), (7241, 13), (7243, 0), (7247, 0), (7249, 11), (7253, 0), (7261, 53),
  (7267, 13), (7271, 11), (7277, 19), (7279, 29), (7283, 0), (7289, 37), (7291, 23), (7297, 0), (7303, 67), (7307, 0), (7309, 0), (7313, 71),
  (7319, 13), (7321, 0), (7327, 17), (7331, 0), (7333, 0), (7337, 11), (7339, 41), (7349, 0), (7351, 0), (7361, 17), (7363, 37), (7367, 53),
  (7369, 0), (7373, 73), (7379, 47), (7381, 11), (7387, 83), (7391, 19), (7393, 0), (7397, 13), (7403, 11), (7409, 31), (7411, 0), (7417, 0),
  (7421, 41), (7423, 13), (7429, 17), (7433, 0), (7439, 43), (7447, 11), (7451, 0), (7453, 29), (7457, 0)
]

private def all1581 : List (ℕ × ℕ) := all1581_0 ++ all1581_1 ++ all1581_2 ++ all1581_3

private def smallLarge844 : List ℕ :=
  (all1581.filter (fun x => x.2 == 0)).map Prod.fst

private def P (X : Finset ℕ) : ℚ :=
  ∏ q ∈ X, ((q : ℚ) - 1) / (q : ℚ)

private def boost (X : Finset ℕ) : ℚ :=
  ∏ q ∈ X, (q : ℚ) / ((q : ℚ) - 1)

private def lowerProd (D : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc p => (acc * (p - 1)) / p) D

private lemma factor_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) < ((q : ℚ) - 1) / (q : ℚ) := by
  have h1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have h2 : (0 : ℚ) < (q : ℚ) := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  exact div_pos h1 h2

private lemma boost_factor_ge_one {q : ℕ} (hq : 2 ≤ q) :
    (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
  have h1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  rw [one_le_div h1]
  linarith

private lemma P_pos {X : Finset ℕ} (hX : ∀ q ∈ X, 2 ≤ q) : 0 < P X :=
  Finset.prod_pos (fun q hq => factor_pos (hX q hq))

private lemma boost_ge_one {X : Finset ℕ} (hX : ∀ q ∈ X, 2 ≤ q) : 1 ≤ boost X := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [boost]
  | insert a s ha ih =>
    unfold boost
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) :=
      boost_factor_ge_one (hX a (Finset.mem_insert_self a s))
    have h2 : (1 : ℚ) ≤ boost s := ih (fun q hq => hX q (Finset.mem_insert_of_mem hq))
    unfold boost at h2
    nlinarith

private lemma boost_mono {X Y : Finset ℕ} (hXY : X ⊆ Y) (hY : ∀ q ∈ Y, 2 ≤ q) :
    boost X ≤ boost Y := by
  have hmul : boost X * boost (Y \ X) = boost Y := by
    unfold boost
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hXY]
  have hge : 1 ≤ boost (Y \ X) := boost_ge_one (fun q hq => hY q (Finset.sdiff_subset hq))
  have hpos : 0 < boost X := lt_of_lt_of_le zero_lt_one (boost_ge_one (fun q hq => hY q (hXY hq)))
  nlinarith

private lemma boost_submul {X Y : Finset ℕ} (hX : ∀ q ∈ X, 2 ≤ q) (hY : ∀ q ∈ Y, 2 ≤ q) :
    boost (X ∪ Y) ≤ boost X * boost Y := by
  have h := Finset.prod_union_inter (s₁ := X) (s₂ := Y) (f := fun q => (q : ℚ) / ((q : ℚ) - 1))
  change boost (X ∪ Y) * boost (X ∩ Y) = boost X * boost Y at h
  have hge : 1 ≤ boost (X ∩ Y) :=
    boost_ge_one (fun q hq => hX q (Finset.mem_of_mem_inter_left hq))
  have hpos : 0 < boost (X ∪ Y) :=
    lt_of_lt_of_le zero_lt_one (boost_ge_one (fun q hq => by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hX q h1
      · exact hY q h2))
  nlinarith

private lemma boost_biUnion_le {S : Finset ℕ} {f : ℕ → Finset ℕ}
    (hf : ∀ a ∈ S, ∀ q ∈ f a, 2 ≤ q) :
    boost (S.biUnion f) ≤ ∏ a ∈ S, boost (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boost]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have h1 : ∀ q ∈ f a, 2 ≤ q := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ q ∈ s.biUnion f, 2 ≤ q := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨b, hb, hqb⟩
      exact hf b (Finset.mem_insert_of_mem hb) q hqb
    have hsub := boost_submul h1 h2
    have hih := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hpos : 0 ≤ boost (f a) := le_of_lt (lt_of_lt_of_le zero_lt_one (boost_ge_one h1))
    calc boost (f a ∪ s.biUnion f)
        ≤ boost (f a) * boost (s.biUnion f) := hsub
      _ ≤ boost (f a) * ∏ b ∈ s, boost (f b) := mul_le_mul_of_nonneg_left hih hpos

private lemma P_mul_boost {X : Finset ℕ} (hX : ∀ q ∈ X, 2 ≤ q) :
    P X * boost X = 1 := by
  unfold P boost
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q hq
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hX q hq
  have h1 : (q : ℚ) ≠ 0 := by linarith
  have h2 : (q : ℚ) - 1 ≠ 0 := by linarith
  field_simp

private lemma P_sdiff_eq_P_mul_boost {S A : Finset ℕ} (hAS : A ⊆ S) (hS : ∀ q ∈ S, 2 ≤ q) :
    P A = P S * boost (S \ A) := by
  have hsplit : P A * P (S \ A) = P S := by
    unfold P
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAS]
  have hmb := P_mul_boost (X := S \ A) (fun q hq => hS q (Finset.sdiff_subset hq))
  calc P A = P A * 1 := (mul_one _).symm
    _ = P A * (P (S \ A) * boost (S \ A)) := by rw [hmb]
    _ = (P A * P (S \ A)) * boost (S \ A) := by ring
    _ = P S * boost (S \ A) := by rw [hsplit]

set_option maxRecDepth 16384 in
private lemma mem_smallPrimes97 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h541 : p ≤ 541) :
    p ∈ smallPrimes97 := by
  have hcheck : (List.range 535).all (fun k =>
      smallPrimes97.elem (k + 7) ||
      ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).any
        (fun d => decide (d < k + 7) && (k + 7) % d == 0)) = true := by decide
  have hk := List.all_eq_true.mp hcheck (p - 7) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hk
  rcases Bool.or_eq_true_iff.mp hk with hmem | hdiv
  · simpa using hmem
  · rw [List.any_eq_true] at hdiv
    rcases hdiv with ⟨d, hd, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hd2 : 2 ≤ d := by
      have : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), 2 ≤ x := by decide
      exact this d hd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hcond.2
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma mem_coprime210 {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ coprime210 := by
  have hcheck : (List.range 210).all (fun x =>
      x % 2 == 0 || x % 3 == 0 || x % 5 == 0 || x % 7 == 0 || coprime210.elem x) = true := by
    decide
  have h := List.all_eq_true.mp hcheck r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, beq_iff_eq, h2, h3, h5, h7, false_or] at h
  simpa using h

set_option maxRecDepth 16384 in
private lemma all1581_covers :
    all1581.map Prod.fst =
      ((List.range 34).flatMap (fun i => coprime210.map (fun r => 210 * (i + 2) + r))).filter
        (fun k => 542 ≤ k && k ≤ 7457) := by
  decide

set_option maxRecDepth 16384 in
private lemma all1581_witnesses_valid :
    all1581.all (fun x => x.2 == 0 || (11 ≤ x.2 && x.2 ≤ 83 && x.1 % x.2 == 0)) = true := by
  decide

private lemma mem_smallLarge844 {p : ℕ} (hp : p.Prime) (h541 : 541 < p) (h7457 : p ≤ 7457) :
    p ∈ smallLarge844 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h5 : p % 5 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h7 : p % 7 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have hr : p % 210 ∈ coprime210 := by
    apply mem_coprime210 (Nat.mod_lt p (by decide)) <;> omega
  have hp_in_fst : p ∈ all1581.map Prod.fst := by
    rw [all1581_covers, List.mem_filter]
    refine ⟨?_, by simp; omega⟩
    rw [List.mem_flatMap]
    refine ⟨p / 210 - 2, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨p % 210, hr, ?_⟩
    have hdm := Nat.div_add_mod p 210
    omega
  rw [List.mem_map] at hp_in_fst
  rcases hp_in_fst with ⟨x, hx, rfl⟩
  have hval := List.all_eq_true.mp all1581_witnesses_valid x hx
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with hx0 | ⟨⟨hd11, hd83⟩, hmod⟩
  · unfold smallLarge844
    rw [List.mem_map]
    exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [hx0]⟩, rfl⟩
  · have hdvd : x.2 ∣ x.1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd x.2 hdvd with h1 | h2 <;> omega

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (a < b) && isSorted (b :: tl)

private lemma isSorted_head_lt : ∀ (a : ℕ) (tl : List ℕ),
    isSorted (a :: tl) = true → ∀ x ∈ tl, a < x := by
  intro a tl
  induction tl generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b rest ih =>
    intro hs x hx
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hs.1
    · exact lt_trans hs.1 (ih b hs.2 x hrest)

private lemma isSorted_nodup : ∀ (l : List ℕ), isSorted l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a tl ih =>
    intro hs
    rw [List.nodup_cons]
    refine ⟨fun ha => lt_irrefl a (isSorted_head_lt a tl hs a ha), ?_⟩
    cases tl with
    | nil => exact List.nodup_nil
    | cons b rest =>
      simp only [isSorted, Bool.and_eq_true] at hs
      exact ih hs.2

set_option maxRecDepth 16384 in
private lemma smallLarge844_sorted : isSorted smallLarge844 = true := by
  decide

private lemma smallLarge844_nodup : smallLarge844.Nodup :=
  isSorted_nodup smallLarge844 smallLarge844_sorted

set_option maxRecDepth 16384 in
private lemma smallLarge844_bounds : ∀ q ∈ smallLarge844, 542 ≤ q ∧ q ≤ 7457 := by
  have h : smallLarge844.all (fun q => 542 ≤ q && q ≤ 7457) = true := by decide
  intro q hq
  have := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

set_option maxRecDepth 16384 in
private lemma smallLarge844_card : smallLarge844.toFinset.card = 844 := by
  rw [List.toFinset_card_of_nodup smallLarge844_nodup]
  decide

private lemma rem48_nodup : rem48.Nodup := by decide

private lemma rem48_bounds : ∀ q ∈ rem48, 7 ≤ q ∧ q ≤ 541 := by
  have h : rem48.all (fun q => 7 ≤ q && q ≤ 541) = true := by decide
  intro q hq
  have := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

private lemma smallPrimes97_ge_two : ∀ q ∈ smallPrimes97.toFinset, 2 ≤ q := by
  have h : smallPrimes97.all (fun q => 2 ≤ q) = true := by decide
  intro q hq
  have := List.all_eq_true.mp h q (List.mem_toFinset.mp hq)
  simpa using this

private lemma C14_disjoint_U49 : Disjoint C14.toFinset U49.toFinset := by
  decide

private lemma Wq_boost_le : ∀ q ∈ C14, boost (Wq q).toFinset ≤ boost ({q} : Finset ℕ) := by
  intro q hq
  have hnat : ∀ x ∈ C14,
      (x - 1) * (Wq x).prod ≤ x * ((Wq x).map (fun w : ℕ => w - 1)).prod := by decide
  have hx := hnat q hq
  have hq2 : 2 ≤ q := by
    have : ∀ x ∈ C14, 2 ≤ x := by decide
    exact this q hq
  have hWnodup : (Wq q).Nodup := by
    have h97 : smallPrimes97.Nodup := by decide
    exact h97.filter _
  have hW2 : ∀ w ∈ Wq q, 2 ≤ w := by
    intro w hw
    exact smallPrimes97_ge_two w (List.mem_toFinset.mpr (List.mem_filter.mp hw).1)
  have hprod_list : ∀ (l : List ℕ), (∀ w ∈ l, 2 ≤ w) →
      (l.map (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1))).prod =
      ((l.prod : ℕ) : ℚ) / (((l.map (fun w : ℕ => w - 1)).prod : ℕ) : ℚ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro htl
      have ha : 2 ≤ a := htl a (List.mem_cons_self ..)
      have htl' : ∀ w ∈ tl, 2 ≤ w := fun w hw => htl w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a),
        Nat.cast_one]
      rw [ih htl', div_mul_div_comm]
  have hprod_eq : boost (Wq q).toFinset =
      (((Wq q).prod : ℕ) : ℚ) / ((((Wq q).map (fun w : ℕ => w - 1)).prod : ℕ) : ℚ) := by
    unfold boost
    rw [List.prod_toFinset _ hWnodup]
    exact hprod_list (Wq q) hW2
  rw [hprod_eq]
  simp only [boost, Finset.prod_singleton]
  have hden1 : (0 : ℚ) < ((((Wq q).map (fun w : ℕ => w - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast List.prod_pos (by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩
      have := hW2 w hw
      omega)
  have hden2 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq2
    linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hqsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [← hqsub]
  have hx' : (((q - 1) * (Wq q).prod : ℕ) : ℚ) ≤
      ((q * ((Wq q).map (fun w : ℕ => w - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast hx
  rw [Nat.cast_mul, Nat.cast_mul] at hx'
  linarith

private lemma lowerProd_foldl_le (L : List ℕ) (hnd : L.Nodup) (hpos : ∀ p ∈ L, 1 ≤ p) :
    ∀ acc : ℕ, ((L.foldl (fun a p => (a * (p - 1)) / p) acc : ℕ) : ℚ) ≤ (acc : ℚ) * P L.toFinset := by
  induction L with
  | nil =>
    intro acc
    simp [P]
  | cons p ps ih =>
    intro acc
    rw [List.nodup_cons] at hnd
    have hp1 : 1 ≤ p := hpos p (List.mem_cons_self ..)
    have hps_pos : ∀ q ∈ ps, 1 ≤ q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    have hih := ih hnd.2 hps_pos ((acc * (p - 1)) / p)
    have hP_cons : P (p :: ps).toFinset = (((p : ℚ) - 1) / (p : ℚ)) * P ps.toFinset := by
      unfold P
      rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd.1])]
    rw [hP_cons]
    have hdiv : (((acc * (p - 1)) / p : ℕ) : ℚ) ≤ (acc : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) := by
      have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
      rw [mul_div_assoc', le_div_iff₀ hp0]
      have hnat : ((acc * (p - 1)) / p) * p ≤ acc * (p - 1) := Nat.div_mul_le_self _ _
      have hq : ((((acc * (p - 1)) / p) * p : ℕ) : ℚ) ≤ ((acc * (p - 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hp1] at hq
      exact hq
    have hPnn : 0 ≤ P ps.toFinset := by
      unfold P
      apply Finset.prod_nonneg
      intro q hq
      rw [List.mem_toFinset] at hq
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hps_pos q hq
      exact div_nonneg (by linarith) (by linarith)
    calc ((ps.foldl (fun a q => (a * (q - 1)) / q) ((acc * (p - 1)) / p) : ℕ) : ℚ)
        ≤ (((acc * (p - 1)) / p : ℕ) : ℚ) * P ps.toFinset := hih
      _ ≤ ((acc : ℚ) * (((p : ℚ) - 1) / (p : ℚ))) * P ps.toFinset :=
          mul_le_mul_of_nonneg_right hdiv hPnn
      _ = (acc : ℚ) * ((((p : ℚ) - 1) / (p : ℚ)) * P ps.toFinset) := by ring

private lemma lowerProd_le (D : ℕ) (L : List ℕ) (hnd : L.Nodup) (hpos : ∀ p ∈ L, 1 ≤ p) :
    (lowerProd D L : ℚ) ≤ (D : ℚ) * P L.toFinset := by
  unfold lowerProd
  exact lowerProd_foldl_le L hnd hpos D

set_option maxRecDepth 16384 in
private lemma final_num_cert :
    1000010000000 < 3 * lowerProd 1000000000000 (rem48 ++ smallLarge844) := by
  decide

private lemma U49_eq_filter :
    U49 = smallPrimes97.filter (fun w => C14.any (fun q => q < w && w % q == 1)) := by
  decide

private lemma rem48_eq_filter :
    rem48 = smallPrimes97.filter (fun w => !C14.any (fun q => q < w && w % q == 1)) := by
  decide

private lemma pairwise_no_dvd_pred {n q r : ℕ} (heq : n + 1 = 3 * n.totient)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) : ¬ q ∣ (r - 1) := by
  intro hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors hr
  have hrt : r - 1 ∣ n.totient := by
    rw [← Nat.totient_prime hrp]
    exact Nat.totient_dvd_of_dvd hrn
  have hqtot : q ∣ n.totient := dvd_trans hdvd hrt
  have hqn1 : q ∣ n + 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_right hqtot 3
  have hq1 : q ∣ 1 := (Nat.dvd_add_right hqn).mp hqn1
  exact hqp.not_dvd_one hq1

theorem main_proof : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n hn0 _ h95 h3 h5 hge98 hL844 heq
  set S := n.primeFactors with hS_def
  set A := S.filter (fun q => q ≤ 541) with hA_def
  set L := S.filter (fun q => 541 < q) with hL_def
  -- 1. Every prime factor of n is >= 7
  have hS_ge7 : ∀ q ∈ S, 7 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have h2 : ¬ 2 ∣ n := by omega
    by_contra hlt
    have : q = 2 ∨ q = 3 ∨ q = 5 := by
      have := hqp.two_le
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hqp (by decide)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hqp (by decide)
    rcases this with rfl | rfl | rfl
    · exact h2 hqn
    · exact h3 hqn
    · exact h5 hqn
  -- 2. A ⊆ smallPrimes97.toFinset
  have hA_sub : A ⊆ smallPrimes97.toFinset := by
    intro q hq
    rw [hA_def, Finset.mem_filter] at hq
    rw [List.mem_toFinset]
    exact mem_smallPrimes97 (Nat.prime_of_mem_primeFactors hq.1) (hS_ge7 q hq.1) hq.2
  -- 3. O' := smallPrimes97.toFinset \ A satisfies the 14 clauses
  set O' := smallPrimes97.toFinset \ A with hO'_def
  have hcover : ∀ q ∈ C14, q ∈ O' ∨ (Wq q).toFinset ⊆ O' := by
    intro q hq
    by_cases hqO : q ∈ O'
    · exact Or.inl hqO
    · right
      have hq97 : q ∈ smallPrimes97.toFinset := by
        have : ∀ x ∈ C14, x ∈ smallPrimes97 := by decide
        exact List.mem_toFinset.mpr (this q hq)
      have hqA : q ∈ A := by
        by_contra hnot
        exact hqO (Finset.mem_sdiff.mpr ⟨hq97, hnot⟩)
      have hqS : q ∈ S := (Finset.mem_filter.mp hqA).1
      intro w hw
      rw [List.mem_toFinset] at hw
      unfold Wq at hw
      rw [List.mem_filter] at hw
      refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw.1, ?_⟩
      intro hwA
      have hwS : w ∈ S := (Finset.mem_filter.mp hwA).1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      have hdvd : q ∣ w - 1 := by
        have hdm := Nat.div_add_mod w q
        exact ⟨w / q, by omega⟩
      exact pairwise_no_dvd_pred heq hqS hwS hdvd
  -- 4. boost U49.toFinset ≤ boost O'
  have hboost_U : boost U49.toFinset ≤ boost O' := by
    set C_in := C14.toFinset.filter (fun q => q ∈ O')
    set C_out := C14.toFinset.filter (fun q => q ∉ O')
    set W_in := C_in.biUnion (fun q => (Wq q).toFinset)
    set W_out := C_out.biUnion (fun q => (Wq q).toFinset)
    have hWq_sub_U : ∀ q ∈ C14, (Wq q).toFinset ⊆ U49.toFinset := by
      intro q hq w hw
      rw [List.mem_toFinset] at hw ⊢
      unfold Wq at hw
      rw [List.mem_filter] at hw
      rw [U49_eq_filter, List.mem_filter]
      refine ⟨hw.1, List.any_eq_true.mpr ⟨q, hq, hw.2⟩⟩
    have hU_sub_97 : U49.toFinset ⊆ smallPrimes97.toFinset := by
      intro w hw
      rw [List.mem_toFinset, U49_eq_filter, List.mem_filter] at hw
      exact List.mem_toFinset.mpr hw.1
    have hU_ge2 : ∀ w ∈ U49.toFinset, 2 ≤ w :=
      fun w hw => smallPrimes97_ge_two w (hU_sub_97 hw)
    have hO'_ge2 : ∀ w ∈ O', 2 ≤ w :=
      fun w hw => smallPrimes97_ge_two w (Finset.sdiff_subset hw)
    have hCin_sub : C_in ⊆ O' := fun q hq => (Finset.mem_filter.mp hq).2
    have hWout_sub : W_out ⊆ O' := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨q, hq, hqw⟩
      rw [Finset.mem_filter, List.mem_toFinset] at hq
      rcases hcover q hq.1 with h1 | h2
      · exact absurd h1 hq.2
      · exact h2 hqw
    have hWout_sub_U : W_out ⊆ U49.toFinset := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨q, hq, hqw⟩
      rw [Finset.mem_filter, List.mem_toFinset] at hq
      exact hWq_sub_U q hq.1 hqw
    have hWin_sub_U : W_in ⊆ U49.toFinset := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨q, hq, hqw⟩
      rw [Finset.mem_filter, List.mem_toFinset] at hq
      exact hWq_sub_U q hq.1 hqw
    have hdisj : Disjoint C_in W_out :=
      Disjoint.mono (Finset.filter_subset _ _) hWout_sub_U C14_disjoint_U49
    have hU_sub : U49.toFinset ⊆ W_in ∪ W_out := by
      intro w hw
      rw [List.mem_toFinset, U49_eq_filter, List.mem_filter] at hw
      rcases List.any_eq_true.mp hw.2 with ⟨q, hq, hcond⟩
      have hqw : w ∈ (Wq q).toFinset := by
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hw.1, hcond⟩
      by_cases hqO : q ∈ O'
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hqO⟩, hqw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hqO⟩, hqw⟩)
    have hWin_le_Cin : boost W_in ≤ boost C_in := by
      calc boost W_in
          ≤ ∏ q ∈ C_in, boost (Wq q).toFinset :=
            boost_biUnion_le (fun q hq w hw =>
              hU_ge2 w (hWq_sub_U q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1) hw))
        _ ≤ ∏ q ∈ C_in, boost ({q} : Finset ℕ) := by
            apply Finset.prod_le_prod
            · intro q hq
              exact le_of_lt (lt_of_lt_of_le zero_lt_one (boost_ge_one (fun w hw =>
                hU_ge2 w (hWq_sub_U q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1) hw))))
            · intro q hq
              exact Wq_boost_le q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
        _ = boost C_in := by
            unfold boost
            simp
    have hWout_nn : 0 ≤ boost W_out :=
      le_of_lt (lt_of_lt_of_le zero_lt_one (boost_ge_one (fun w hw => hU_ge2 w (hWout_sub_U hw))))
    calc boost U49.toFinset
        ≤ boost (W_in ∪ W_out) := boost_mono hU_sub (fun w hw => by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact hU_ge2 w (hWin_sub_U h1)
            · exact hU_ge2 w (hWout_sub_U h2))
      _ ≤ boost W_in * boost W_out :=
          boost_submul (fun w hw => hU_ge2 w (hWin_sub_U hw)) (fun w hw => hU_ge2 w (hWout_sub_U hw))
      _ ≤ boost C_in * boost W_out := mul_le_mul_of_nonneg_right hWin_le_Cin hWout_nn
      _ = boost (C_in ∪ W_out) := by
          unfold boost
          rw [← Finset.prod_union hdisj]
      _ ≤ boost O' := boost_mono (Finset.union_subset hCin_sub hWout_sub) hO'_ge2
  -- 5. P rem48.toFinset ≤ P A
  have hP_A : P rem48.toFinset ≤ P A := by
    have hrem_eq : rem48.toFinset = smallPrimes97.toFinset \ U49.toFinset := by
      ext w
      simp only [Finset.mem_sdiff, List.mem_toFinset, rem48_eq_filter, U49_eq_filter, List.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun ⟨_, h3⟩ => by simp [h3] at h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        cases hb : C14.any (fun q => q < w && w % q == 1)
        · rfl
        · exact absurd ⟨h1, hb⟩ h2
    have hU_sub : U49.toFinset ⊆ smallPrimes97.toFinset := by
      intro w hw
      rw [List.mem_toFinset, U49_eq_filter, List.mem_filter] at hw
      exact List.mem_toFinset.mpr hw.1
    have hP97_pos : 0 ≤ P smallPrimes97.toFinset :=
      le_of_lt (P_pos smallPrimes97_ge_two)
    have h1 : P rem48.toFinset = P smallPrimes97.toFinset * boost U49.toFinset := by
      rw [hrem_eq]
      have hss : smallPrimes97.toFinset \ (smallPrimes97.toFinset \ U49.toFinset) = U49.toFinset :=
        Finset.sdiff_sdiff_eq_self hU_sub
      rw [P_sdiff_eq_P_mul_boost Finset.sdiff_subset smallPrimes97_ge_two, hss]
    rw [h1, P_sdiff_eq_P_mul_boost hA_sub smallPrimes97_ge_two]
    exact mul_le_mul_of_nonneg_left hboost_U hP97_pos
  -- 6. P smallLarge844.toFinset ≤ P L
  have hP_L : P smallLarge844.toFinset ≤ P L := by
    set M := smallLarge844.toFinset with hM_def
    set Lin := L ∩ M
    set Lout := L \ M
    set Mout := M \ L
    have hdisj_L : Disjoint Lin Lout := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hdisj_M : Disjoint Lin Mout := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hunion_L : Lin ∪ Lout = L := by
      ext x
      simp only [Lin, Lout, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : x ∈ M
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨h, hm⟩
    have hunion_M : Lin ∪ Mout = M := by
      ext x
      simp only [Lin, Mout, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hl : x ∈ L
        · exact Or.inl ⟨hl, h⟩
        · exact Or.inr ⟨h, hl⟩
    have hcard_le : Lout.card ≤ Mout.card := by
      have h1 : Lin.card + Lout.card = L.card := by
        rw [← Finset.card_union_of_disjoint hdisj_L, hunion_L]
      have h2 : Lin.card + Mout.card = M.card := by
        rw [← Finset.card_union_of_disjoint hdisj_M, hunion_M]
      rw [hM_def, smallLarge844_card] at h2
      omega
    have hc_pos : (0 : ℚ) < (7456 : ℚ) / 7457 := by norm_num
    have hc_le1 : (7456 : ℚ) / 7457 ≤ 1 := by norm_num
    have hMout_le : P Mout ≤ ((7456 : ℚ) / 7457) ^ Mout.card := by
      unfold P
      calc ∏ q ∈ Mout, ((q : ℚ) - 1) / (q : ℚ)
          ≤ ∏ _q ∈ Mout, ((7456 : ℚ) / 7457) := by
            apply Finset.prod_le_prod
            · intro q hq
              have hb := smallLarge844_bounds q (List.mem_toFinset.mp (Finset.sdiff_subset hq))
              exact le_of_lt (factor_pos (by omega))
            · intro q hq
              have hb := smallLarge844_bounds q (List.mem_toFinset.mp (Finset.sdiff_subset hq))
              have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
              have hqle : (q : ℚ) ≤ 7457 := by exact_mod_cast hb.2
              rw [div_le_div_iff₀ hq0 (by norm_num : (0 : ℚ) < 7457)]
              linarith
        _ = ((7456 : ℚ) / 7457) ^ Mout.card := Finset.prod_const _
    have hLout_ge : ((7456 : ℚ) / 7457) ^ Lout.card ≤ P Lout := by
      unfold P
      calc ((7456 : ℚ) / 7457) ^ Lout.card
          = ∏ _q ∈ Lout, ((7456 : ℚ) / 7457) := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ Lout, ((q : ℚ) - 1) / (q : ℚ) := by
            apply Finset.prod_le_prod (fun _ _ => le_of_lt hc_pos)
            intro q hq
            rw [Finset.mem_sdiff] at hq
            have hqL := hq.1
            rw [hL_def, Finset.mem_filter] at hqL
            have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqL.1
            have hgt : 7457 < q := by
              by_contra hle
              exact hq.2 (List.mem_toFinset.mpr (mem_smallLarge844 hqp hqL.2 (by omega)))
            have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
            have hqge : (7457 : ℚ) ≤ q := by exact_mod_cast (by omega : 7457 ≤ q)
            rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 7457) hq0]
            linarith
    have hpow_le : ((7456 : ℚ) / 7457) ^ Mout.card ≤ ((7456 : ℚ) / 7457) ^ Lout.card :=
      pow_le_pow_of_le_one (le_of_lt hc_pos) hc_le1 hcard_le
    have hLin_nn : 0 ≤ P Lin := by
      apply le_of_lt (P_pos _)
      intro q hq
      have hqM := Finset.mem_of_mem_inter_right hq
      have hb := smallLarge844_bounds q (List.mem_toFinset.mp hqM)
      omega
    have hPM : P M = P Lin * P Mout := by
      unfold P
      rw [← Finset.prod_union hdisj_M, hunion_M]
    have hPL : P L = P Lin * P Lout := by
      unfold P
      rw [← Finset.prod_union hdisj_L, hunion_L]
    rw [hPM, hPL]
    exact mul_le_mul_of_nonneg_left (le_trans (le_trans hMout_le hpow_le) hLout_ge) hLin_nn
  -- 7. Combine P S = P A * P L >= P (rem48 ++ smallLarge844) >= lowerProd / 10^12
  have hS_split : P S = P A * P L := by
    unfold P
    have hdisj : Disjoint A L := by
      rw [Finset.disjoint_left]
      intro q hqA hqL
      rw [hA_def, Finset.mem_filter] at hqA
      rw [hL_def, Finset.mem_filter] at hqL
      omega
    have hunion : A ∪ L = S := by
      ext q
      simp only [Finset.mem_union, hA_def, hL_def, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : q ≤ 541
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.prod_union hdisj]
  have hrem_nn : 0 ≤ P rem48.toFinset :=
    le_of_lt (P_pos (fun q hq => by have := rem48_bounds q (List.mem_toFinset.mp hq); omega))
  have hPS_ge : P (rem48 ++ smallLarge844).toFinset ≤ P S := by
    have hdisj : Disjoint rem48.toFinset smallLarge844.toFinset := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have b1 := rem48_bounds q (List.mem_toFinset.mp h1)
      have b2 := smallLarge844_bounds q (List.mem_toFinset.mp h2)
      omega
    have hprod : P (rem48 ++ smallLarge844).toFinset = P rem48.toFinset * P smallLarge844.toFinset := by
      unfold P
      rw [List.toFinset_append, Finset.prod_union hdisj]
    rw [hprod, hS_split]
    exact mul_le_mul hP_A hP_L
      (le_of_lt (P_pos (fun q hq => by have := smallLarge844_bounds q (List.mem_toFinset.mp hq); omega)))
      (le_trans hrem_nn hP_A)
  have happ_nd : (rem48 ++ smallLarge844).Nodup := by
    rw [List.nodup_append]
    refine ⟨rem48_nodup, smallLarge844_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    have b1 := rem48_bounds a ha
    have b2 := smallLarge844_bounds a hb
    omega
  have happ_pos : ∀ p ∈ rem48 ++ smallLarge844, 1 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · have := rem48_bounds p h1; omega
    · have := smallLarge844_bounds p h2; omega
  have hlow : (lowerProd 1000000000000 (rem48 ++ smallLarge844) : ℚ) ≤
      (1000000000000 : ℚ) * P (rem48 ++ smallLarge844).toFinset :=
    lowerProd_le 1000000000000 (rem48 ++ smallLarge844) happ_nd happ_pos
  -- 8. Express P S = (n.totient : ℚ) / n = (n + 1 : ℚ) / (3 * n) and derive contradiction
  have htot_eq : (n.totient : ℚ) = (n : ℚ) * P S := by
    rw [Nat.totient_eq_mul_prod_factors n]
    refine congrArg ((n : ℚ) * ·) ?_
    unfold P
    apply Finset.prod_congr rfl
    intro q hq
    have hq0 : (q : ℚ) ≠ 0 := by
      have := hS_ge7 q hq
      exact_mod_cast (by omega : q ≠ 0)
    field_simp
  have hn_ge : 1000000 ≤ n := by
    have hdvd : ∏ q ∈ S, q ∣ n := Nat.prod_primeFactors_dvd n
    have hle : ∏ q ∈ S, q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have h7pow : 7 ^ S.card ≤ ∏ q ∈ S, q := by
      calc 7 ^ S.card = ∏ _q ∈ S, 7 := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod' (fun q hq => hS_ge7 q hq)
    have h7_8 : 1000000 ≤ 7 ^ 8 := by decide
    have hpow_mono : 7 ^ 8 ≤ 7 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hkill : ∀ (c : ℕ) (p1 p2 : ℚ),
      1000010000000 < 3 * c →
      (c : ℚ) ≤ (1000000000000 : ℚ) * p1 →
      p1 ≤ p2 →
      (n.totient : ℚ) = (n : ℚ) * p2 →
      False := by
    intro c p1 p2 hc h1 h2 htot
    have hc_q : (1000010000000 : ℚ) < 3 * (c : ℚ) := by exact_mod_cast hc
    have hlow' : (c : ℚ) ≤ (1000000000000 : ℚ) * p2 :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have heq_q : (n : ℚ) + 1 = 3 * (n.totient : ℚ) := by exact_mod_cast heq
    have hn_ge_q : (1000000 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
    have h3nP : 3 * (n : ℚ) * p2 = (n : ℚ) + 1 := by nlinarith [htot, heq_q]
    nlinarith [hc_q, hlow', h3nP, hn_ge_q]
  exact hkill _ _ _ final_num_cert hlow hPS_ge htot_eq

end OMA.P_oeis_a254576_H1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.P_oeis_a254576_H1.main_proof
