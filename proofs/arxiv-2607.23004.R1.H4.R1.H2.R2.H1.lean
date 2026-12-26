import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R2

-- Step arxiv-2607.23004.R1.H4.R1.H2.R2.H1
-- Formalization by @billylubanski with Codex (GPT-6).
-- Source: https://lefttosolve.com/p/arxiv-2607.23004.R1.H4.R1.H2.R2.H1
-- Reused by lts-wiki: the catalogue, trace expansion and parts of the clique
-- argument below are adapted from the sibling H2 proof by @sturdy4days.
-- The H1 premise also permits long windows with only one exact side trace.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/arxiv-2607.23004.R1.H4.R1.H2.R2.H2.lean (via LTS Wiki)

-- Sibling step arxiv-2607.23004.R1.H4.R1.H2.R2.H2
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/arxiv-2607.23004.R1.H4.R1.H2.R2.H2
-- Reduction and AP enumeration by @para1lel in https://github.com/lefttosolve2/open-math-agents/pull/289019

/-!
The 13-point AP intersection bound was computed independently by A. Albayrak
and J. Bie (https://doi.org/10.5281/zenodo.24780738 and
https://doi.org/10.5281/zenodo.24877040, as credited in the sibling proof).
This file formalizes the four-record case of the stated 13-point reduction.

If the completion X were compatible, F = W ∪ X would be a clique of size 83.
For a long record there are two ways to qualify. Among the possible masks,
write a, b, c for the three trace classes and Z for the legal AP witnesses.
Either F meets all of a, b, c, or it contains p and u and meets Z.
In both cases F must meet eight explicit sets, including a and b ∪ c.
The shorter certificate for any other record just uses {p}, {u}, Z.

The kernel first checks a cover of the record choices by 152 subproblems.
In each we maintain a region containing F. If a witness must lie in that
region, we can restrict the region to the union of the witnesses' closed
neighborhoods. At a fork we consider membership and nonmembership of a
single row. At a leaf a greedy coloring discards at most one member of
F per color, and the region empties in at most 82 colors. The search codes
only guide these operations. The decoding and pivot choices are never
assumed to be correct. Each resulting bound is checked in the kernel.
-/

open Finset
namespace ExactWindows

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def smallAP : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,20,21,24,28,30,31,32,33,34,36,40,42,48,56,60,62,63,64,65,66,68,72,73,80,84,85,96,112,120,124,126,127,128,129,130,132,136,144,146,160,168,170,192,224,240,248,252,254,255,256,257,258,260,264,272,273,288,292,320,336,340,341,384,448,480,496,504,508,510,511,512,513,514,516,520,528,544,546,576,584,585,640,672,680,682,768,896,960,992,1008,1016,1020,1022,1023,1024,1025,1026,1028,1032,1040,1056,1057,1088,1092,1152,1168,1170,1280,1344,1360,1364,1365,1536,1792,1920,1984,2016,2032,2040,2044,2046,2047,2048,2049,2050,2052,2056,2064,2080,2112,2114,2176,2184,2304,2336,2340,2560,2688,2720,2728,2730,3072,3584,3840,3968,4032,4064,4080,4088,4092,4094,4095,4096,4097,4098,4100,4104,4112,4128,4160,4161,4224,4228,4352,4368,4369,4608,4672,4680,4681,5120,5376,5440,5456,5460,5461,6144,7168,7680,7936,8064,8128,8160,8176,8184,8188,8190,8191]

private def bigAP : Finset ℕ := ([63,126,127,252,254,255,504,508,510,511,1008,1016,1020,1022,1023,1365,2016,2032,2040,2044,2046,2047,2730,4032,4064,4080,4088,4092,4094,4095,5460,5461,8064,8128,8160,8176,8184,8188,8190,8191] : List ℕ).toFinset
private def long : Finset ℕ := ([127,254,508,1016,2032,2047,4064,4094,5461,8128,8188] : List ℕ).toFinset
private def book : Finset Row := ([(127,73,85,126),(254,146,170,252),(508,292,340,504),(1016,584,680,1008),(2032,1168,1360,2016),(2047,1057,1365,2047),(4064,2336,2720,4032),(4094,2114,2730,4094),(5461,4161,4369,5460),(8128,4672,5440,8064),(8188,4228,5460,8188),(511,273,341,510),(1022,546,682,1020),(1023,585,585,1023),(2044,1092,1364,2040),(2046,1170,1170,2046),(4088,2184,2728,4080),(4092,2340,2340,4092),(8176,4368,5456,8160),(8184,4680,4680,8184),(8191,8191,8191,8191)] : List (ℕ × ℕ × ℕ × ℕ)).toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem allAP :
    ((range 13).biUnion fun a => (Icc 1 12).biUnion fun d =>
      (Icc 1 ((12-a)/d+1)).image fun k => ∑ i ∈ range k, (2:ℕ)^(a+i*d)) = smallAP.toFinset := by
  decide +kernel

private def apMask : ℕ := 0xd101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000000000000000100000000000000000000000000000000000000000000000000000000000300010000000000000000000000000000001100000000000000030000000100010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000501000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000011000000010000000000000000000000000000010100000000000000050000000100010117d101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000031000100000000000000010000000000000000000000000005000100000000000000110000000300010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000005010000000100000000000003010000000500010117d101000100000001000000000000000100000000003100010000001100030117d1010001000000010000050100050117d101000100310317d1010517d137d7fe

/-- Pack the union of a finite list of sets in the binary digits of a natural. -/
private def gather (L : List ℕ) (f : ℕ → ℕ) : ℕ :=
  L.foldr (fun t b => f t ||| b) 0

private lemma in_gather {x y : ℕ} {L : List ℕ} {f : ℕ → ℕ} (hy : y ∈ L)
    (h : (f y).testBit x = true) : (gather L f).testBit x = true := by
  unfold gather
  induction L with
  | nil => simp at hy
  | cons a L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl h
    · exact Or.inr (ih hy)

/-- Saturate a set of traces by all bits below n that are missing from v. -/
private def grow (v b : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 =>
    let c := grow v b n
    if v.testBit n then c else c ||| (c <<< (2^n))

private lemma grow_hit (v b n x t : ℕ) (hx : x < 2^n)
    (h : b.testBit (t + (x &&& v)) = true) :
    (grow v b n).testBit (t + x) = true := by
  induction n generalizing x t with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simpa [hx0, grow] using h
  | succ n ih =>
    rw [grow]
    by_cases hl : x < 2^n
    · have hit := ih x t hl h
      split
      · exact hit
      · rw [Nat.testBit_or, hit, Bool.true_or]
    rw [pow_succ, mul_two] at hx
    obtain ⟨a,ha,rfl⟩ : ∃ a < 2^n, x = a + 2^n := ⟨x-2^n, by omega, by omega⟩
    rw [← Nat.or_two_pow_eq_add_of_lt ha, Nat.and_or_distrib_right,
      Nat.and_comm (2^n), Nat.and_two_pow] at h
    split
    next hv =>
      have u : a &&& v < 2^n := Nat.and_le_left.trans_lt ha
      rw [hv, Bool.toNat_true, one_mul, Nat.or_two_pow_eq_add_of_lt u,
        ← add_assoc, add_right_comm] at h
      rw [← add_assoc, add_right_comm]
      exact ih a (t+2^n) ha h
    next hv =>
      have hv0 : v.testBit n = false := Bool.eq_false_iff.mpr hv
      simp only [hv0, Bool.toNat_false, zero_mul, Nat.or_zero] at h
      rw [Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by rw [← add_assoc, Nat.add_sub_cancel]; exact ih a t ha h⟩

set_option maxRecDepth 2000 in
private lemma ap_hit : ∀ t ∈ smallAP, apMask.testBit t = true := by
  decide +kernel

private def Clique (F : Finset ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x &&& y ∈ smallAP.toFinset

private lemma from_gather {x : ℕ} {L : List ℕ} {f : ℕ → ℕ}
    (h : (gather L f).testBit x = true) : ∃ y ∈ L, (f y).testBit x = true := by
  unfold gather at h
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    obtain ⟨y, hy, e⟩ := ih h
    exact ⟨y, List.mem_cons_of_mem a hy, e⟩

private abbrev Group := List ℕ
private abbrev Groups := List Group
private def Met (F : Finset ℕ) (g : Group) : Prop := ∃ x ∈ F, x ∈ g
private def Satisfied (F : Finset ℕ) (L : Groups) : Prop := ∀ g ∈ L, Met F g
private def HasRecord (F : Finset ℕ) (r : Row) : Prop :=
  (r.1 ∈ long ∧ ∀ t ∈ ({r.1,r.2.1,r.2.2.1} : Finset ℕ), ∃ x ∈ F, x &&& r.1 = t) ∨
  (r.1 ∈ F ∧ r.2.2.2 ∈ F ∧ ∃ x ∈ F, x ∈ smallAP.toFinset ∧ (x ∈ bigAP → x ≤ r.1) ∧
    (x &&& r.1 = r.2.1 ∨ x &&& r.1 = r.2.2.1))

/- The three trace groups and the short-progression support are listed in
   increasing order. The group constraints are the same for both ways of
   witnessing a long record. -/
private structure WitnessGroups where
  partner : ℕ
  top : Group
  left : Group
  right : Group
  extra : Group

private def groupData (p : ℕ) : WitnessGroups :=
  if p=127 then ⟨126,[127,255,383,511,639,767,895,1023,1151,1279,1407,1535,1663,1791,1919,2047,2175,2303,2431,2559,2687,2815,2943,3071,3199,3327,3455,3583,3711,3839,3967,4095,4223,4351,4479,4607,4735,4863,4991,5119,5247,5375,5503,5631,5759,5887,6015,6143,6271,6399,6527,6655,6783,6911,7039,7167,7295,7423,7551,7679,7807,7935,8063,8191],[73,201,329,457,585,713,841,969,1097,1225,1353,1481,1609,1737,1865,1993,2121,2249,2377,2505,2633,2761,2889,3017,3145,3273,3401,3529,3657,3785,3913,4041,4169,4297,4425,4553,4681,4809,4937,5065,5193,5321,5449,5577,5705,5833,5961,6089,6217,6345,6473,6601,6729,6857,6985,7113,7241,7369,7497,7625,7753,7881,8009,8137],[85,213,341,469,597,725,853,981,1109,1237,1365,1493,1621,1749,1877,2005,2133,2261,2389,2517,2645,2773,2901,3029,3157,3285,3413,3541,3669,3797,3925,4053,4181,4309,4437,4565,4693,4821,4949,5077,5205,5333,5461,5589,5717,5845,5973,6101,6229,6357,6485,6613,6741,6869,6997,7125,7253,7381,7509,7637,7765,7893,8021,8149],[73,85,341,585,4681]⟩
  else if p=254 then ⟨252,[254,255,510,511,766,767,1022,1023,1278,1279,1534,1535,1790,1791,2046,2047,2302,2303,2558,2559,2814,2815,3070,3071,3326,3327,3582,3583,3838,3839,4094,4095,4350,4351,4606,4607,4862,4863,5118,5119,5374,5375,5630,5631,5886,5887,6142,6143,6398,6399,6654,6655,6910,6911,7166,7167,7422,7423,7678,7679,7934,7935,8190,8191],[146,147,402,403,658,659,914,915,1170,1171,1426,1427,1682,1683,1938,1939,2194,2195,2450,2451,2706,2707,2962,2963,3218,3219,3474,3475,3730,3731,3986,3987,4242,4243,4498,4499,4754,4755,5010,5011,5266,5267,5522,5523,5778,5779,6034,6035,6290,6291,6546,6547,6802,6803,7058,7059,7314,7315,7570,7571,7826,7827,8082,8083],[170,171,426,427,682,683,938,939,1194,1195,1450,1451,1706,1707,1962,1963,2218,2219,2474,2475,2730,2731,2986,2987,3242,3243,3498,3499,3754,3755,4010,4011,4266,4267,4522,4523,4778,4779,5034,5035,5290,5291,5546,5547,5802,5803,6058,6059,6314,6315,6570,6571,6826,6827,7082,7083,7338,7339,7594,7595,7850,7851,8106,8107],[146,170,682,1170]⟩
  else if p=508 then ⟨504,[508,509,510,511,1020,1021,1022,1023,1532,1533,1534,1535,2044,2045,2046,2047,2556,2557,2558,2559,3068,3069,3070,3071,3580,3581,3582,3583,4092,4093,4094,4095,4604,4605,4606,4607,5116,5117,5118,5119,5628,5629,5630,5631,6140,6141,6142,6143,6652,6653,6654,6655,7164,7165,7166,7167,7676,7677,7678,7679,8188,8189,8190,8191],[292,293,294,295,804,805,806,807,1316,1317,1318,1319,1828,1829,1830,1831,2340,2341,2342,2343,2852,2853,2854,2855,3364,3365,3366,3367,3876,3877,3878,3879,4388,4389,4390,4391,4900,4901,4902,4903,5412,5413,5414,5415,5924,5925,5926,5927,6436,6437,6438,6439,6948,6949,6950,6951,7460,7461,7462,7463,7972,7973,7974,7975],[340,341,342,343,852,853,854,855,1364,1365,1366,1367,1876,1877,1878,1879,2388,2389,2390,2391,2900,2901,2902,2903,3412,3413,3414,3415,3924,3925,3926,3927,4436,4437,4438,4439,4948,4949,4950,4951,5460,5461,5462,5463,5972,5973,5974,5975,6484,6485,6486,6487,6996,6997,6998,6999,7508,7509,7510,7511,8020,8021,8022,8023],[292,340,341,1364,2340]⟩
  else if p=1016 then ⟨1008,[1016,1017,1018,1019,1020,1021,1022,1023,2040,2041,2042,2043,2044,2045,2046,2047,3064,3065,3066,3067,3068,3069,3070,3071,4088,4089,4090,4091,4092,4093,4094,4095,5112,5113,5114,5115,5116,5117,5118,5119,6136,6137,6138,6139,6140,6141,6142,6143,7160,7161,7162,7163,7164,7165,7166,7167,8184,8185,8186,8187,8188,8189,8190,8191],[584,585,586,587,588,589,590,591,1608,1609,1610,1611,1612,1613,1614,1615,2632,2633,2634,2635,2636,2637,2638,2639,3656,3657,3658,3659,3660,3661,3662,3663,4680,4681,4682,4683,4684,4685,4686,4687,5704,5705,5706,5707,5708,5709,5710,5711,6728,6729,6730,6731,6732,6733,6734,6735,7752,7753,7754,7755,7756,7757,7758,7759],[680,681,682,683,684,685,686,687,1704,1705,1706,1707,1708,1709,1710,1711,2728,2729,2730,2731,2732,2733,2734,2735,3752,3753,3754,3755,3756,3757,3758,3759,4776,4777,4778,4779,4780,4781,4782,4783,5800,5801,5802,5803,5804,5805,5806,5807,6824,6825,6826,6827,6828,6829,6830,6831,7848,7849,7850,7851,7852,7853,7854,7855],[584,585,680,682,2728,4680,4681]⟩
  else if p=2032 then ⟨2016,[2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,2043,2044,2045,2046,2047,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,6128,6129,6130,6131,6132,6133,6134,6135,6136,6137,6138,6139,6140,6141,6142,6143,8176,8177,8178,8179,8180,8181,8182,8183,8184,8185,8186,8187,8188,8189,8190,8191],[1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,3216,3217,3218,3219,3220,3221,3222,3223,3224,3225,3226,3227,3228,3229,3230,3231,5264,5265,5266,5267,5268,5269,5270,5271,5272,5273,5274,5275,5276,5277,5278,5279,7312,7313,7314,7315,7316,7317,7318,7319,7320,7321,7322,7323,7324,7325,7326,7327],[1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,3408,3409,3410,3411,3412,3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,5456,5457,5458,5459,5460,5461,5462,5463,5464,5465,5466,5467,5468,5469,5470,5471,7504,7505,7506,7507,7508,7509,7510,7511,7512,7513,7514,7515,7516,7517,7518,7519],[1168,1170,1360,1364,1365,5456]⟩
  else if p=2047 then ⟨2047,[2047,4095,6143,8191],[1057,3105,5153,7201],[1365,3413,5461,7509],[1057,1365]⟩
  else if p=4064 then ⟨4032,[4064,4065,4066,4067,4068,4069,4070,4071,4072,4073,4074,4075,4076,4077,4078,4079,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,8160,8161,8162,8163,8164,8165,8166,8167,8168,8169,8170,8171,8172,8173,8174,8175,8176,8177,8178,8179,8180,8181,8182,8183,8184,8185,8186,8187,8188,8189,8190,8191],[2336,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347,2348,2349,2350,2351,2352,2353,2354,2355,2356,2357,2358,2359,2360,2361,2362,2363,2364,2365,2366,2367,6432,6433,6434,6435,6436,6437,6438,6439,6440,6441,6442,6443,6444,6445,6446,6447,6448,6449,6450,6451,6452,6453,6454,6455,6456,6457,6458,6459,6460,6461,6462,6463],[2720,2721,2722,2723,2724,2725,2726,2727,2728,2729,2730,2731,2732,2733,2734,2735,2736,2737,2738,2739,2740,2741,2742,2743,2744,2745,2746,2747,2748,2749,2750,2751,6816,6817,6818,6819,6820,6821,6822,6823,6824,6825,6826,6827,6828,6829,6830,6831,6832,6833,6834,6835,6836,6837,6838,6839,6840,6841,6842,6843,6844,6845,6846,6847],[2336,2340,2720,2728,2730]⟩
  else if p=4094 then ⟨4094,[4094,4095,8190,8191],[2114,2115,6210,6211],[2730,2731,6826,6827],[2114,2730]⟩
  else if p=5461 then ⟨5460,[5461,5463,5469,5471,5493,5495,5501,5503,5589,5591,5597,5599,5621,5623,5629,5631,5973,5975,5981,5983,6005,6007,6013,6015,6101,6103,6109,6111,6133,6135,6141,6143,7509,7511,7517,7519,7541,7543,7549,7551,7637,7639,7645,7647,7669,7671,7677,7679,8021,8023,8029,8031,8053,8055,8061,8063,8149,8151,8157,8159,8181,8183,8189,8191],[4161,4163,4169,4171,4193,4195,4201,4203,4289,4291,4297,4299,4321,4323,4329,4331,4673,4675,4681,4683,4705,4707,4713,4715,4801,4803,4809,4811,4833,4835,4841,4843,6209,6211,6217,6219,6241,6243,6249,6251,6337,6339,6345,6347,6369,6371,6377,6379,6721,6723,6729,6731,6753,6755,6761,6763,6849,6851,6857,6859,6881,6883,6889,6891],[4369,4371,4377,4379,4401,4403,4409,4411,4497,4499,4505,4507,4529,4531,4537,4539,4881,4883,4889,4891,4913,4915,4921,4923,5009,5011,5017,5019,5041,5043,5049,5051,6417,6419,6425,6427,6449,6451,6457,6459,6545,6547,6553,6555,6577,6579,6585,6587,6929,6931,6937,6939,6961,6963,6969,6971,7057,7059,7065,7067,7089,7091,7097,7099],[4161,4369,4681]⟩
  else if p=8128 then ⟨8064,[8128,8129,8130,8131,8132,8133,8134,8135,8136,8137,8138,8139,8140,8141,8142,8143,8144,8145,8146,8147,8148,8149,8150,8151,8152,8153,8154,8155,8156,8157,8158,8159,8160,8161,8162,8163,8164,8165,8166,8167,8168,8169,8170,8171,8172,8173,8174,8175,8176,8177,8178,8179,8180,8181,8182,8183,8184,8185,8186,8187,8188,8189,8190,8191],[4672,4673,4674,4675,4676,4677,4678,4679,4680,4681,4682,4683,4684,4685,4686,4687,4688,4689,4690,4691,4692,4693,4694,4695,4696,4697,4698,4699,4700,4701,4702,4703,4704,4705,4706,4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719,4720,4721,4722,4723,4724,4725,4726,4727,4728,4729,4730,4731,4732,4733,4734,4735],[5440,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451,5452,5453,5454,5455,5456,5457,5458,5459,5460,5461,5462,5463,5464,5465,5466,5467,5468,5469,5470,5471,5472,5473,5474,5475,5476,5477,5478,5479,5480,5481,5482,5483,5484,5485,5486,5487,5488,5489,5490,5491,5492,5493,5494,5495,5496,5497,5498,5499,5500,5501,5502,5503],[4672,4680,4681,5440,5456,5460,5461]⟩
  else if p=8188 then ⟨8188,[8188,8189,8190,8191],[4228,4229,4230,4231],[5460,5461,5462,5463],[4228,5460,5461]⟩
  else if p=511 then ⟨510,[],[],[],[273,341,4369]⟩
  else if p=1022 then ⟨1020,[],[],[],[546,682]⟩
  else if p=1023 then ⟨1023,[],[],[],[585,4681]⟩
  else if p=2044 then ⟨2040,[],[],[],[1092,1364,1365]⟩
  else if p=2046 then ⟨2046,[],[],[],[1170]⟩
  else if p=4088 then ⟨4080,[],[],[],[2184,2728,2730]⟩
  else if p=4092 then ⟨4092,[],[],[],[2340]⟩
  else if p=8176 then ⟨8160,[],[],[],[4368,4369,5456,5460,5461]⟩
  else if p=8184 then ⟨8184,[],[],[],[4680,4681]⟩
  else if p=8191 then ⟨8191,[],[],[],[8191]⟩
  else ⟨0,[],[],[],[]⟩

private def longGroups (p : ℕ) (w : WitnessGroups) : Groups :=
  [w.top, w.left ++ [p], w.right ++ [p],
   w.left ++ [w.partner], w.right ++ [w.partner],
   w.left ++ w.extra, w.right ++ w.extra, w.left ++ w.right]

private def groups (p : ℕ) : Groups :=
  let w := groupData p
  if p ∈ long then longGroups p w else [[p], [w.partner], w.extra]

private def traceTest (p t : ℕ) (g : Group) : Bool :=
  let all := grow p (1 <<< t) 13
  (all &&& gather g (fun x => 1 <<< x)) == all

private lemma traceTest_mem {p t x : ℕ} {g : Group}
    (h : traceTest p t g = true) (hx : x < 8192) (he : x &&& p = t) : x ∈ g := by
  have h0 : (1 <<< t : ℕ).testBit (0+(x &&& p)) = true := by
    rw [he,zero_add,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ⟨le_rfl,Nat.sub_self _⟩
  have hg := grow_hit p (1 <<< t) 13 x 0 hx h0
  rw [zero_add] at hg
  dsimp only [traceTest] at h
  have e := congrArg (fun b : ℕ => b.testBit x) (beq_iff_eq.mp h)
  rw [Nat.testBit_and,hg,Bool.true_and] at e
  obtain ⟨y,hy,hit⟩ := from_gather e
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
  exact (show x=y by omega).symm ▸ hy

private def groupChecks (r : Row) : Bool :=
  let p := r.1
  let w := groupData p
  decide (w.partner = r.2.2.2) &&
  (if p ∈ long then
     traceTest p p w.top && traceTest p r.2.1 w.left && traceTest p r.2.2.1 w.right
   else true) &&
  smallAP.all (fun x =>
    if x &&& p = r.2.1 ∨ x &&& p = r.2.2.1 then
      decide ((x ∈ bigAP → x ≤ p) → x ∈ w.extra)
    else true)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem groupChecks_ok : ∀ r ∈ book, groupChecks r = true := by decide +kernel

private lemma Met.extendL {F : Finset ℕ} {a : Group} (h : Met F a) (b : Group) :
    Met F (a ++ b) := by
  obtain ⟨x,hx,hm⟩ := h
  exact ⟨x,hx,List.mem_append.mpr (Or.inl hm)⟩
private lemma Met.extendR {F : Finset ℕ} {b : Group} (h : Met F b) (a : Group) :
    Met F (a ++ b) := by
  obtain ⟨x,hx,hm⟩ := h
  exact ⟨x,hx,List.mem_append.mpr (Or.inr hm)⟩
private lemma groupPrimary {F : Finset ℕ} {p : ℕ} {w : WitnessGroups}
    (a : Met F w.top) (b : Met F w.left) (c : Met F w.right) :
    Satisfied F (longGroups p w) := by
  simp only [Satisfied,longGroups,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true]
  exact ⟨a,b.extendL _,c.extendL _,b.extendL _,c.extendL _,b.extendL _,c.extendL _,b.extendL _⟩

private lemma groupSecondary {F : Finset ℕ} {p : ℕ} {w : WitnessGroups}
    (a : Met F w.top) (b : Met F [p]) (c : Met F [w.partner])
    (d : Met F w.extra) (e : Met F (w.left ++ w.right)) :
    Satisfied F (longGroups p w) := by
  simp only [Satisfied,longGroups,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true]
  exact ⟨a,b.extendR _,b.extendR _,c.extendR _,c.extendR _,d.extendR _,d.extendR _,e⟩

private theorem groups_hit {F : Finset ℕ} {r : Row} (hb : ∀ x ∈ F, x < 8192)
    (hr : r ∈ book) (hh : HasRecord F r) : Satisfied F (groups r.1) := by
  have ht := groupChecks_ok r hr
  simp only [groupChecks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨hu,htr⟩,hz⟩ := ht
  dsimp only [groups]
  rcases hh with ⟨hl,h⟩|⟨hp,hq,x,hx,ha,hbig,hs⟩
  · rw [if_pos hl]
    rw [if_pos hl] at htr
    simp only [Bool.and_eq_true] at htr
    obtain ⟨u,fu,tu⟩ := h r.1 (by simp)
    obtain ⟨v,fv,tv⟩ := h r.2.1 (by simp)
    obtain ⟨z,fz,tz⟩ := h r.2.2.1 (by simp)
    exact groupPrimary ⟨u,fu,traceTest_mem htr.1.1 (hb _ fu) tu⟩
      ⟨v,fv,traceTest_mem htr.1.2 (hb _ fv) tv⟩ ⟨z,fz,traceTest_mem htr.2 (hb _ fz) tz⟩
  · have bp : Met F [r.1] := ⟨_,hp,List.mem_singleton_self _⟩
    have bq : Met F [(groupData r.1).partner] := by
      rw [hu]
      exact ⟨_,hq,List.mem_singleton_self _⟩
    have bx : Met F (groupData r.1).extra := by
      have he := hz x (List.mem_toFinset.mp ha)
      rw [if_pos hs] at he
      exact ⟨x,hx,(of_decide_eq_true he) hbig⟩
    split
    next hl =>
      rw [if_pos hl] at htr
      simp only [Bool.and_eq_true] at htr
      apply groupSecondary ⟨_,hp,traceTest_mem htr.1.1 (hb _ hp) (Nat.and_self _)⟩ bp bq bx
      refine ⟨x,hx,List.mem_append.mpr ?_⟩
      rcases hs with hs|hs
      · exact Or.inl (traceTest_mem htr.1.2 (hb _ hx) hs)
      · exact Or.inr (traceTest_mem htr.2 (hb _ hx) hs)
    next =>
      simp only [Satisfied,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨bp,bq,bx⟩
private def lengthEleven : List ℕ := [2047,4094,8188]
private def lengthSeven : List ℕ := [127,254,508,1016,2032,4064,5461,8128]
private def extraKeys : List ℕ := [511,1022,1023,2044,2046,4088,4092,8176,8184,8191]

/-- Select exactly k entries in the original order, taking the head branch first. -/
private def pickKeys : List ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | [], _+1 => []
  | a::L, k+1 => (pickKeys L k).map (a :: ·) ++ pickKeys L (k+1)

private def withEleven : List (List ℕ) :=
  lengthEleven.map (fun b => [b])

private def mixedKeys (i j : ℕ) : List (List ℕ) :=
  (pickKeys lengthSeven i).flatMap fun s => (pickKeys extraKeys j).map (s ++ ·)

private def cases : List (List ℕ) :=
  withEleven ++ (mixedKeys 2 2 ++ (mixedKeys 3 1 ++ mixedKeys 4 0))

private lemma pickKeys_hit (U : Finset ℕ) (L : List ℕ) (k : ℕ)
    (hk : k ≤ (U ∩ L.toFinset).card) :
    ∃ w ∈ pickKeys L k, ∀ p ∈ w, p ∈ U := by
  induction L generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨[], by simp [pickKeys], by simp⟩
    | succ k => simp at hk
  | cons a L ih =>
    cases k with
    | zero => exact ⟨[], by simp [pickKeys], by simp⟩
    | succ k =>
      rw [pickKeys]
      by_cases ha : a ∈ U
      · have hs : U ∩ (a::L).toFinset ⊆ insert a (U ∩ L.toFinset) := by
          intro p hp
          simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons] at hp
          simp only [Finset.mem_insert, Finset.mem_inter, List.mem_toFinset]
          exact hp.2.imp_right (fun h => ⟨hp.1,h⟩)
        have h := hk.trans ((card_le_card hs).trans (card_insert_le _ _))
        obtain ⟨w,hw,hU⟩ := ih k (by omega)
        refine ⟨a::w, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩)), ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ha
        · exact hU p hp
      · have hs : U ∩ (a::L).toFinset ⊆ U ∩ L.toFinset := by
          intro p hp
          simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons] at hp
          refine Finset.mem_inter.mpr ⟨hp.1,List.mem_toFinset.mpr ?_⟩
          exact hp.2.resolve_left (fun h => ha (h ▸ hp.1))
        obtain ⟨w,hw,hU⟩ := ih (k+1) (hk.trans (card_le_card hs))
        exact ⟨w,List.mem_append.mpr (Or.inr hw),hU⟩

private lemma mixedKeys_hit (U : Finset ℕ) (i j : ℕ)
    (hi : i ≤ (U ∩ lengthSeven.toFinset).card)
    (hj : j ≤ (U ∩ extraKeys.toFinset).card) :
    ∃ w ∈ mixedKeys i j, ∀ p ∈ w, p ∈ U := by
  obtain ⟨s,hs,hU⟩ := pickKeys_hit U lengthSeven i hi
  obtain ⟨e,he,hV⟩ := pickKeys_hit U extraKeys j hj
  refine ⟨s ++ e,List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨e,he,rfl⟩⟩,?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (hU p) (hV p)

private lemma select_hit (U : Finset ℕ)
    (h4 : 4 ≤ U.card) (h2 : 2 ≤ (U ∩ long).card)
    (hc : ∀ p ∈ U, p ∈ long ∨ p ∈ extraKeys) :
    ∃ w ∈ cases, ∀ p ∈ w, p ∈ U := by
  by_cases h : ∃ b ∈ U, b ∈ lengthEleven
  · obtain ⟨b,hb,he⟩ := h
    have hw : [b] ∈ withEleven := List.mem_map.mpr ⟨b,he,rfl⟩
    exact ⟨[b], List.mem_append.mpr (Or.inl hw), by simp [hb]⟩
  · have partition : ∀ p ∈ long, p ∈ lengthEleven ∨ p ∈ lengthSeven := by decide +kernel
    have sub : U ∩ long ⊆ U ∩ lengthSeven.toFinset := by
      intro p hp
      obtain ⟨hu,hl⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_inter.mpr ⟨hu,List.mem_toFinset.mpr
        ((partition p hl).resolve_left fun he => h ⟨p,hu,he⟩)⟩
    have hs := h2.trans (card_le_card sub)
    have all : U ⊆ (U ∩ lengthSeven.toFinset) ∪ (U ∩ extraKeys.toFinset) := by
      intro p hp
      apply Finset.mem_union.mpr
      exact (hc p hp).imp (fun hl => sub (Finset.mem_inter.mpr ⟨hp,hl⟩))
        (fun he => Finset.mem_inter.mpr ⟨hp,List.mem_toFinset.mpr he⟩)
    have ht := h4.trans ((card_le_card all).trans (card_union_le _ _))
    by_cases h4s : 4 ≤ (U ∩ lengthSeven.toFinset).card
    · obtain ⟨w,hw,hU⟩ := mixedKeys_hit U 4 0 h4s (Nat.zero_le _)
      exact ⟨w,List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_append.mpr (.inr hw))))),hU⟩
    by_cases h3s : 3 ≤ (U ∩ lengthSeven.toFinset).card
    · obtain ⟨w,hw,hU⟩ := mixedKeys_hit U 3 1 h3s (by omega)
      exact ⟨w,List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_append.mpr (.inl hw))))),hU⟩
    obtain ⟨w,hw,hU⟩ := mixedKeys_hit U 2 2 hs (by omega)
    exact ⟨w,List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hw))),hU⟩

private theorem cases_hit (D : Finset Row) (hd : D ⊆ book) (h4 : 4 ≤ D.card)
    (h2 : 2 ≤ (D.filter (fun r => r.1 ∈ long)).card) :
    ∃ keys ∈ cases, ∀ p ∈ keys, ∃ r ∈ D, r.1 = p := by
  have unique : ∀ r ∈ book, ∀ s ∈ book, r.1 = s.1 → r = s := by decide +kernel
  have classifies : ∀ r ∈ book, r.1 ∈ long ∨ r.1 ∈ extraKeys := by decide +kernel
  have counts (T : Finset Row) (ht : T ⊆ D) : (T.image Prod.fst).card = T.card := by
    apply Finset.card_image_of_injOn
    intro r hr s hs he
    exact unique r (hd (ht hr)) s (hd (ht hs)) he
  have hU : 4 ≤ (D.image Prod.fst).card := by
    rw [counts D (fun _ h => h)]
    exact h4
  have hL : 2 ≤ ((D.image Prod.fst) ∩ long).card := by
    rw [← counts _ (Finset.filter_subset _ _) ] at h2
    apply h2.trans
    apply Finset.card_le_card
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨r,hu,rfl⟩,hl⟩
  obtain ⟨w,hw,h⟩ := select_hit (D.image Prod.fst) hU hL (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact classifies r (hd hr))
  exact ⟨w,hw,fun p hp => Finset.mem_image.mp (h p hp)⟩

/- Single-pass closed neighborhoods. At each bit absent from v we retain
   traces with that bit clear, then copy them into the matching upper block.
   The checker uses a fully unrolled sequence of primitive operations. -/
private def maskZero (i : ℕ) : ℕ :=
  ((1 <<< 8192)-1) / ((1 <<< (1 <<< i))+1)

private theorem zero_flip : ∀ i : Fin 13,
    (maskZero i.val ^^^ (maskZero i.val <<< (2^i.val))) = (1 <<< 8192)-1 := by
  decide +kernel

private lemma ones_bit {x n : ℕ} (h : x < n) : ((1 <<< n)-1 : ℕ).testBit x=true := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact h

private lemma zero_spec {i t : ℕ} (hi : i<13) (ht : t<8192) :
    (maskZero i).testBit t= !(t.testBit i) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have q : (maskZero i ^^^ (maskZero i <<< (2^i))) = (1 <<< 8192)-1 := zero_flip ⟨i,hi⟩
    have b := congrArg (fun w : ℕ => w.testBit t) q
    rw [Nat.testBit_xor,Nat.testBit_shiftLeft,ones_bit ht] at b
    by_cases low : t < 2^i
    · simp only [decide_eq_false (Nat.not_le.mpr low),Bool.false_and,Bool.xor_false] at b
      rw [b,Nat.testBit_lt_two_pow low]
      rfl
    · have e : t.testBit i= !((t-2^i).testBit i) := by
        simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt low)] using
          Nat.testBit_two_pow_add_eq (t-2^i) i
      have pos := Nat.two_pow_pos i
      rw [decide_eq_true (Nat.le_of_not_gt low),Bool.true_and,
        ih (t-2^i) (by omega) (by omega)] at b
      rw [e]
      cases h : (maskZero i).testBit t <;> cases h' : (t-2^i).testBit i <;>
        simp [h,h'] at b ⊢

private def fuse (v : ℕ) : ℕ → ℕ
  | 0 => apMask
  | i+1 =>
    let a := fuse v i
    let k : ℕ := 1 <<< i
    bif Nat.beq (Nat.land v k) 0 then
      let b := Nat.land a (maskZero i)
      Nat.lor b (Nat.shiftLeft b k)
    else a

private lemma fuse_step (v i : ℕ) :
    fuse v (i+1) =
      if v.testBit i then fuse v i
      else
        let b := fuse v i &&& maskZero i
        b ||| (b <<< (2^i)) := by
  have h : Nat.land v (1 <<< i) = (v.testBit i).toNat * 2^i := by
    change v &&& (1 <<< i) = _
    rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow]
  rw [fuse]
  dsimp only
  rw [h,Nat.shiftLeft_eq,one_mul]
  cases v.testBit i
  · rw [Bool.toNat_false,zero_mul,Nat.beq_refl]
    rfl
  · have hx : Nat.beq (2^i) 0=false := by
      apply Bool.eq_false_iff.mpr
      exact fun hx => (Nat.ne_of_gt (Nat.two_pow_pos i)) (Nat.eq_of_beq_eq_true hx)
    rw [Bool.toNat_true,one_mul,hx]
    rfl

private lemma low_clear {a t n : ℕ} (ha : a<2^n) (ht : 2^(n+1) ∣ t) :
    (t+a).testBit n=false := by
  obtain ⟨d,rfl⟩ := ht
  have h : a<2^(n+1) := by
    rw [pow_succ]
    omega
  rw [Nat.testBit_two_pow_mul_add d h n,if_pos (Nat.lt_succ_self n)]
  exact Nat.testBit_lt_two_pow ha

private lemma fuse_hit (v n x t : ℕ) (hn : n ≤ 13) (hx : x < 2^n)
    (ht : 2^n ∣ t) (hb : t+x < 8192) (h : apMask.testBit (t+(x &&& v)) = true) :
    (fuse v n).testBit (t+x) = true := by
  induction n generalizing x t with
  | zero =>
    have e : x=0 := by simpa using hx
    simpa [e,fuse] using h
  | succ n ih =>
    have hi : n<13 := hn
    have ht' : 2^n ∣ t := dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) ht
    rw [fuse_step]
    by_cases hlow : x < 2^n
    · have a := ih x t (by omega) hlow ht' hb h
      split
      · exact a
      · simp only [Nat.testBit_or,Nat.testBit_and,a,zero_spec hi hb,low_clear hlow ht,
          Bool.not_false,Bool.true_and,Bool.true_or]
    rw [pow_succ,mul_two] at hx
    obtain ⟨a,ha,rfl⟩ : ∃ a < 2^n, x=a+2^n := ⟨x-2^n,by omega,by omega⟩
    rw [← Nat.or_two_pow_eq_add_of_lt ha,Nat.and_or_distrib_right,
      Nat.and_comm (2^n),Nat.and_two_pow] at h
    split
    next hv =>
      have z : a &&& v < 2^n := Nat.and_le_left.trans_lt ha
      rw [hv,Bool.toNat_true,one_mul,Nat.or_two_pow_eq_add_of_lt z,
        ← add_assoc,add_right_comm] at h
      rw [← add_assoc,add_right_comm]
      exact ih a (t+2^n) (by omega) ha (Nat.dvd_add ht' dvd_rfl) (by omega) h
    next hv =>
      have h0 : v.testBit n=false := Bool.eq_false_iff.mpr hv
      rw [h0,Bool.toNat_false,zero_mul,Nat.or_zero] at h
      have b : t+a<8192 := by omega
      have r := ih a t (by omega) ha ht' b h
      rw [Nat.testBit_or,Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        ← add_assoc,Nat.add_sub_cancel,Nat.testBit_and,r,zero_spec hi b,low_clear ha ht]
      exact ⟨by omega,rfl⟩

private def closed (v : ℕ) : ℕ :=
  let a0 := apMask
  let a1 := bif (Nat.beq (Nat.land v 1) 0) then (let y := (Nat.land a0 (maskZero 0)); Nat.lor y (Nat.shiftLeft y 1)) else a0
  let a2 := bif (Nat.beq (Nat.land v 2) 0) then (let y := (Nat.land a1 (maskZero 1)); Nat.lor y (Nat.shiftLeft y 2)) else a1
  let a3 := bif (Nat.beq (Nat.land v 4) 0) then (let y := (Nat.land a2 (maskZero 2)); Nat.lor y (Nat.shiftLeft y 4)) else a2
  let a4 := bif (Nat.beq (Nat.land v 8) 0) then (let y := (Nat.land a3 (maskZero 3)); Nat.lor y (Nat.shiftLeft y 8)) else a3
  let a5 := bif (Nat.beq (Nat.land v 16) 0) then (let y := (Nat.land a4 (maskZero 4)); Nat.lor y (Nat.shiftLeft y 16)) else a4
  let a6 := bif (Nat.beq (Nat.land v 32) 0) then (let y := (Nat.land a5 (maskZero 5)); Nat.lor y (Nat.shiftLeft y 32)) else a5
  let a7 := bif (Nat.beq (Nat.land v 64) 0) then (let y := (Nat.land a6 (maskZero 6)); Nat.lor y (Nat.shiftLeft y 64)) else a6
  let a8 := bif (Nat.beq (Nat.land v 128) 0) then (let y := (Nat.land a7 (maskZero 7)); Nat.lor y (Nat.shiftLeft y 128)) else a7
  let a9 := bif (Nat.beq (Nat.land v 256) 0) then (let y := (Nat.land a8 (maskZero 8)); Nat.lor y (Nat.shiftLeft y 256)) else a8
  let a10 := bif (Nat.beq (Nat.land v 512) 0) then (let y := (Nat.land a9 (maskZero 9)); Nat.lor y (Nat.shiftLeft y 512)) else a9
  let a11 := bif (Nat.beq (Nat.land v 1024) 0) then (let y := (Nat.land a10 (maskZero 10)); Nat.lor y (Nat.shiftLeft y 1024)) else a10
  let a12 := bif (Nat.beq (Nat.land v 2048) 0) then (let y := (Nat.land a11 (maskZero 11)); Nat.lor y (Nat.shiftLeft y 2048)) else a11
  let a13 := bif (Nat.beq (Nat.land v 4096) 0) then (let y := (Nat.land a12 (maskZero 12)); Nat.lor y (Nat.shiftLeft y 4096)) else a12
  Nat.lor a13 (if v < 8192 then Nat.shiftLeft 1 v else 0)

private lemma closed_eq (v : ℕ) : closed v =
    fuse v 13 ||| (if v<8192 then 1 <<< v else 0) := by rfl

private lemma closed_hit {x v : ℕ} (hx : x < 8192)
    (h : x = v ∨ x &&& v ∈ smallAP.toFinset) : (closed v).testBit x = true := by
  rw [closed_eq,Nat.testBit_or,Bool.or_eq_true]
  rcases h with rfl | hm
  · right
    rw [if_pos hx,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ⟨le_rfl,Nat.sub_self _⟩
  · left
    simpa only [zero_add] using fuse_hit v 13 x 0 le_rfl hx (dvd_zero _)
      (by simpa only [zero_add] using hx)
      (by simpa only [zero_add] using ap_hit _ (List.mem_toFinset.mp hm))

/- One greedy class. The remaining candidates t are nonadjacent to every
   vertex already removed in this round. Invalid picks stop the round.
   After 256 choices we may use the partial class and start a new round. -/
private def discardBits (a b : ℕ) := a ^^^ (a &&& b)

private def peel (pick : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun m _ => m)
    (fun _ rest m t =>
      bif Nat.beq t 0 then m else
      let v := pick t
      bif Nat.ble v 8191 then
        let b := Nat.shiftLeft 1 v
        bif Nat.beq (Nat.land t b) 0 then m else
          rest (Nat.xor m (Nat.land m b)) (Nat.xor t (Nat.land t (closed v)))
      else m)

private def greedyWith (pick : ℕ → ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun m => Nat.beq m 0)
    (fun _ rest m => bif Nat.beq m 0 then true else rest (peel pick 256 m m))

private lemma peel_step (pick : ℕ → ℕ) (n m t : ℕ) :
    peel pick (n+1) m t =
      if t=0 then m else
        let v := pick t
        if v < 8192 ∧ t.testBit v = true then
          peel pick n (discardBits m (1 <<< v)) (discardBits t (closed v))
        else m := by
  change (bif Nat.beq t 0 then m else
      let v := pick t
      bif Nat.ble v 8191 then
        let b := Nat.shiftLeft 1 v
        bif Nat.beq (Nat.land t b) 0 then m else
          peel pick n (discardBits m b) (discardBits t (closed v))
      else m) = _
  have bit (v : ℕ) : Nat.land t (Nat.shiftLeft 1 v) = (t.testBit v).toNat * 2^v := by
    change t &&& (1 <<< v) = _
    rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow]
  simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq,bit]
  have bound : pick t ≤ 8191 ↔ pick t < 8192 := by omega
  cases t.testBit (pick t) <;> simp [bound]

private lemma greedyWith_step (pick : ℕ → ℕ) (k m : ℕ) :
    greedyWith pick (k+1) m =
      if m=0 then true else greedyWith pick k (peel pick 256 m m) := by
  change (bif Nat.beq m 0 then true else greedyWith pick k (peel pick 256 m m)) = _
  simp only [Bool.cond_eq_ite,Nat.beq_eq]

/-- Locate the highest candidate by halving the interval of 8192 positions. -/
private def upperBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a =>
    let k : ℕ := 1 <<< n
    let b := a >>> k
    if b=0 then upperBit n a else k+upperBit n b

private def highPick (t : ℕ) := if (t >>> 8192)=0 then upperBit 13 t else 8192

private def greedyOK (m : ℕ) := greedyWith highPick 82 m

private lemma discard_at (a b x : ℕ) :
    (discardBits a b).testBit x = (a.testBit x && !b.testBit x) := by
  rw [discardBits,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit x <;> cases b.testBit x <;> rfl

private lemma keep_other {x v m : ℕ} (hne : x ≠ v) (hx : m.testBit x = true) :
    (discardBits m (1 <<< v)).testBit x = true := by
  have he : (1 <<< v : ℕ).testBit x=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    omega
  rw [discard_at,hx,he]
  rfl

private lemma peel_keep (pick : ℕ → ℕ) (n : ℕ) {x m t : ℕ}
    (hx : m.testBit x = true) (ht : t.testBit x=false ∨ 8192 ≤ x) :
    (peel pick n m t).testBit x = true := by
  induction n generalizing m t with
  | zero => exact hx
  | succ n ih =>
    rw [peel_step]
    split
    · exact hx
    dsimp only
    split
    next h =>
      have ne : x ≠ pick t := by
        intro e
        rw [e] at ht
        rcases ht with z|z
        · exact Bool.false_ne_true (z.symm.trans h.2)
        · exact (Nat.not_le.mpr h.1) z
      apply ih (keep_other ne hx)
      rcases ht with u|u
      · left; rw [discard_at,u,Bool.false_and]
      · exact Or.inr u
    · exact hx

private lemma peel_neighbor (pick : ℕ → ℕ) (n : ℕ) {x v m t : ℕ}
    (hx : m.testBit x = true) (hne : x ≠ v) (hadj : x &&& v ∈ smallAP.toFinset) :
    (peel pick n (discardBits m (1 <<< v)) (discardBits t (closed v))).testBit x = true := by
  apply peel_keep pick n (keep_other hne hx)
  by_cases hb : x < 8192
  · left
    rw [discard_at,closed_hit hb (Or.inr hadj)]
    simp
  · exact Or.inr (Nat.le_of_not_gt hb)

private lemma peel_pair (pick : ℕ → ℕ) (n : ℕ) {x y m t : ℕ}
    (hx : m.testBit x = true) (hy : m.testBit y = true)
    (hne : x ≠ y) (hadj : x &&& y ∈ smallAP.toFinset) :
    (peel pick n m t).testBit x = true ∨ (peel pick n m t).testBit y = true := by
  induction n generalizing m t with
  | zero => exact Or.inl hx
  | succ n ih =>
    rw [peel_step]
    split
    · exact Or.inl hx
    dsimp only
    split
    · by_cases ex : x=pick t
      · subst x
        rw [Nat.and_comm] at hadj
        exact Or.inr (peel_neighbor pick n hy (Ne.symm hne) hadj)
      by_cases ey : y=pick t
      · subst y
        exact Or.inl (peel_neighbor pick n hx hne hadj)
      exact ih (keep_other ex hx) (keep_other ey hy)
    · exact Or.inl hx

private lemma greedyWith_le {pick : ℕ → ℕ} {k m : ℕ} (hg : greedyWith pick k m = true)
    (F : Finset ℕ) (hc : Clique F) (hm : ∀ x ∈ F, m.testBit x=true) : F.card ≤ k := by
  induction k generalizing F m with
  | zero =>
    change Nat.beq m 0=true at hg
    rw [Nat.beq_eq] at hg
    subst m
    have he : F=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      simpa using hm x hx)
    simp [he]
  | succ k ih =>
    rw [greedyWith_step] at hg
    split at hg
    next h =>
      subst m
      have he : F=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro x hx
        simpa using hm x hx)
      simp [he]
    next =>
      let z := peel pick 256 m m
      let G := F.filter (fun x => z.testBit x ≠ true)
      have small : G.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        obtain ⟨hy,hf⟩ := mem_filter.mp hy
        by_contra hne
        exact (peel_pair pick 256 (t:=m) (hm x hx) (hm y hy) hne (hc x hx y hy hne)).elim he hf
      have rest : (F \ G).card ≤ k := by
        apply ih hg
        · exact fun x hx y hy => hc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
        · intro x hx
          obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
          by_contra he
          exact hn (mem_filter.mpr ⟨hx,he⟩)
      have eq : (F \ G).card + G.card=F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      omega

private lemma greedyWith_bound {pick : ℕ → ℕ} {m : ℕ} (hg : greedyWith pick 82 m = true)
    (F : Finset ℕ) (hc : Clique F) (hm : ∀ x ∈ F, m.testBit x = true) : F.card ≤ 82 :=
  greedyWith_le hg F hc hm

private lemma greedy_bound {m : ℕ} (hg : greedyOK m = true)
    (F : Finset ℕ) (hc : Clique F) (hm : ∀ x ∈ F, m.testBit x=true) : F.card ≤ 82 :=
  greedyWith_bound hg F hc hm

/- Pick a row by isolating the low bit. The two lookup tables map a single
   set bit to its position using cycles of lengths 83 and 106. The picker is
   a search heuristic. The proof checks the chosen vertices independently. -/
private def lowA : ℕ := 0x4f8000000000000007f880000001ea4000194200016c6000000061b80000000ac400000005cc00000000000473800000000003d4870a0001c28000109043e80d400013e00000b2e0d40000000000000008b23ef1a1600006a000000000000b982968000000000000000000001d661f79f0e87d11640001dd052d000000000002470daa26180006ef8774000000031b000000000000eea0b678e80000001238000000000000000000e7e04f98042121b544a8800000010268628e14000130c0000000000027c10918d80b98000000151e0000ee8000000000005cc00019ac000000057c9f7801a80005e695886a0000027c204c0001c9259700003502120000048e0001cfc000056206a000018d8c020848cd600013765129aea0000000
private def lowB : ℕ := 0x112f62917ab80657fe7c81c8814c1e277dcc96710dd27b067de7a3295b3c0cf8e9712280a643720bf2eb1ecd67c02452450f3d0e44c525068fe3014c0f92acd99d58318f72ffc629206ca6061442981759c354c845830f921b88595ae926e903642255135ac81f22c197054f1c7226e3d94a5d61d2e1f204dd21b9be248a118284482eb76054c081b1a434dd08c13679cdb3e4220b47555b97f1946d2835dd4352d2ce05315666a58e4433e165f2d64df11b3ceea19f07750000000

private def pickLow (m : ℕ) : ℕ :=
  let w := Nat.xor m (Nat.land m (Nat.sub m 1))
  Nat.mod (Nat.add (Nat.mod (Nat.shiftRight lowA (Nat.mul (Nat.mod w 167) 14)) 16384)
                   (Nat.mod (Nat.shiftRight lowB (Nat.mul (Nat.mod w 107) 14)) 16384)) 8798

private def band0 : ℕ := 0x110100010000000100000000000000010000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031000100000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030500000000000000000000000000000000000000000000000000000000000000000000000000030105000000000000000000000000000000120000000000000007000000120000000051010001000000010000000000000001000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000070000000000000000d101000100000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031000500000000000000000000000000000000000000000000000200000000000000040000000200000000d1010001000000010000000000000003000000000000000000000000000000070000000000000000000000000000000000000000000002000000000000070000d101000100000001000000000000000200000000003100010000000000020702d1010001000000010000000000000000d101000100310204d100000000000000
private def band1 : ℕ := 0xe000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440004000000000000010000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000c02000000000005005000000000000000000000000000000000000000000000000000000001000c041a0000000100000001000000000005006800010001000003180101004801050000a404000400000004000000000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000012000000000000000000000000000300b00000000000000000000000000000000000000000000000000000000b0002070c000000000000000000000000000002a20101000000310358d1000002d12200002404000400000004000000000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000c40000000000000000010400000000000000000000000000000008000000000000005100000008000002002404000400000004000000000000000c00000000000000000000000000000058000000000000000000000002000000020000000000000d0700000002003800f0240400040000000400000000000000080000000000c400040000000a0008080c2404000e0000000e00000000000e00a22404000e00c4095b2e020002d0000000
private def band2 : ℕ := 0x404000400000000000000000000000200000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000011a0000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000070005065f0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000301000000000001001000000000000000000000000000000001000000000000000000000001000301050000000100000001000000000005001200000001000000035000000311375240d1010001000000010000000000000001000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800002000000000000040a0000000000000000000000000005000700000000000000150000011000050744110100010000000100000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000001800000007000252ae0001000100000001000000000000000100000000000100010000001600000ac0000100000000000200000503000203855100000200310440d0000fa5d03252000200000000000002000000000000000a00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000537000000000000000000000000000000000000000000031000100000000000000000000000000000000000000000000000200000000000000150000000201055d0a5101000100000001000000000000000100000000000000000000000000000001000000000000000000000a00000000e80000000000000200000000000014d24a51010001000000010000000000000000000000000031000100000014000108d151010001000000010000000000070018d000000100000c20000100b8221dd2800200000000000002000000000000000a00000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000527500000000000000000000000000000000000000000000000a000000000000040b00000000000000000000000000050200000000000000032a000007051107dd880200000000000002000000000000001000000000000000000000000000000000000000000000000000000a08000000f80000000000000058000000b800c0d20a02020002000000020000000000000005000000000002000a00000015000500d0020200000000000000000a02000102180202000000000400000d0aa82322c000

/- These are priority classes used to select high-degree rows early. They do
   not restrict the clique, and the proof works for any choice of pivot. -/
private def firstIn (band : ℕ) (g fallback : ℕ → ℕ) (m : ℕ) : ℕ :=
  let z := m &&& band
  if z=0 then fallback m else g z
private def band3 : ℕ := 0xafafffafffffffafffffffffffffff8ffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee0fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff8fffaf8a0fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfefffffffffffeffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffcfefafffffffefffffffefffffffffffaffedfffffffefffffff8aefeffeceec8adbf2efefffefffffffefffffffffffffffefffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0afff8fffffffffffffaf0fffffffffffffffffffffffffffafff8ffffffffffffffeafffffee8fffaf8bbeefefffefffffffefffffffffffffffefffffffffffffffffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffff0e0fffffff8fff8ad01fffefffefffffffefffffffffffffffefffffffffffefffeffffffe8fff0f020fffefffefffffffcfffffafcfff8fc00aefefffcffcef8a02efef0002ec8adff08fafffafffffff8fffffffffffffff0ffffffffffffffffffffffffffffffe0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffac80ffffffffffffffffffffffffffffffffffffffffffcefffefffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeafffffffdfefaa0f5aefefffefffffffefffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffff5fdffffff05fffffffffffffdffffffffffffe82d05aefefffefffffffeffffffffffffffffffffffffffcefffeffffffe0fffcf020aefefffefffffffefffffffffff8fd452efefffeffcef0802efeff450cc02d7f08fafffafffffff8fffffffffffffff0ffffffffffffffffffffffffffffffe0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffad80ffffffffffffffffffffffffffffffffffffffffff0afff0fffffffffffffaf0fffffffffffffffffffffffffffafdf5fffffffffffffc80fffff8f0eef8207708fafffafffffff8ffffffffffffffe0ffffffffffffffffffffffffffffffa0fffffffffffffffffffff5f5ffffff05fffffffffffff0a0ffffff45ff002d0508f8fff8fffffff8fffffffffffffff0ffffffffff08fff0ffffffe0fff0f02108f8fff0fffffff0fffff5fdfff0fd4508f8fff0ff0af0a000f0f5550cdd3fff
private def policy : ℕ → ℕ → ℕ
  | 0 => pickLow
  | 1 => highPick
  | 2 => firstIn band0 pickLow (firstIn band1 pickLow (firstIn band2 pickLow (pickLow)))
  | 3 => firstIn band0 highPick (firstIn band1 pickLow (firstIn band2 pickLow (pickLow)))
  | 4 => firstIn band0 pickLow (firstIn band1 pickLow (firstIn band3 pickLow (highPick)))
  | 5 => firstIn band1 pickLow (firstIn band0 highPick (firstIn band2 pickLow (highPick)))
  | _ => pickLow

/- Each node restricts the masks still able to contain the whole clique.
   A cut uses a witness of one group. A fork asks whether v belongs to the
   clique, including v itself in its closed neighborhood. -/
private inductive Tree where
  | leaf (idx : ℕ)
  | cut (g : ℕ) (c : Tree)
  | fork (v : ℕ) (yes no : Tree)

private def checks (G : Groups) : ℕ → Tree → Bool
  | m, .leaf i => greedyWith (policy i) 82 m
  | m, .cut j c =>
      match G[j]? with
      | none => false
      | some g => checks G (m &&& gather g (fun v => if m.testBit v then closed v else 0)) c
  | m, .fork v yes no =>
      if v < 8192 then
        checks G (m &&& closed v) yes && checks G (m ^^^ (m &&& (1 <<< v))) no
      else false

private lemma clique_closed {F : Finset ℕ} (hb : F ⊆ range 8192) (hc : Clique F)
    {x v : ℕ} (hx : x ∈ F) (hv : v ∈ F) : (closed v).testBit x = true := by
  apply closed_hit (mem_range.mp (hb hx))
  exact or_iff_not_imp_left.mpr (hc x hx v hv)

private lemma checks_bound {G : Groups} {m : ℕ} {t : Tree} {F : Finset ℕ}
    (hb : F ⊆ range 8192) (hc : Clique F) (hg : Satisfied F G)
    (hm : ∀ x ∈ F, m.testBit x = true) (h : checks G m t = true) : F.card ≤ 82 := by
  induction t generalizing m with
  | leaf i =>
    rw [checks] at h
    exact greedyWith_bound h F hc hm
  | cut j c ih =>
    rw [checks] at h
    cases e : G[j]? with
    | none => rw [e] at h; exact (Bool.false_ne_true h).elim
    | some g =>
      obtain ⟨v,hv,hg'⟩ := hg g (List.mem_of_getElem? e)
      rw [e] at h
      apply ih _ h
      intro x hx
      rw [Nat.testBit_and,hm x hx,Bool.true_and]
      apply in_gather hg'
      rw [if_pos (hm v hv)]
      exact clique_closed hb hc hx hv
  | fork v yes no iy ino =>
    rw [checks] at h
    split at h
    · rw [Bool.and_eq_true] at h
      by_cases hv : v ∈ F
      · apply iy _ h.1
        intro x hx
        rw [Nat.testBit_and, hm x hx, Bool.true_and]
        exact clique_closed hb hc hx hv
      · apply ino _ h.2
        intro x hx
        have hn : x ≠ v := fun e => hv (e ▸ hx)
        have hz : (1 <<< v : ℕ).testBit x = false := by
          apply Bool.eq_false_iff.mpr
          intro hbit
          rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at hbit
          omega
        rw [Nat.testBit_xor,Nat.testBit_and,hm x hx,hz]
        rfl
    · exact (Bool.false_ne_true h).elim

private def run (keys : List ℕ) (tree : Tree) : Bool :=
  checks (keys.flatMap groups) ((1 <<< 8192)-1) tree

private lemma full_bit {x n : ℕ} (h : x < n) : ((1 <<< n)-1 : ℕ).testBit x = true := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact h

private lemma run_bound {keys : List ℕ} {t : Tree} {F : Finset ℕ}
    (hb : F ⊆ range 8192) (hc : Clique F) (hg : Satisfied F (keys.flatMap groups))
    (h : run keys t = true) : F.card ≤ 82 := by
  apply checks_bound hb hc hg _ h
  intro x hx
  exact full_bit (mem_range.mp (hb hx))

/- The proof plans use numerals as short prefix codes. A value below 6 is
   the choice of greedy order. A larger even value selects one of the first
   32 witness groups. An odd value records a 13-bit row, the bit length
   of the affirmative branch and then both subtrees. The decoder's fuel
   affects completeness only, since every decoded tree must pass checks. -/
private def decode : ℕ → Tree :=
  Nat.rec (motive := fun _ => ℕ → Tree) (fun _ => .leaf 0)
    (fun _ prev k =>
      if k < 6 then .leaf k else
        let z := (k - 6) / 2
        if k % 2 = 0 then .cut (z % 32) (prev (z / 32))
        else
          let x := z % 8192
          let i := (z / 8192) % 65536
          let a := z >>> 29
          .fork x (prev (a % (1 <<< i))) (prev (a >>> i))) 96

private abbrev Job := List ℕ × ℕ
private def solveJob (e : Job) : Bool := run e.1 (decode e.2)
private abbrev Batch := {L : List Job // L.all solveJob = true}

private def batchKeys (data : List Batch) : List (List ℕ) :=
  data.flatMap (fun b => b.val.map Prod.fst)

private lemma batchCap (data : List Batch) (F : Finset ℕ) (hb : F ⊆ range 8192)
    (hc : Clique F) (keys : List ℕ) (hk : keys ∈ batchKeys data)
    (hg : Satisfied F (keys.flatMap groups)) : F.card ≤ 82 := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hk
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact run_bound hb hc hg (t := decode e.2) (List.all_eq_true.mp b.property e he)

/- It is enough to meet an already checked sublist of each chosen record
   list. The indices supply the witnesses for this finite coverage test. -/
private def selectOK (pool : List (List ℕ)) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k::ks, j::js =>
    match pool[j]? with
    | none => false
    | some ps => (ps.all fun p => decide (p ∈ k)) && selectOK pool ks js

private lemma selectOK_hit (pool : List (List ℕ)) {ks : List (List ℕ)}
    {js : List ℕ} {k : List ℕ} (h : selectOK pool ks js = true) (hk : k ∈ ks) :
    ∃ ps ∈ pool, ∀ p ∈ ps, p ∈ k := by
  induction ks generalizing js with
  | nil => simp at hk
  | cons a KS ih =>
    cases js with
    | nil => simp [selectOK] at h
    | cons j js =>
      rw [selectOK] at h
      cases e : pool[j]? with
      | none => simp [e] at h
      | some ps =>
        rw [e,Bool.and_eq_true,List.all_eq_true] at h
        rcases List.mem_cons.mp hk with rfl | hm
        · exact ⟨ps,List.mem_of_getElem? e,fun p hp => of_decide_eq_true (h.1 p hp)⟩
        exact ih h.2 hm
private lemma selectCap (data : List Batch) (ids : List ℕ)
    (hv : selectOK (batchKeys data) cases ids = true)
    (F : Finset ℕ) (hb : F ⊆ range 8192)
    (hc : Clique F) (keys : List ℕ) (hk : keys ∈ cases)
    (hg : Satisfied F (keys.flatMap groups)) : F.card ≤ 82 := by
  obtain ⟨ps,hp,hs⟩ := selectOK_hit _ hv hk
  apply batchCap data F hb hc ps hp
  intro g h
  obtain ⟨p,hm,hg'⟩ := List.mem_flatMap.mp h
  exact hg g (List.mem_flatMap.mpr ⟨p,hs p hm,hg'⟩)

private def r000 : List Job := [
([2047],0x111e000011480006032000124c8000684e00012138000444e000190b8000442e00019238000448e00005438000010a0000e038000070e00000228000140e00000e38000005200000118000490e000040b8000090e00001058000006200010138000211600018278000603e000070380000112000001f8000481e0000403a04690c001d424a04486000b6126486000ee1252800024470000aabc0003f870000002401e8849406)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r000ok : r000.all solveJob = true := by decide +kernel

private def r001 : List Job := [
([4094],0x14248000508e00010238000203200003c38000406e000082480001e0e000103380003f0e00012238000421e0001a8380004a0e0001f0380005c0e00013038000605200018138000800a000120b8000608e00018838000484e00012438000502e00018438000520e0001a038000640e00004058000002e0000005a045486000fc22d022486000e4236486000ec23528000908b406)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r001ok : r001.all solveJob = true := by decide +kernel

private def r002 : List Job := [
([8188],0xc00020890000781c0003f0700002064000020f0000049c00000cb0000601c00003070000022400000670000008c0003e070000921c00030070000211c00006070000061c00000370000005400020070000201c00002070000021c00000270000003c000380b0000a02c0003c0b0000902c000400500008424000002f0000007d088a40001f8700008424000108b0000aa1c00022270000702c00040030000f02c00008050000044400000cb0000c01c0000c0700000c1c00000c7000000dc00000150000281e0002071c000002b000000840003f0700007c1c00018070000181c00001870000019c00000190000004c00020070000201c00002070000021c0000027000000440003e070000a81c000003f0000003c128aab14089218003a11322486000e8446486000e84552c00020050000003c00fa10f486)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r002ok : r002.all solveJob = true := by decide +kernel

private def r003 : List Job := [
([8191],0x86)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r003ok : r003.all solveJob = true := by decide +kernel

private def r004 : List Job := [
([127,1022],0x621e00012078000003200010028000002a900000133700051265240e28819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r004ok : r004.all solveJob = true := by decide +kernel

private def r005 : List Job := [
([127,2046],0x240c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r005ok : r005.all solveJob = true := by decide +kernel

private def r006 : List Job := [
([127,4088],0x96b0002556c000155700439264000049940e28819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r006ok : r006.all solveJob = true := by decide +kernel

private def r007 : List Job := [
([127,4092],0x40c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r007ok : r007.all solveJob = true := by decide +kernel

private def r008 : List Job := [
([127,8184],0x6288e320002040c00a81054086a0c547600040589d00002a87000001dc00fc103008b041402e2499286696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r008ok : r008.all solveJob = true := by decide +kernel

private def r009 : List Job := [
([254,1023],0x20610d490920008a4ad2430002056d03348002212b433248700008424000382b00000424000003f0000007c0001fe700c207fc03a055b019b92652408696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r009ok : r009.all solveJob = true := by decide +kernel

private def r010 : List Job := [
([254,2044],0x330ec00045574ec00044574ec00048574e8000855d38000015d68c3b48000055d48000015d6904a00ad4600002028012155e00aa095a5a889c0001005000000fc0128ab1800022270000c09c00000230000401401e8aaf010524ac07e01ff49028819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r010ok : r010.all solveJob = true := by decide +kernel

private def r011 : List Job := [
([254,4092],0x240c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r011ok : r011.all solveJob = true := by decide +kernel

private def r012 : List Job := [
([254,8176],0xd187490000004ad2000024ac01341ff49028819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r012ok : r012.all solveJob = true := by decide +kernel

private def r013 : List Job := [
([254,8184],0x8e68c8350000e499002c07fd240a206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r013ok : r013.all solveJob = true := by decide +kernel

private def r014 : List Job := [
([508,1023],0x121000105628184359c6470004549e6600051279c641280002956292124b8000411200012438000444e000190b80000c0e00000448061155e9210000200a00010018000003e00b8157a10050000821c000038700000a1c00002090000181c00001090000800c037c2b102a30fdc0c9e499488696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r014ok : r014.all solveJob = true := by decide +kernel

private def r015 : List Job := [
([508,2046],0x40000017a00000157a101400010050000008c011caaf412308696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r015ok : r015.all solveJob = true := by decide +kernel

private def r016 : List Job := [
([508,4088],0x461d8000855a9d800091599d8000815a9d00011566700000566d1874900001566900000566d209570000041400020036a00c0000607002a555c024424f4b5fc70000551c00030470000015c019d55bfc700001f1c0003207000000fc00010030000800c0289557014a493c09e43f741228819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r016ok : r016.all solveJob = true := by decide +kernel

private def r017 : List Job := [
([508,8184],0x48184351c64000492899000104a271924840000f81c00008030000aa1c00024870000085c02642b149080008aaf4200020abc045c3f701959265048a206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r017ok : r017.all solveJob = true := by decide +kernel

private def r018 : List Job := [
([511,2046],0x8a40c206)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r018ok : r018.all solveJob = true := by decide +kernel

private def r019 : List Job := [
([1016,511],0x198d18749a8250018000042e000001b80254932824000024ca18001492e0187114a4d7870000021400034270000909c000210f0000521c000310f0000c42400022270000a81c000003f00000e1c00010050000085c0002003480000497c83c000310f0000c13c0003f070000cc1c0002f070000a81c00002030000181c0000089000000fc00020890000889c000200300000a1c06ca497ffc00024870000401401184994810342b105231f9d028819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r019ok : r019.all solveJob = true := by decide +kernel

private def r020 : List Job := [
([1016,2046],0xdd00000155d0800c0001005002c156d0308696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r020ok : r020.all solveJob = true := by decide +kernel

private def r021 : List Job := [
([1016,4092],0x800c000005740000055743f0006555d0308696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r021ok : r021.all solveJob = true := by decide +kernel

private def r022 : List Job := [
([1016,8176],0x8c3b0001156330ec00045574ec00041584ec0004158cec00041574ecc0008557cec0004157cecc00085564e8c00081564ed04a0000aaafa50000555652800028abf0000515652420002125d28000a4974a0000f81c00024870000aa1c0003c070000021c0262499800024870000aa1c0003c070000400c00000490098126409a87e76a47140023113b5187600022ac67600020ac27600020ac6760004aaf9d00010abe61d241280002a870000f81c00024870000f01c000040f0000889c0002a070000400c03ca49949080008497f870000fffc00024170000fc1c0001f070000921c0002a870000f81c0003c070000021c0468499aac40003f070000921c0001fff0000aa1c0003e070000902c0003c070000a81c00022270000901c04ea49703dd1f9d204d9aabe187412c00010050000801400fa499412c00084994128000a49700bf1f9d200f288a7e1c0003f070000f81c00024870000a81c0003c070000903c00002030000109d280008497f81c0000fff0000921c0003c070000905c00006070000800c000008700e01267ffc00024870000f81c00022270000f01c00000c700001014000007700de925d238a032eaa9d028819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r022ok : r022.all solveJob = true := by decide +kernel

private def r023 : List Job := [
([1022,4088],0x912c00024470000842400012470000c13c00030470000926400024170000c42400031070000c82c000308b0000b03c000240f0000a11c00010050000d41c00025070000843c00024870000909c00029070000d01c0000c070000013d0912c000244700008424000124f0000811c00011090000926400024170000c42400031070000841c00012470000922400020050000201400035070000941c000210f0000a11c00024870000c11c00024270000a41c00022170000d01c000002b02fc556ca38c206)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r023ok : r023.all solveJob = true := by decide +kernel

private def r024 : List Job := [
([1023,8176],0x9028e306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r024ok : r024.all solveJob = true := by decide +kernel

private def r025 : List Job := [
([1023,8184],0x8a306)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r025ok : r025.all solveJob = true := by decide +kernel

private def r026 : List Job := [
([2032,1022],0x12c0700000e1c00a892b48e28819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r026ok : r026.all solveJob = true := by decide +kernel

private def r027 : List Job := [
([2032,1023],0x240c21ace328001d2566400054939c64124200022ac5282240002487002caa9d24200022abd0800004870000181c00f8aa7010f3f1c063a49948a206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r027ok : r027.all solveJob = true := by decide +kernel

private def r028 : List Job := [
([2032,8184],0x2420002aa9d03086b8c8000892d38c8e000824c4c8000892938c924200022ac509000292529210000040f0000889c0003c070000085c01ecaaf490800000c700202a9d0fffc00024870000f81c0002a070000f01c00000870000025c030aaa7022c3f1c0b62499488696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r028ok : r028.all solveJob = true := by decide +kernel

private def r029 : List Job := [
([4064,511],0xc68e9200000923a5ac00082b10025493c01c9f8741228819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r029ok : r029.all solveJob = true := by decide +kernel

private def r030 : List Job := [
([4064,1023],0x103086a38c920000556c000155700447e1c01c249948a206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r030ok : r030.all solveJob = true := by decide +kernel

private def r031 : List Job := [
([4064,2044],0x1987600022aba7600022a9a74600046a92740004aac9d00012a92d1874940001554d4a0000baa4a40000aaca40000aa4b48250001248e96b00022ac7c0700000c1c00b0aaf006f493c0585f8741228819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r031ok : r031.all solveJob = true := by decide +kernel

private def r032 : List Job := [
([4064,2046],0x1048c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r032ok : r032.all solveJob = true := by decide +kernel

private def r033 : List Job := [
([5461,4088],0x819a30a19a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r033ok : r033.all solveJob = true := by decide +kernel

private def r034 : List Job := [
([5461,4092],0x3490286696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r034ok : r034.all solveJob = true := by decide +kernel

private def r035 : List Job := [
([5461,8176],0x825d0001555e0049044a4754200000a9c008209940013622d4aa0001311ca09466000504e990001491a66000504699000020060041044e0001001801049130000502e00014038000540e00010028000400e013104c99ff70000485c00040050000882c0001f870000fc1c0001f070000f81c0003fff0000e05c00028170000f02c000248b0000a81c00022070000903400024090000921c0003c070000029c091eaaf041788a52921c0003c07000001a400022270000e01c00002873aaa70000f81c00022270000aa1c0003c070000805c0003fff00c288a4eaa1c0002087000048240003fff0000903c0003f070000921c0003e070000803c0000427000006640000189000100140002117000070340001c090000f02c000380b0000a02c0001f070000844c0001e07000088a400038170000a05c000220b0000f01c00022270000a81c00020270000031c0e4aaaf05409265019a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r035ok : r035.all solveJob = true := by decide +kernel

private def r036 : List Job := [
([8128,1022],0x12c000a4998000a49748e28819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r036ok : r036.all solveJob = true := by decide +kernel

private def r037 : List Job := [
([8128,2046],0x248c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r037ok : r037.all solveJob = true := by decide +kernel

private def r038 : List Job := [
([8128,4088],0x1187400055569d800095599d800095499d0001551a7400055559d00015516d18749ad2400002489412430470000e01c00030270000800c0000407008692650480002487c00001570000201400fa4970168556f80b0000901c00028470000800c0000407480002487805000c925d200da555c0a27f0741228819a616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r038ok : r038.all solveJob = true := by decide +kernel

private def r039 : List Job := [
([8128,4092],0x9048c206696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r039ok : r039.all solveJob = true := by decide +kernel

private def r040 : List Job := [
([127,254,511],0x21045080002f15b8a484000232adc400010add48411621ef20610004c095c552483d242ac0000040c008a229004602c6ac88a400034270000909c0003fc70000ea1c000222700a4040c03182b1015907fda019524ae281822aa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r040ok : r040.all solveJob = true := by decide +kernel

private def r041 : List Job := [
([127,508,8176],0x240872aa0002aabea000088a60000b5588000444e3400041028d0001080b0001100b020002d0058100017002c08000c001405d03f78182161aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r041ok : r041.all solveJob = true := by decide +kernel

private def r042 : List Job := [
([127,511,2044],0xa08000001620046558b51900010207048400040588014156200e9114a0d4600000132000104cc0001001800004120000012802e4932000024c990000010600010448000284e00008138000111e00004438000010a00001c38000008a0001a138000484e0001a448000493200011138000490e000108780f1020706600002932600002132600000133000141330000490e00011138000007e00b924cc000424c99e1c00000830000822400014270000221c00000850000d224000249900000e1c0000045000088a400034270000909c00020270000422c00022270000921c00032470209040c0d54ab1065b0ac4881a79c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r042ok : r042.all solveJob = true := by decide +kernel

private def r043 : List Job := [
([127,1016,2044],0x1143400041028c00002028c00004028000220b0001200a00009028000280a00014028000300a00010028000600a0002002d0002700a034524cc500010932000024bd5000001328100000a4ca0400006933160000101460000201400011050000401400021050000481400022050000501400024050000c41400028050000801400030050000601400032050000d01400040050000e0140894499921c0002a0b00001024000003f1b000208146800084051a000220140001105800090050000481400014050000a01400018050000c01400020050001001400038050208926628000849705092ac60002223e281079a6081aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r043ok : r043.all solveJob = true := by decide +kernel

private def r044 : List Job := [
([127,2032,8128],0x35133c510e4040d60800042ac600020ac4012c8051a8082a000110b12b282a001282c4ab000180b182200020ab1c88000a4998000849900480ac404a040501c73f1c8c981a9821a3a861680008fe7a169b452cc10c2d1055844001d058954800090ac4aac000802c4024cfe700dafe1c82a6016a44146e311618001550f851622298005e48922268ac26009c84146f2d824450f394056000455890555513500000554e004dfc39000bc858956080008aa7c20003582c4a960004816391000149324000021330001093240039056203987e390c0112840a40c55a6b1cb1e000c24a56b1cac8a0859758000d545dd0001550f7560004555f7564000164978000a499b00146ab1400408ab18a0ecb8001a48fb38000aaaf002292660000aabc008249700b02abc0838fc78188ab0000248bb2e0006923ec9cee0000aa1c0098fc7004c92660002925c0380aa78ad7256000b92570695893964000524480131f8f66e600047e38014491766e00001262e0000126ee00001252e47000021627000005627000001634d00017f0e0050081805a1f8e028d24cd9c80008fc70025923f723800000b1a60000ff1e68000bf87004c040c0240fc700b6925c0cc6aa7bac072b041724a24286982a6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r044ok : r044.all solveJob = true := by decide +kernel

private def r045 : List Job := [
([127,4064,8176],0x4084a2000602c6279a82a18004954f89a82a1800495498226981aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r045ok : r045.all solveJob = true := by decide +kernel

private def r046 : List Job := [
([127,5461,2044],0x4e3d04500014113141800010051800008051a000210146800082051a0000921c000384b000000fc017010501179264059eaaf822c622320002040c00a0105005488a624202161aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r046ok : r046.all solveJob = true := by decide +kernel

private def r047 : List Job := [
([127,8128,511],0x6d60005557b0d40005543c2a800082b15a42a90001492e00461588027ff8ec0052554ec2d55b8f50003aa1dc882a000104b12a22000308b12a000110b1800042ac4a2002dbf07010988a50aa7a0002aabdc7a0000925c0082aa771e8c800081030028aa1dc800004264888001889922000292648000012648009cfc1c06102b102ddfe1c85aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r047ok : r047.all solveJob = true := by decide +kernel

private def r048 : List Job := [
([254,508,1022],0x1f0000fe1cc222c851c00030470000a11c000001f006807fc022924f89e69822aa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r048ok : r048.all solveJob = true := by decide +kernel

private def r049 : List Job := [
([254,2032,5461],0x1aa18aa6921454002f802cd02141155091c5000c4453444d248500049914c4f3502540c0055116806f600255081154dd0e5155080006445a35524001111480341f8f440854c00597563455360839064a58002255b4b000182ba958001615b48022d92bb2400039927c9cc904b28100012d56d04ae8100012557724b28100012c56d2ba040004915d4b240003215d4ae810001215752b28100014956d2ba040004815d4b810000e856c07d8fc74909cc000189270000649c0000fc7c801b812b4a3ac00065577038000315b3ac00064574ec2c000c857703ac00061574ec0001a55b3ac00060574e0000856f03bcb0000688b70cac8000aaaf002688a401f01ffc32020a24ad2401766ab1ca2430a9a60a226586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r049ok : r049.all solveJob = true := by decide +kernel

private def r050 : List Job := [
([254,8128,511],0x62290002d50e91c542a58004615b4902885aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r050ok : r050.all solveJob = true := by decide +kernel

private def r051 : List Job := [
([508,1022,4092],0x7ce29a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r051ok : r051.all solveJob = true := by decide +kernel

private def r052 : List Job := [
([508,2032,511],0x700000fc7338c0005849e6700000927720000aac400028490000093c00000a70000926400024870000889c0002a070000800c000020b8210f0000422c00024990000922400020890000483c00020870000482c00024870000a81c0002003000004240560ab1820000909c00010050000c91c00022470000039c00002290000031c00022270000921c0002a07012e2a9e0000909c00022270000921c0002a070000039c0262aa7000024ac000092704ee3f1d880280005fee00017ff8000600600018028042b24ec400010018000400a007d493c0004c95c0001002801052570001724f0000f92b06df0fdc8dc80008fc70000e4ac011a24fdc80008fc70000649d88000a92b000064ae0002e4ac02ab24fab900011f8ec40005493b00000c93c0005495800032560001c938000725687200023f1d80000a49c00019270000a4ac000192b0000e49c000392b00df2abd0308c000924f408a914001f127f18000b093e48a000ec93c0ab22296085aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r052ok : r052.all solveJob = true := by decide +kernel

private def r053 : List Job := [
([508,2032,4092],0x38300022ac6089c60aaa6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r053ok : r053.all solveJob = true := by decide +kernel

private def r054 : List Job := [
([508,4064,5461],0x2a822a9a0941151500120003344850c55444f340031114c8a8a8001788b6094542c003b91480626002d5103154dd066b55c500007445200741fbd08544003f556b4553584084b458000d5598a5800235478b0001aa931004424a7650000704a79215d111043651000a24a70651100024925c0c440128158a11411980003049e0000129c00041fbe400e0923c586696c80057099c320006c2270cb2c0013314e5b058003f229c329eac86800083ff0028aabc0139f87007488a70c805cd24f8a003e7aac50ca24b0a9a60a226586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r054ok : r054.all solveJob = true := by decide +kernel

private def r055 : List Job := [
([508,4064,8176],0x1560005557d5000144530001444f00015563140004923c4f35282a0011552626a4a0a8005155989aaa0000c5536a80003155d81089a6081aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r055ok : r055.all solveJob = true := by decide +kernel

private def r056 : List Job := [
([508,5461,511],0x819c00003c70000011400034270000909c00032170000c81c0002a870000a81c000020740c220002493f8000a127a0400000c9f00012c9e8552138000550e00008028000540e0001fe380000052e00004912000104c80006112000184c800069120001a4c9840000249fc0005093c80000193c000164f8a08000a2298000b26298a324870000c43c000304f0000aa1c000100500000825e000088a403203f700ee926708000a8226282000288a4000208930881c000c493c80000193e070003024f0000593e000ecc8a680002362904ad0ac508085aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r056ok : r056.all solveJob = true := by decide +kernel

private def r057 : List Job := [
([508,8128,2044],0x119000107ef56b30661a58004624f325b080005ff96b40005fffad00017fee82d06100011fe2d690a0002925e000292660002922401882b140023bfe75b0840004157a18680002a878000aaaf8000aaa78000aab100890ac5000deff1c09b03f7598a2338000a12799000124a7000104a7440011127ce0004249e64870001424f0000094e20006893f8000a927a13900017e0e0050157a1c7a0002aa1e0002aac60002aabe8000a4990000925c0002489005eaa9dca0880002a87820002aac60002aabe0000060e00435538058fe0e0378158815e07ee0747fc3900d4c558a110b4c10001e001ad820002fffb5a00013ff9216860002bf8d5b040005ffd6b608000bffa56c100017fe5ad820002ffc95a100013fffad300011fc4ad300011fc5ad1980005494ccc000284a2660001425360c800083f72002bfff75a1980005494ccc000284a2660001425360c800061fb900163ff3ad1980005494ccc000284a2660001425360c9000149330001492e00861fb9001e1fe3acc78ce0002a4aa64e000404aa64f000444a26780016253338000a92899c0005494cce000284a2670001425333c000b12799380001243c8000aaa700239266000292260002925c029c3f7722300001255328800222513220006894cc800082553200024944c0000494cc0000093c00002510000094e00006893eaa7000e493cc8a00000aac6088001a48d8220006926e088001a48b8000024898a00000921e2000092640002497aac400024870000c09c000200300001014000010f00a4aabe0270000181c0000405004aaa1ea070000aac400024990000921c00022070000c09c0292aa703240fdc13a3f070753fe1c30fcaaf6085aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r057ok : r057.all solveJob = true := by decide +kernel

private def r058 : List Job := [
([1016,2044,8184],0x103461d4135000115630000caaf0049926401bc7e729a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r058ok : r058.all solveJob = true := by decide +kernel

private def r059 : List Job := [
([1016,4064,8184],0x3820002556e0718a2000849260628800212516288002124d8800192552aaa00000556e07180038925e260aaa6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r059ok : r059.all solveJob = true := by decide +kernel

private def r060 : List Job := [
([1016,5461,1023],0x52da0005eac566a8aae9e8000248700000abc0002003000002c400000890098aabc02f87e728039a4990112aac5a296aa6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r060ok : r060.all solveJob = true := by decide +kernel

private def r061 : List Job := [
([1016,5461,2044],0x2a870000889c00014870000921c00004870000221c00001050000201400010058a4a0002125c00a20897a4a0002925d2002e88a6480023229920000925d2002c88b648002322d48e2a0f00058ab2540800064ab291507900011556522a0f2000222aec50200025aacc502000252aef107900017557607900012d57508885aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r061ok : r061.all solveJob = true := by decide +kernel

private def r062 : List Job := [
([1016,5461,8128],0x48e29aa9858004a22d48a62a5a41a000eaad5859ac3a00021f9ce89ec3b180012ab19d01800182b29d8c00091584ec600048ac661d80008aac9dc30002c55d3b0001055918ea09a8c000bf8700341f9e001a488b608a638c8000a4973263a09210001492e9210001093200ba3f3a0018b114c58e7b3a0002158ce0000157c0132aaf98ea68000bf877a9b0002fe1c00a22297a9a0002ffde68000bf8b9a0002ff9e6800020270000021c00fbfc79aaa70000925c0002a870000fc1c0001f070000f81c00024870000f01c00022290000844c000210f0000903c00024470000909c00000890000a81c000100501eefe1c0ba2aaf03801f9ca0429926500740aac508a881a60a226586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r062ok : r062.all solveJob = true := by decide +kernel

private def r063 : List Job := [
([2032,511,8176],0x190000cfc721a79c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r063ok : r063.all solveJob = true := by decide +kernel

private def r064 : List Job := [
([2032,2044,8176],0x906a33e070000926400022270000a81c00024870000209c0003c070000401400000670000801608000a229830000f81c00022270000a81c00024870000f01c000100500010014000004f00f2aabf0000fc1c0001f070001000c0003e070000781c0003c070000921c0002a070000281c00000670000021c0532ab103c23f1c803ee2ac6300000927800089298000892b324990000f81c0002a070000921c0003c070000401400040050000013e08000a2278248e0000102800000ce0093114c0030000882c00022270000fc1c00040050000a03c0000187000092640003e070000a81c00024870000f01c00028170000e01c0000067000080140746aa7aa1c00020030000485c0003f070000889c000088900001c1c00020870000491c0003e070000881c00010870000249c0002a070000921c0003c070001001400008070000021c08aaaaf05aa3f1c18d0aaf21a79c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r064ok : r064.all solveJob = true := by decide +kernel

private def r065 : List Job := [
([2032,2046,4088],0xe2a079c696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r065ok : r065.all solveJob = true := by decide +kernel

private def r066 : List Job := [
([2032,4064,4088],0x904a400020aad4a00022aad280002d556c55020973e070000f83c00b1f870000c92c000124d0000495400032530000c9340003255aa10f0000555c00015470000a41c00031070000e025c00aa556ce28077492b41280ef81e080600000828014aab600b67e3c0000c559c0000c556c0000c55ab8c007e924f842a0011aacf08540023556f18a900017aad5049822aa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r066ok : r066.all solveJob = true := by decide +kernel

private def r067 : List Job := [
([2032,4092,8176],0xcc22079c696)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r067ok : r067.all solveJob = true := by decide +kernel

private def r068 : List Job := [
([2032,5461,511],0x308822c20002a0898a308000e926608aa8c80008fc7002888a602161aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r068ok : r068.all solveJob = true := by decide +kernel

private def r069 : List Job := [
([2032,5461,2044],0x208a030000192b0000649e0000624ac01b222d822a00008c8a608a33800015578011924f0001324f39138000080a00005038000100a00008028041555e01504958097c453119c7a38000104cb80001244b8000104480004932011b116b8f47000272297a7000031c970000309d7000020cd70000218d7000030c97000031897200029275c0000d265c8000b08d70000248d70000348970000209d7000030997000021c97200028325c00008625c8000a08d720002c225c8000a0997200029225c8000a49972000282240cb222971e822c000a22d822a00008c8a628000a4998a0002822608b12b0000c49c000310f0000ff9c000242b0000909c00024870000a81c00002290000800c0000077000080140000207017688a4092aaaf06ad3f1e28085aaa26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r069ok : r069.all solveJob = true := by decide +kernel

private def r070 : List Job := [
([4064,5461,8184],0x125521630861621a0029556d049a216aa6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r070ok : r070.all solveJob = true := by decide +kernel

private def r071 : List Job := [
([4064,8176,8184],0x6926a041221a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r071ok : r071.all solveJob = true := by decide +kernel

private def r072 : List Job := [
([5461,511,1023],0xe9410000010e000000f801f493200cf557b54000e22919a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r072ok : r072.all solveJob = true := by decide +kernel

private def r073 : List Job := [
([5461,511,8184],0x219a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r073ok : r073.all solveJob = true := by decide +kernel

private def r074 : List Job := [
([5461,2044,8184],0x219a81c616)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r074ok : r074.all solveJob = true := by decide +kernel

private def r075 : List Job := [
([5461,8128,1023],0x928000a0893b000288a4a586aa6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r075ok : r075.all solveJob = true := by decide +kernel

private def r076 : List Job := [
([8128,1023,2044],0x21a069e716)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r076ok : r076.all solveJob = true := by decide +kernel

private def r077 : List Job := [
([127,254,508,1016],0x32baa48e29e727a174001a4ad8cf8212096a1e3b2c0008649940027312bc9279cc9619404c0440a800952500387a578400230ad8cf8086612583c019ec95e493ce482591580009493383c32091e16583c00f5495b9910b60920002b2ae05b049e40006cd580a036093c80011cab013e08893c86001f0895b980c96501c0790c0008cab1cb080c980f50004655800f26164f218006b4256e40c0c064287b8c92003055602c9f03113249e430009f24af0712c9079c80825d960002124ca19251410c04324b08800ad92bc928a0c404123b2c220030a4af0c9242282021e58610004a095c28c11130c04311324c288015512bf2c209811000b955e9648611440f2c308002304b011328802ea12b8a096571c5000e82b7962181821925c600048aac049860218899261004b12580412cae38a001d156c1008200032810eb8a18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r077ok : r077.all solveJob = true := by decide +kernel

private def r078 : List Job := [
([127,254,508,2032],0x240c225b0005913244b6000ba264896c0016c4ccb6000be266281840008825644503cd6165104af0921a24404a102b0a248017d24fc2882470d95e12608912207104a0655261440107127c0879c386100054127c3022baa4c042063aca30aa005bc9402ca043ae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r078ok : r078.all solveJob = true := by decide +kernel

private def r079 : List Job := [
([127,254,508,4064],0xc064c2d90822832baa0018556d2c908308a2180f708594184001d82570452caea8e28008c15bcb641848acaea800d855b8b301c279b038c08b28004624b02ca043ae2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r079ok : r079.all solveJob = true := by decide +kernel

private def r080 : List Job := [
([127,254,508,5461],0x71175b71d600025802e1d44d40c71b7a0e3023ab28002ffac7681c630888e3ac224380018c8a50c10fbc8b868025ac05da8bab287b0e0007b2298a0e08c3aa001d2eb1db0b28e3aa2000888a62838230ea8006eeac62e36ea1a08a02034000338adc11404070a0001f656e280e140002e6adc5c044280006e55b8a01c2f8006095b8a00006856ec8a040004864f1aca280001a15b1a284240012924f42282c90822885840002eeadc510a00011656e08a02184000338adc5080002e95b8a214000226adc504243080007e55b8a10be0012256e284180008c2b6861141f090308001d04ae29f090308002024ac09a83f7801312ab1c4281103ae28608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r080ok : r080.all solveJob = true := by decide +kernel

private def r081 : List Job := [
([127,254,508,8128],0x5c715038c5921b60714f39800103fe007dff3803507efc61440d31b40e31921c44f340030058a0444941c6912d9403001e4133c65d5480c01bdfc4a5b5d159c20611844f35d70300065517d40c238c2279a002faa9fa8b879ac1020009092b01010fdf8c226a8014fff1f8dbacaeaa08bb0a12ca0849408000fa49eb245003592b6961921045e84f216506100060095c4d416c12810cae002f856d02228200d820984c65754007a2adc52fb2baa38a0029056e0630c907bc233c0006040c00d01ff6b269020022092b02e4fe202ca043aaa8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r081ok : r081.all solveJob = true := by decide +kernel

private def r082 : List Job := [
([127,254,1016,2032],0x896165102217dd0018616296217dd000c456296217dd000c41641258443849218411608594184001202571444048e2870c087c92185940014924f022125440013caadc4f6162617d02db2036215091d9550003642b71032baa48e2c3024861650003a4938d9550221259550005922b714130bee8e28008c15bc20985f7471400462ae051430f92408c2ca000d492bc42810eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r082ok : r082.all solveJob = true := by decide +kernel

private def r083 : List Job := [
([127,254,1016,4064],0x247148118411608594184001202570450c0e307284a154001b24cc0e1c00131265238a0099056f61b04284a8001c932825049c000007fd238a003b056d0e1281828035155bc2086070e50972f00001249f00001f87004a07fc01b6499e1c000c1265238a00ec156e2f30d93010e3022ca0010892bc42810eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r083ok : r083.all solveJob = true := by decide +kernel

private def r084 : List Job := [
([127,254,1016,5461],0x6515d534a71824541b4115d531811d0018756317186dd44f3584217db303089083040003212b83651608800042895a1345064f220606100054495e2000816454085b0432806ca26a0c000fe229ca30a1a2aa0001a92660ca2c00856ab1c4281103ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r084ok : r084.all solveJob = true := by decide +kernel

private def r085 : List Job := [
([127,254,1016,8128],0x25f7481c540e3109303043822ca000dc92b818d13e17dd6d822181d25c60811651c5b0007493365b2094460010492f13486c4007ec2570310c0db043822ca000dd12bc3ce10b28308003004b02c2043ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r085ok : r085.all solveJob = true := by decide +kernel

private def r086 : List Job := [
([127,254,2032,4064],0x217d85942608476490e121b6142504590f122a0caea800cd55b8a17d85942608476492216c37585094000f30ada1825945064862126070f206100084095c504b2baa38a0023156e296575471400460ade515b0c9548700909e6800842b14424c043820022492c0b2810eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r086ok : r086.all solveJob = true := by decide +kernel

private def r087 : List Job := [
([127,254,4064,5461],0x40e31170f34575b4864f4cb3836483d0ca29a0c908b0cc040c20009012b822c33010308002424ac02fc1ffc20ca20133aac728a0440eb8a9a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r087ok : r087.all solveJob = true := by decide +kernel

private def r088 : List Job := [
([127,254,4064,8128],0x1821919826122011944f4ce61b7897d38597e02471400b40adc4d58cd863bc9b6fa1e2595d50011d517365f00358206884c25d1401942adc4d732c3ec9238a84188195400470589508480d3000f496291505b09a0432a800beab1da1651080e7de7195492030029ff13030825b00d042b7945535341f5091c5590826001742c522a1650b0e04c00522589501a6001192c80442812a18e8a011d55702ca2810e2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r088ok : r088.all solveJob = true := by decide +kernel

private def r089 : List Job := [
([127,254,5461,8128],0x1141945868ac34000230ad80224933b0d14195d44b0db41179c216184001202571416810d8007615b8a0f3842c308002424ae200fd88a60e30aa8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r089ok : r089.all solveJob = true := by decide +kernel

private def r090 : List Job := [
([127,508,1016,2032],0x500000155f00000055fe421800349298430006b253086000da4a610c001bc94e58000020518000040580004441400008058000448140001005800045014000280580004601400030058100017002c0002700b0000a002f90001524f000152570001724f30860011a4a4000392b98430008f252052924bc0001553f908001c9290000a49e10003d2520001495c2000764a4000392784000fc948000725707800004948000524e0001494800052560000c948000724e0001c948000725601ec557c10001055e35040004158f80001493c00054958000724e0001c958054040a35e0000524e00014958000724e0001c958040080b4000d105f000029270000a4ac00039270000e4ac01f8805800092058000900500005017c0006a0140001805f0001b00500008017c0006e017c000700141726499cbc0006125f2c2e81c6202616580d970921850a80d8592400da927c0c5d520611859420380484920006caab91851dd5700f0a2001b555eae01e1440036aadc55004949338514591845d50013692f4595d5000d6933865136100f0449f821e5941840015049f4595d54491e13cd00122aaf95509e6920019955ea8923c279a0024556e13cd2400332ad8d4595d54491c584f340054aabe554279a480066557aa248e2c279a002a556e13cd2400332ad8095040a3516575512471613cd00152aaf95509e6920019955ea89238b09e6800a955b84f349000ccab602542028d16575512471613cd00152aaf95509e6920019955ea89238b09e6800a955b84f349000ccab602504028d18465d5600048a02ec3586554491c584f340054aabd509e6920019956e248e2c279a002a556d000e74016232eab0cab088e28004260162baa330cc2438a08004280170ca309a073dc93f10a243ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r090ok : r090.all solveJob = true := by decide +kernel

private def r091 : List Job := [
([127,508,1016,4064],0x36204190e17605dc61038c49e690c08b28002f493e06205d579c20611842c4a279a0023555f0c924302288435d581170005724d01c44d0081c49f15d50e121d4445d5610b2279a48008d557c32490230a221c2baa88009249a0ba89a010dc93f042ca0c20009024fc42890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r091ok : r091.all solveJob = true := by decide +kernel

private def r092 : List Job := [
([127,508,1016,5461],0x1038c65755d5ce31015c6c0055914e5571b5d811074e300055d58f1b7503c426caac4272cae8410aba0000e822810a0c32c2e800030499cb082e000c925f0007e88a8282ebe86000044146000010146800c0000037002c0814682240000037000000c40128105821800008051800011051a09000a10146822400000a70000022401282051aa870000921c00020890000401401a010501722abc0a7aaaf02c41f9e002f4926410303f7c0119eab1c2109103ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r092ok : r092.all solveJob = true := by decide +kernel

private def r093 : List Job := [
([127,508,1016,8128],0x160000124be0000024bed00017f8fb60003fe2f68000bfe70000ffdc0003fff0001000c000400582610001093380000092e009a157c1308000a497c20001893384000424b803b155f038c516c6600035127b1b6110009549f140c617552fba89e68e2800bc55bc2a85115f74f340056aabe1f74f3471400482abc2d092ea229e6800d555c0b0890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r093ok : r093.all solveJob = true := by decide +kernel

private def r094 : List Job := [
([127,508,2032,2044],0x58758c460004082b90b28308001d093f0002893e330002040c00a124f72b20002e49ec8000992bb20002a4aec81840008924e0000c93c0005493c0c20004492bb21a20000a8814688000292051a20000a8414600004014688000291051800008051a000210146800082051888200020abd082320000921c000004f003e040c01902b100b4041408b0fc703660fde804652ac60c62300020415c8594184000e849f8001449f1800000818013249ee440c00018028d00008c028c00014028d41000198828d00008a028d000092028d000089028d000091028d0001200a340002220a340002420a3645800007e38016100a364590000493200407e38026080a37640002524e459000009330001493200807e3804a040a31159c0009494d980008c95d980009495d980008c93d980009493d9c0008494d90000093200407e399592000564a6c0000a4a6c000064aec8000a92bb00001927b20002a49ec80002924e0000494c0001492bb24c8000493284f000702c5080002487000092640002003005c0ac40350fc70245040c0e7c10506ff0fdc1fd8aaf4286081bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r094ok : r094.all solveJob = true := by decide +kernel

private def r095 : List Job := [
([127,508,2032,4064],0x2481165217dd40c8680006554a0baca902018007b54a0bb03881c620610000084ca04000061338204594003ba49f0312584810001c558d9465b20318485980006d495d94424b3006001fa4a6d0c0e226b2010d893e408b290beea1b5190c003aaa505d44d64010b927c2ca0c2000742500b2890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r095ok : r095.all solveJob = true := by decide +kernel

private def r096 : List Job := [
([127,508,2032,5461],0xbc6dc11441d38c00157563c6dd402428000a22a09ca104282ca0004a08a0be86800081050028aabe0b28005e926810ac320002040ecc6230002041400b8fc7007e88a405b83f701cbaac6109103ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r096ok : r096.all solveJob = true := by decide +kernel

private def r097 : List Job := [
([127,508,4064,8128],0x1985e20611670002d099408caeabce1c1b8420642c1e180121549432c08a9e720261204657428108bee80095547408caac3c430f86c202430360024841510b0a20e86009055272aa145f740032aabe5570364c2810ea21800e554b840d864910ba8800d955b022e0fe02ca243ae2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r097ok : r097.all solveJob = true := by decide +kernel

private def r098 : List Job := [
([127,508,5461,8128],0x70811639e20611000030932810000084cf9000060133c590100019244a0471b40002504c808107ef031643620005c64fca0718001282272b68000bfc7db0001ff17b00007fcfb00007fef00017ffe00020018000800b700004453038c5b6000b193e060057a499838c2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r098ok : r098.all solveJob = true := by decide +kernel

private def r099 : List Job := [
([127,1016,2032,4064],0x2035c5034300a2000660051a060511440d3000632028d09b0210b22000ad005e06c2c0a22881a6000ca2051a11205d059c0c4024279a2c4cb108868012649782160f34589962134008724c806b1f8fc008f900c17540d08818c9e6a70c0cb8003012672a8a220698008d84146844817416428402b1132c0b0a08f1c63228008955782160f34522265884d0024c92e01d47e401d71400a2880a3429b80945c8445d05901e6c22b0840cb02c283c21c632280091557b03029f0c0c000b849984581962134005724b80931f90175400ce040b00c511066181865042840000c5528279a00492ac828c0c288328224ae420f38718003c249f2842fba79a00242a9e104283a79a002a2abf2f20892bc043881c60010892bda07c0e430288000daaa70259041610b2438aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r099ok : r099.all solveJob = true := by decide +kernel

private def r100 : List Job := [
([127,1016,2032,5461],0x38b868adaca20228e80093ab1e36eb80830611142159cc427a0118517d0001555e005904505061140000024cc504000524bc000d111505f60005114fd800012051800010051800008051800011051a000210146b0800020030020aa9c01182051ac20002aa9c00a01050169aabc06ce49902c21f9c0bdcfc7800d52ab1842440eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r100ok : r100.all solveJob = true := by decide +kernel

private def r101 : List Job := [
([127,1016,4064,5461],0x1561c50d15d6db279a830ca0180049249ca21b08001beab1842c9103ae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r101ok : r101.all solveJob = true := by decide +kernel

private def r102 : List Job := [
([127,1016,4064,8128],0x1028623ec2ca38190d0000da493961440f3561a908afba0029555e06b2c2eaa84bee8e2800f055bfba38a0018155e6a12f8e2a85a0426001e42c80442a12e8a008a5570283243ae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r102ok : r102.all solveJob = true := by decide +kernel

private def r103 : List Job := [
([127,1016,8128,1023],0x99e6aaa3c56173c00003f3801dff0f475e2aea9ea6aae8a0008fc1c00b3f8700581f9c024e499a9a2a6eb6)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r103ok : r103.all solveJob = true := by decide +kernel

private def r104 : List Job := [
([127,2032,4064,5461],0x21d1847185d038c61551c14c75b4d9603399620221000f125634d960e6c20ca110001a923e194220003524fc881b0cb10becb0cc0c0007b22a0bc32000e926810b0c80001247cbcc200012552700000493f2008a88a4050010501e73f1f00283aac82ca303ae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r104ok : r104.all solveJob = true := by decide +kernel

private def r105 : List Job := [
([127,4064,5461,8128],0x321968a0caef22586822f0c479c580046923c5e58b4160c0048aa4c5079a188f38b000a524f88041a229822e30aa8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r105ok : r105.all solveJob = true := by decide +kernel

private def r106 : List Job := [
([127,8128,2044,8176],0x2aa1889c0008041400d0ab1862270002010500342abd06081aabaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r106ok : r106.all solveJob = true := by decide +kernel

private def r107 : List Job := [
([254,508,1016,2032],0x430130104b2ba160001a2aee50c04300019557612180009cabc161921066124861038c60864960881e718661000932581810c362324b000292ac78c06cb10920024e4af8c06c9ec424800a992e0930c04311324c268064524f818c28c086c4609000e9564071b10920015e4b00e346124002b49706088986044862264985134024f127b10892c1103ce22000624b80e36113e1240042c9701c68c248005692e0930c0890c44c930a26804ac251808796506100056127e0b301243089e6ad90cb04c200260ac810a26bdb2438c1200262ac828c0412c4289a010fc93e18192488188513cd59550c0002f55bab2180007caba364871824011d557c4f4321b04c200238ac028c0412c4289a017249473012430b2279a86090e1000ea560144d4440e12180085ab00a30104b10a26803e2251c42e93010c4289e690c130a268019b251c42890eb8a18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r107ok : r107.all solveJob = true := by decide +kernel

private def r108 : List Job := [
([254,508,1016,4064],0xc10fff80007fce000100180003fd20001ffb80007f920000ffc80007ffe000100080007fd20001002800080060001ffc80008002000200280d88ab681844b6000b44ac896c0017895912d8002d12d96c0017896c500007fce000100180003fd20001ffb80003ff20001fe480007ffe000100080007fd20001002800080060001ffc800080020002002a000000ada061003b81279113cd616510121a2b90e130a0718540ac2892006d925f0a22812da2b904c281c61502b0a24801b04998908424a071889108009015e092bab010822a92009c9266043ce1c308002a125f10a243ae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r108ok : r108.all solveJob = true := by decide +kernel

private def r109 : List Job := [
([254,508,1016,5461],0x184085ce1c544d51c20485f6d2438e8005f005da4865c74003b602edec2cc930bee1c00000fdc014f001dbca7037593800001fbf195000b3600f0424555c6d2ea041c488c28420e98004deac70a36eb0110b24b0001288a522b0442732b9238a8258848000ba49f04b2c10c324c20018c4ad0c42c8004912b42580005c256824866160714003c495e490086155f0496484b0000b84ad0c42c8004912bc90490cc038ac3300b0b0003c24af24803c42b1029e0fdf0400cc2ab1c210a2440ea8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r109ok : r109.all solveJob = true := by decide +kernel

private def r110 : List Job := [
([254,508,1016,8128],0x5483046d0892eb8001e000f6eb8810c2aa182000dbfe9da1d7115d540960845c0023fffe811b4bae20c2aa18002fff276865d71124f60e5842e4ba8a0e12002f1266174097514090017c93201441fba040080ffeec25015b5c6146224904aeaa2408003b925e2eb86b0aa80097fe276865d71124f60e490814ea282eb24840a75c45024861c184751000f0ab600fa3f3806807ef014830400a0ffcfb6200e165220475c4493d839720961021d4502586308e2cea20027156e043a8924202000c249785d025d291409001a893202501fba5014c00dc7f8f86dd712606422b1284242e8ac9218411490c12800076aaf4908308a2180f206100052127c113d0c12418c122800bcaaf8b048e2800602af8b301c301e6b02000d124fc1023249063000300ac407f87e70269fe202c2243ae2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r110ok : r110.all solveJob = true := by decide +kernel

private def r111 : List Job := [
([254,508,2032,4064],0xe16d441d2095939a0e0711408001c2aba82510e031c651408001b6ab6941b0e151d2000550aea504528586575942217dd00121563961f7513cd00121554175944800690aba96165032217dd45b42145f218594000f24a015113d96a141d619448006c4ab694114a16195d650885f740048558e587dd44f34004855505d6512001a40aea585940c885f7516d08517c861650003c92805444f65a8507586512001b10adc086512598101da86071038c0021025696575513cd00122ab6921165754f3400482ada5165754f3400480ada594080e2c303881c6000f492c0b2890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r111ok : r111.all solveJob = true := by decide +kernel

private def r112 : List Job := [
([254,508,2032,8128],0x4086c961209300028558e194112484303881c60009412b490230b288223a000207ff881c60012892ba3c19cd9e4122b619e41c8a82285c00068562007e1fbb892195444401aa494f103891c5683688005615b48acaa8801d492d83ce1c6000789280b2890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r112ok : r112.all solveJob = true := by decide +kernel

private def r113 : List Job := [
([254,508,4064,8128],0x24740e3214482616606c3709850151318650070a089240903ce0010d2480b0cae80818485d44f34006eaade5824715038c85120916181c8491585a02060e17dd5113cd00242ab6940c15161400812a93942fba89e680095557ca17dd44f34004aaa3e515b0c9548700909e68008455b4905430124382002552500b2890eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r113ok : r113.all solveJob = true := by decide +kernel

private def r114 : List Job := [
([254,508,5461,8128],0x81e7154d481c20715038c20511474c5536490d9c921864002e927ec324839b21740959c640024095a09559c64002c495c0915c6d0212420cae92096080c0047116e520940002924ce1948250000302569420000b856d0a80002892b4802562290161fe1c08ac3f7400af6ab19a0ca2438c2aa1a608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r114ok : r114.all solveJob = true := by decide +kernel

private def r115 : List Job := [
([254,1016,2032,4064],0x810018000080a00012018000440a00004028000500600008028000800600018018000480a00010028000500a00020028000600b000002aae00002ab80eb2ab7e4218003524b8430006e497086000d493610c001b926e5e0003124f95d038c40406c88c12442a1501b0b2c120067925e062021b64460922150a80d8596090033893396082614330120017d520249e6c043269200899267043cb28308002a125e10b243ae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r115ok : r115.all solveJob = true := by decide +kernel

private def r116 : List Job := [
([254,1016,2032,4088],0x32eb000004060042aade0000100c60000080c011555700a824adc63242eaa86081bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r116ok : r116.all solveJob = true := by decide +kernel

private def r117 : List Job := [
([254,1016,2032,8128],0x1b4086cf34961020900091563844921011859442bc0e20718002b24ae8caea90308f3882084e3195d500158ab7046181c40c41279ac902000a6499432a88010824a7279ad92e3279a8203a165754004a2adc2181c40c65b3cd2590012493291595401fa496c083ce1c6000949280a0c90eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r117ok : r117.all solveJob = true := by decide +kernel

private def r118 : List Job := [
([254,1016,4064,1022],0x76000024a360000648f600002492e4b0002649772b0002049972c9cc200028497c000a497c000849900707e1dcae880008556ec80007924d90000d251b20002c93ec80009249b20002c91ec80004491e6b8c000007fc80036493eccc000084b4cc8001912d3320006c4acc000024b4c0000a4acc000004b4c000084acc000004af0000644ac000092b332c22c00010050026556c00015478014000010700000c1c012955700d607fc09a9f8703f81f9e86089bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r118ok : r118.all solveJob = true := by decide +kernel

private def r119 : List Job := [
([254,1016,4064,4088],0x9cc320000551c00a87e7c3a859418439180000496990001525660000025a640005095992c00007e1c009c1ff00e19267000001ff0022126633000207fc00a2497725980008928d9180011927d980008924d980009923d865640005924d80000928d90001649f60000249360000648f640001524780002a49e020c0ffd99800004969900015256640000c0958000025a0001095c0000c49599000000aae8414838000012e00582ad803d03fe02e8fc381b78fcf402a0aab7059420610e4320002a4acc000004b4c000084acc800060ff804c4933800000ff8011093319000103fe005124bb90c80007096990c00008018d000110063000008063580000fc380120406017049699000152566580000fc38012025a64000384acca0001812bc7580000fc3d00066495992c90002a49b648001724bb00001251b20001e49f600002493640005923d900005491c000124b80002a49f640000015b429070000800c00004050000025c01a055b00af7e1c089c1ff04611f9c17955574286081bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r119ok : r119.all solveJob = true := by decide +kernel

private def r120 : List Job := [
([254,1016,4064,5461],0xb515c60850475b6fb08104a6c2040006355bc104b2c1080006255b4b2c10fa0001e157824b041e6a8ca043e003605752c1079aa328100030856e2c92c108006e6ab1842c90eaaa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r120ok : r120.all solveJob = true := by decide +kernel

private def r121 : List Job := [
([254,1016,4064,8128],0x920459485f750321a00019aa302eb0a40806001eaa382ec081c62161651092cc018007d24db28cb64063090b30000d9251b40c10c9e68007aab20c06b8c8047049a0388188184000042568100001096a181165000ef24bcb00001249a00001251a2430005a49a9652040000025a0001096900000496d94000024934000024a2811400672ab7f750a06c8005ea8beb6428c86001eaa37acbe408c2ca00091549ca7dd0007aa8ed64050524cc2ca0c2000744980a0c90eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r121ok : r121.all solveJob = true := by decide +kernel

private def r122 : List Job := [
([254,1016,5461,1022],0xaa86089bae36),
([254,2032,511,4088],0xc2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r122ok : r122.all solveJob = true := by decide +kernel

private def r123 : List Job := [
([254,2032,4064,8128],0x7216091d038c84844940e43038c0006492b832d8703848a8b0ca14438215913cd001baab71610652413020408f387180041491f28517dd3cd0012aa8f10e085d44f340060aabe52f204224c0810e08718004d49402ca2438aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r123ok : r123.all solveJob = true := by decide +kernel

private def r124 : List Job := [
([254,4064,5461,1022],0x2aa182265bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r124ok : r124.all solveJob = true := by decide +kernel

private def r125 : List Job := [
([254,4064,5461,8128],0x1847d454438c85150d7554dc59045200055526c586836b12ba2c864961e70004e923c1164324b0f380027493d081288047eab19c2892438c2aa1a60ada6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r125ok : r125.all solveJob = true := by decide +kernel

private def r126 : List Job := [
([254,5461,511,1022],0xab0baca26),
([254,5461,1022,2046],0x6985aac2ca26),
([508,1016,1022,2044],0xc2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r126ok : r126.all solveJob = true := by decide +kernel

private def r127 : List Job := [
([508,1016,2032,2044],0x4f7000155597a70002055d7a700022559a08eb041c7a8a0000921c00022270000a81c01724998aa1c00024870000020c0120499800084973088800182512220006893c888001925188001b24f2220006095620006894e0002894620006495620006c94c0003251000089540003255b22000624a6880022927a2000824b788002292ba20008e49f0002a4a62000664a688002392b88001992d8000a92d8000b9298000b92d8bae2b28a4200022abe00020abc01224998a0000821c00012290000921c0000887007a126628000849730888001a24f2288002324f2288002225388001b25301de3f1f880023927a20008e4ae280001855980001a5598a000065566280001855d200bf8ab1079e1f9e840883a001e5576840883a001ed566840883a001e9576ca10308ea0002ad5760a1823ae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r127ok : r127.all solveJob = true := by decide +kernel

private def r128 : List Job := [
([508,1016,2032,4064],0x5135244080005f55b6a481a040003baacc5080f26161a182144f35000032ab3135a0400020aaeb5a0400021aacc113d28048401c8558a584602214185944c0b9081c62481a181100118937031032481a0851001749370310d9240d0428800bc49e0924408150a24aa015724ae8d30a0964812079c0017ea9306984f34003524d05941240d0c089a0029926da832432dc303821243260012055b8481a066144f34006f24ea4881940a4612595403f7493d130110a0964812079c0017ea9304980884f34004d24d05941240d0c089a00291275a832432dc303821243260012055b92212068198513cd0020c93a9220650291849655010d1253021e70e1840015124fc4d49034080007555dda30387c282e819186040946181020610005415aa503a1206100048159c61808409658113c4850001315639404227c2812002b2aa405d8fc74b30110a04b2a8090e92bb68c0e1f0a0bb0bcd24829140764d2200023ea9723b24910200029d56e20400023aacc61810250c8002e2b341282232502281e242003c0ac52840f1218198081210020856603ea7e3a598088502595404f6496e040f8495d5020003cab4039086ba303c420ca0421240032555a5948121000a156601327e3a6022140965500ac5253010812caea908424b2a8013e92d842c92eb8a18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r128ok : r128.all solveJob = true := by decide +kernel

private def r129 : List Job := [
([508,1016,2032,5461],0xc200008227ea2000888a6880023229a2000888b620006c8b5080003fff000002a028000a229000082260002c8a6000288b4000322d00e02abe27a0f9000121566283e8100018556604080009cab3141f408000c0abb0c08100019d56618102000332aef907d020003caaec08100013d57503088a108004924f4088a1080048253e2f20c0004855d830000c956e08500009cab30c080004e55d860400027aacc1184020e929d9468229a040004b5578a68100012955e18100009eab2845084017c495d14d045bc80003c55d8bc1a00012156618100009caba8450840180c93d842c00004e45308500000988b5082308020592b836a144000d116d9440845084003c495a061110d0840030129c0885d5040070f563b42fa0000688a8288001b22940c2228420012493f0b288443421000eb24f022175410021d55ac2c30889e6a5754715c60874006aaabc4d6495d51c571821d001e0ab72718e3ac100029556e2012fc0061619022175410006bd5ad8230baa00088001b04617440010e00b0b0c22079b02823a004200160442ea8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r129ok : r129.all solveJob = true := by decide +kernel

private def r130 : List Job := [
([508,1016,2032,8128],0x44450001093300007ffe0001fe580007fd78400057ff20001ffde100016000800080078400057ffb840005800a027124cc51840007092f84225b0005c4a32d8002e25522290308000009448000049450225b0005c4a24000004aa000092acb6000b895403d849990225b0005c49e4000024a32d8002e251225b0005c4a6000012a800024ab2d8002e25501189266281840008892e05cd553e11114200001251d8001a2512000002550000495760006895402c449980003fff0000ff2c0003febc20002bff90000ffee000140010001000f08000afff600014005012c926628c20003849702592a9f09080008aaf800082afda800082af0022ff1e0002ff9c0003f8b8000bff70000ff2e0002fffc0003feb000100040003ffb0001000c0004005308da2000c893c88b6000c894c8022c2ac6279a811060002e2acc4d4088300017556626a04418000b8abb0220c0005d55d830b28818426140e80985b448400031558a04250320548851240166495d1e6c079af3882038c6c8721809001b8ab7c40c4f35b2192400302adb5b219240030aade4d00464933031944f34003024ed944f34003524ec116552403b0494c0879c386100054493cca279a85f7595d52400562adc4d42baa4800645596a17dd6575490015aab70aea920019556608b2a92014b24b828324bae28698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r130ok : r130.all solveJob = true := by decide +kernel

private def r131 : List Job := [
([508,1016,4064,1022],0x712a0e2889bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r131ok : r131.all solveJob = true := by decide +kernel

private def r132 : List Job := [
([508,1016,4064,8128],0x10281238a0018aaa8281238a0018aa2530a06321c3012c3281079c38c0012a48f95d09cc2248e1970381a10be4a2c1a006d55270cb7887d0000ff07ec241280786040e300056128021209314005daab70d1358821449358001f2a97942fba48e2800955478217dd24714004aaaba594080e2c303881c6000f52500a0c92eb8aa8698288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r132ok : r132.all solveJob = true := by decide +kernel

private def r133 : List Job := [
([508,1016,5461,1022],0x2aa0e2889bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r133ok : r133.all solveJob = true := by decide +kernel

private def r134 : List Job := [
([508,2032,4064,8128],0x1020002aac000000aac7c8430006c91f0a018004e4918430006c9270a018004e495cbc0006491f2bb90b0800061549cb90b0800061559cb90c0e3080009154de43038c20002455770ca071885b261199612442b1e68008d55b2324b0a406910b24802b892b62021b85125920661036e230924000ad55b4084b0a43022690c9200ce24a7043cb28308002a249f2c130c023109289e6c04310baca2692007e24b82ca24bae2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r134ok : r134.all solveJob = true := by decide +kernel

private def r135 : List Job := [
([508,2032,5461,8128],0x7aa26e28408a9c6000aaab5a26ab0cacf3840873200020fdc009092b006688a7272b2ec3281840008c113948184000a493200e7557e19464db890f0001824f0000094fc0006493d0f00003f0700242abd0f2cc1c002aaaf002efc1c01482b1012cfe1c05643f7017f88a40920fc70302aac50cb8c2aa18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r135ok : r135.all solveJob = true := by decide +kernel

private def r136 : List Job := [
([508,2032,8128,8176],0xcaae9ecc00000fdc009aaaf8c00000fdc009aaa779c8594184000e924f19000107eef0017125319580001f83801307ee0098495b930eb32ca108221600007e0e00481588025954f000001256841580001f838013155f05600007e0e004c558809f87ef41002e3558f564175610001d558dd60003551774a0000baaa6e0000aa1ec880000155e004ff8380834453598000924dd98000924cd980009245d980009244d86564000164878000a49900009226400022497008f0fdec8c0000494cc80001824f00000944000025380001924f32000002ac4000092bf00020abc0088aa742a070000889c000010f004a2abc03c03f701c4fc1e80349aabe0cc00000954cc0009251320002494cc00000944c0000094cca80008093ea0002124f325920005924ec0000926ec90002c923640005245d900005921e0002926600029224000248f900008925ecd240000024f0000493eab1000010140002005004a0abd0fffc00002270000081c0128aaf0120fc1c0a403f703c0aa9c284cfc74286081bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r136ok : r136.all solveJob = true := by decide +kernel

private def r137 : List Job := [
([508,5461,1022,2044],0xc2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r137ok : r137.all solveJob = true := by decide +kernel

private def r138 : List Job := [
([508,8128,511,8176],0x306400041fba0460001524f41822abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r138ok : r138.all solveJob = true := by decide +kernel

private def r139 : List Job := [
([1016,2032,2044,4088],0xc2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r139ok : r139.all solveJob = true := by decide +kernel

private def r140 : List Job := [
([1016,2032,4064,5461],0x10c2e70e2a2688e290bedb8eaca20888c324b8e80124001db8308eaca208b0c92e3a004effc768000b001dbda7137493800007e3f091000b37f8d157186d974e65851020474c0021556a811b750310b2490001288a72a8a43109ca0c90c3432000e493510b0964884002e929e58419200025923c9648840034925e16480007249396130104c10900029493c0618fc7430021daac510b28c0ea8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r140ok : r140.all solveJob = true := by decide +kernel

private def r141 : List Job := [
([1016,2032,4064,8128],0x1168100008555b04586484a0850619450000f4933141282141859449031f0c072605c841031304288008c92f82181c26180800159563842608510011126201da7e3c0c436e130110a2002f24cd24205428c04aa01c3493e8c46181e20440e657550381902428120031553f2aa146070384811024007aaa4a5955c302040800215567721204000daabf0c0e0c2201920031554610c8100032ab0a4865029186025954049e925e144301ec9c964f0008926293ce428c0832818442146025e2060020a49f94289280006554fe430224088000a955f91c5460210245001aaaa70a30204080025558c0664fc78188b704240eca2003024b6471595d544005249aa19291655016e2493021e70e1840015248f092ba4206428a0221808000f9256d6c81a040003d556a040055aab3b8118505d1860409650a30204900025493d04a03229408227890800f055b00cd7e1d2cc0442812caa0221494e82145d40002524cc206e14505d03230c08128c302040c2000a85634a074240c2000905600c10908a04b28404426228122800d954b2b28410982228000a955b01917e1f2422caa0236494617dd44f3506504aea948c0f204800ed24f810f3870c2000a9247aa48a440e424b0545014003b24d0108512430045aa9f2214089e680066a93812041c300047559a1c8588a00011926804210a220600f1557f2a80a7124d85f7513cd652bab0110a28120035493e043ce1c308002a491f2a80349256090ca2eb8a18288da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r141ok : r141.all solveJob = true := by decide +kernel

private def r142 : List Job := [
([1016,2032,8128,2044],0xbaa0002ffdc0003f8b8000bfff0000ff2c0003feb000100040003ffb0001000c000400501142ac60002223dce92000c24a7a48003092d48e2b087400222aca45610e8004555948ae30874002e2aef1843a001755750a182889bae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r142ok : r142.all solveJob = true := by decide +kernel

private def r143 : List Job := [
([1016,4064,5461,1022],0x2aa182265bae36),
([1016,5461,1022,8184],0x1a5b0aaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r143ok : r143.all solveJob = true := by decide +kernel

private def r144 : List Job := [
([2032,4064,5461,8128],0x288aa9a8a90001300050aa26ba818a268a0e28a8c2000aaac59a2440a2a881150002f11d00871759150d0041ffe33514156110214000e4473151c5440036556b340818451545000064453151c544003655831513556d045759b5d0000f2a9b04580d9400030aa9c586d9400030aafc576dc597400048aacc506d95c0030aa7c5641700092a9267140001c49bec66d045c5d6400030aacc5759000092a93b45064012c495c50190459400018ab0c11619210000c2ac71619400024aa9c11597400024aa6c5000032aa31619400024aafc565d000092ab314195c0024aa7c5641700092a9284504cbce000552478b0ca163d0000df87003288a72f38006e493c0b0cfc78015ceab1ca2e30aa8608da6586)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r144ok : r144.all solveJob = true := by decide +kernel

private def r145 : List Job := [
([2032,4064,8128,8176],0xf01c0003c17c240e00011138015d55e61180003125e460000c4999180003127e460000c498e0000c4a1e0000c49ae0000c4a0c80014945c2a70000043c0002a070000200cc2001c2ab1b3a0006923fa0006927fa00069247a0006924fa00069287a0006928fa00069257a0006929629840005558d86100076923c4f3575100011558a14110740098aa7c4d4185dd5a08000faac6e4b0420e801a554989ad0a0883a0020557e0cb0ea8200032ab1c92c1083a0066556626a428220e80081553830ea8200032ab14b0420e8016954da960841d0010aaa321411d400040ab1d821d400034aaecb043a800075555c10ea000185587042ca0c23a8000c1565822a1823ae36)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r145ok : r145.all solveJob = true := by decide +kernel

private def r146 : List Job := [
([2032,8128,511,2044],0x183200023f1d8216c2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r146ok : r146.all solveJob = true := by decide +kernel

private def r147 : List Job := [
([5461,8128,511,2044],0xaa48e8000a229610586c2abaca26)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem r147ok : r147.all solveJob = true := by decide +kernel
set_option maxRecDepth 8000 in
private def schedule : List Batch := [
⟨r000,r000ok⟩,
⟨r001,r001ok⟩,
⟨r002,r002ok⟩,
⟨r003,r003ok⟩,
⟨r004,r004ok⟩,
⟨r005,r005ok⟩,
⟨r006,r006ok⟩,
⟨r007,r007ok⟩,
⟨r008,r008ok⟩,
⟨r009,r009ok⟩,
⟨r010,r010ok⟩,
⟨r011,r011ok⟩,
⟨r012,r012ok⟩,
⟨r013,r013ok⟩,
⟨r014,r014ok⟩,
⟨r015,r015ok⟩,
⟨r016,r016ok⟩,
⟨r017,r017ok⟩,
⟨r018,r018ok⟩,
⟨r019,r019ok⟩,
⟨r020,r020ok⟩,
⟨r021,r021ok⟩,
⟨r022,r022ok⟩,
⟨r023,r023ok⟩,
⟨r024,r024ok⟩,
⟨r025,r025ok⟩,
⟨r026,r026ok⟩,
⟨r027,r027ok⟩,
⟨r028,r028ok⟩,
⟨r029,r029ok⟩,
⟨r030,r030ok⟩,
⟨r031,r031ok⟩,
⟨r032,r032ok⟩,
⟨r033,r033ok⟩,
⟨r034,r034ok⟩,
⟨r035,r035ok⟩,
⟨r036,r036ok⟩,
⟨r037,r037ok⟩,
⟨r038,r038ok⟩,
⟨r039,r039ok⟩,
⟨r040,r040ok⟩,
⟨r041,r041ok⟩,
⟨r042,r042ok⟩,
⟨r043,r043ok⟩,
⟨r044,r044ok⟩,
⟨r045,r045ok⟩,
⟨r046,r046ok⟩,
⟨r047,r047ok⟩,
⟨r048,r048ok⟩,
⟨r049,r049ok⟩,
⟨r050,r050ok⟩,
⟨r051,r051ok⟩,
⟨r052,r052ok⟩,
⟨r053,r053ok⟩,
⟨r054,r054ok⟩,
⟨r055,r055ok⟩,
⟨r056,r056ok⟩,
⟨r057,r057ok⟩,
⟨r058,r058ok⟩,
⟨r059,r059ok⟩,
⟨r060,r060ok⟩,
⟨r061,r061ok⟩,
⟨r062,r062ok⟩,
⟨r063,r063ok⟩,
⟨r064,r064ok⟩,
⟨r065,r065ok⟩,
⟨r066,r066ok⟩,
⟨r067,r067ok⟩,
⟨r068,r068ok⟩,
⟨r069,r069ok⟩,
⟨r070,r070ok⟩,
⟨r071,r071ok⟩,
⟨r072,r072ok⟩,
⟨r073,r073ok⟩,
⟨r074,r074ok⟩,
⟨r075,r075ok⟩,
⟨r076,r076ok⟩,
⟨r077,r077ok⟩,
⟨r078,r078ok⟩,
⟨r079,r079ok⟩,
⟨r080,r080ok⟩,
⟨r081,r081ok⟩,
⟨r082,r082ok⟩,
⟨r083,r083ok⟩,
⟨r084,r084ok⟩,
⟨r085,r085ok⟩,
⟨r086,r086ok⟩,
⟨r087,r087ok⟩,
⟨r088,r088ok⟩,
⟨r089,r089ok⟩,
⟨r090,r090ok⟩,
⟨r091,r091ok⟩,
⟨r092,r092ok⟩,
⟨r093,r093ok⟩,
⟨r094,r094ok⟩,
⟨r095,r095ok⟩,
⟨r096,r096ok⟩,
⟨r097,r097ok⟩,
⟨r098,r098ok⟩,
⟨r099,r099ok⟩,
⟨r100,r100ok⟩,
⟨r101,r101ok⟩,
⟨r102,r102ok⟩,
⟨r103,r103ok⟩,
⟨r104,r104ok⟩,
⟨r105,r105ok⟩,
⟨r106,r106ok⟩,
⟨r107,r107ok⟩,
⟨r108,r108ok⟩,
⟨r109,r109ok⟩,
⟨r110,r110ok⟩,
⟨r111,r111ok⟩,
⟨r112,r112ok⟩,
⟨r113,r113ok⟩,
⟨r114,r114ok⟩,
⟨r115,r115ok⟩,
⟨r116,r116ok⟩,
⟨r117,r117ok⟩,
⟨r118,r118ok⟩,
⟨r119,r119ok⟩,
⟨r120,r120ok⟩,
⟨r121,r121ok⟩,
⟨r122,r122ok⟩,
⟨r123,r123ok⟩,
⟨r124,r124ok⟩,
⟨r125,r125ok⟩,
⟨r126,r126ok⟩,
⟨r127,r127ok⟩,
⟨r128,r128ok⟩,
⟨r129,r129ok⟩,
⟨r130,r130ok⟩,
⟨r131,r131ok⟩,
⟨r132,r132ok⟩,
⟨r133,r133ok⟩,
⟨r134,r134ok⟩,
⟨r135,r135ok⟩,
⟨r136,r136ok⟩,
⟨r137,r137ok⟩,
⟨r138,r138ok⟩,
⟨r139,r139ok⟩,
⟨r140,r140ok⟩,
⟨r141,r141ok⟩,
⟨r142,r142ok⟩,
⟨r143,r143ok⟩,
⟨r144,r144ok⟩,
⟨r145,r145ok⟩,
⟨r146,r146ok⟩,
⟨r147,r147ok⟩]
set_option maxRecDepth 12000 in
private def ids : List ℕ := [
0,1,2,4,9,10,5,6,7,12,8,3,4,4,4,4,4,4,4,3,9,5,6,7,9,8,3,5,6,7,10,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,
4,14,42,5,6,7,41,8,3,4,4,4,4,4,4,4,3,14,5,6,7,14,8,3,5,6,7,41,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,4,19,19,
5,6,7,19,8,3,4,4,4,4,4,4,4,3,43,5,6,7,22,8,3,5,6,7,22,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,4,27,42,5,6,7,
63,8,3,4,4,4,4,4,4,4,3,27,5,6,7,24,8,3,5,6,7,64,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,4,29,29,5,6,7,29,8,3,
4,4,4,4,4,4,4,3,30,5,6,7,24,8,3,5,6,7,31,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,4,72,42,5,6,7,35,8,3,4,4,4,
4,4,4,4,3,46,5,6,7,24,8,3,5,6,7,35,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,4,47,42,5,6,7,47,8,3,4,4,4,4,4,4,
4,3,76,5,6,7,24,8,3,5,6,7,106,8,3,5,5,5,5,3,6,6,6,3,7,7,3,8,3,3,48,9,10,15,16,11,12,13,3,9,10,15,16,11,12,13,3,9,
9,9,9,9,9,3,10,10,10,10,10,3,15,11,12,13,3,11,12,13,3,11,11,3,12,3,3,19,9,10,18,19,11,12,13,3,9,10,20,23,11,12,13,3,9,9,9,9,
9,9,3,10,10,10,10,10,3,20,11,12,13,3,11,12,13,3,11,11,3,12,3,3,26,9,10,18,123,11,12,13,3,9,10,26,23,11,12,13,3,9,9,9,9,9,9,3,
10,10,10,10,10,3,65,11,12,13,3,11,12,13,3,11,11,3,12,3,3,29,9,10,18,29,11,12,13,3,9,10,32,23,11,12,13,3,9,9,9,9,9,9,3,10,10,10,
10,10,3,32,11,12,13,3,11,12,13,3,11,11,3,12,3,3,127,9,10,18,33,11,12,13,3,9,10,128,23,11,12,13,3,9,9,9,9,9,9,3,10,10,10,10,10,3,
33,11,12,13,3,11,12,13,3,11,11,3,12,3,3,36,9,10,18,38,11,12,13,3,9,10,36,23,11,12,13,3,9,9,9,9,9,9,3,10,10,10,10,10,3,37,11,12,
13,3,11,12,13,3,11,11,3,12,3,3,19,14,19,15,16,19,19,17,3,14,129,15,16,21,22,17,3,14,14,14,14,14,14,3,15,16,21,22,17,3,15,15,15,15,3,16,
16,16,3,21,17,3,17,3,3,26,14,52,15,16,52,52,17,3,14,26,15,16,26,26,17,3,14,14,14,14,14,14,3,15,16,53,64,17,3,15,15,15,15,3,16,16,16,3,
53,17,3,17,3,3,29,14,29,15,16,29,29,17,3,14,31,15,16,51,55,17,3,14,14,14,14,14,14,3,15,16,31,31,17,3,15,15,15,15,3,16,16,16,3,55,17,3,
17,3,3,56,14,56,15,16,34,35,17,3,14,140,15,16,34,35,17,3,14,14,14,14,14,14,3,15,16,34,35,17,3,15,15,15,15,3,16,16,16,3,34,17,3,17,3,3,
36,14,57,15,16,39,141,17,3,14,36,15,16,36,36,17,3,14,14,14,14,14,14,3,15,16,39,57,17,3,15,15,15,15,3,16,16,16,3,39,17,3,17,3,3,19,19,19,
18,19,19,19,19,3,26,26,20,23,21,22,26,3,27,20,27,21,22,25,3,20,142,21,22,28,3,20,20,20,20,3,21,22,28,3,21,21,3,22,3,3,19,19,19,18,19,19,
19,19,3,30,31,20,23,21,22,59,3,30,20,30,21,22,25,3,20,31,21,22,31,3,20,20,20,20,3,21,22,59,3,21,21,3,22,3,3,19,19,19,18,19,19,19,19,3,
60,61,20,23,21,22,147,3,60,20,33,21,22,25,3,20,33,21,22,58,3,20,20,20,20,3,21,22,33,3,21,21,3,22,3,3,19,19,19,18,19,19,19,19,3,36,36,20,
23,21,22,36,3,76,20,38,21,22,25,3,20,38,21,22,58,3,20,20,20,20,3,21,22,38,3,21,21,3,22,3,3,26,27,29,18,29,29,29,28,3,26,26,26,23,26,26,
26,3,27,27,27,27,24,25,3,31,31,31,31,28,3,32,32,32,28,3,66,66,28,3,67,28,3,28,3,3,26,27,68,18,33,34,35,28,3,26,26,26,23,26,26,26,3,27,
27,27,27,24,25,3,69,33,34,35,28,3,33,34,35,28,3,33,33,28,3,34,28,3,28,3,3,26,27,150,18,38,39,63,28,3,26,26,26,23,26,26,26,3,27,27,27,27,
24,25,3,37,38,39,64,28,3,37,37,37,28,3,38,38,28,3,39,28,3,28,3,3,29,29,29,18,29,29,29,29,3,30,31,32,23,34,35,70,3,30,30,30,30,24,25,3,
31,31,31,31,31,3,32,32,32,32,3,33,33,33,3,34,34,3,35,3,3,29,29,29,18,29,29,29,29,3,30,31,32,23,36,36,36,3,30,30,30,30,24,25,3,31,31,31,
31,31,3,32,32,32,32,3,38,38,38,3,39,39,3,71,3,3,36,72,151,18,33,34,35,73,3,36,36,36,23,34,35,36,3,75,37,33,34,24,25,3,37,33,34,35,74,3,
33,34,35,37,3,33,33,33,3,34,34,3,35,3,3,40,4,9,10,5,6,7,12,8,3,19,4,9,10,5,6,7,12,8,3,40,4,9,10,5,6,7,12,8,3,29,4,9,
10,5,6,7,12,8,3,40,4,9,10,5,6,7,12,8,3,40,4,9,10,5,6,7,12,8,3,19,4,14,43,5,6,7,22,8,3,52,4,14,94,5,6,7,41,8,3,29,
4,14,31,5,6,7,41,8,3,56,4,14,46,5,6,7,35,8,3,47,4,14,57,5,6,7,41,8,3,19,4,27,43,5,6,7,22,8,3,19,4,30,31,5,6,7,22,8,
3,19,4,60,43,5,6,7,22,8,3,19,4,103,43,5,6,7,22,8,3,29,4,27,31,5,6,7,45,8,3,68,4,27,46,5,6,7,35,8,3,44,4,27,44,5,6,7,
44,8,3,29,4,30,31,5,6,7,35,8,3,29,4,30,31,5,6,7,45,8,3,47,4,75,46,5,6,7,35,8,3,19,48,9,10,15,16,11,12,13,3,52,26,9,10,15,
16,11,12,13,3,29,48,9,10,15,16,11,12,13,3,56,48,9,10,15,16,11,12,13,3,50,36,9,10,15,16,11,12,13,3,19,26,9,10,20,116,11,12,13,3,19,118,9,
10,20,119,11,12,13,3,19,122,9,10,20,33,11,12,13,3,19,36,9,10,20,38,11,12,13,3,29,26,9,10,32,66,11,12,13,3,49,26,9,10,49,33,11,12,13,3,50,
26,9,10,37,38,11,12,13,3,29,125,9,10,32,33,11,12,13,3,29,36,9,10,32,38,11,12,13,3,50,36,9,10,37,33,11,12,13,3,19,26,14,130,15,16,21,22,17,
3,19,134,14,31,15,16,21,22,17,3,19,136,14,61,15,16,21,22,17,3,19,36,14,57,15,16,21,22,17,3,29,26,14,31,15,16,53,55,17,3,52,26,14,69,15,16,34,
35,17,3,52,26,14,57,15,16,39,139,17,3,29,54,14,31,15,16,34,35,17,3,29,36,14,31,15,16,39,55,17,3,56,36,14,57,15,16,34,35,17,3,19,26,27,31,20,
66,21,22,28,3,19,26,27,61,20,33,21,22,28,3,19,26,27,145,20,38,21,22,28,3,19,146,30,31,20,33,21,22,59,3,19,36,30,31,20,38,21,22,59,3,19,36,60,
61,20,33,21,22,62,3,29,26,27,31,32,33,34,35,28,3,29,26,27,31,32,38,39,149,28,3,68,26,27,69,37,33,34,35,28,3,29,36,30,31,32,33,34,35,70,3,77,
78,79,80,81,82,83,84,85,86,49,44,87,88,89,90,91,92,93,95,96,44,54,97,98,99,100,44,101,102,62,104,44,44,105,107,108,109,110,111,49,112,54,113,114,115,49,117,120,
121,62,49,124,49,126,131,132,133,54,135,62,54,137,138,54,143,144,62,62,148]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem schedule_ok : selectOK (batchKeys schedule) cases ids = true := by
  decide +kernel

private lemma caseCap (F : Finset ℕ) (hb : F ⊆ range 8192)
    (hc : Clique F) (keys : List ℕ) (hkeys : keys ∈ cases)
    (hg : Satisfied F (keys.flatMap groups)) : F.card ≤ 82 :=
  selectCap schedule ids schedule_ok F hb hc keys hkeys hg

private lemma HasRecord.extend {W : Finset ℕ} {r : Row} (h : HasRecord W r)
    (X : Finset ℕ) : HasRecord (W ∪ X) r := by
  rcases h with ⟨hl,hw⟩ | ⟨hp,hq,x,hx,hu⟩
  · left
    refine ⟨hl,fun t ht => ?_⟩
    obtain ⟨x,hx,he⟩ := hw t ht
    exact ⟨x,mem_union_left _ hx,he⟩
  · exact Or.inr ⟨mem_union_left _ hp,mem_union_left _ hq,x,mem_union_left _ hx,hu⟩

end ExactWindows

open ExactWindows

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R2.H1 := by
  unfold OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R2.H1
  rw [allAP]
  dsimp only
  intro W hW hsize hw h4 h2 X hx
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
  have dis : Disjoint W X := by
    apply disjoint_left.mpr
    intro x hxw hxx
    exact (mem_sdiff.mp (mem_filter.mp (sub hxx)).1).2 hxw
  have hb : W ∪ X ⊆ range 8192 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_powerset.mp hW h
    exact (mem_sdiff.mp (mem_filter.mp (sub h)).1).1
  by_contra bad
  have hc : Clique (W ∪ X) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with k | k
    · exact hw x h y k ne
    · rw [Nat.and_comm]
      exact (mem_filter.mp (sub k)).2 x h
    · exact (mem_filter.mp (sub h)).2 y k
    by_contra no
    exact bad ⟨x,h,y,k,ne,no⟩
  obtain ⟨keys,hkeys,hit⟩ := cases_hit _ (filter_subset _ _) h4 h2
  have hg : Satisfied (W ∪ X) (keys.flatMap groups) := by
    intro g hg
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hg
    obtain ⟨r,hr,rfl⟩ := hit p hp
    obtain ⟨hr,ha⟩ := mem_filter.mp hr
    exact groups_hit (fun _ hx => mem_range.mp (hb hx)) hr (HasRecord.extend ha X) g hm
  have le := caseCap (W ∪ X) hb hc keys hkeys hg
  rw [card_union_of_disjoint dis] at le
  omega
