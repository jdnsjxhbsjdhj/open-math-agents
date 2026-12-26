import OMAReductions.R_mo_509519_R2

-- Credit: @kumagi
/-!
# Double coverage and dyadic separation of gap records
https://mathoverflow.net/questions/509519

A violation forces a strict record for the span of three successive
primes. In the initial range a sparse chain certifies two later primes
in each window for starts between 1000 and 65536. The gap witnesses
are drawn from https://oeis.org/A002386 and https://oeis.org/A005250
and independently checked in Lean. For the tail we give two sufficient estimates, one
for empty intervals and one for the isolation of a prime at the center
of a record span. These estimates are not asserted to be necessary.
-/

namespace OMA.R_mo_509519_R2_H2_R2
open OMA.S_mo_509519

/-- An earlier gap at least as large as the dyadic benchmark. -/
def H1 : Prop := ∀ k : ℕ, 24 ≤ k →
    ∃ a : ℕ, a.Prime ∧ a < 2^k ∧
      ∀ b : ℕ, b.Prime → a < b → a + (k-2)^2 / 4 ≤ b

/-- At a record two-step span, the central prime has another prime nearby. -/
def H2 : Prop := ∀ k i : ℕ, 16 ≤ k →
    2^k ≤ Nat.nth Nat.Prime i → Nat.nth Nat.Prime i < 2^(k+1) →
    (∀ j < i, gap j + gap (j+1) < gap i + gap (i+1)) →
    ∃ b : ℕ, b.Prime ∧ b ≠ Nat.nth Nat.Prime (i+1) ∧
      b ≤ Nat.nth Nat.Prime (i+1) + (k-2)^2 / 4 ∧
      Nat.nth Nat.Prime (i+1) ≤ b + (k-2)^2 / 4

theorem mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem next_le {i b : ℕ} (hb : b.Prime) (lt : Nat.nth Nat.Prime i < b) :
    Nat.nth Nat.Prime (i+1) ≤ b := by
  rw [← Nat.nth_count hb] at lt ⊢
  exact mono.monotone (mono.lt_iff_lt.mp lt)

theorem record_above {a t i : ℕ} (recGap : IsRecord i)
    (ha : a.Prime) (earlier : a < Nat.nth Nat.Prime i)
    (empty : ∀ b : ℕ, b.Prime → a < b → a+t ≤ b) :
    t < gap i := by
  let j := Nat.count Nat.Prime a
  have e : Nat.nth Nat.Prime j = a := Nat.nth_count ha
  have lt : j < i := mono.lt_iff_lt.mp (by rw [e]; exact earlier)
  have lower := empty _ (prime (j+1)) (by rw [← e]; exact mono (Nat.lt_succ_self _))
  apply lt_of_le_of_lt _ (recGap j lt)
  unfold gap
  omega

/-- Every violation sets a new record for the sum of two consecutive
gaps, including when compared with the overlapping previous pair. -/
theorem span_record {i : ℕ} (h : IsRecord i) (rise : gap i < gap (i+1)) :
    ∀ j < i, gap j + gap (j+1) < gap i + gap (i+1) := by
  intro j lt
  have a := h j lt
  rcases lt_or_eq_of_le (show j+1 ≤ i from lt) with l | e
  · have b := h _ l
    omega
  · rw [e]
    omega

theorem bound_of_pair {i a b t : ℕ} (lo : Nat.nth Nat.Prime i < a)
    (ab : a < b) (ha : a.Prime) (hb : b.Prime) (hi : b ≤ Nat.nth Nat.Prime i + (2*t+2))
    (large : t < gap i) : gap (i+1) ≤ gap i := by
  have l := next_le ha lo
  have r := next_le hb (lt_of_le_of_lt l ab)
  unfold gap at *
  omega

/-- Each pair covers all possible starts from the current endpoint
up to (but excluding) the first prime of the pair. -/
theorem cover {i t B : ℕ} (upper : Nat.nth Nat.Prime i < B) (large : t < gap i)
    (xs : List (ℕ × ℕ)) (start : ℕ) (lower : start ≤ Nat.nth Nat.Prime i)
    (cert : (xs.foldr (fun z (f : ℕ → Bool) u =>
      decide (z.1 < z.2 ∧ z.2 ≤ u + (2*t+2) ∧
        2 ≤ z.1 ∧ z.1.minFac = z.1 ∧ z.2.minFac = z.2) && f z.1)
      (fun u => decide (B ≤ u))) start = true) :
    gap (i+1) ≤ gap i := by
  induction xs generalizing start with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq] at cert
    omega
  | cons z xs ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at cert
    obtain ⟨⟨lt,hi,lo,pa,pb⟩,tail⟩ := cert
    by_cases h : z.1 ≤ Nat.nth Nat.Prime i
    · exact ih z.1 h tail
    exact bound_of_pair (by omega : Nat.nth Nat.Prime i < z.1) lt
      (Nat.prime_def_minFac.mpr ⟨lo,pa⟩) (Nat.prime_def_minFac.mpr ⟨by omega,pb⟩)
      (by omega) large

set_option maxRecDepth 4000 in
theorem desert887 {i : ℕ} (h : IsRecord i) (l : 887 < Nat.nth Nat.Prime i) :
    20 < gap i := by
  apply record_above (a := 887) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 19, (888+j).minFac < 888+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-888) (Finset.mem_range.mpr (by omega))
  rw [show 888 + (b-888) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem desert1327 {i : ℕ} (h : IsRecord i) (l : 1327 < Nat.nth Nat.Prime i) :
    34 < gap i := by
  apply record_above (a := 1327) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 33, (1328+j).minFac < 1328+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-1328) (Finset.mem_range.mpr (by omega))
  rw [show 1328 + (b-1328) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem desert15683 {i : ℕ} (h : IsRecord i) (l : 15683 < Nat.nth Nat.Prime i) :
    44 < gap i := by
  apply record_above (a := 15683) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 43, (15684+j).minFac < 15684+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-15684) (Finset.mem_range.mpr (by omega))
  rw [show 15684 + (b-15684) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem desert19609 {i : ℕ} (h : IsRecord i) (l : 19609 < Nat.nth Nat.Prime i) :
    52 < gap i := by
  apply record_above (a := 19609) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 51, (19610+j).minFac < 19610+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-19610) (Finset.mem_range.mpr (by omega))
  rw [show 19610 + (b-19610) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem desert31397 {i : ℕ} (h : IsRecord i) (l : 31397 < Nat.nth Nat.Prime i) :
    72 < gap i := by
  apply record_above (a := 31397) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 71, (31398+j).minFac < 31398+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-31398) (Finset.mem_range.mpr (by omega))
  rw [show 31398 + (b-31398) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem desert370261 {i : ℕ} (h : IsRecord i) (l : 370261 < Nat.nth Nat.Prime i) :
    112 < gap i := by
  apply record_above (a := 370261) h (by norm_num) l
  have check : ∀ j ∈ Finset.range 111, (370262+j).minFac < 370262+j := by decide +kernel
  intro b hb gt
  by_contra! hi
  have e := check (b-370262) (Finset.mem_range.mpr (by omega))
  rw [show 370262 + (b-370262) = b by omega, hb.minFac_eq] at e
  omega

set_option maxRecDepth 4000 in
theorem window1000 {i : ℕ} (h : IsRecord i) (lo : 1000 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 1361) : gap (i+1) ≤ gap i := by
  apply cover hi (desert887 h (by omega))
    [(1033,1039), (1063,1069), (1097,1103), (1123,1129), (1153,1163), (1187,1193),
       (1223,1229), (1249,1259), (1289,1291), (1321,1327), (1327,1361), (1361,1367)] 1000 lo
  decide +kernel

set_option maxRecDepth 4000 in
theorem window1361 {i : ℕ} (h : IsRecord i) (lo : 1361 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 8192) : gap (i+1) ≤ gap i := by
  apply cover hi (desert1327 h (by omega))
    [(1427,1429), (1489,1493), (1553,1559), (1619,1621), (1667,1669), (1723,1733),
       (1787,1789), (1831,1847), (1889,1901), (1949,1951), (2011,2017), (2069,2081),
       (2131,2137), (2161,2179), (2213,2221), (2273,2281), (2339,2341), (2393,2399),
       (2447,2459), (2477,2503), (2539,2543), (2593,2609), (2659,2663), (2719,2729),
       (2777,2789), (2837,2843), (2897,2903), (2957,2963), (3019,3023), (3083,3089),
       (3121,3137), (3187,3191), (3253,3257), (3319,3323), (3373,3389), (3413,3433),
       (3467,3469), (3529,3533), (3583,3593), (3637,3643), (3697,3701), (3761,3767),
       (3821,3823), (3881,3889), (3943,3947), (4007,4013), (4057,4073), (4111,4127),
       (4159,4177), (4219,4229), (4283,4289), (4339,4349), (4397,4409), (4457,4463),
       (4519,4523), (4567,4583), (4621,4637), (4679,4691), (4729,4733), (4793,4799),
       (4831,4861), (4877,4889), (4937,4943), (4999,5003), (5051,5059), (5113,5119),
       (5171,5179), (5233,5237), (5297,5303), (5347,5351), (5413,5417), (5479,5483),
       (5527,5531), (5581,5591), (5647,5651), (5711,5717), (5749,5779), (5807,5813),
       (5867,5869), (5923,5927), (5981,5987), (6043,6047), (6101,6113), (6151,6163),
       (6217,6221), (6277,6287), (6337,6343), (6389,6397), (6449,6451), (6481,6491),
       (6547,6551), (6599,6607), (6659,6661), (6709,6719), (6763,6779), (6829,6833),
       (6883,6899), (6947,6949), (7001,7013), (7057,7069), (7121,7127), (7177,7187),
       (7243,7247), (7307,7309), (7351,7369), (7411,7417), (7477,7481), (7541,7547),
       (7603,7607), (7669,7673), (7723,7727), (7789,7793), (7841,7853), (7901,7907),
       (7951,7963), (8011,8017), (8069,8081), (8117,8123), (8171,8179), (8233,8237)] 1361 lo
  decide +kernel

set_option maxRecDepth 4000 in
theorem window8192 {i : ℕ} (h : IsRecord i) (lo : 8192 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 15727) : gap (i+1) ≤ gap i := by
  apply cover hi (desert1327 h (by omega))
    [(8237,8243), (8293,8297), (8353,8363), (8419,8423), (8461,8467), (8521,8527),
       (8573,8581), (8629,8641), (8693,8699), (8753,8761), (8819,8821), (8867,8887),
       (8929,8933), (8971,8999), (9029,9041), (9067,9091), (9133,9137), (9199,9203),
       (9241,9257), (9293,9311), (9343,9349), (9403,9413), (9467,9473), (9521,9533),
       (9551,9587), (9613,9619), (9677,9679), (9739,9743), (9791,9803), (9857,9859),
       (9907,9923), (9967,9973), (10009,10037), (10069,10079), (10133,10139), (10181,10193),
       (10243,10247), (10303,10313), (10357,10369), (10399,10427), (10459,10463), (10513,10529),
       (10559,10567), (10613,10627), (10663,10667), (10729,10733), (10789,10799), (10853,10859),
       (10903,10909), (10957,10973), (11003,11027), (11069,11071), (11119,11131), (11173,11177),
       (11239,11243), (11287,11299), (11351,11353), (11399,11411), (11447,11467), (11497,11503),
       (11549,11551), (11597,11617), (11633,11657), (11699,11701), (11731,11743), (11789,11801),
       (11833,11839), (11897,11903), (11953,11959), (12007,12011), (12071,12073), (12113,12119),
       (12161,12163), (12211,12227), (12277,12281), (12343,12347), (12409,12413), (12473,12479),
       (12539,12541), (12589,12601), (12653,12659), (12713,12721), (12763,12781), (12823,12829),
       (12889,12893), (12953,12959), (13007,13009), (13049,13063), (13103,13109), (13163,13171),
       (13219,13229), (13259,13267), (13313,13327), (13367,13381), (13417,13421), (13477,13487),
       (13523,13537), (13577,13591), (13627,13633), (13693,13697), (13759,13763), (13807,13829),
       (13873,13877), (13931,13933), (13997,13999), (14051,14057), (14087,14107), (14149,14153),
       (14197,14207), (14249,14251), (14293,14303), (14341,14347), (14407,14411), (14449,14461),
       (14503,14519), (14561,14563), (14627,14629), (14669,14683), (14731,14737), (14783,14797),
       (14843,14851), (14891,14897), (14951,14957), (15013,15017), (15077,15083), (15137,15139),
       (15193,15199), (15259,15263), (15319,15329), (15377,15383), (15439,15443), (15493,15497),
       (15551,15559), (15607,15619), (15667,15671), (15733,15737)] 8192 lo
  decide +kernel

set_option maxRecDepth 4000 in
theorem window15727 {i : ℕ} (h : IsRecord i) (lo : 15727 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 19661) : gap (i+1) ≤ gap i := by
  apply cover hi (desert15683 h (by omega))
    [(15809,15817), (15887,15889), (15971,15973), (16057,16061), (16139,16141), (16223,16229),
       (16273,16301), (16361,16363), (16447,16451), (16519,16529), (16603,16607), (16691,16693),
       (16759,16763), (16831,16843), (16903,16921), (16987,16993), (17053,17077), (17123,17137),
       (17207,17209), (17291,17293), (17359,17377), (17443,17449), (17509,17519), (17597,17599),
       (17681,17683), (17749,17761), (17837,17839), (17921,17923), (17987,17989), (18061,18077),
       (18143,18149), (18229,18233), (18311,18313), (18397,18401), (18461,18481), (18539,18541),
       (18593,18617), (18671,18679), (18749,18757), (18803,18839), (18859,18869), (18919,18947),
       (19001,19009), (19081,19087), (19157,19163), (19231,19237), (19309,19319), (19387,19391),
       (19471,19477), (19553,19559), (19603,19609), (19681,19687)] 15727 lo
  decide +kernel

set_option maxRecDepth 4000 in
theorem window19661 {i : ℕ} (h : IsRecord i) (lo : 19661 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 31469) : gap (i+1) ≤ gap i := by
  apply cover hi (desert19609 h (by omega))
    [(19759,19763), (19853,19861), (19937,19949), (20023,20029), (20123,20129), (20201,20219),
       (20287,20297), (20389,20393), (20479,20483), (20551,20563), (20639,20641), (20731,20743),
       (20807,20809), (20899,20903), (20983,21001), (21067,21089), (21163,21169), (21247,21269),
       (21341,21347), (21419,21433), (21521,21523), (21613,21617), (21701,21713), (21799,21803),
       (21881,21893), (21961,21977), (22063,22067), (22157,22159), (22247,22259), (22343,22349),
       (22441,22447), (22541,22543), (22639,22643), (22739,22741), (22811,22817), (22901,22907),
       (22993,23003), (23087,23099), (23173,23189), (23269,23279), (23369,23371), (23459,23473),
       (23561,23563), (23633,23663), (23689,23719), (23773,23789), (23873,23879), (23971,23977),
       (24071,24077), (24151,24169), (24247,24251), (24329,24337), (24419,24421), (24509,24517),
       (24593,24611), (24691,24697), (24781,24793), (24859,24877), (24943,24953), (25033,25037),
       (25121,25127), (25189,25219), (25253,25261), (25349,25357), (25447,25453), (25537,25541),
       (25639,25643), (25733,25741), (25801,25819), (25889,25903), (25969,25981), (26041,26053),
       (26119,26141), (26203,26209), (26297,26309), (26393,26399), (26489,26497), (26573,26591),
       (26647,26669), (26731,26737), (26821,26833), (26921,26927), (27011,27017), (27107,27109),
       (27197,27211), (27283,27299), (27361,27367), (27449,27457), (27541,27551), (27631,27647),
       (27733,27737), (27823,27827), (27917,27919), (28001,28019), (28097,28099), (28183,28201),
       (28283,28289), (28351,28387), (28439,28447), (28537,28541), (28631,28643), (28723,28729),
       (28813,28817), (28901,28909), (28961,28979), (29059,29063), (29147,29153), (29243,29251),
       (29339,29347), (29437,29443), (29531,29537), (29629,29633), (29717,29723), (29803,29819),
       (29879,29881), (29959,29983), (30047,30059), (30137,30139), (30223,30241), (30319,30323),
       (30391,30403), (30493,30497), (30577,30593), (30671,30677), (30763,30773), (30859,30869),
       (30941,30949), (31033,31039), (31123,31139), (31219,31223), (31319,31321), (31393,31397),
       (31481,31489)] 19661 lo
  decide +kernel

set_option maxRecDepth 4000 in
theorem window31469 {i : ℕ} (h : IsRecord i) (lo : 31469 ≤ Nat.nth Nat.Prime i)
    (hi : Nat.nth Nat.Prime i < 65536) : gap (i+1) ≤ gap i := by
  apply cover hi (desert31397 h (by omega))
    [(31601,31607), (31729,31741), (31859,31873), (31991,32003), (32117,32119), (32257,32261),
       (32381,32401), (32503,32507), (32633,32647), (32771,32779), (32911,32917), (33049,33053),
       (33181,33191), (33311,33317), (33427,33457), (33563,33569), (33679,33703), (33809,33811),
       (33937,33941), (34057,34061), (34171,34183), (34303,34313), (34429,34439), (34543,34549),
       (34679,34687), (34807,34819), (34939,34949), (35081,35083), (35221,35227), (35353,35363),
       (35461,35491), (35597,35603), (35729,35731), (35863,35869), (35999,36007), (36131,36137),
       (36269,36277), (36383,36389), (36527,36529), (36653,36671), (36791,36793), (36929,36931),
       (37057,37061), (37199,37201), (37337,37339), (37463,37483), (37591,37607), (37699,37717),
       (37813,37831), (37951,37957), (38069,38083), (38197,38201), (38329,38333), (38459,38461),
       (38593,38603), (38729,38737), (38867,38873), (38977,38993), (39113,39119), (39241,39251),
       (39373,39383), (39509,39511), (39623,39631), (39761,39769), (39887,39901), (40013,40031),
       (40151,40153), (40283,40289), (40427,40429), (40543,40559), (40637,40639), (40763,40771),
       (40897,40903), (41023,41039), (41149,41161), (41269,41281), (41411,41413), (41543,41549),
       (41681,41687), (41809,41813), (41947,41953), (42083,42089), (42223,42227), (42349,42359),
       (42487,42491), (42589,42611), (42719,42727), (42859,42863), (42989,43003), (43117,43133),
       (43237,43261), (43321,43331), (43451,43457), (43591,43597), (43717,43721), (43801,43853),
       (43933,43943), (44059,44071), (44201,44203), (44281,44293), (44389,44417), (44531,44533),
       (44651,44657), (44789,44797), (44917,44927), (45053,45061), (45191,45197), (45329,45337),
       (45433,45439), (45557,45569), (45691,45697), (45827,45833), (45959,45971), (46099,46103),
       (46229,46237), (46349,46351), (46477,46489), (46601,46619), (46727,46747), (46861,46867),
       (46993,46997), (47129,47137), (47251,47269), (47387,47389), (47527,47533), (47657,47659),
       (47791,47797), (47917,47933), (48029,48049), (48157,48163), (48281,48299), (48409,48413),
       (48539,48541), (48677,48679), (48821,48823), (48947,48953), (49069,49081), (49207,49211),
       (49333,49339), (49463,49477), (49597,49603), (49739,49741), (49871,49877), (49993,49999),
       (50129,50131), (50263,50273), (50383,50387), (50513,50527), (50647,50651), (50777,50789),
       (50909,50923), (51043,51047), (51157,51169), (51283,51287), (51421,51427), (51551,51563),
       (51683,51691), (51827,51829), (51971,51973), (52081,52103), (52201,52223), (52313,52321),
       (52453,52457), (52579,52583), (52711,52721), (52817,52837), (52957,52963), (53093,53101),
       (53233,53239), (53359,53377), (53479,53503), (53617,53623), (53731,53759), (53857,53861),
       (53993,54001), (54133,54139), (54269,54277), (54409,54413), (54541,54547), (54673,54679),
       (54787,54799), (54917,54919), (55057,55061), (55171,55201), (55291,55313), (55399,55411),
       (55529,55541), (55667,55673), (55807,55813), (55933,55949), (56041,56053), (56171,56179),
       (56299,56311), (56437,56443), (56543,56569), (56681,56687), (56821,56827), (56957,56963),
       (57089,57097), (57221,57223), (57349,57367), (57487,57493), (57593,57601), (57731,57737),
       (57853,57859), (57977,57991), (58109,58111), (58237,58243), (58369,58379), (58481,58511),
       (58603,58613), (58733,58741), (58789,58831), (58913,58921), (59051,59053), (59183,59197),
       (59273,59281), (59417,59419), (59557,59561), (59693,59699), (59809,59833), (59929,59951),
       (60037,60041), (60167,60169), (60289,60293), (60413,60427), (60527,60539), (60659,60661),
       (60779,60793), (60919,60923), (61051,61057), (61153,61169), (61291,61297), (61409,61417),
       (61547,61553), (61681,61687), (61813,61819), (61933,61949), (62057,62071), (62191,62201),
       (62323,62327), (62459,62467), (62597,62603), (62731,62743), (62869,62873), (62987,62989),
       (63127,63131), (63241,63247), (63367,63377), (63493,63499), (63617,63629), (63743,63761),
       (63857,63863), (63977,63997), (64109,64123), (64231,64237), (64333,64373), (64451,64453),
       (64579,64591), (64709,64717), (64849,64853), (64951,64969), (65071,65089), (65203,65213),
       (65323,65327), (65447,65449), (65581,65587)] 31469 lo
  decide +kernel

theorem initial {i : ℕ} (hp : 1000 < Nat.nth Nat.Prime i)
    (limit : Nat.nth Nat.Prime i < 65536) (h : IsRecord i) :
    gap (i+1) ≤ gap i := by
  by_cases c1000 : Nat.nth Nat.Prime i < 1361
  · exact window1000 h (by omega) c1000
  by_cases c1361 : Nat.nth Nat.Prime i < 8192
  · exact window1361 h (by omega) c1361
  by_cases c8192 : Nat.nth Nat.Prime i < 15727
  · exact window8192 h (by omega) c8192
  by_cases c15727 : Nat.nth Nat.Prime i < 19661
  · exact window15727 h (by omega) c15727
  by_cases c19661 : Nat.nth Nat.Prime i < 31469
  · exact window19661 h (by omega) c19661
  exact window31469 h (by omega) limit

theorem main : H1 → H2 → OMA.R_mo_509519_R2.H2 := by
  intro earlier close i hp h
  by_cases small : Nat.nth Nat.Prime i < 65536
  · exact initial hp small h
  let k := Nat.log 2 (Nat.nth Nat.Prime i)
  have hk : 16 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have l : 2^k ≤ Nat.nth Nat.Prime i := Nat.pow_log_le_self _ (by omega)
  have u : Nat.nth Nat.Prime i < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : (k-2)^2 / 4 < gap i := by
    by_cases e : 24 ≤ k
    · obtain ⟨a,ha,lt,empty⟩ := earlier k e
      exact record_above h ha (lt_of_lt_of_le lt l) empty
    by_cases f : 19 ≤ k
    · have start : 2^19 ≤ Nat.nth Nat.Prime i :=
        (Nat.pow_le_pow_right (by decide) f).trans l
      have big := desert370261 h (by norm_num at start; omega)
      have := Nat.pow_le_pow_left (show k-2 ≤ 21 by omega) 2
      omega
    · have big := desert31397 h (by omega)
      have := Nat.pow_le_pow_left (show k-2 ≤ 16 by omega) 2
      omega
  by_contra! rise
  obtain ⟨b,hb,ne,left,right⟩ := close k i hk l u (span_record h rise)
  rcases lt_or_gt_of_ne ne with before | after
  · have bb : b ≤ Nat.nth Nat.Prime i := by
      by_contra! bad
      exact (not_lt_of_ge (next_le hb bad)) before
    unfold gap at size
    omega
  · have bb := next_le hb after
    unfold gap at size rise
    omega


end OMA.R_mo_509519_R2_H2_R2
