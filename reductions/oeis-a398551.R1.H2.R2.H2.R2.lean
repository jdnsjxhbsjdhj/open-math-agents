import OMAReductions.R_oeis_a398551_R1_H2_R2

-- Reduction oeis-a398551.R1.H2.R2.H2.R2 of step oeis-a398551.R1.H2.R2.H2
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a398551_R1_H2_R2_H2_R2

-- Source: https://oeis.org/A398551
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/296014 (the 2310 wheel)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/361872 (bit and prime lemmas)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (sumset certificates)

open OMA.S_oeis_a398551

/- The finite result works for every even number in the interval, without
the wheel restriction. The remaining condition uses only ordinary primes.
G counts ordered Goldbach pairs, L and R mark a twin on the respective
side. Overlap L ∩ R must be added back for the converse to hold. -/
def H1 : Prop := ∀ n : ℕ, 628 < n → n ≤ 400000 → Even n →
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 400000 < n → Even n → n % 2310 ∈ ([2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048,
      1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850,
      1892, 1978, 1982, 2098, 2102, 2308] : List ℕ) →
    let G := (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
    let L := G.filter (fun p => (p-2).Prime ∨ (p+2).Prime)
    let R := G.filter (fun p => (n-p-2).Prime ∨ (n-p+2).Prime)
    2 * L.card < G.card + (L ∩ R).card

theorem count_iff (n : ℕ) :
    let G := (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
    let L := G.filter (fun p => (p-2).Prime ∨ (p+2).Prime)
    let R := G.filter (fun p => (n-p-2).Prime ∨ (n-p+2).Prime)
    2 * L.card < G.card + (L ∩ R).card ↔
      ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  intro G L R
  have mem (a : ℕ) : a ∈ G ↔ a < n+1 ∧ a.Prime ∧ (n-a).Prime := by
    simp only [G, Finset.mem_filter, Finset.mem_range]
  have flip (a : ℕ) (ha : a ∈ G) : n-a ∈ G := by
    obtain ⟨b,h,k⟩ := (mem a).mp ha
    exact (mem _).mpr ⟨by omega,k,by rwa [show n-(n-a) = a by omega]⟩
  have symm : L.card = R.card := by
    refine Finset.card_bij (fun a _ => n-a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ag,atw⟩ := Finset.mem_filter.mp ha
      have := ((mem a).mp ag).1
      exact Finset.mem_filter.mpr ⟨flip a ag,by rwa [show n-(n-a) = a by omega]⟩
    · intro a ha b hb e
      have x := ((mem a).mp (Finset.mem_filter.mp ha).1).1
      have y := ((mem b).mp (Finset.mem_filter.mp hb).1).1
      omega
    · intro a ha
      obtain ⟨ag,atw⟩ := Finset.mem_filter.mp ha
      have := ((mem a).mp ag).1
      exact ⟨n-a,Finset.mem_filter.mpr ⟨flip a ag,atw⟩,by omega⟩
  have add := Finset.card_union_add_card_inter L R
  constructor
  · intro h
    obtain ⟨a,ag,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (L ∪ R).card < G.card by omega)
    have noL := fun ha => good (Finset.mem_union_left R (show a ∈ L from ha))
    have noR := fun ha => good (Finset.mem_union_right L (show a ∈ R from ha))
    obtain ⟨b,hp,hq⟩ := (mem a).mp ag
    exact ⟨a,n-a,⟨hp,fun t => noL (Finset.mem_filter.mpr ⟨ag,.inl t⟩),
      fun t => noL (Finset.mem_filter.mpr ⟨ag,.inr t⟩)⟩,
      ⟨hq,fun t => noR (Finset.mem_filter.mpr ⟨ag,.inl t⟩),
      fun t => noR (Finset.mem_filter.mpr ⟨ag,.inr t⟩)⟩,by omega⟩
  · rintro ⟨a,b,ha,hb,e⟩
    have sub : L ∪ R ⊆ G := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have eq : n-a = b := by omega
    have lt : (L ∪ R).card < G.card := by
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset sub).mpr
      refine ⟨a,(mem a).mpr ⟨by omega,ha.1,by rw [eq]; exact hb.1⟩,?_⟩
      intro h
      rcases Finset.mem_union.mp h with x|x
      · exact (Finset.mem_filter.mp x).2.elim ha.2.1 ha.2.2
      · have y := (Finset.mem_filter.mp x).2
        rw [eq] at y
        exact y.elim hb.2.1 hb.2.2
    omega

private theorem bit_union {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private theorem seed_prime {p : ℕ} (hp : p < 1002001)
    (h : (if p ≤ 1000 then decide p.Prime else decide (p.Coprime (Nat.factorial 1000))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hc : p.Coprime (Nat.factorial 1000) := of_decide_eq_true h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 1001 ≤ p.minFac by omega) 2
    omega

private def ok (p : ℕ) : Bool :=
  decide (p < 1002001) &&
    (if p ≤ 1000 then decide p.Prime else decide (p.Coprime (Nat.factorial 1000)))

private def bits (xs : List ℕ) : ℕ :=
  xs.foldr (fun a m => 2^a ||| m) 0

private theorem owns (xs : List ℕ) (i : ℕ) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  unfold bits
  rw [bit_union xs (fun a => 2^a)]
  simp [Nat.testBit_two_pow]

private theorem ok_sound {p : ℕ} (h : ok p = true) : p.Prime := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact seed_prime h.1 h.2

private def sums (xs : List ℕ) : ℕ :=
  let mask := bits xs
  xs.foldr (fun i acc => (mask <<< i) ||| acc) 0

private theorem sums_iff (xs : List ℕ) (n : ℕ) :
    (sums xs).testBit n = true ↔ ∃ i ∈ xs, ∃ j ∈ xs, i+j = n := by
  rw [show sums xs = xs.foldr (fun i acc => (bits xs <<< i) ||| acc) 0 from rfl,
    bit_union xs (fun i => bits xs <<< i)]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, owns]
  constructor
  · rintro ⟨i,hi,le,h⟩
    exact ⟨i,hi,n-i,h,by omega⟩
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨i,hi,by omega,by rwa [show n-i = j by omega]⟩

private def wheel : List ℕ :=
  (List.range 2310).filter fun r =>
    decide (Nat.gcd r 2310 = 1 ∧ 1 < Nat.gcd (r+2308) 2310 ∧ 1 < Nat.gcd (r+2) 2310)

private theorem wheel_mem (r : ℕ) : r ∈ wheel ↔ r < 2310 ∧
    Nat.gcd r 2310 = 1 ∧ 1 < Nat.gcd (r+2308) 2310 ∧ 1 < Nat.gcd (r+2) 2310 := by
  simp [wheel]

private def misses : List ℕ := [2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048,
      1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850,
      1892, 1978, 1982, 2098, 2102, 2308]

/- Two possible lifts of an even residue, below 2310 and above it.
The exclusive-or equality certifies both coverage and disjointness. -/
private def wrap (m : ℕ) : ℕ := (m ||| (m >>> 2310)) &&& (2^2310-1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem classify : wrap (sums wheel) ^^^ bits misses =
    bits ((List.range 1155).map (fun x => 2*x)) := by
  decide +kernel

private theorem obstructed (n : ℕ) (he : Even n) :
    (¬ ∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) ↔
    n % 2310 ∈ misses := by
  let t := n % 2310
  have ht : t < 2310 := Nat.mod_lt _ (by decide)
  have even : (bits ((List.range 1155).map (fun x => 2*x))).testBit t = true := by
    rw [owns,List.mem_map]
    obtain ⟨k,hk⟩ := he
    refine ⟨t/2,List.mem_range.mpr (by omega),?_⟩
    unfold t
    have e := Nat.mod_add_div n 2310
    omega
  rw [← classify,Nat.testBit_xor] at even
  have alt : (wrap (sums wheel)).testBit t = true ↔
      (sums wheel).testBit t = true ∨ (sums wheel).testBit (t+2310) = true := by
    simp only [wrap,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,decide_eq_true ht,Bool.and_true,Bool.or_eq_true,Nat.add_comm]
  have split : (¬ (wrap (sums wheel)).testBit t = true) ↔ t ∈ misses := by
    rw [← owns]
    cases e : (wrap (sums wheel)).testBit t <;> simp [e] at even ⊢ <;> simp [even]
  rw [← split,alt,sums_iff,sums_iff]
  apply not_congr
  constructor
  · rintro ⟨r,s,h₁,h₂,h₃,h₄,h₅,h₆,h⟩
    have hr := (wheel_mem _).mpr ⟨r.isLt,h₁,h₂,h₃⟩
    have hs := (wheel_mem _).mpr ⟨s.isLt,h₄,h₅,h₆⟩
    by_cases b : r.val + s.val < 2310
    · exact .inl ⟨_,hr,_,hs,by unfold t; omega⟩
    · exact .inr ⟨_,hr,_,hs,by unfold t; omega⟩
  · have lift (r s : ℕ) (hr : r ∈ wheel) (hs : s ∈ wheel) (h : (r+s)%2310 = t) :
        ∃ a b : Fin 2310, Nat.gcd a.val 2310 = 1 ∧ 1 < Nat.gcd (a.val+2308) 2310 ∧
        1 < Nat.gcd (a.val+2) 2310 ∧ Nat.gcd b.val 2310 = 1 ∧ 1 < Nat.gcd (b.val+2308) 2310 ∧
        1 < Nat.gcd (b.val+2) 2310 ∧ (a.val+b.val)%2310 = n%2310 := by
      obtain ⟨ra,rb,rc,rd⟩ := (wheel_mem _).mp hr
      obtain ⟨sa,sb,sc,sd⟩ := (wheel_mem _).mp hs
      exact ⟨⟨r,ra⟩,⟨s,sa⟩,rb,rc,rd,sb,sc,sd,h⟩
    rintro (⟨r,hr,s,hs,h⟩|⟨r,hr,s,hs,h⟩)
    · exact lift r s hr hs (by omega)
    · exact lift r s hr hs (by omega)

private def windowMask (offset width : ℕ) := ((2^width-1 : ℕ) <<< offset)

private theorem window (n offset width : ℕ) (lo : offset ≤ n) (hi : n < offset+width) :
    (windowMask offset width).testBit n = true := by
  rw [windowMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

private theorem ok_complete {p : ℕ} (lt : p < 1002001) (hp : p.Prime) : ok p = true := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨lt,?_⟩
  split
  · exact decide_eq_true hp
  · apply decide_eq_true
    rw [Nat.coprime_factorial_iff hp.ne_one,hp.minFac_eq]
    omega

private def valid (i : ℕ) : Bool :=
  let p := 2*i+1
  decide (p ≤ 400000) && ok p && !ok (p-2) && !ok (p+2)

private theorem entry {xs : List ℕ} (h : xs.all valid = true) {i : ℕ} (hi : i ∈ xs) :
    IsIsolated (2*i+1) := by
  have v := List.all_eq_true.mp h i hi
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨lt,hp⟩,hl⟩,hr⟩ := v
  refine ⟨ok_sound hp,?_,?_⟩
  · intro prime
    have good := ok_complete (p:=2*i+1-2) (by omega) prime
    rw [good] at hl
    cases hl
  · intro prime
    have good := ok_complete (p:=2*i+1+2) (by omega) prime
    rw [good] at hr
    cases hr

private def certified (xs : List ℕ) : Prop :=
  xs.all valid = true ∧ windowMask 314 199686 &&& sums xs = windowMask 314 199686

private theorem basis_sound (xs : List ℕ) (h : certified xs) : H1 := by
  rintro n lo hi ⟨m,eq⟩
  have hit := window (m-1) 314 199686 (by omega) (by omega)
  have e := congrArg (fun b : ℕ => b.testBit (m-1)) h.2
  change (windowMask 314 199686 &&& sums xs).testBit (m-1) =
    (windowMask 314 199686).testBit (m-1) at e
  rw [Nat.testBit_and,hit,Bool.true_and] at e
  obtain ⟨i,hi,j,hj,hij⟩ := (sums_iff _ _).mp e
  exact ⟨_,_,entry h.1 hi,entry h.1 hj,by omega⟩

private def indices : List ℕ :=
  [11, 18, 23, 26, 39, 41, 44, 48, 65, 78, 83, 86, 105, 111, 116, 125, 138, 165, 179, 186,
  204, 219, 228, 239, 243, 245, 249, 270, 273, 278, 281, 288, 293, 296, 303, 306, 315,
  323, 336, 338, 341, 345, 350, 354, 359, 363, 369, 378, 380, 384, 386, 419, 426, 431,
  453, 464, 470, 476, 485, 543, 558, 561, 590, 596, 606, 608, 624, 641, 663, 680, 683,
  711, 719, 735, 765, 771, 774, 785, 800, 806, 818, 831, 854, 888, 891, 900, 923, 933,
  944, 950, 993, 1001, 1005, 1031, 1034, 1049, 1121, 1125, 1140, 1175, 1178, 1194, 1199,
  1211, 1218, 1223, 1260, 1278, 1289, 1308, 1341, 1359, 1383, 1451, 1476, 1505, 1509,
  1520, 1533, 1539, 1544, 1595, 1601, 1604, 1610, 1661, 1673, 1728, 1749, 1755, 1785,
  1811, 1869, 1898, 1901, 1973, 2013, 2039, 2049, 2088, 2141, 2144, 2204, 2220, 2225,
  2280, 2301, 2310, 2336, 2339, 2345, 2406, 2415, 2435, 2451, 2468, 2471, 2475, 2493,
  2529, 2576, 2604, 2630, 2648, 2693, 2765, 2784, 2786, 2834, 2841, 2844, 2874, 2910,
  2913, 2919, 2930, 2951, 2961, 2990, 2993, 3026, 3101, 3114, 3273, 3288, 3318, 3336,
  3411, 3458, 3488, 3506, 3519, 3593, 3596, 3609, 3648, 3660, 3696, 3740, 3764, 3801,
  3821, 3845, 3870, 3914, 3926, 3936, 3959, 3963, 3996, 4058, 4083, 4085, 4134, 4155,
  4158, 4209, 4230, 4250, 4304, 4344, 4403, 4433, 4443, 4446, 4575, 4586, 4706, 4773,
  4775, 4793, 4809, 4953, 4970, 5030, 5051, 5079, 5105, 5144, 5160, 5195, 5243, 5315,
  5343, 5361, 5369, 5376, 5423, 5441, 5496, 5501, 5513, 5523, 5541, 5621, 5643, 5664,
  5684, 5789, 5808, 5828, 5871, 5913, 5919, 5948, 5990, 6056, 6138, 6228, 6243, 6300,
  6351, 6378, 6654, 6683, 6705, 6720, 6743, 6768, 6809, 6824, 6875, 6899, 6936, 7025,
  7035, 7053, 7098, 7103, 7121, 7140, 7146, 7170, 7184, 7271, 7334, 7368, 7370, 7379,
  7389, 7391, 7461, 7574, 7580, 7599, 7613, 7629, 7631, 7653, 7659, 7686, 7755, 7779,
  7880, 7929, 8045, 8111, 8133, 8169, 8336, 8379, 8393, 8411, 8493, 8516, 8520, 8526,
  8591, 8601, 8615, 8660, 8733, 8735, 8748, 8811, 8925, 9105, 9216, 9293, 9308, 9330,
  9339, 9365, 9378, 9504, 9515, 9534, 9629, 9633, 9636, 9644, 9788, 9804, 9830, 9863,
  9896, 10014, 10025, 10044, 10050, 10056, 10196, 10199, 10203, 10271, 10299, 10500,
  10605, 10610, 10743, 10856, 10886, 10940, 11039, 11151, 11204, 11223, 11255, 11358,
  11388, 11403, 11453, 11460, 11468, 11508, 11535, 11729, 11748, 11783, 11799, 11886,
  11900, 11936, 12021, 12068, 12164, 12273, 12366, 12420, 12444, 12476, 12494, 12770,
  12804, 12833, 12858, 12870, 12944, 13001, 13014, 13026, 13154, 13178, 13218, 13224,
  13278, 13320, 13379, 13460, 13493, 13538, 13629, 13680, 13826, 13908, 13911, 13950,
  13973, 14000, 14061, 14105, 14141, 14246, 14256, 14295, 14343, 14474, 14513, 14583,
  14589, 14763, 14799, 14816, 14831, 14916, 15048, 15126, 15318, 15381, 15446, 15455,
  15470, 15491, 15569, 15573, 15594, 15596, 15609, 15611, 15629, 15783, 15870, 15908,
  15945, 15981, 15995, 16025, 16041, 16179, 16239, 16245, 16301, 16356, 16491, 16493,
  16514, 16545, 16655, 16658, 16671, 16730, 16739, 16814, 16895, 16928, 16946, 17019,
  17091, 17133, 17268, 17274, 17364, 17564, 17579, 17610, 17661, 17760, 17801, 17915,
  17925, 17955, 17996, 18003, 18008, 18041, 18048, 18114, 18228, 18471, 18689, 18744,
  18758, 18824, 18978, 18983, 18998, 19019, 19088, 19115, 19185, 19296, 19401, 19523,
  19539, 19556, 19595, 19679, 19683, 19770, 19790, 19803, 19895, 19934, 19964, 20055,
  20235, 20385, 20414, 20439, 20466, 20699, 20733, 20739, 20840, 21065, 21084, 21146,
  21165, 21221, 21266, 21341, 21344, 21398, 21476, 21483, 21551, 21566, 21588, 21720,
  21795, 21855, 21966, 22010, 22061, 22110, 22274, 22289, 22328, 22376, 22563, 22595,
  22629, 22640, 22701, 22716, 22719, 22766, 22836, 22881, 22913, 22971, 23013, 23238,
  23244, 23261, 23309, 23478, 23720, 23984, 23990, 24054, 24098, 24110, 24185, 24231,
  24399, 24444, 24476, 24534, 24611, 24716, 24731, 24813, 24816, 24840, 24900, 24963,
  24999, 25034, 25046, 25076, 25220, 25410, 25715, 25796, 25823, 25901, 25908, 25956,
  26028, 26040, 26406, 26654, 26739, 26751, 26846, 26909, 27000, 27024, 27288, 27300,
  27311, 27434, 27453, 27528, 27539, 27600, 27614, 27743, 27819, 27845, 27848, 27893,
  27924, 27960, 28001, 28200, 28365, 28368, 28478, 28538, 28574, 28589, 28686, 28865,
  28875, 29096, 29154, 29255, 29355, 29444, 29495, 29591, 29598, 29670, 29675, 29861,
  29898, 29978, 30080, 30144, 30213, 30701, 30773, 30851, 30980, 30993, 30995, 31026,
  31211, 31233, 31319, 31529, 31533, 31736, 31833, 31868, 31926, 31928, 31953, 31988,
  32061, 32118, 32201, 32505, 32619, 32799, 32856, 32933, 32940, 33068, 33084, 33173,
  33188, 33233, 33300, 33350, 33356, 33366, 33398, 33524, 33536, 33671, 33761, 33803,
  33945, 34011, 34020, 34109, 34155, 34236, 34374, 34533, 34536, 34610, 34658, 34685,
  34826, 35009, 35025, 35160, 35303, 35319, 35511, 35658, 35676, 35954, 35973, 36189,
  36444, 36446, 36590, 36638, 36684, 36860, 36863, 36885, 36933, 36938, 36986, 37148,
  37226, 37244, 37311, 37353, 37373, 37479, 37590, 37664, 37703, 37805, 37814, 37839,
  37956, 37983, 38019, 38124, 38193, 38348, 38400, 38423, 38600, 38606, 38639, 38688,
  38771, 38820, 38840, 38886, 38984, 39155, 39170, 39200, 39276, 39321, 39324, 39450,
  39464, 39600, 39804, 39878, 40070, 40119, 40268, 40464, 40466, 40679, 40773, 40874,
  41393, 41501, 41613, 41636, 41711, 41984, 42131, 42153, 42228, 42233, 42456, 42480,
  42504, 42611, 42651, 42723, 42788, 42819, 42875, 42896, 43194, 43199, 43245, 43289,
  43299, 43541, 43638, 43649, 43710, 43716, 43875, 43883, 43896, 43898, 44144, 44396,
  44496, 44525, 44724, 44729, 44756, 44933, 44994, 45093, 45156, 45240, 45255, 45315,
  45323, 45365, 45431, 45458, 45465, 45693, 45698, 45795, 45960, 46038, 46053, 46094,
  46134, 46349, 46358, 46410, 46569, 46761, 47024, 47114, 47363, 47373, 47385, 47405,
  47418, 47436, 47609, 47735, 47780, 47961, 48168, 48215, 48374, 48384, 48503, 48729,
  48785, 48983, 49064, 49205, 49253, 49418, 49490, 49511, 49541, 49616, 49734, 49785,
  49821, 49904, 49911, 50106, 50135, 50148, 50279, 50324, 50393, 50405, 50540, 50763,
  50916, 50978, 51009, 51015, 51053, 51146, 51164, 51216, 51261, 51269, 51476, 51561,
  51699, 51821, 51834, 51849, 51861, 52121, 52148, 52605, 52700, 52880, 52985, 53106,
  53121, 53130, 53220, 53324, 53346, 53625, 53790, 53810, 53823, 53975, 54020, 54150,
  54380, 54410, 54458, 54836, 54909, 55008, 55799, 56103, 56148, 56201, 56508, 56639,
  56861, 56865, 57078, 57236, 57288, 57371, 57441, 57444, 57456, 57530, 57533, 57581,
  57591, 57629, 57663, 57699, 57710, 57756, 57780, 57815, 57828, 57846, 57905, 58083,
  58119, 58128, 58164, 58676, 59094, 59214, 59246, 59723, 59805, 59879, 60060, 60138,
  60159, 60389, 60453, 60498, 60561, 60578, 60660, 60671, 61040, 61049, 61058, 61221,
  61266, 61619, 61629, 61644, 61655, 61908, 62069, 62183, 62349, 62376, 62396, 62409,
  62426, 62621, 62813, 62858, 62865, 63000, 63048, 63075, 63105, 63116, 63273, 63366,
  63390, 63456, 63494, 63561, 63699, 63791, 63798, 63873, 64026, 64145, 64236, 64341,
  64346, 64418, 64646, 64724, 64754, 64766, 65013, 65171, 65261, 65273, 65294, 65429,
  65463, 65564, 65658, 65753, 65808, 66029, 66128, 66204, 66339, 66516, 66779, 66890,
  66938, 66996, 67088, 67304, 67598, 67808, 68111, 68196, 68753, 68759, 68768, 68783,
  69248, 69258, 69308, 69339, 69341, 69444, 69479, 69654, 69656, 70236, 70389, 70511,
  70553, 70701, 70935, 71003, 71028, 71178, 71195, 71300, 71496, 71526, 71628, 71640,
  71990, 72018, 72120, 72213, 72248, 72288, 72486, 72588, 72911, 72930, 73323, 73400,
  73536, 73673, 73700, 73775, 73886, 73940, 73988, 74010, 74193, 74205, 74250, 74286,
  74648, 74675, 74901, 74949, 74996, 75065, 75164, 75171, 75236, 75308, 75513, 75741,
  75776, 75833, 75846, 75891, 76364, 76640, 76724, 76935, 76970, 77000, 77055, 77399,
  77403, 77543, 77750, 77778, 77888, 78120, 78294, 78320, 78329, 78489, 78540, 78581,
  78621, 78651, 78653, 78759, 78824, 79035, 79328, 79395, 79646, 79701, 79781, 79841,
  80036, 80100, 80340, 80348, 80378, 80453, 80795, 80813, 81288, 81426, 81453, 81498,
  81894, 82019, 82056, 82209, 82394, 82404, 82566, 82586, 82605, 82683, 82695, 82805,
  82808, 83006, 83078, 83109, 83123, 83280, 83351, 83516, 83543, 83658, 83724, 84063,
  84161, 84365, 84699, 84746, 84830, 84888, 84929, 84971, 84993, 85014, 85301, 85350,
  85449, 85764, 85853, 85905, 85934, 86175, 86270, 86526, 86609, 86808, 86853, 86856,
  86961, 87221, 87329, 87458, 87479, 87654, 87740, 88064, 88121, 88173, 88176, 88244,
  88320, 88398, 88451, 88565, 88689, 88893, 88976, 88989, 89075, 89103, 89310, 89684,
  89924, 90068, 90180, 90236, 90284, 90405, 90570, 90621, 90951, 90959, 91130, 91259,
  91386, 91394, 91410, 91478, 91575, 91688, 91694, 91736, 91841, 91914, 92076, 92099,
  92154, 92334, 92439, 92456, 92525, 92574, 92621, 92633, 92993, 93035, 93420, 93429,
  93504, 93521, 93693, 93731, 93765, 93779, 93786, 93830, 94215, 94376, 94421, 94653,
  94655, 94830, 94856, 94871, 94950, 94988, 95306, 95640, 95706, 95789, 95853, 95858,
  95964, 96045, 96060, 96333, 96416, 96525, 96630, 96756, 96831, 96885, 96938, 96989,
  97001, 97215, 97284, 97449, 97560, 97629, 97895, 97931, 97988, 98298, 98375, 98408,
  98480, 98541, 98568, 98786, 98838, 98901, 99023, 99213, 99245, 99429, 99524, 99686,
  99714, 99891, 99909, 100181, 100256, 100344, 100430, 100569, 100878, 101121, 101169,
  101178, 101204, 101306, 101378, 101444, 101493, 101639, 101826, 101880, 101910, 102125,
  102159, 102311, 102410, 102648, 102743, 102776, 103004, 103034, 103145, 103466, 103539,
  103569, 103685, 103700, 103965, 104024, 104183, 104616, 104624, 104900, 104969, 105005,
  105071, 105240, 105329, 105369, 105401, 105426, 105503, 105635, 106113, 106148, 106230,
  106278, 106286, 106440, 106499, 106533, 106601, 106674, 106730, 106868, 106971, 107034,
  107043, 107148, 107270, 107301, 107361, 107405, 107493, 107636, 107654, 107748, 107928,
  108063, 108164, 108320, 108375, 108534, 108581, 108609, 108635, 108744, 108840, 108843,
  108869, 109071, 109095, 109124, 109470, 109611, 109676, 109883, 110108, 110139, 110279,
  110385, 110546, 110655, 111144, 111393, 111441, 111456, 111518, 111629, 111818, 112005,
  112125, 112133, 112175, 112230, 112263, 112314, 112784, 112800, 112818, 112844, 112910,
  113000, 113699, 113994, 114239, 114426, 114701, 114729, 114743, 114764, 114879, 115110,
  115233, 115364, 115709, 115794, 115889, 115950, 116001, 116045, 116243, 116340, 116438,
  116453, 116625, 116661, 116873, 117143, 117191, 117255, 117285, 117483, 117644, 118010,
  118454, 118568, 118803, 118881, 118938, 119046, 119225, 119273, 119354, 119390, 119426,
  119664, 119711, 119789, 120003, 120044, 120069, 120275, 120350, 120714, 120731, 120783,
  121239, 121389, 121485, 121550, 121788, 121890, 122169, 122393, 122535, 122604, 122645,
  122931, 123185, 123248, 123365, 123611, 123639, 123725, 123750, 123969, 124080, 124215,
  124341, 124626, 124670, 124860, 124863, 125133, 125271, 125360, 125393, 125403, 125676,
  125696, 125763, 125921, 126254, 126270, 126411, 126440, 126816, 127311, 127535, 127548,
  127604, 127901, 127923, 128039, 128060, 128109, 128174, 128270, 128294, 128304, 128546,
  128549, 128594, 129575, 129654, 129710, 129813, 129974, 130001, 130284, 130380, 130386,
  130491, 131096, 131118, 131165, 131283, 131490, 131606, 131619, 131795, 131828, 132131,
  132174, 132503, 132878, 133004, 133596, 133601, 133653, 133670, 134103, 134303, 134448,
  134558, 134615, 134730, 134820, 134850, 135300, 135326, 135354, 135590, 135666, 135696,
  135731, 135951, 136128, 136131, 136179, 136368, 136479, 136556, 137040, 137405, 137600,
  137765, 137958, 138056, 138171, 138194, 138249, 138474, 138503, 139134, 139139, 139295,
  139350, 139490, 140051, 140064, 140243, 140355, 140375, 140429, 140565, 140831, 140916,
  140946, 141386, 141423, 141488, 141581, 141603, 142074, 142188, 142379, 142403, 142511,
  142613, 142836, 143121, 143325, 143549, 143724, 143891, 144123, 144194, 144401, 144590,
  144645, 144680, 144894, 144944, 145056, 145184, 145298, 145430, 146073, 146111, 146244,
  146363, 146454, 146486, 146561, 146586, 146610, 146874, 147134, 147239, 147459, 147659,
  147708, 148079, 148719, 148761, 148965, 149174, 150255, 150404, 150579, 150956, 151004,
  151304, 151503, 151704, 151734, 151796, 151865, 151929, 151953, 152208, 152448, 152534,
  152681, 152720, 153183, 153621, 153788, 153969, 154020, 154799, 154994, 155024, 156801,
  157056, 157233, 157845, 157925, 157953, 158246, 158589, 158888, 159038, 159284, 159335,
  159530, 159675, 159716, 159788, 159803, 161424, 161469, 162080, 162251, 162371, 162470,
  162854, 163505, 164054, 164085, 164106, 164441, 164513, 164640, 164798, 164855, 165666,
  165983, 166034, 166305, 166598, 166836, 166889, 166970, 167270, 167421, 168606, 168918,
  169139, 169380, 169661, 170843, 171050, 171173, 171240, 171581, 171599, 171813, 172398,
  172431, 172569, 172590, 172635, 172836, 173039, 173165, 173613, 174000, 174126, 174225,
  175401, 176378, 176469, 177269, 177731, 177756, 177926, 178050, 178374, 178479, 178488,
  178499, 178614, 179111, 179486, 179703, 180954, 180959, 181451, 181580, 182070, 182151,
  183395, 183594, 183978, 184641, 185640, 185660, 185816, 186645, 186750, 188936, 189378,
  190388, 190421, 191714, 192236, 196251]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6500000 in
private theorem verified : certified indices := by
  unfold certified
  decide +kernel

theorem H1_holds : H1 := basis_sound indices verified

theorem main : H1 → H2 → OMA.R_oeis_a398551_R1_H2_R2.H2 := by
  intro small count n hn he h
  by_cases b : n ≤ 400000
  · exact small n (by omega) b he
  exact (count_iff n).mp (count n (by omega) he ((obstructed n he).mp h))

theorem tail_iff : OMA.R_oeis_a398551_R1_H2_R2.H2 ↔ H2 := by
  refine ⟨?_,main H1_holds⟩
  intro h n hn he e
  exact (count_iff n).mpr (h n (by omega) he ((obstructed n he).mpr e))

end OMA.R_oeis_a398551_R1_H2_R2_H2_R2
