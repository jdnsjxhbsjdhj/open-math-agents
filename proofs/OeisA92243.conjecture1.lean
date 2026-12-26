import FormalConjectures.OEIS.«92243»

/-! A finite certificate for the prime-gap score. A number in the scan range is
composite precisely when it has a prime divisor at most 1920, apart from the
small prime cases handled directly. Each block verifies its ending prime
index, last prime, last gap, and cumulative score in the Lean kernel.

Based on Vincent T. Mossman’s original certificate, hafidh561’s scoped options,
and ijohanne’s generic checkpoint. Each
checkpoint below names the next odd candidate and the state after scanning
up to that boundary. Most blocks check 16384 odd candidates. The final
block ends immediately after the prime at index 261150. -/

open OeisA92243

namespace OMA.PrimeGap

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


-- All possible composite scan entries have a prime factor at most 1920.
def sieveProduct : ℕ := 330299814997665459752503875936311543658654867563977165754682006007076789023726298028755353475271999414453764134871401945863424316247498974525140884502213619463897242701793280976314619522940952707678656355866315555813453709146270396483864711972590100553162544989477344756108882470964672146103057849578011704570100638149372613055636349494040526380005363336573870322107486828807474961912982325253455883323020690855949007426633568611938908672810913185726817817735856245280443222830596087494005801000571579740438132076783124492309104396505888935213078665394872422903777412625904361394221872967927700481448076066485794738700362833072432132949703400435636025207134810624436376055618005498163855585536582182713434179261367383522239622181965584795602707040077669355630046755401445847804541645846120576194385396822416810

set_option maxRecDepth 16384 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 1920 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 16384 in
lemma small_divisors : ((List.range 1920).all fun i => sieveProduct ^ 10 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 1920) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 1920 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 10)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 43 then decide n.Prime else Nat.gcd n 60415263063373835637355132068513997507264512000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 1920) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 43 = 60415263063373835637355132068513997507264512000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 43) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 1920 then smallTest n else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 3666582) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 1920 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h.2
  · intro hp
    have hm (q : ℕ) (hq : q.Prime) (hle : q ≤ 1920) : n % q ≠ 0 := by
      intro h
      exact (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).elim
        hq.ne_one (by omega)
    exact ⟨⟨⟨hm 2 (by decide) (by decide), hm 3 (by decide) (by decide)⟩,
      hm 5 (by decide) (by decide)⟩, by
      exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))⟩

lemma initial : Valid 6 ⟨2,5,2,1⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

def scanOdd : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → State
  | 0, _, i, last, gap, score => ⟨i, last, gap, score⟩
  | k+1, b, i, last, gap, score =>
    if test b then
      scanOdd k (b+2) (i+1) b (b-last) (score + ((b-last : ℕ) - (gap : ℤ)).sign)
    else scanOdd k (b+2) i last gap score

lemma odd_valid (k b : ℕ) (s : State) (hs : Valid b s) (hodd : Odd b)
    (hlo : 5 ≤ b) (hbound : b+2*k ≤ 3666583) :
    Valid (b+2*k) (scanOdd k b s.index s.last s.gap s.score) := by
  induction k generalizing b s with
  | zero => simpa [scanOdd] using hs
  | succ k ih =>
    obtain ⟨j, hj⟩ := hodd
    have heven : ¬ (b+1).Prime := by
      intro hp
      obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hn : Odd (b+2) := ⟨j+1, by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    have hlt : b < 3666582 := by omega
    rw [he]
    by_cases hp : b.Prime
    · simpa only [scanOdd, (test_spec b hlt).mpr hp, if_true, next] using
        ih (b+2) (next s b) (valid_skip (valid_next hs hp) heven) hn (by omega) (by omega)
    · have hno : test b = false := Bool.eq_false_iff.mpr (mt (test_spec b hlt).mp hp)
      simpa only [scanOdd, hno, Bool.false_eq_true, if_false] using
        ih (b+2) s (valid_skip (valid_skip hs hp) heven) hn (by omega) (by omega)

lemma odd_advance {b k : ℕ} {s t : State} (hs : Valid b s)
    (ho : Odd b) (hl : 5 ≤ b) (hb : b + 2*k ≤ 3666583)
    (hscan : scanOdd k b s.index s.last s.gap s.score = t) : Valid (b+2*k) t :=
  hscan ▸ odd_valid k b s hs ho hl hb


lemma block0 : Valid 7 ⟨2, 5, 2, 1⟩ := valid_skip initial (by decide)

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

/-- Certify one checkpoint from the preceding one. The numerical obligations
are evaluated at each concrete application of this lemma. -/
lemma checkpoint {b : ℕ} {s : State} (hs : Valid b s) {e : ℕ} {t : State}
    (odd : Odd b := by decide +kernel) (lo : 5 ≤ b := by decide +kernel)
    (bound : e ≤ 3666583 := by decide +kernel)
    (width : b + 2*((e-b)/2) = e := by decide +kernel)
    (scan : scanOdd ((e-b)/2) b s.index s.last s.gap s.score = t := by decide +kernel) :
    Valid e t := by
  have h := odd_advance hs odd lo (width.le.trans bound) scan
  exact width ▸ h

lemma block2 : Valid 32775 ⟨3512, 32771, 22, 37⟩ := checkpoint block0
lemma block4 : Valid 65543 ⟨6543, 65539, 2, 38⟩ := checkpoint block2
lemma block6 : Valid 98311 ⟨9438, 98299, 2, 66⟩ := checkpoint block4
lemma block8 : Valid 131079 ⟨12250, 131071, 8, 68⟩ := checkpoint block6
lemma block10 : Valid 163847 ⟨14999, 163841, 22, 83⟩ := checkpoint block8
lemma block12 : Valid 196615 ⟨17704, 196613, 16, 61⟩ := checkpoint block10
lemma block14 : Valid 229383 ⟨20378, 229373, 22, 49⟩ := checkpoint block12
lemma block16 : Valid 262151 ⟨23000, 262147, 8, 54⟩ := checkpoint block14
lemma block18 : Valid 294919 ⟨25606, 294911, 18, 37⟩ := checkpoint block16
lemma block20 : Valid 327687 ⟨28222, 327673, 6, 42⟩ := checkpoint block18
lemma block22 : Valid 360455 ⟨30788, 360439, 18, 27⟩ := checkpoint block20
lemma block24 : Valid 393223 ⟨33334, 393209, 6, 26⟩ := checkpoint block22
lemma block26 : Valid 425991 ⟨35852, 425989, 2, 25⟩ := checkpoint block24
lemma block28 : Valid 458759 ⟨38367, 458747, 18, 33⟩ := checkpoint block26
lemma block30 : Valid 491527 ⟨40882, 491503, 2, 17⟩ := checkpoint block28
lemma block32 : Valid 524295 ⟨43389, 524287, 18, 5⟩ := checkpoint block30
lemma block34 : Valid 557063 ⟨45859, 557059, 2, 33⟩ := checkpoint block32
lemma block36 : Valid 589831 ⟨48340, 589829, 18, 58⟩ := checkpoint block34
lemma block38 : Valid 622599 ⟨50804, 622577, 6, 71⟩ := checkpoint block36
lemma block40 : Valid 655367 ⟨53227, 655357, 6, 38⟩ := checkpoint block38
lemma block42 : Valid 688135 ⟨55672, 688133, 22, 41⟩ := checkpoint block40
lemma block44 : Valid 720903 ⟨58097, 720901, 2, 66⟩ := checkpoint block42
lemma block46 : Valid 753671 ⟨60508, 753659, 12, 12⟩ := checkpoint block44
lemma block48 : Valid 786439 ⟨62946, 786433, 2, 42⟩ := checkpoint block46
lemma block50 : Valid 819207 ⟨65347, 819187, 14, 53⟩ := checkpoint block48
lemma block52 : Valid 851975 ⟨67763, 851971, 14, 46⟩ := checkpoint block50
lemma block54 : Valid 884743 ⟨70168, 884717, 18, 71⟩ := checkpoint block52
lemma block56 : Valid 917511 ⟨72546, 917503, 32, 86⟩ := checkpoint block54
lemma block58 : Valid 950279 ⟨74927, 950269, 18, 66⟩ := checkpoint block56
lemma block60 : Valid 983047 ⟨77278, 982981, 8, 73⟩ := checkpoint block58
lemma block62 : Valid 1015815 ⟨79667, 1015813, 44, 69⟩ := checkpoint block60
lemma block64 : Valid 1048583 ⟨82024, 1048573, 2, 92⟩ := checkpoint block62
lemma block66 : Valid 1081351 ⟨84378, 1081337, 6, 118⟩ := checkpoint block64
lemma block68 : Valid 1114119 ⟨86756, 1114117, 6, 165⟩ := checkpoint block66
lemma block70 : Valid 1146887 ⟨89082, 1146881, 4, 145⟩ := checkpoint block68
lemma block72 : Valid 1179655 ⟨91465, 1179649, 8, 152⟩ := checkpoint block70
lemma block74 : Valid 1212423 ⟨93793, 1212401, 4, 101⟩ := checkpoint block72
lemma block76 : Valid 1245191 ⟨96113, 1245187, 18, 126⟩ := checkpoint block74
lemma block78 : Valid 1277959 ⟨98460, 1277957, 46, 126⟩ := checkpoint block76
lemma block80 : Valid 1310727 ⟨100786, 1310723, 4, 134⟩ := checkpoint block78
lemma block82 : Valid 1343495 ⟨103109, 1343491, 12, 99⟩ := checkpoint block80
lemma block84 : Valid 1376263 ⟨105407, 1376257, 20, 115⟩ := checkpoint block82
lemma block86 : Valid 1409031 ⟨107738, 1409027, 10, 128⟩ := checkpoint block84
lemma block88 : Valid 1441799 ⟨110055, 1441771, 14, 127⟩ := checkpoint block86
lemma block90 : Valid 1474567 ⟨112362, 1474559, 10, 118⟩ := checkpoint block88
lemma block92 : Valid 1507335 ⟨114699, 1507321, 20, 96⟩ := checkpoint block90
lemma block94 : Valid 1540103 ⟨116972, 1540087, 8, 76⟩ := checkpoint block92
lemma block96 : Valid 1572871 ⟨119268, 1572869, 16, 58⟩ := checkpoint block94
lemma block98 : Valid 1605639 ⟨121549, 1605631, 2, -7⟩ := checkpoint block96
lemma block100 : Valid 1638407 ⟨123840, 1638353, 4, -20⟩ := checkpoint block98
lemma block102 : Valid 1671175 ⟨126128, 1671161, 22, -14⟩ := checkpoint block100
lemma block104 : Valid 1703943 ⟨128413, 1703941, 38, 2⟩ := checkpoint block102
lemma block106 : Valid 1736711 ⟨130665, 1736701, 12, -32⟩ := checkpoint block104
lemma block108 : Valid 1769479 ⟨132937, 1769473, 32, -61⟩ := checkpoint block106
lemma block110 : Valid 1802247 ⟨135226, 1802239, 8, -67⟩ := checkpoint block108
lemma block112 : Valid 1835015 ⟨137523, 1835003, 4, -62⟩ := checkpoint block110
lemma block114 : Valid 1867783 ⟨139801, 1867771, 2, -93⟩ := checkpoint block112
lemma block116 : Valid 1900551 ⟨142070, 1900543, 2, -57⟩ := checkpoint block114
lemma block118 : Valid 1933319 ⟨144347, 1933301, 12, -64⟩ := checkpoint block116
lemma block120 : Valid 1966087 ⟨146604, 1966079, 30, -92⟩ := checkpoint block118
lemma block122 : Valid 1998855 ⟨148857, 1998839, 12, -80⟩ := checkpoint block120
lemma block124 : Valid 2031623 ⟨151127, 2031611, 12, -78⟩ := checkpoint block122
lemma block126 : Valid 2064391 ⟨153384, 2064389, 10, -113⟩ := checkpoint block124
lemma block128 : Valid 2097159 ⟨155610, 2097143, 10, -121⟩ := checkpoint block126
lemma block130 : Valid 2129927 ⟨157879, 2129903, 12, -132⟩ := checkpoint block128
lemma block132 : Valid 2162695 ⟨160143, 2162681, 18, -143⟩ := checkpoint block130
lemma block134 : Valid 2195463 ⟨162373, 2195461, 18, -117⟩ := checkpoint block132
lemma block136 : Valid 2228231 ⟨164597, 2228221, 12, -121⟩ := checkpoint block134
lemma block138 : Valid 2260999 ⟨166848, 2260967, 6, -155⟩ := checkpoint block136
lemma block140 : Valid 2293767 ⟨169083, 2293757, 6, -169⟩ := checkpoint block138
lemma block142 : Valid 2326535 ⟨171291, 2326517, 10, -133⟩ := checkpoint block140
lemma block144 : Valid 2359303 ⟨173513, 2359267, 6, -143⟩ := checkpoint block142
lemma block146 : Valid 2392071 ⟨175761, 2392067, 10, -134⟩ := checkpoint block144
lemma block148 : Valid 2424839 ⟨177974, 2424833, 6, -129⟩ := checkpoint block146
lemma block150 : Valid 2457607 ⟨180196, 2457569, 6, -137⟩ := checkpoint block148
lemma block152 : Valid 2490375 ⟨182419, 2490337, 8, -191⟩ := checkpoint block150
lemma block154 : Valid 2523143 ⟨184634, 2523139, 6, -239⟩ := checkpoint block152
lemma block156 : Valid 2555911 ⟨186865, 2555897, 4, -212⟩ := checkpoint block154
lemma block158 : Valid 2588679 ⟨189110, 2588671, 2, -253⟩ := checkpoint block156
lemma block160 : Valid 2621447 ⟨191307, 2621431, 44, -277⟩ := checkpoint block158
lemma block162 : Valid 2654215 ⟨193541, 2654213, 4, -291⟩ := checkpoint block160
lemma block164 : Valid 2686983 ⟨195746, 2686979, 6, -245⟩ := checkpoint block162
lemma block166 : Valid 2719751 ⟨198007, 2719747, 6, -235⟩ := checkpoint block164
lemma block168 : Valid 2752519 ⟨200168, 2752517, 4, -235⟩ := checkpoint block166
lemma block170 : Valid 2785287 ⟨202375, 2785273, 12, -244⟩ := checkpoint block168
lemma block172 : Valid 2818055 ⟨204612, 2818043, 10, -217⟩ := checkpoint block170
lemma block174 : Valid 2850823 ⟨206842, 2850811, 14, -232⟩ := checkpoint block172
lemma block176 : Valid 2883591 ⟨209013, 2883577, 14, -250⟩ := checkpoint block174
lemma block178 : Valid 2916359 ⟨211204, 2916343, 6, -249⟩ := checkpoint block176
lemma block180 : Valid 2949127 ⟨213389, 2949119, 6, -232⟩ := checkpoint block178
lemma block182 : Valid 2981895 ⟨215593, 2981887, 14, -237⟩ := checkpoint block180
lemma block184 : Valid 3014663 ⟨217807, 3014659, 6, -220⟩ := checkpoint block182
lemma block186 : Valid 3047431 ⟨219972, 3047423, 4, -196⟩ := checkpoint block184
lemma block188 : Valid 3080199 ⟨222164, 3080167, 8, -180⟩ := checkpoint block186
lemma block190 : Valid 3112967 ⟨224357, 3112943, 10, -200⟩ := checkpoint block188
lemma block192 : Valid 3145735 ⟨226548, 3145721, 10, -194⟩ := checkpoint block190
lemma block194 : Valid 3178503 ⟨228754, 3178499, 10, -164⟩ := checkpoint block192
lemma block196 : Valid 3211271 ⟨230983, 3211213, 6, -144⟩ := checkpoint block194
lemma block198 : Valid 3244039 ⟨233181, 3244013, 4, -198⟩ := checkpoint block196
lemma block200 : Valid 3276807 ⟨235370, 3276803, 4, -203⟩ := checkpoint block198
lemma block202 : Valid 3309575 ⟨237544, 3309571, 8, -168⟩ := checkpoint block200
lemma block204 : Valid 3342343 ⟨239725, 3342341, 10, -150⟩ := checkpoint block202
lemma block206 : Valid 3375111 ⟨241873, 3375109, 26, -141⟩ := checkpoint block204
lemma block208 : Valid 3407879 ⟨244068, 3407857, 6, -186⟩ := checkpoint block206
lemma block210 : Valid 3440647 ⟨246281, 3440627, 6, -165⟩ := checkpoint block208
lemma block212 : Valid 3473415 ⟨248428, 3473399, 16, -144⟩ := checkpoint block210
lemma block214 : Valid 3506183 ⟨250562, 3506179, 8, -132⟩ := checkpoint block212
lemma block216 : Valid 3538951 ⟨252687, 3538949, 16, -125⟩ := checkpoint block214
lemma block218 : Valid 3571719 ⟨254866, 3571699, 18, -94⟩ := checkpoint block216
lemma block220 : Valid 3604487 ⟨257024, 3604481, 30, -25⟩ := checkpoint block218
lemma block222 : Valid 3637255 ⟨259243, 3637223, 6, -10⟩ := checkpoint block220
lemma block224 : Valid 3666583 ⟨261150, 3666581, 42, 1⟩ := checkpoint block222

end

end

end OMA.PrimeGap

theorem OMA.solution : type_of% @OeisA92243.conjecture1 := by
  refine ⟨261150, by decide, ?_⟩
  have h : OeisA92243.a 261150 = 1 := OMA.PrimeGap.block224.2.2.2.2
  omega
