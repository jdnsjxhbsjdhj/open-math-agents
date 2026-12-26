import OMAReductions.R_oeis_a263321_R1_H3_R1_H1_R1

/-!
Step oeis-a263321.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a263321.R1.H3.R1.H1_R1.

Proof summary (pure Nat, kernel-verified):
1. Certify all 63 primes <= 310 via trial division up to 17 and a 311-bit sieve.
2. Certify Nat.totient k for 1 <= k <= 310 via prime power factorizations.
3. Certify Nat.primeCounting (k^2) for 1 <= k <= 310 via a 48050-bit odd-prime bitmask
   and 5-step SWAR320 popcount modulo 2^32 - 1.
4. Certify the exact table f(k) = phi(k) * pi(k^2) and running even-half count for k <= 310.
5. Eliminate all n in [11, 310] via 30 plateau upper bounds (sorted permutation certificates)
   and 964 single-pair collision witnesses covering every m = 4 (mod 8) in [52, 7762].
-/

namespace OeisA263321R1H3R1H1R1H1

open OMA.S_oeis_a263321

private def f (k : ℕ) : ℕ := Nat.totient k * Nat.primeCounting (k ^ 2)

private def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1
    else
      let h := pow2Aux fuel (n / 2)
      if n % 2 = 0 then h * h else 2 * h * h

private def pow2 (n : ℕ) : ℕ := pow2Aux 20 n

private theorem pow2Aux_eq : ∀ fuel n, n < 2 ^ fuel → pow2Aux fuel n = 2 ^ n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; rfl
  | fuel + 1, n, hn => by
    unfold pow2Aux
    split_ifs with h0 he
    · subst h0; rfl
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      rw [pow2Aux_eq fuel (n / 2) hhalf, ← pow_add]; congr 1; omega
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      rw [pow2Aux_eq fuel (n / 2) hhalf, mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega

private theorem pow2_eq {n : ℕ} (hn : n < 1048576) : pow2 n = 2 ^ n :=
  pow2Aux_eq 20 n (by norm_num; exact hn)

private theorem testBit_pow2_sub_one_eq (n i : ℕ) (hn : n < 1048576) : (pow2 n - 1).testBit i = decide (i < n) := by
  rw [pow2_eq hn, Nat.testBit_two_pow_sub_one]

private theorem testBit_add_mul_two_pow (a b p i : ℕ) (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hsub : p = (p - i) + i := by omega
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = a / 2 ^ i + 2 ^ (p - i) * b := by
      rw [hsub, pow_add, mul_right_comm, mul_comm (2 ^ (p - i)) b]
      have hpos : 0 < 2 ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel, mul_comm b]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
    have hmod : (a / 2 ^ i + 2 ^ (p - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, zero_mul, Nat.zero_mod,
        add_zero, Nat.mod_mod]
    simp [hmod]
  · have hsub : i = p + (i - p) := by omega
    have hpos_p : 0 < 2 ^ p := by positivity
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = b / 2 ^ (i - p) := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_p,
        Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]
    simp [hdiv]

private def geom (p k : ℕ) : ℕ := (pow2 (k * p) - 1) / (pow2 p - 1)

private def geomRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * geomRec p k

private theorem geomRec_mul (p : ℕ) : ∀ k, geomRec p k * (2 ^ p - 1) = 2 ^ (k * p) - 1
  | 0 => by simp [geomRec]
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    simp only [geomRec]
    rw [add_mul, one_mul, mul_assoc, geomRec_mul p k]
    have hmul : 2 ^ p * (2 ^ (k * p) - 1) = 2 ^ (k * p + p) - 2 ^ p := by
      rw [Nat.mul_sub, mul_one, ← pow_add, add_comm p (k * p)]
    rw [hmul, add_mul, one_mul]
    have h3 : 2 ^ p ≤ 2 ^ (k * p + p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private theorem geom_eq_geomRec {p k : ℕ} (hp : 0 < p) (hpB : p < 1048576)
    (hkpB : k * p < 1048576) : geom p k = geomRec p k := by
  unfold geom
  rw [pow2_eq hkpB, pow2_eq hpB, ← geomRec_mul p k]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  exact Nat.mul_div_cancel _ hpos

private theorem testBit_geomRec {p : ℕ} (hp : 0 < p) :
    ∀ k i, (geomRec p k).testBit i = decide (p ∣ i ∧ i < k * p)
  | 0, i => by simp [geomRec]
  | k + 1, i => by
    simp only [geomRec]
    have h1 : (1 : ℕ) < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [testBit_add_mul_two_pow 1 (geomRec p k) p i h1]
    split_ifs with hi
    · have hbit1 : (1 : ℕ).testBit i = decide (i = 0) := by
        cases i with
        | zero => rfl
        | succ n =>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.div_eq_of_lt this]
      rw [hbit1]
      have hiff : i = 0 ↔ p ∣ i ∧ i < (k + 1) * p := by
        constructor
        · rintro rfl; exact ⟨dvd_zero p, by positivity⟩
        · rintro ⟨hd, _⟩
          by_contra hne
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
          omega
      simp [hiff]
    · rw [testBit_geomRec hp k (i - p)]
      have hiff : (p ∣ i - p ∧ i - p < k * p) ↔ (p ∣ i ∧ i < (k + 1) * p) := by
        have hadd : (k + 1) * p = k * p + p := by ring
        have hge : p ≤ i := by omega
        constructor
        · rintro ⟨hd, hlt⟩
          refine ⟨?_, by omega⟩
          obtain ⟨q, hq⟩ := hd; exact ⟨q + 1, by rw [mul_add, mul_one, ← hq]; omega⟩
        · rintro ⟨hd, hlt⟩
          refine ⟨?_, by omega⟩
          obtain ⟨q, hq⟩ := hd
          have hqpos : 1 ≤ q := by nlinarith
          exact ⟨q - 1, by zify [hqpos, hge] at hq ⊢; linarith⟩
      exact decide_eq_decide.mpr hiff

private theorem testBit_mul_geomRec {w : ℕ} (hw : 0 < w) :
    ∀ m i, ((2 ^ w - 1) * geomRec (2 * w) m).testBit i =
      decide (i % (2 * w) < w ∧ i < m * (2 * w))
  | 0, i => by simp [geomRec]
  | m + 1, i => by
    simp only [geomRec]
    have hrew : (2 ^ w - 1) * (1 + 2 ^ (2 * w) * geomRec (2 * w) m) =
        (2 ^ w - 1) + 2 ^ (2 * w) * ((2 ^ w - 1) * geomRec (2 * w) m) := by ring
    rw [hrew]
    have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have hmono : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    rw [testBit_add_mul_two_pow _ _ (2 * w) i hlt]
    split_ifs with hi
    · rw [Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt hi]
      have hbound : i < (m + 1) * (2 * w) := by nlinarith
      simp [hbound]
    · rw [testBit_mul_geomRec hw m (i - 2 * w)]
      have hmod : (i - 2 * w) % (2 * w) = i % (2 * w) := by
        have hge : 2 * w ≤ i := by omega
        have := Nat.mod_eq_sub_mod hge; exact this.symm
      have hlt_iff : i - 2 * w < m * (2 * w) ↔ i < (m + 1) * (2 * w) := by
        have : (m + 1) * (2 * w) = m * (2 * w) + 2 * w := by ring
        omega
      simp [hmod, hlt_iff]

-- 1. Primes <= 310
private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isSmallPrime (p : ℕ) : Bool :=
  2 ≤ p && p < 361 && smallDivs.all (fun d => d ≥ p || p % d != 0)

private theorem smallDivs_complete : ∀ p ≤ 18, p.Prime → p ∈ smallDivs := by
  intro p hle hp
  interval_cases p <;> simp [smallDivs] at hp ⊢ <;> norm_num at hp

private theorem prime_of_isSmallPrime {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨h2, hlt⟩, hdiv⟩
  by_contra hnp
  have hp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hle : Nat.minFac p ≤ 18 := by nlinarith
  have hmem : Nat.minFac p ∈ smallDivs := smallDivs_complete _ hle hp
  have hd := hdiv _ hmem
  have hmin_lt : Nat.minFac p < p :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hp))
  have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hd with hge | hne
  · omega
  · exact hne hmod

private def oddPrimes : List ℕ :=[
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307
]

private theorem oddPrimes_ok : oddPrimes.all (fun p => isSmallPrime p && 3 ≤ p && p ≤ 310) = true := by
  decide +kernel

private theorem oddPrimes_prime {p : ℕ} (hp : p ∈ oddPrimes) : p.Prime := by
  have h := List.all_eq_true.mp oddPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_isSmallPrime h.1.1

private theorem oddPrimes_ge3 {p : ℕ} (hp : p ∈ oddPrimes) : 3 ≤ p := by
  have h := List.all_eq_true.mp oddPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private theorem oddPrimes_le310 {p : ℕ} (hp : p ∈ oddPrimes) : p ≤ 310 := by
  have h := List.all_eq_true.mp oddPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem oddPrimes_complete_check :
    (List.range 154).all (fun i => let p := 2 * i + 3; !isSmallPrime p || oddPrimes.contains p) = true := by
  decide +kernel

private theorem oddPrimes_complete {p : ℕ} (h3 : 3 ≤ p) (hle : p ≤ 310) (hp : p.Prime) :
    p ∈ oddPrimes := by
  have hodd : p % 2 = 1 := by
    have hne : p ≠ 2 := by omega
    exact (hp.eq_two_or_odd.resolve_left hne)
  have hi : (p - 3) / 2 < 154 := by omega
  have hpeq : 2 * ((p - 3) / 2) + 3 = p := by omega
  have hchk := List.all_eq_true.mp oddPrimes_complete_check ((p - 3) / 2) (List.mem_range.mpr hi)
  simp only [hpeq, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
  have hsp : isSmallPrime p = true := by
    simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro d hd
    by_cases hge : d ≥ p
    · exact Or.inl hge
    · refine Or.inr ?_
      intro hmod
      have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := by
        simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd; omega
      rcases hp.eq_one_or_self_of_dvd d hdv with h1 | hs <;> omega
  rcases hchk with hf | hm
  · simp [hsp] at hf
  · exact hm

-- 2. Prime-mask sieve over odd numbers 2*i + 1 for i < L = 48050 (covers 1..96099)
private def L : ℕ := 48050

private def M : ℕ := 0x100802420014106020c20124802114100002430c840021225240000020145024041104228020028a4030424110810002084800892500982420c100108200a45a0880002412900010c040028101001940a20145200200a0404800030004424084182c30100024080992400c02000c82906020104400420900010180014c200809101001840a2804502184580802002030020030020080c02000004400900402d001200969808000220800920001128200b0096184000822100826010912402480000112000c84090024002d10084110c20910102422430c10982800104184800002810826000824182d125204048100040225260204340108008a00240021100124001948a01040001200140869004205004008820100008840008960004101024000b40108205245800020049220005244000908029861900301800001021044120020204a4080080910c02120000402004900c020908300808000205a0820114000c000b4026090000100110880882102ca04204009020101a24008b29049028020244320020109061040a0890000000110c34012022c800b00049904204021208140924220001040840144004a05204000101029240a0c12100512500100810080902124420036994020024110000102d22000180c00002002102400c800028204020000309004100060140820001100001040040840004020b08141808204800944040100225000808a0180522880130c84006800d26024c021100021240a0080080102502414016000c20026000c041828020801140060104108821a00000045224004000828108108805040000060008224100260044204244100840844305840208168049128001140a21009205800244000061208800000060048100004a4c300104000804048820064028260940120040225000804068860200041300060109000020a4484190000820410486900410424100830902000900000c30002030120010812090520102500c000040008804304a0102912484090c10006000d22000080884c20886020092900010026480012002810002410882014102100400814100100c041000841805104820340100001004821248909848004060008200161021a60a00100001004045048a0800812404020020010832000084006092402c001b00200001201025108029840300224a0c90000400120410c200024008240148b0814822106100000012020c845a0006810930806020404880100800510410802c104a01844220000129a0484400000900804110006094820022430000090802c044240020805024801b08b4104002100524c100008101821204b01061001040b4c120064228000840108100301801804008020120241044008908209841808148164000a0004802080400c224800a0002c101240b04961001104000000368041001a4510420184120000410002012820d02084414084402902010c001124009a24008808008028800004300004108045840140808124a6000010112120000520080810930106004c10882000c200100008024004a40240201140021824a40301004008021108108809100805000240028108004140841028229821900209005200a0524c80914030c800808300009108a2024002086c12c00410802810500004410400904902080030480092002180084c201005205004040100920300800a4020100d008a0490880100c02022180084000812006520804800002c201200a2180000880034ca08005201000204040104005244800821068128024104320009205064908800800004800b0c108121120201044040829301041904040040028000144160000008045200928145020a4004022182030d22080004000830420490802906010080510026000d025000248148801000821344109848200064048028025008004108a00021024221800a0000820480090424190022400584482112012400024824010500022130802804820402024000004400004490002080c02c025040140941220a4520c200009004000a00248824109841a00940001008a04000941064000840000a0810500120084c06006c20000590020004c305004a08200928220244044209824124041804101004009a2400880810000500120c10800802980424426086002926584004800d10500100802912810800110420080820c86104c10190420c20530080010810100104400802900826080486004110024190032084800106400800914110080114480980d024060348200824208021348000804300820040308164100020b00300041204044000800100004020000361129008a00304a20005005000000b0890402580020c80884000124000c221100020200844b21808000064008128049101820a04200900204040800a21024325001a40000840200801008001804008225800021024001820808241008001220940a6800422020420420904902c844204200800200820904308821220825140048164308801004a0002010184080836006410506110080090512104020014086822800124086100410480020c241105020004204101120301045204220029100804200941829000044008000804000825100100068120a0094400010c02480190020102022ca0100410100030d260840128141108260248b01801008001840a48104205000a04048061008004200a6802412886100884016022400100810980420c80500012010c02020004404082c00124510830810000102120006090002804400004880c028800048900060205800204021028005024840100040101240000941808129044100908849300a2180412986100804490024812802806104c10912120582014000900020c02000402810900922000c00006c300021900900144200220108041108220040a00240921024840204240025025220000901008000a00a08b0010000102490c02000d308020108148801220a60904048040008840240240004004801240809121224a05200801928008a04a0c801001120060240a60001220044008820000101841100220001220a0090000110902d06180420000420102434014880810806184892904000002090414000112020404084010920400500832000910000190424802c32400014414080420480110000880800100104822012812022400ca20065200040940200141001a04b0030892110c84400000110802906184080884402920424486004c304820a00901165100000008000060224044808248805000804300248049000800140061821221821a0010114000080024c128940301a0100c200125120a04008140028024060100248840121a4400812894110820514000112020c001800848021000204044848060300040a0c22100c021824204a2082110502094000094802484130c160101020245800a48021201840908a0014020c80100086884c10d20424810110910800400820006810c00184022804022106490004180012420080406900d100801244b4892002000414812112c009861204200024100840804101800208044008b60100200021204349000220200844800905300041100a4084400c20014402014000822480800914000920080c90100d028260140b40040124065300129020228804844020001001040a08241004220021040061120008820a4032900510082400894080020c02410014094930580100c008028008004140229005009000a04201860009800144061060105045844028001028044a4810080c12806004014800810420490c120120008a01000a2910c104841000140100000a2130000110430022504080104d02120090080106120024100816004410122400c24086102420180400190022902084804890502082014880990410ca6480080106c100200a0090184102d001048160040000860a08001140304801204060121109040004148104020200208028020009a4000ca0810900006010092002902804510802810c000a4080010092032884484406810c009800040b09800204804208829068004260808101068009204240000861320020140a20141301801a0026002100c04400082990130402034480104102582120c04012000020120c30800d10826094806000000d041800a20140220064a00129908104005840820105001820108208804005220240021840209001004900005120a2404880104102402184830000d00586010034084810884120084912520002010830806402182004494884020404080400106912880480032100100500004004080410424400c328000304a00a0082980812902010c048840020a2104812980020804000c10806400984004420082c201244000a6010430024000422094800000480484112d000020a4810002120522010804086010504420092100000920420410100d10c205100a08100004860100329800024044000048028229020844048820228021044160104100860a0012910d00022020496082522000500010004c204800000041969100040b04220800328841808241065004a0530884010030020400000116d00900014802004430120584834000c00402090012102022c800000021900220840040809041008804040840028304024204209109120060000a4184400520480890884d12420130002004130400400422812d225001a4824084122022430010082c105261040220004121840200b4080c10d240808948808320005100121801108000904229025325020004a01920208204200060864004844000201049021a44304b0104c205000140128809201004104248009028205904a4102022882000434000000c201048900808308224a08200168000200148800000124004148040141121801a0824800800c805004a20101100040a44909864008821104048848008a20008a0800412084010ca0000422802104086880c025044000021961108840340240929108000b00a00101209004340820124209040208808061121a2404c060840321001940800004000065808000101200805940a0910400c820144908140009000204048800205a00a4800002110884480806080c00020004026000912102080c269061104a45200809008104021340301160005004200901844208020240108005108064240240028329060848108104101a60904201141224804244008828228841a0014096120100000484010c009224044821041100a0010812006102124004016890912080420830084820c801340020920300000048000001025805000969060200041840a09104021020a48021821200240100020944104a21304260028000040304200901024801b0020800402c221100848920300804a0c800049009860a0c10084402004190810890d02126400816000820c241a0000000500982004000900522080500892006030480584c201108008000944b4186512020510084884500020520810096830484180000800822886010c00092022180504484092830406404c008040029800344a2004000d204800048104320225300160029208200304861005329040b04b0000520500420c84080c00c021244b20060120844240000020221021800100900300841b0020802912020090084802c205801144000000005a20040149820004a25848a0014d009a2030002184820902400092004520080410c26184112004424000812910484124800010100d021044160060100a0020c00802402920400c24100822424110034094930082080406004800820094000192820502020400190402400020c801140208245800128004021004244821868020224808908040220841908248121320040040a0012d100020104049044008a2024014814020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private def compMask (p : ℕ) : ℕ :=
  let s := (3 * p - 1) / 2
  let k := (L - s + p - 1) / p
  (geom p k <<< s) &&& (pow2 L - 1)

private def allCover : ℕ := oddPrimes.foldl (fun acc p => acc ||| compMask p) 0

private theorem no_overlap : oddPrimes.all (fun p => (M &&& compMask p) == 0) = true := rfl

private theorem full_cover : ((M ||| allCover) &&& (pow2 L - 2)) = pow2 L - 2 := rfl

private theorem M_bit0 : M.testBit 0 = false := rfl

private theorem testBit_foldl_or (ps : List ℕ) (acc i : ℕ) :
    (ps.foldl (fun a p => a ||| compMask p) acc).testBit i = true →
      acc.testBit i = true ∨ ∃ p ∈ ps, (compMask p).testBit i = true := by
  induction ps generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons p ps ih =>
    intro h
    rcases ih (acc ||| compMask p) h with h1 | ⟨q, hq, hb⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with ha | hc
      · exact Or.inl ha
      · exact Or.inr ⟨p, List.mem_cons_self, hc⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hb⟩

private theorem testBit_compMask_true {p i : ℕ} (hp : p ∈ oddPrimes)
    (h : (compMask p).testBit i = true) : ¬ (2 * i + 1).Prime := by
  have hp3 := oddPrimes_ge3 hp
  have hple := oddPrimes_le310 hp
  unfold compMask at h
  set s := (3 * p - 1) / 2
  set k := (L - s + p - 1) / p
  have hLlt : L < 1048576 := by unfold L; omega
  rw [Nat.testBit_land, Bool.and_eq_true] at h
  have hshift := h.1
  have hiL : i < L := by
    have h2 := h.2
    rw [testBit_pow2_sub_one_eq L i hLlt, decide_eq_true_eq] at h2
    exact h2
  rw [Nat.testBit_shiftLeft] at hshift
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshift
  have hsi : s ≤ i := hshift.1
  have hg := hshift.2
  have hkp : k * p < 1048576 := by
    have hk_le : k * p ≤ L - s + p - 1 := Nat.div_mul_le_self _ _
    unfold L at hk_le; omega
  rw [geom_eq_geomRec (by omega) (by omega) hkp, testBit_geomRec (by omega),
    decide_eq_true_eq] at hg
  obtain ⟨q, hq⟩ := hg.1
  have hodd_p : p % 2 = 1 := (oddPrimes_prime hp).eq_two_or_odd.resolve_left (by omega)
  have heq : 2 * i + 1 = p * (2 * q + 3) := by
    have hmul : p * (2 * q + 3) = 2 * (p * q) + 3 * p := by ring
    omega
  intro hpr
  rw [heq] at hpr
  rcases hpr.eq_one_or_self_of_dvd p ⟨2 * q + 3, rfl⟩ with h1 | hs <;> nlinarith

private theorem testBit_compMask_of_dvd {p i : ℕ} (hp : p ∈ oddPrimes)
    (hiL : i < L) (hdvd : p ∣ 2 * i + 1) (hlt : p < 2 * i + 1) :
    (compMask p).testBit i = true := by
  have hp3 := oddPrimes_ge3 hp
  have hple := oddPrimes_le310 hp
  have hodd_p : p % 2 = 1 := (oddPrimes_prime hp).eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : m % 2 = 1 := by
    by_contra he
    have h2 : (p * m) % 2 = 0 := by rw [Nat.mul_mod, hodd_p]; omega
    rw [← hm] at h2; omega
  have hm_ge3 : 3 ≤ m := by
    have : 1 < m := by nlinarith
    omega
  set s := (3 * p - 1) / 2
  set k := (L - s + p - 1) / p
  have h3pm : 3 * p ≤ p * m := by rw [mul_comm 3 p]; exact Nat.mul_le_mul_left p hm_ge3
  have hsi : s ≤ i := by omega
  have h2m : 2 * ((m - 3) / 2) = m - 3 := by omega
  have hdiff : i - s = p * ((m - 3) / 2) := by
    have hmul : 2 * (p * ((m - 3) / 2)) = p * (m - 3) := by
      rw [← mul_assoc, mul_comm 2 p, mul_assoc, h2m]
    have hsubm : p * (m - 3) = p * m - 3 * p := by rw [Nat.mul_sub]; ring
    omega
  unfold compMask
  have hLlt : L < 1048576 := by unfold L; omega
  rw [Nat.testBit_land, Bool.and_eq_true]
  refine ⟨?_, by rw [pow2_eq hLlt, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hiL⟩
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hsi, ?_⟩
  have hkp : k * p < 1048576 := by
    have hk_le : k * p ≤ L - s + p - 1 := Nat.div_mul_le_self _ _
    unfold L at hk_le; omega
  rw [geom_eq_geomRec (by omega) (by omega) hkp, testBit_geomRec (by omega),
    decide_eq_true_eq]
  refine ⟨⟨(m - 3) / 2, hdiff⟩, ?_⟩
  have hlt_mul : i - s < L - s := by omega
  have hkp_ge : L - s ≤ k * p := by
    have hmod := Nat.div_add_mod (L - s + p - 1) p
    have hmlt := Nat.mod_lt (L - s + p - 1) (by omega : 0 < p)
    change p * k + (L - s + p - 1) % p = L - s + p - 1 at hmod
    rw [mul_comm] at hmod; omega
  omega

private theorem testBit_M {i : ℕ} (hi : i < L) : M.testBit i = decide (2 * i + 1).Prime := by
  by_cases hi0 : i = 0
  · subst hi0; rw [M_bit0]; decide
  · have hpos : 1 ≤ i := by omega
    have hpowL : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by unfold L; omega)
    by_cases hM : M.testBit i = true
    · rw [hM]; symm; rw [decide_eq_true_eq]
      by_contra hnp
      have hqp : (Nat.minFac (2 * i + 1)).Prime := Nat.minFac_prime (by omega)
      have hsq : Nat.minFac (2 * i + 1) ^ 2 ≤ 2 * i + 1 := Nat.minFac_sq_le_self (by omega) hnp
      have hqle : Nat.minFac (2 * i + 1) ≤ 310 := by unfold L at hi; nlinarith
      have hqne2 : Nat.minFac (2 * i + 1) ≠ 2 := by
        intro h2; have hd := Nat.minFac_dvd (2 * i + 1); rw [h2] at hd; omega
      have hq3 : 3 ≤ Nat.minFac (2 * i + 1) := by have := hqp.two_le; omega
      have hqmem : Nat.minFac (2 * i + 1) ∈ oddPrimes := oddPrimes_complete hq3 hqle hqp
      have hqlt : Nat.minFac (2 * i + 1) < 2 * i + 1 :=
        lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hqp))
      have hcm := testBit_compMask_of_dvd hqmem hi (Nat.minFac_dvd _) hqlt
      have hdisj : (M &&& compMask (Nat.minFac (2 * i + 1))) = 0 := by
        have := List.all_eq_true.mp no_overlap _ hqmem
        simpa using this
      have htb : (M &&& compMask (Nat.minFac (2 * i + 1))).testBit i = true := by
        rw [Nat.testBit_land, hM, hcm]; rfl
      rw [hdisj] at htb; simp at htb
    · simp only [Bool.not_eq_true] at hM
      rw [hM]; symm; rw [decide_eq_false_iff_not]
      have hcov : ((M ||| allCover) &&& (pow2 L - 2)).testBit i = true := by
        have hLlt : L < 1048576 := by unfold L; omega
        rw [full_cover, pow2_eq hLlt]
        have hbit : (2 ^ L - 1).testBit i = true := by
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]
        have hLpos : 1 ≤ L := by unfold L; omega
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel hLpos]
        have heq1 : 2 ^ L - 1 = 1 + 2 ^ 1 * (2 ^ (L - 1) - 1) := by norm_num; omega
        have heq2 : 2 ^ L - 2 = 0 + 2 ^ 1 * (2 ^ (L - 1) - 1) := by norm_num; omega
        have hne : (2 ^ L - 2).testBit i = (2 ^ L - 1).testBit i := by
          rw [heq2, heq1, testBit_add_mul_two_pow 0 _ 1 i (by norm_num),
            testBit_add_mul_two_pow 1 _ 1 i (by norm_num)]
          simp [show ¬ i < 1 by omega]
        rw [hne, hbit]
      rw [Nat.testBit_land, Bool.and_eq_true, Nat.testBit_lor, Bool.or_eq_true] at hcov
      rcases hcov.1 with hMt | hct
      · simp [hM] at hMt
      · rcases testBit_foldl_or oddPrimes 0 i hct with h0 | ⟨q, hq, hqc⟩
        · simp at h0
        · exact testBit_compMask_true hq hqc

-- 3. Bit-sum and SWAR320 popcount
private def bitSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitSum x k + (if x.testBit k then 1 else 0)

private theorem bitSum_add (x a : ℕ) : ∀ d, bitSum x (a + d) = bitSum x a + bitSum (x >>> a) d
  | 0 => by simp [bitSum]
  | d + 1 => by
    rw [← add_assoc, bitSum, bitSum, bitSum_add x a d, Nat.testBit_shiftRight, add_assoc]

private theorem bitSum_mod_pow (x k d : ℕ) (hk : k ≤ d) :
    bitSum (x &&& (2 ^ d - 1)) k = bitSum x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitSum, ih (by omega), Nat.testBit_land, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : k < d), Bool.and_true]

private theorem count_prime_odd (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ L) :
    Nat.count Nat.Prime (2 * m + 1) = 1 + bitSum M m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [bitSum, show bitSum M 0 = 0 from rfl, zero_add, M_bit0]; decide
    · rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.count_succ, Nat.count_succ,
        ih (by omega) (by omega), bitSum, testBit_M (by omega)]
      have hnotp : ¬ (2 * m + 2).Prime := by
        intro hp; rcases hp.eq_two_or_odd with h2 | ho <;> omega
      rw [if_neg hnotp]; by_cases hpr : (2 * m + 1).Prime <;> simp [hpr]; omega

private theorem primeCounting_sq_eq (k : ℕ) (hk2 : 2 ≤ k) (hkle : k ≤ 310) :
    Nat.primeCounting (k ^ 2) = 1 + bitSum M ((k ^ 2 - 1) / 2 + 1) := by
  have hk2sq : 4 ≤ k ^ 2 := by nlinarith
  have hkle_sq : k ^ 2 ≤ 96100 := by nlinarith
  have heq : Nat.primeCounting (k ^ 2) = Nat.count Nat.Prime (2 * ((k ^ 2 - 1) / 2 + 1) + 1) := by
    change Nat.count Nat.Prime (k ^ 2 + 1) = _
    by_cases hodd : (k ^ 2) % 2 = 1
    · have hsub : 2 * ((k ^ 2 - 1) / 2 + 1) + 1 = (k ^ 2 + 1) + 1 := by omega
      conv_rhs => rw [hsub, Nat.count_succ]
      have hnotp : ¬ (k ^ 2 + 1).Prime := by
        intro hp; rcases hp.eq_two_or_odd with h2 | ho <;> omega
      rw [if_neg hnotp]; omega
    · congr 1; omega
  rw [heq, count_prime_odd _ (by omega) (by unfold L; omega)]

private def lane (w x i : ℕ) : ℕ := (x >>> (i * w)) &&& (2 ^ w - 1)

private theorem lane_eq_mod (w x i : ℕ) : lane w x i = (x / 2 ^ (i * w)) % 2 ^ w := by
  unfold lane; rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private def sumLanes (w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumLanes w x k + lane w x k

private theorem bitSum_eq_sumLanes (x k : ℕ) : bitSum x k = sumLanes 1 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitSum, sumLanes, ih, lane_eq_mod, mul_one, pow_one]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1]

private theorem lane_one_le (x i : ℕ) : lane 1 x i ≤ 1 := by
  rw [lane_eq_mod]; have := Nat.mod_lt (x / 2 ^ (i * 1)) (by norm_num : 0 < 2); omega

private theorem lane_add_of_lt {W : ℕ} :
    ∀ j a b, (∀ i, lane W a i + lane W b i < 2 ^ W) →
      lane W (a + b) j = lane W a j + lane W b j
  | 0, a, b, h => by
    have h0 := h 0; simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | j + 1, a, b, h => by
    have h0 := h 0; simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      have ha := Nat.div_add_mod a (2 ^ W)
      have hb := Nat.div_add_mod b (2 ^ W)
      have hpos : 0 < 2 ^ W := by positivity
      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
    have hshift : ∀ z i, lane W (z / 2 ^ W) i = lane W z (i + 1) := by
      intro z i; simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
    rw [← hshift (a + b) j, hdiv,
      lane_add_of_lt j (a / 2 ^ W) (b / 2 ^ W) (fun i => by rw [hshift, hshift]; exact h (i + 1)),
      hshift, hshift]

private def swarMask (w m : ℕ) : ℕ := (pow2 w - 1) * geom (2 * w) m

private def swarStep (w m x : ℕ) : ℕ :=
  (x &&& swarMask w m) + ((x >>> w) &&& swarMask w m)

private theorem lane_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (x j : ℕ) :
    lane (2 * w) (x &&& swarMask w m) j = if j < m then lane w x (2 * j) else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk2 : k < 2 * w
  · rw [decide_eq_true hk2, Bool.and_true]
    have hsm : swarMask w m = (2 ^ w - 1) * geomRec (2 * w) m := by
      unfold swarMask; rw [pow2_eq (by omega), geom_eq_geomRec (by omega) hwB hmwB]
    rw [hsm, testBit_mul_geomRec hw m (j * (2 * w) + k)]
    have hmod : (j * (2 * w) + k) % (2 * w) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
    have hlt_iff : j * (2 * w) + k < m * (2 * w) ↔ j < m := by
      constructor <;> intro h <;> nlinarith
    simp only [hmod, hlt_iff]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hidx : j * (2 * w) + k = 2 * j * w + k := by ring
      rw [hidx]; by_cases hkw : k < w <;> simp [hkw, hjm]
    · simp [hjm]
  · rw [decide_eq_false hk2, Bool.and_false]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      rw [decide_eq_false (by omega : ¬ k < w), Bool.and_false]
    · simp

private theorem lane_shift_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (x j : ℕ) :
    lane (2 * w) ((x >>> w) &&& swarMask w m) j = if j < m then lane w x (2 * j + 1) else 0 := by
  rw [lane_and_swarMask hw hwB hmwB (x >>> w) j]
  split_ifs with hjm
  · simp only [lane_eq_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring
  · rfl

private theorem swarStep_lane {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j =
      if j < m then lane w x (2 * j) + lane w x (2 * j + 1) else 0 := by
  unfold swarStep
  have hbound : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hnc : ∀ i, lane (2 * w) (x &&& swarMask w m) i +
      lane (2 * w) ((x >>> w) &&& swarMask w m) i < 2 ^ (2 * w) := by
    intro i; rw [lane_and_swarMask hw hwB hmwB x i, lane_shift_and_swarMask hw hwB hmwB x i]
    split_ifs
    · have := hb (2 * i); have := hb (2 * i + 1); omega
    · positivity
  rw [lane_add_of_lt j _ _ hnc, lane_and_swarMask hw hwB hmwB x j,
    lane_shift_and_swarMask hw hwB hmwB x j]
  split_ifs <;> rfl

private theorem swarStep_bound {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j ≤ 2 * w := by
  rw [swarStep_lane hw hwB hmwB hb j]
  split_ifs
  · have := hb (2 * j); have := hb (2 * j + 1); omega
  · omega

private theorem swarStep_sumLanes {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) :
    ∀ k, k ≤ m → sumLanes (2 * w) (swarStep w m x) k = sumLanes w x (2 * k)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumLanes, swarStep_sumLanes hw hwB hmwB hb k (by omega)]
    rw [swarStep_lane hw hwB hmwB hb k, if_pos (by omega)]
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k, sumLanes, sumLanes, add_assoc]

private theorem swarStep_lt {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) :
    swarStep w m x < 2 ^ (m * (2 * w)) := by
  have hz : swarStep w m x / 2 ^ (m * (2 * w)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    set t := m * (2 * w) + k
    have hq : m ≤ t / (2 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_add_right _ _)
    set j := t / (2 * w); set r := t % (2 * w)
    have htr : t = j * (2 * w) + r := by
      have := Nat.div_add_mod t (2 * w); rw [mul_comm] at this; exact this.symm
    have hrlt : r < 2 * w := Nat.mod_lt _ (by omega)
    have hlj : lane (2 * w) (swarStep w m x) j = 0 := by
      rw [swarStep_lane hw hwB hmwB hb j, if_neg (by omega)]
    have hbit : (lane (2 * w) (swarStep w m x) j).testBit r = false := by rw [hlj]; simp
    simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hrlt, Bool.and_true] at hbit
    rwa [htr]
  rcases Nat.div_eq_zero_iff.mp hz with h0 | hlt
  · exfalso; exact (Nat.two_pow_pos _).ne' h0
  · exact hlt

private theorem sumLanes_shift (W x : ℕ) : ∀ m, sumLanes W x (m + 1) = lane W x 0 + sumLanes W (x / 2 ^ W) m
  | 0 => by simp [sumLanes]
  | m + 1 => by
    rw [sumLanes, sumLanes_shift W x m, sumLanes]
    have hshift : lane W (x / 2 ^ W) m = lane W x (m + 1) := by
      simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
    rw [hshift, add_assoc]

private theorem sumLanes_mod {W : ℕ} (hW : 2 ≤ W) :
    ∀ m x, x < 2 ^ (m * W) → sumLanes W x m % (2 ^ W - 1) = x % (2 ^ W - 1)
  | 0, x, hx => by simp at hx; subst hx; simp [sumLanes]
  | m + 1, x, hx => by
    rw [sumLanes_shift]
    have hdiv_lt : x / 2 ^ W < 2 ^ (m * W) := by
      rw [add_mul, one_mul, pow_add] at hx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ih := sumLanes_mod hW m (x / 2 ^ W) hdiv_lt
    have hpow_ge : 4 ≤ 2 ^ W := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    have h1lt : 1 < 2 ^ W - 1 := by omega
    have hpow_mod : 2 ^ W % (2 ^ W - 1) = 1 := by
      have hsub : 2 ^ W = 1 + (2 ^ W - 1) := by omega
      conv_lhs => arg 1; rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have hl0 : lane W x 0 = x % 2 ^ W := by simp [lane_eq_mod]
    rw [hl0]
    have hx_split : x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
    calc (x % 2 ^ W + sumLanes W (x / 2 ^ W) m) % (2 ^ W - 1)
        = (x % 2 ^ W % (2 ^ W - 1) + sumLanes W (x / 2 ^ W) m % (2 ^ W - 1)) % (2 ^ W - 1) := Nat.add_mod _ _ _
      _ = (x % 2 ^ W % (2 ^ W - 1) + x / 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [ih]
      _ = (x / 2 ^ W % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [add_comm]
      _ = ((2 ^ W % (2 ^ W - 1) * (x / 2 ^ W % (2 ^ W - 1))) % (2 ^ W - 1) +
            x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [hpow_mod, one_mul, Nat.mod_mod]
      _ = ((2 ^ W * (x / 2 ^ W)) % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [← Nat.mul_mod]
      _ = (2 ^ W * (x / 2 ^ W) + x % 2 ^ W) % (2 ^ W - 1) := (Nat.add_mod _ _ _).symm
      _ = x % (2 ^ W - 1) := by rw [← hx_split]

private theorem sumLanes_le {W x : ℕ} (hb : ∀ i, lane W x i ≤ W) : ∀ m, sumLanes W x m ≤ m * W
  | 0 => by simp [sumLanes]
  | m + 1 => by
    simp only [sumLanes]
    have h1 := sumLanes_le hb m; have h2 := hb m
    rw [add_mul, one_mul]; omega

private def swar320 (x : ℕ) : ℕ :=
  let x1 := swarStep 1 160 x
  let x2 := swarStep 2 80 x1
  let x3 := swarStep 4 40 x2
  let x4 := swarStep 8 20 x3
  let x5 := swarStep 16 10 x4
  x5 % (pow2 32 - 1)

private theorem swar320_eq (x : ℕ) : swar320 x = bitSum x 320 := by
  unfold swar320
  set x1 := swarStep 1 160 x
  set x2 := swarStep 2 80 x1
  set x3 := swarStep 4 40 x2
  set x4 := swarStep 8 20 x3
  set x5 := swarStep 16 10 x4
  have b0 := lane_one_le x
  have b1 := swarStep_bound (w := 1) (m := 160) (x := x) (by norm_num) (by norm_num) (by norm_num) b0
  have b2 := swarStep_bound (w := 2) (m := 80) (x := x1) (by norm_num) (by norm_num) (by norm_num) b1
  have b3 := swarStep_bound (w := 4) (m := 40) (x := x2) (by norm_num) (by norm_num) (by norm_num) b2
  have b4 := swarStep_bound (w := 8) (m := 20) (x := x3) (by norm_num) (by norm_num) (by norm_num) b3
  have b5 := swarStep_bound (w := 16) (m := 10) (x := x4) (by norm_num) (by norm_num) (by norm_num) b4
  have h5_lt : x5 < 2 ^ (10 * (2 * 16)) := swarStep_lt (by decide) (by decide) (by decide) b4
  have hs1 := swarStep_sumLanes (w := 1) (m := 160) (x := x) (by norm_num) (by norm_num) (by norm_num) b0 160 le_rfl
  have hs2 := swarStep_sumLanes (w := 2) (m := 80) (x := x1) (by norm_num) (by norm_num) (by norm_num) b1 80 le_rfl
  have hs3 := swarStep_sumLanes (w := 4) (m := 40) (x := x2) (by norm_num) (by norm_num) (by norm_num) b2 40 le_rfl
  have hs4 := swarStep_sumLanes (w := 8) (m := 20) (x := x3) (by norm_num) (by norm_num) (by norm_num) b3 20 le_rfl
  have hs5 := swarStep_sumLanes (w := 16) (m := 10) (x := x4) (by norm_num) (by norm_num) (by norm_num) b4 10 le_rfl
  have hsum : sumLanes 32 x5 10 = bitSum x 320 := by
    rw [bitSum_eq_sumLanes]
    simpa using hs5.trans (hs4.trans (hs3.trans (hs2.trans hs1)))
  have hle : sumLanes 32 x5 10 ≤ 320 := by simpa using sumLanes_le b5 10
  rw [pow2_eq (by norm_num), ← sumLanes_mod (by norm_num) 10 x5 h5_lt, hsum]
  exact Nat.mod_eq_of_lt (by rw [hsum] at hle; norm_num; omega)

private theorem bitSum_slice_eq (x d : ℕ) (hd : d ≤ 320) :
    bitSum x d = swar320 (x &&& (pow2 d - 1)) := by
  rw [swar320_eq, pow2_eq (by omega)]
  have hsplit : bitSum (x &&& (2 ^ d - 1)) 320 =
      bitSum (x &&& (2 ^ d - 1)) d + bitSum ((x &&& (2 ^ d - 1)) >>> d) (320 - d) := by
    simpa [Nat.add_sub_cancel' hd] using bitSum_add (x &&& (2 ^ d - 1)) d (320 - d)
  rw [hsplit, bitSum_mod_pow x d d le_rfl]
  have hzero : ∀ n, bitSum ((x &&& (2 ^ d - 1)) >>> d) n = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [bitSum, ih, zero_add, Nat.testBit_shiftRight, Nat.testBit_land,
        Nat.testBit_two_pow_sub_one, decide_eq_false (by omega : ¬ d + n < d),
        Bool.and_false]; rfl
  rw [hzero, add_zero]

-- 4. Verified tables for phi(k), pi(k^2), f(k), and evenHalf(k) for k in 0..310
private def phiTable : List ℕ :=[
  0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8,
  8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30,
  16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46,
  16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36,
  32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78,
  32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72,
  32, 96, 42, 60, 40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72,
  48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100, 36, 126,
  64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120,
  48, 112, 72, 84, 72, 148, 40, 150, 72, 96, 60, 120, 48, 156, 78, 104,
  64, 132, 54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56, 120,
  80, 116, 88, 178, 48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190,
  64, 192, 96, 96, 84, 196, 60, 198, 80, 132, 100, 168, 64, 160, 102, 132,
  96, 180, 48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222,
  96, 120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156, 96, 238,
  64, 240, 110, 162, 120, 168, 80, 216, 120, 164, 100, 250, 72, 220, 126, 128,
  128, 256, 84, 216, 96, 168, 130, 262, 80, 208, 108, 176, 132, 268, 72, 270,
  128, 144, 136, 200, 88, 276, 138, 180, 96, 280, 92, 282, 140, 144, 120, 240,
  96, 272, 112, 192, 144, 292, 84, 232, 144, 180, 148, 264, 80, 252, 150, 200,
  144, 240, 96, 306, 120, 204, 120
]

private def piTable : List ℕ :=[
  0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48,
  54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162,
  172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329,
  342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503, 519, 532, 549,
  564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757, 779, 793, 811,
  834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121,
  1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381, 1400, 1423, 1447, 1471,
  1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667, 1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877,
  1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310,
  2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788,
  2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302,
  3338, 3377, 3407, 3436, 3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868,
  3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480,
  4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106,
  5152, 5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
  5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454, 6495,
  6542, 6595, 6636, 6684, 6735, 6783, 6823, 6869, 6910, 6960, 7007, 7057, 7108, 7161, 7206, 7252,
  7300, 7351, 7399, 7450, 7499, 7544, 7594, 7650, 7694, 7743, 7789, 7842, 7891, 7950, 7999, 8053,
  8103, 8152, 8198, 8251, 8303, 8354, 8405, 8452, 8506, 8555, 8600, 8657, 8713, 8769, 8821, 8870,
  8928, 8985, 9041, 9089, 9147, 9205, 9260
]

private def fTable : List ℕ :=[
  0, 0, 2, 8, 12, 36, 22, 90, 72, 132,
  100, 300, 136, 468, 264, 384, 432, 976, 396, 1296,
  624, 1020, 920, 2178, 840, 2280, 1464, 2322, 1644, 4088,
  1232, 4860, 2752, 3620, 3056, 4800, 2520, 7884, 4104, 5760,
  4016, 10520, 3288, 11886, 5900, 7344, 7018, 15134, 5472, 14994,
  7340, 12096, 9432, 21268, 7578, 17360, 10680, 16452, 13272, 28246,
  8048, 31140, 15960, 19764, 18048, 27744, 11880, 40194, 19968, 28204,
  15696, 47250, 16560, 50760, 25992, 29560, 27252, 46740, 19032, 63258,
  26688, 45738, 34680, 72652, 21744, 59072, 39438, 53760, 39280, 88000,
  24432, 74736, 46552, 64620, 50600, 80712, 36544, 111648, 49770, 72480,
  49160, 125200, 40768, 131988, 63120, 64128, 70564, 146386, 50400, 153684,
  57880, 105912, 71904, 170576, 55692, 138336, 89264, 116424, 95468, 160032,
  53952, 188650, 104580, 141280, 107760, 182100, 66528, 236502, 121600, 161616,
  93504, 256880, 80160, 219456, 135762, 150336, 135552, 291176, 95172, 302220,
  106704, 206816, 159670, 277200, 112032, 264992, 172224, 203784, 176832, 368372,
  100600, 382050, 185760, 250272, 158220, 320640, 129696, 425724, 215046, 289952,
  180352, 376332, 155682, 472230, 236080, 238400, 246820, 505138, 147648, 484692,
  201280, 343224, 269724, 557452, 183344, 396240, 267040, 391732, 299816, 611608,
  166848, 632160, 255672, 430200, 319000, 526464, 221700, 596960, 346380, 409860,
  276048, 734920, 250112, 757440, 382656, 385728, 340368, 801444, 247620, 824472,
  336240, 559152, 427100, 724584, 278528, 703360, 452472, 591360, 433440, 819180,
  220272, 971670, 485576, 658980, 502758, 803208, 347112, 874260, 529092, 711648,
  398240, 964224, 364680, 1133532, 494592, 622920, 585648, 1191924, 382896, 1221168,
  474936, 653040, 614096, 1281104, 401040, 1032424, 655632, 888888, 551328, 1378496,
  373440, 1411680, 651860, 966816, 722160, 1017912, 488080, 1327752, 742320, 1022048,
  627500, 1580000, 458280, 1411080, 813204, 831360, 837376, 1688320, 557424, 1443744,
  646560, 1139544, 886990, 1799678, 552800, 1447680, 756756, 1242032, 938256, 1919148,
  518832, 1958040, 934400, 1058544, 1006264, 1490000, 659912, 2082144, 1047972, 1377000,
  738624, 2168040, 716588, 2211444, 1104740, 1144800, 959880, 1932720, 777888, 2217344,
  918176, 1584192, 1195632, 2439368, 706020, 1960864, 1224864, 1539900, 1272800, 2285448,
  697040, 2209788, 1323150, 1774000, 1285632, 2156400, 867936, 2781234, 1097640, 1877820,
  1111200
]

private def evenTable : List ℕ :=[
  0, 1, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12,
  13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23, 24, 25, 26,
  27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 39,
  40, 40, 41, 42, 43, 44, 44, 45, 46, 47, 48, 48, 49, 50, 51, 52,
  53, 54, 55, 55, 56, 57, 58, 58, 59, 60, 61, 62, 63, 64, 65, 65,
  66, 66, 67, 68, 69, 70, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 81, 82, 83, 84, 85, 86, 87, 88, 89, 89, 90, 91, 92, 93,
  94, 95, 96, 97, 98, 99, 100, 101, 102, 102, 103, 104, 105, 106, 107, 107,
  108, 109, 110, 111, 112, 113, 113, 114, 115, 116, 117, 118, 119, 120, 120, 121,
  122, 123, 124, 125, 126, 127, 128, 128, 129, 130, 131, 132, 133, 134, 134, 135,
  136, 137, 137, 137, 138, 139, 140, 140, 141, 142, 143, 144, 145, 146, 147, 148,
  149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164,
  165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180,
  181, 182, 183, 183, 184, 185, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194,
  195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210,
  211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226,
  227, 228, 229, 230, 231, 232, 232, 232, 233, 234, 235, 236, 237, 238, 239, 240,
  241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
  257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 270, 271,
  272, 273, 274, 274, 275, 276, 277
]


-- 4a. Verify phi(k) via prime power factorizations
private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * prodPow t

private def phiFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ (e - 1) * (p - 1) * phiFac t

private def checkInc : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (p1, _) :: (p2, e2) :: t => p1 < p2 && checkInc ((p2, e2) :: t)

private def checkFacEntry (k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  checkInc fs && fs.all (fun pe => isSmallPrime pe.1 && 0 < pe.2) &&
  prodPow fs == k && phiFac fs == phiTable.getD k 0

private theorem coprime_of_lt_all {p e : ℕ} (hp : p.Prime) :
    ∀ t : List (ℕ × ℕ), t.all (fun pe => isSmallPrime pe.1 && p < pe.1) = true →
      Nat.Coprime (p ^ e) (prodPow t)
  | [], _ => by simp [prodPow]
  | (q, f) :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hq : q.Prime := prime_of_isSmallPrime h.1.1
    have hne : p ≠ q := by omega
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have ih := coprime_of_lt_all (e := e) hp t h.2
    exact (hcpq.pow e f).mul_right ih

private theorem all_lt_of_checkInc {p e : ℕ} :
    ∀ t : List (ℕ × ℕ), checkInc ((p, e) :: t) = true →
      t.all (fun pe => p < pe.1) = true
  | [], _ => rfl
  | (q, f) :: t, h => by
    simp only [checkInc, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h.1, ?_⟩
    have ih := all_lt_of_checkInc t h.2
    exact List.all_eq_true.mpr (fun pe hpe => by
      have := List.all_eq_true.mp ih pe hpe
      simp only [decide_eq_true_eq] at this ⊢; omega)

private theorem totient_prodPow_eq :
    ∀ fs : List (ℕ × ℕ), checkInc fs = true →
      fs.all (fun pe => isSmallPrime pe.1 && 0 < pe.2) = true →
      Nat.totient (prodPow fs) = phiFac fs
  | [], _, _ => by simp [prodPow, phiFac]
  | (p, e) :: t, hinc, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hp : p.Prime := prime_of_isSmallPrime hall.1.1
    have he : 0 < e := hall.1.2
    have hlt := all_lt_of_checkInc t hinc
    have hcop_all : t.all (fun pe => isSmallPrime pe.1 && p < pe.1) = true :=
      List.all_eq_true.mpr (fun pe hpe => by
        have h1 := List.all_eq_true.mp hall.2 pe hpe
        have h2 := List.all_eq_true.mp hlt pe hpe
        simp only [Bool.and_eq_true] at h1 ⊢; exact ⟨h1.1, h2⟩)
    have hinc_t : checkInc t = true := by
      cases t with
      | nil => rfl
      | cons q t' =>
        simp only [checkInc, Bool.and_eq_true] at hinc; exact hinc.2
    simp only [prodPow, phiFac]
    rw [Nat.totient_mul (coprime_of_lt_all hp t hcop_all),
      Nat.totient_prime_pow hp he, totient_prodPow_eq t hinc_t hall.2]

private theorem totient_eq_of_checkFacEntry {k : ℕ} {fs : List (ℕ × ℕ)}
    (h : checkFacEntry k fs = true) : Nat.totient k = phiTable.getD k 0 := by
  simp only [checkFacEntry, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hinc, hall⟩, hprod⟩, hphi⟩
  rw [← hprod, totient_prodPow_eq fs hinc hall, hphi, hprod]

private def facTable : List (ℕ × List (ℕ × ℕ)) := [
  (1, []),
  (2, [(2, 1)]),
  (3, [(3, 1)]),
  (4, [(2, 2)]),
  (5, [(5, 1)]),
  (6, [(2, 1), (3, 1)]),
  (7, [(7, 1)]),
  (8, [(2, 3)]),
  (9, [(3, 2)]),
  (10, [(2, 1), (5, 1)]),
  (11, [(11, 1)]),
  (12, [(2, 2), (3, 1)]),
  (13, [(13, 1)]),
  (14, [(2, 1), (7, 1)]),
  (15, [(3, 1), (5, 1)]),
  (16, [(2, 4)]),
  (17, [(17, 1)]),
  (18, [(2, 1), (3, 2)]),
  (19, [(19, 1)]),
  (20, [(2, 2), (5, 1)]),
  (21, [(3, 1), (7, 1)]),
  (22, [(2, 1), (11, 1)]),
  (23, [(23, 1)]),
  (24, [(2, 3), (3, 1)]),
  (25, [(5, 2)]),
  (26, [(2, 1), (13, 1)]),
  (27, [(3, 3)]),
  (28, [(2, 2), (7, 1)]),
  (29, [(29, 1)]),
  (30, [(2, 1), (3, 1), (5, 1)]),
  (31, [(31, 1)]),
  (32, [(2, 5)]),
  (33, [(3, 1), (11, 1)]),
  (34, [(2, 1), (17, 1)]),
  (35, [(5, 1), (7, 1)]),
  (36, [(2, 2), (3, 2)]),
  (37, [(37, 1)]),
  (38, [(2, 1), (19, 1)]),
  (39, [(3, 1), (13, 1)]),
  (40, [(2, 3), (5, 1)]),
  (41, [(41, 1)]),
  (42, [(2, 1), (3, 1), (7, 1)]),
  (43, [(43, 1)]),
  (44, [(2, 2), (11, 1)]),
  (45, [(3, 2), (5, 1)]),
  (46, [(2, 1), (23, 1)]),
  (47, [(47, 1)]),
  (48, [(2, 4), (3, 1)]),
  (49, [(7, 2)]),
  (50, [(2, 1), (5, 2)]),
  (51, [(3, 1), (17, 1)]),
  (52, [(2, 2), (13, 1)]),
  (53, [(53, 1)]),
  (54, [(2, 1), (3, 3)]),
  (55, [(5, 1), (11, 1)]),
  (56, [(2, 3), (7, 1)]),
  (57, [(3, 1), (19, 1)]),
  (58, [(2, 1), (29, 1)]),
  (59, [(59, 1)]),
  (60, [(2, 2), (3, 1), (5, 1)]),
  (61, [(61, 1)]),
  (62, [(2, 1), (31, 1)]),
  (63, [(3, 2), (7, 1)]),
  (64, [(2, 6)]),
  (65, [(5, 1), (13, 1)]),
  (66, [(2, 1), (3, 1), (11, 1)]),
  (67, [(67, 1)]),
  (68, [(2, 2), (17, 1)]),
  (69, [(3, 1), (23, 1)]),
  (70, [(2, 1), (5, 1), (7, 1)]),
  (71, [(71, 1)]),
  (72, [(2, 3), (3, 2)]),
  (73, [(73, 1)]),
  (74, [(2, 1), (37, 1)]),
  (75, [(3, 1), (5, 2)]),
  (76, [(2, 2), (19, 1)]),
  (77, [(7, 1), (11, 1)]),
  (78, [(2, 1), (3, 1), (13, 1)]),
  (79, [(79, 1)]),
  (80, [(2, 4), (5, 1)]),
  (81, [(3, 4)]),
  (82, [(2, 1), (41, 1)]),
  (83, [(83, 1)]),
  (84, [(2, 2), (3, 1), (7, 1)]),
  (85, [(5, 1), (17, 1)]),
  (86, [(2, 1), (43, 1)]),
  (87, [(3, 1), (29, 1)]),
  (88, [(2, 3), (11, 1)]),
  (89, [(89, 1)]),
  (90, [(2, 1), (3, 2), (5, 1)]),
  (91, [(7, 1), (13, 1)]),
  (92, [(2, 2), (23, 1)]),
  (93, [(3, 1), (31, 1)]),
  (94, [(2, 1), (47, 1)]),
  (95, [(5, 1), (19, 1)]),
  (96, [(2, 5), (3, 1)]),
  (97, [(97, 1)]),
  (98, [(2, 1), (7, 2)]),
  (99, [(3, 2), (11, 1)]),
  (100, [(2, 2), (5, 2)]),
  (101, [(101, 1)]),
  (102, [(2, 1), (3, 1), (17, 1)]),
  (103, [(103, 1)]),
  (104, [(2, 3), (13, 1)]),
  (105, [(3, 1), (5, 1), (7, 1)]),
  (106, [(2, 1), (53, 1)]),
  (107, [(107, 1)]),
  (108, [(2, 2), (3, 3)]),
  (109, [(109, 1)]),
  (110, [(2, 1), (5, 1), (11, 1)]),
  (111, [(3, 1), (37, 1)]),
  (112, [(2, 4), (7, 1)]),
  (113, [(113, 1)]),
  (114, [(2, 1), (3, 1), (19, 1)]),
  (115, [(5, 1), (23, 1)]),
  (116, [(2, 2), (29, 1)]),
  (117, [(3, 2), (13, 1)]),
  (118, [(2, 1), (59, 1)]),
  (119, [(7, 1), (17, 1)]),
  (120, [(2, 3), (3, 1), (5, 1)]),
  (121, [(11, 2)]),
  (122, [(2, 1), (61, 1)]),
  (123, [(3, 1), (41, 1)]),
  (124, [(2, 2), (31, 1)]),
  (125, [(5, 3)]),
  (126, [(2, 1), (3, 2), (7, 1)]),
  (127, [(127, 1)]),
  (128, [(2, 7)]),
  (129, [(3, 1), (43, 1)]),
  (130, [(2, 1), (5, 1), (13, 1)]),
  (131, [(131, 1)]),
  (132, [(2, 2), (3, 1), (11, 1)]),
  (133, [(7, 1), (19, 1)]),
  (134, [(2, 1), (67, 1)]),
  (135, [(3, 3), (5, 1)]),
  (136, [(2, 3), (17, 1)]),
  (137, [(137, 1)]),
  (138, [(2, 1), (3, 1), (23, 1)]),
  (139, [(139, 1)]),
  (140, [(2, 2), (5, 1), (7, 1)]),
  (141, [(3, 1), (47, 1)]),
  (142, [(2, 1), (71, 1)]),
  (143, [(11, 1), (13, 1)]),
  (144, [(2, 4), (3, 2)]),
  (145, [(5, 1), (29, 1)]),
  (146, [(2, 1), (73, 1)]),
  (147, [(3, 1), (7, 2)]),
  (148, [(2, 2), (37, 1)]),
  (149, [(149, 1)]),
  (150, [(2, 1), (3, 1), (5, 2)]),
  (151, [(151, 1)]),
  (152, [(2, 3), (19, 1)]),
  (153, [(3, 2), (17, 1)]),
  (154, [(2, 1), (7, 1), (11, 1)]),
  (155, [(5, 1), (31, 1)]),
  (156, [(2, 2), (3, 1), (13, 1)]),
  (157, [(157, 1)]),
  (158, [(2, 1), (79, 1)]),
  (159, [(3, 1), (53, 1)]),
  (160, [(2, 5), (5, 1)]),
  (161, [(7, 1), (23, 1)]),
  (162, [(2, 1), (3, 4)]),
  (163, [(163, 1)]),
  (164, [(2, 2), (41, 1)]),
  (165, [(3, 1), (5, 1), (11, 1)]),
  (166, [(2, 1), (83, 1)]),
  (167, [(167, 1)]),
  (168, [(2, 3), (3, 1), (7, 1)]),
  (169, [(13, 2)]),
  (170, [(2, 1), (5, 1), (17, 1)]),
  (171, [(3, 2), (19, 1)]),
  (172, [(2, 2), (43, 1)]),
  (173, [(173, 1)]),
  (174, [(2, 1), (3, 1), (29, 1)]),
  (175, [(5, 2), (7, 1)]),
  (176, [(2, 4), (11, 1)]),
  (177, [(3, 1), (59, 1)]),
  (178, [(2, 1), (89, 1)]),
  (179, [(179, 1)]),
  (180, [(2, 2), (3, 2), (5, 1)]),
  (181, [(181, 1)]),
  (182, [(2, 1), (7, 1), (13, 1)]),
  (183, [(3, 1), (61, 1)]),
  (184, [(2, 3), (23, 1)]),
  (185, [(5, 1), (37, 1)]),
  (186, [(2, 1), (3, 1), (31, 1)]),
  (187, [(11, 1), (17, 1)]),
  (188, [(2, 2), (47, 1)]),
  (189, [(3, 3), (7, 1)]),
  (190, [(2, 1), (5, 1), (19, 1)]),
  (191, [(191, 1)]),
  (192, [(2, 6), (3, 1)]),
  (193, [(193, 1)]),
  (194, [(2, 1), (97, 1)]),
  (195, [(3, 1), (5, 1), (13, 1)]),
  (196, [(2, 2), (7, 2)]),
  (197, [(197, 1)]),
  (198, [(2, 1), (3, 2), (11, 1)]),
  (199, [(199, 1)]),
  (200, [(2, 3), (5, 2)]),
  (201, [(3, 1), (67, 1)]),
  (202, [(2, 1), (101, 1)]),
  (203, [(7, 1), (29, 1)]),
  (204, [(2, 2), (3, 1), (17, 1)]),
  (205, [(5, 1), (41, 1)]),
  (206, [(2, 1), (103, 1)]),
  (207, [(3, 2), (23, 1)]),
  (208, [(2, 4), (13, 1)]),
  (209, [(11, 1), (19, 1)]),
  (210, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (211, [(211, 1)]),
  (212, [(2, 2), (53, 1)]),
  (213, [(3, 1), (71, 1)]),
  (214, [(2, 1), (107, 1)]),
  (215, [(5, 1), (43, 1)]),
  (216, [(2, 3), (3, 3)]),
  (217, [(7, 1), (31, 1)]),
  (218, [(2, 1), (109, 1)]),
  (219, [(3, 1), (73, 1)]),
  (220, [(2, 2), (5, 1), (11, 1)]),
  (221, [(13, 1), (17, 1)]),
  (222, [(2, 1), (3, 1), (37, 1)]),
  (223, [(223, 1)]),
  (224, [(2, 5), (7, 1)]),
  (225, [(3, 2), (5, 2)]),
  (226, [(2, 1), (113, 1)]),
  (227, [(227, 1)]),
  (228, [(2, 2), (3, 1), (19, 1)]),
  (229, [(229, 1)]),
  (230, [(2, 1), (5, 1), (23, 1)]),
  (231, [(3, 1), (7, 1), (11, 1)]),
  (232, [(2, 3), (29, 1)]),
  (233, [(233, 1)]),
  (234, [(2, 1), (3, 2), (13, 1)]),
  (235, [(5, 1), (47, 1)]),
  (236, [(2, 2), (59, 1)]),
  (237, [(3, 1), (79, 1)]),
  (238, [(2, 1), (7, 1), (17, 1)]),
  (239, [(239, 1)]),
  (240, [(2, 4), (3, 1), (5, 1)]),
  (241, [(241, 1)]),
  (242, [(2, 1), (11, 2)]),
  (243, [(3, 5)]),
  (244, [(2, 2), (61, 1)]),
  (245, [(5, 1), (7, 2)]),
  (246, [(2, 1), (3, 1), (41, 1)]),
  (247, [(13, 1), (19, 1)]),
  (248, [(2, 3), (31, 1)]),
  (249, [(3, 1), (83, 1)]),
  (250, [(2, 1), (5, 3)]),
  (251, [(251, 1)]),
  (252, [(2, 2), (3, 2), (7, 1)]),
  (253, [(11, 1), (23, 1)]),
  (254, [(2, 1), (127, 1)]),
  (255, [(3, 1), (5, 1), (17, 1)]),
  (256, [(2, 8)]),
  (257, [(257, 1)]),
  (258, [(2, 1), (3, 1), (43, 1)]),
  (259, [(7, 1), (37, 1)]),
  (260, [(2, 2), (5, 1), (13, 1)]),
  (261, [(3, 2), (29, 1)]),
  (262, [(2, 1), (131, 1)]),
  (263, [(263, 1)]),
  (264, [(2, 3), (3, 1), (11, 1)]),
  (265, [(5, 1), (53, 1)]),
  (266, [(2, 1), (7, 1), (19, 1)]),
  (267, [(3, 1), (89, 1)]),
  (268, [(2, 2), (67, 1)]),
  (269, [(269, 1)]),
  (270, [(2, 1), (3, 3), (5, 1)]),
  (271, [(271, 1)]),
  (272, [(2, 4), (17, 1)]),
  (273, [(3, 1), (7, 1), (13, 1)]),
  (274, [(2, 1), (137, 1)]),
  (275, [(5, 2), (11, 1)]),
  (276, [(2, 2), (3, 1), (23, 1)]),
  (277, [(277, 1)]),
  (278, [(2, 1), (139, 1)]),
  (279, [(3, 2), (31, 1)]),
  (280, [(2, 3), (5, 1), (7, 1)]),
  (281, [(281, 1)]),
  (282, [(2, 1), (3, 1), (47, 1)]),
  (283, [(283, 1)]),
  (284, [(2, 2), (71, 1)]),
  (285, [(3, 1), (5, 1), (19, 1)]),
  (286, [(2, 1), (11, 1), (13, 1)]),
  (287, [(7, 1), (41, 1)]),
  (288, [(2, 5), (3, 2)]),
  (289, [(17, 2)]),
  (290, [(2, 1), (5, 1), (29, 1)]),
  (291, [(3, 1), (97, 1)]),
  (292, [(2, 2), (73, 1)]),
  (293, [(293, 1)]),
  (294, [(2, 1), (3, 1), (7, 2)]),
  (295, [(5, 1), (59, 1)]),
  (296, [(2, 3), (37, 1)]),
  (297, [(3, 3), (11, 1)]),
  (298, [(2, 1), (149, 1)]),
  (299, [(13, 1), (23, 1)]),
  (300, [(2, 2), (3, 1), (5, 2)]),
  (301, [(7, 1), (43, 1)]),
  (302, [(2, 1), (151, 1)]),
  (303, [(3, 1), (101, 1)]),
  (304, [(2, 4), (19, 1)]),
  (305, [(5, 1), (61, 1)]),
  (306, [(2, 1), (3, 2), (17, 1)]),
  (307, [(307, 1)]),
  (308, [(2, 2), (7, 1), (11, 1)]),
  (309, [(3, 1), (103, 1)]),
  (310, [(2, 1), (5, 1), (31, 1)])
]

private def checkFacRange (lo cnt : ℕ) (xs : List (ℕ × List (ℕ × ℕ))) : Bool :=
  match cnt, xs with
  | 0, _ => true
  | _, [] => false
  | c + 1, (k, fs) :: t => k == lo && checkFacEntry k fs && checkFacRange (lo + 1) c t

private theorem mem_of_checkFacRange (lo cnt : ℕ) (xs : List (ℕ × List (ℕ × ℕ)))
    (h : checkFacRange lo cnt xs = true) (k : ℕ) (hlo : lo ≤ k) (hhi : k < lo + cnt) :
    ∃ fs, checkFacEntry k fs = true := by
  induction cnt generalizing lo xs with
  | zero => omega
  | succ c ih =>
    cases xs with
    | nil => simp [checkFacRange] at h
    | cons hd t =>
      rcases hd with ⟨k0, fs⟩
      simp only [checkFacRange, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hk0, hok⟩, ht⟩
      by_cases hk : k = lo
      · subst hk; subst hk0; exact ⟨fs, hok⟩
      · exact ih (lo + 1) t ht (by omega) (by omega)

private theorem fac_ok_0 : checkFacRange 1 31 (facTable.drop 0) = true := by decide +kernel
private theorem fac_ok_1 : checkFacRange 32 31 (facTable.drop 31) = true := by decide +kernel
private theorem fac_ok_2 : checkFacRange 63 31 (facTable.drop 62) = true := by decide +kernel
private theorem fac_ok_3 : checkFacRange 94 31 (facTable.drop 93) = true := by decide +kernel
private theorem fac_ok_4 : checkFacRange 125 31 (facTable.drop 124) = true := by decide +kernel
private theorem fac_ok_5 : checkFacRange 156 31 (facTable.drop 155) = true := by decide +kernel
private theorem fac_ok_6 : checkFacRange 187 31 (facTable.drop 186) = true := by decide +kernel
private theorem fac_ok_7 : checkFacRange 218 31 (facTable.drop 217) = true := by decide +kernel
private theorem fac_ok_8 : checkFacRange 249 31 (facTable.drop 248) = true := by decide +kernel
private theorem fac_ok_9 : checkFacRange 280 31 (facTable.drop 279) = true := by decide +kernel

private theorem totient_eq_phiTable {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 310) :
    Nat.totient k = phiTable.getD k 0 := by
  have h : ∃ fs, checkFacEntry k fs = true := by
    by_cases h0 : k ≤ 31
    · exact mem_of_checkFacRange 1 31 _ fac_ok_0 k (by omega) (by omega)
    by_cases h1 : k ≤ 62
    · exact mem_of_checkFacRange 32 31 _ fac_ok_1 k (by omega) (by omega)
    by_cases h2 : k ≤ 93
    · exact mem_of_checkFacRange 63 31 _ fac_ok_2 k (by omega) (by omega)
    by_cases h3 : k ≤ 124
    · exact mem_of_checkFacRange 94 31 _ fac_ok_3 k (by omega) (by omega)
    by_cases h4 : k ≤ 155
    · exact mem_of_checkFacRange 125 31 _ fac_ok_4 k (by omega) (by omega)
    by_cases h5 : k ≤ 186
    · exact mem_of_checkFacRange 156 31 _ fac_ok_5 k (by omega) (by omega)
    by_cases h6 : k ≤ 217
    · exact mem_of_checkFacRange 187 31 _ fac_ok_6 k (by omega) (by omega)
    by_cases h7 : k ≤ 248
    · exact mem_of_checkFacRange 218 31 _ fac_ok_7 k (by omega) (by omega)
    by_cases h8 : k ≤ 279
    · exact mem_of_checkFacRange 249 31 _ fac_ok_8 k (by omega) (by omega)
    exact mem_of_checkFacRange 280 31 _ fac_ok_9 k (by omega) (by omega)
  rcases h with ⟨fs, hfs⟩
  exact totient_eq_of_checkFacEntry hfs

-- 4b. Verify pi(k^2) for 1 <= k <= 310 via SWAR320 slices of M
private def endIdx (k : ℕ) : ℕ := (k ^ 2 - 1) / 2 + 1

private def checkPiSlices (k : ℕ) (cnt : ℕ) (cur acc : ℕ) : Bool :=
  match cnt with
  | 0 => true
  | c + 1 =>
    let a := endIdx (k - 1)
    let b := endIdx k
    let d := b - a
    let acc' := acc + swar320 (cur &&& (pow2 d - 1))
    (d ≤ 320) && (1 + acc' == piTable.getD k 0) && checkPiSlices (k + 1) c (cur >>> d) acc'

private theorem pi_of_checkPiSlices (k cnt cur acc : ℕ)
    (hk2 : 2 ≤ k) (hhi : k + cnt ≤ 311)
    (hcur : cur = M >>> endIdx (k - 1))
    (hacc : bitSum M (endIdx (k - 1)) = acc)
    (h : checkPiSlices k cnt cur acc = true) :
    ∀ j, k ≤ j → j < k + cnt → 1 + bitSum M (endIdx j) = piTable.getD j 0 := by
  induction cnt generalizing k cur acc with
  | zero => intro j h1 h2; omega
  | succ c ih =>
    simp only [checkPiSlices, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hd, hpi⟩, hrest⟩
    have hle : endIdx (k - 1) ≤ endIdx k := by
      unfold endIdx; have hsq : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right hsq 1))
    have hbs : bitSum M (endIdx k) = acc + swar320 (cur &&& (pow2 (endIdx k - endIdx (k - 1)) - 1)) := by
      have hsplit : bitSum M (endIdx k) =
          bitSum M (endIdx (k - 1)) + bitSum (M >>> endIdx (k - 1)) (endIdx k - endIdx (k - 1)) := by
        simpa [Nat.add_sub_cancel' hle] using bitSum_add M (endIdx (k - 1)) (endIdx k - endIdx (k - 1))
      rw [hsplit, hacc, ← hcur, bitSum_slice_eq cur _ hd]
    intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk; rw [hbs, hpi]
    · apply ih (k + 1) (cur >>> (endIdx k - endIdx (k - 1)))
        (acc + swar320 (cur &&& (pow2 (endIdx k - endIdx (k - 1)) - 1)))
        (by omega) (by omega) ?_ (by simpa using hbs) hrest j (by omega) (by omega)
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1, hcur, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hle]

private theorem pi_chunk_0 : checkPiSlices 2 31 (M >>> 1) 0 = true := by decide +kernel
private theorem pi_chunk_1 : checkPiSlices 33 31 (M >>> 512) 171 = true := by decide +kernel
private theorem pi_chunk_2 : checkPiSlices 64 31 (M >>> 1985) 548 = true := by decide +kernel
private theorem pi_chunk_3 : checkPiSlices 95 31 (M >>> 4418) 1099 = true := by decide +kernel
private theorem pi_chunk_4 : checkPiSlices 126 31 (M >>> 7813) 1820 = true := by decide +kernel
private theorem pi_chunk_5 : checkPiSlices 157 31 (M >>> 12168) 2701 = true := by decide +kernel
private theorem pi_chunk_6 : checkPiSlices 188 31 (M >>> 17485) 3730 = true := by decide +kernel
private theorem pi_chunk_7 : checkPiSlices 219 31 (M >>> 23762) 4898 = true := by decide +kernel
private theorem pi_chunk_8 : checkPiSlices 250 31 (M >>> 31001) 6231 = true := by decide +kernel
private theorem pi_chunk_9 : checkPiSlices 281 30 (M >>> 39200) 7693 = true := by decide +kernel

private theorem pi_eq_piTable {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 310) :
    Nat.primeCounting (k ^ 2) = piTable.getD k 0 := by
  by_cases h1 : k = 1
  · subst h1; decide
  rw [primeCounting_sq_eq k (by omega) hk]
  have ha0 : bitSum M (endIdx 1) = 0 := by unfold endIdx; rw [show (1^2 - 1)/2 + 1 = 1 by decide]; simp only [bitSum, zero_add]; rw [M_bit0]; rfl
  by_cases hc0 : k ≤ 32
  · exact pi_of_checkPiSlices 2 31 _ _ (by omega) (by omega) rfl ha0 pi_chunk_0 k (by omega) (by omega)
  have ha1 : bitSum M (endIdx 32) = 171 := by
    have := pi_of_checkPiSlices 2 31 _ _ (by omega) (by omega) rfl ha0 pi_chunk_0 32 (by omega) (by omega)
    have hv : piTable.getD 32 0 = 172 := by decide +kernel
    omega
  by_cases hc1 : k ≤ 63
  · exact pi_of_checkPiSlices 33 31 _ _ (by omega) (by omega) rfl ha1 pi_chunk_1 k (by omega) (by omega)
  have ha2 : bitSum M (endIdx 63) = 548 := by
    have := pi_of_checkPiSlices 33 31 _ _ (by omega) (by omega) rfl ha1 pi_chunk_1 63 (by omega) (by omega)
    have hv : piTable.getD 63 0 = 549 := by decide +kernel
    omega
  by_cases hc2 : k ≤ 94
  · exact pi_of_checkPiSlices 64 31 _ _ (by omega) (by omega) rfl ha2 pi_chunk_2 k (by omega) (by omega)
  have ha3 : bitSum M (endIdx 94) = 1099 := by
    have := pi_of_checkPiSlices 64 31 _ _ (by omega) (by omega) rfl ha2 pi_chunk_2 94 (by omega) (by omega)
    have hv : piTable.getD 94 0 = 1100 := by decide +kernel
    omega
  by_cases hc3 : k ≤ 125
  · exact pi_of_checkPiSlices 95 31 _ _ (by omega) (by omega) rfl ha3 pi_chunk_3 k (by omega) (by omega)
  have ha4 : bitSum M (endIdx 125) = 1820 := by
    have := pi_of_checkPiSlices 95 31 _ _ (by omega) (by omega) rfl ha3 pi_chunk_3 125 (by omega) (by omega)
    have hv : piTable.getD 125 0 = 1821 := by decide +kernel
    omega
  by_cases hc4 : k ≤ 156
  · exact pi_of_checkPiSlices 126 31 _ _ (by omega) (by omega) rfl ha4 pi_chunk_4 k (by omega) (by omega)
  have ha5 : bitSum M (endIdx 156) = 2701 := by
    have := pi_of_checkPiSlices 126 31 _ _ (by omega) (by omega) rfl ha4 pi_chunk_4 156 (by omega) (by omega)
    have hv : piTable.getD 156 0 = 2702 := by decide +kernel
    omega
  by_cases hc5 : k ≤ 187
  · exact pi_of_checkPiSlices 157 31 _ _ (by omega) (by omega) rfl ha5 pi_chunk_5 k (by omega) (by omega)
  have ha6 : bitSum M (endIdx 187) = 3730 := by
    have := pi_of_checkPiSlices 157 31 _ _ (by omega) (by omega) rfl ha5 pi_chunk_5 187 (by omega) (by omega)
    have hv : piTable.getD 187 0 = 3731 := by decide +kernel
    omega
  by_cases hc6 : k ≤ 218
  · exact pi_of_checkPiSlices 188 31 _ _ (by omega) (by omega) rfl ha6 pi_chunk_6 k (by omega) (by omega)
  have ha7 : bitSum M (endIdx 218) = 4898 := by
    have := pi_of_checkPiSlices 188 31 _ _ (by omega) (by omega) rfl ha6 pi_chunk_6 218 (by omega) (by omega)
    have hv : piTable.getD 218 0 = 4899 := by decide +kernel
    omega
  by_cases hc7 : k ≤ 249
  · exact pi_of_checkPiSlices 219 31 _ _ (by omega) (by omega) rfl ha7 pi_chunk_7 k (by omega) (by omega)
  have ha8 : bitSum M (endIdx 249) = 6231 := by
    have := pi_of_checkPiSlices 219 31 _ _ (by omega) (by omega) rfl ha7 pi_chunk_7 249 (by omega) (by omega)
    have hv : piTable.getD 249 0 = 6232 := by decide +kernel
    omega
  by_cases hc8 : k ≤ 280
  · exact pi_of_checkPiSlices 250 31 _ _ (by omega) (by omega) rfl ha8 pi_chunk_8 k (by omega) (by omega)
  have ha9 : bitSum M (endIdx 280) = 7693 := by
    have := pi_of_checkPiSlices 250 31 _ _ (by omega) (by omega) rfl ha8 pi_chunk_8 280 (by omega) (by omega)
    have hv : piTable.getD 280 0 = 7694 := by decide +kernel
    omega
  exact pi_of_checkPiSlices 281 30 _ _ (by omega) (by omega) rfl ha9 pi_chunk_9 k (by omega) (by omega)

private theorem fTable_eq_mul : (List.range 311).all (fun k => fTable.getD k 0 == phiTable.getD k 0 * piTable.getD k 0) = true := by decide +kernel

private theorem f_eq_fTable {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 310) :
    f k = fTable.getD k 0 := by
  unfold f; rw [totient_eq_phiTable hk1 hk, pi_eq_piTable hk1 hk]
  have h := List.all_eq_true.mp fTable_eq_mul k (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h; exact h.symm

private theorem evenTable_step_ok :
    (List.range 310).all (fun i =>
      let k := i + 1
      evenTable.getD k 0 == evenTable.getD i 0 + (if (fTable.getD k 0 / 2) % 2 == 0 then 1 else 0)) = true := by
  decide +kernel

private theorem evenTable_zero : evenTable.getD 0 0 = 0 := rfl

private theorem evenCount_eq_evenTable (n : ℕ) (hn : n ≤ 310) :
    ((Finset.Icc 1 n).filter (fun k => Even (f k / 2))).card = evenTable.getD n 0 := by
  induction n with
  | zero => rw [evenTable_zero]; simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hstep := List.all_eq_true.mp evenTable_step_ok n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hstep
    rw [hIcc, Finset.filter_insert, hstep, ← ih (by omega)]
    have hfeq := f_eq_fTable (by omega : 1 ≤ n + 1) hn
    have hev : Even (f (n + 1) / 2) ↔ (fTable.getD (n + 1) 0 / 2) % 2 = 0 := by
      rw [hfeq, Nat.even_iff]
    by_cases hE : Even (f (n + 1) / 2)
    · rw [if_pos hE, Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1),
        if_pos (hev.mp hE)]
    · rw [if_neg hE, if_neg (fun h => hE (hev.mpr h)), add_zero]

-- 5. Plateau upper bounds via sorted permutation certificates
private def checkStrictMod (M : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => (fTable.getD x 0 % M < fTable.getD y 0 % M) && checkStrictMod M (y :: t)

private theorem lt_of_checkStrictMod {M : ℕ} :
    ∀ (xs : List ℕ) (x y : ℕ), checkStrictMod M (x :: xs) = true → y ∈ xs →
      fTable.getD x 0 % M < fTable.getD y 0 % M
  | [], _, _, _, hy => by cases hy
  | z :: t, x, y, h, hy => by
    simp only [checkStrictMod, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact h.1
    · exact lt_trans h.1 (lt_of_checkStrictMod t z y h.2 hyt)

private theorem nodup_of_checkStrictMod {M : ℕ} :
    ∀ xs : List ℕ, checkStrictMod M xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    have ht : checkStrictMod M t = true := by
      cases t with | nil => rfl | cons y t' => simp only [checkStrictMod, Bool.and_eq_true] at h; exact h.2
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_of_checkStrictMod t ht⟩
    exact lt_irrefl _ (lt_of_checkStrictMod t x x h hx)

private theorem inj_of_checkStrictMod {M : ℕ} :
    ∀ xs : List ℕ, checkStrictMod M xs = true →
      ∀ x ∈ xs, ∀ y ∈ xs, fTable.getD x 0 % M = fTable.getD y 0 % M → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | z :: t, h, x, hx, y, hy, heq => by
    have ht : checkStrictMod M t = true := by
      cases t with | nil => rfl | cons w t' => simp only [checkStrictMod, Bool.and_eq_true] at h; exact h.2
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exfalso; have := lt_of_checkStrictMod t x y h hyt; omega
    · exfalso; have := lt_of_checkStrictMod t y x h hxt; omega
    · exact inj_of_checkStrictMod t ht x hxt y hyt heq

private def checkPerm (n M : ℕ) (perm : List ℕ) : Bool :=
  (0 < M) && (perm.length == n) && perm.all (fun k => 1 ≤ k && k ≤ n) && checkStrictMod M perm

private theorem good_of_pos {n : ℕ} (hpos : 0 < a n) :
    0 < a n ∧ Set.InjOn (fun k => f k % a n) (Finset.Icc 1 n : Set ℕ) := by
  by_cases hne : {m : ℕ | 0 < m ∧ Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
      (Finset.Icc 1 n : Set ℕ)}.Nonempty
  · exact Nat.sInf_mem hne
  · change 0 < sInf _ at hpos
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at hpos; omega

private def perm_0 : List ℕ :=[
  1, 2, 7, 13, 5, 3, 11, 4, 10, 8, 9, 12, 6
]
private theorem plat_0_ok : checkPerm 13 29 perm_0 = true := by decide +kernel

private def perm_1 : List ℕ :=[
  1, 2, 11, 14, 3, 4, 15, 7, 9, 6, 13, 12, 10, 8, 5
]
private theorem plat_1_ok : checkPerm 15 37 perm_1 = true := by decide +kernel

private def perm_2 : List ℕ :=[
  1, 2, 11, 3, 4, 8, 9, 21, 12, 16, 6, 14, 15, 7, 17, 20, 22, 5, 10, 18,
  23, 13, 19
]
private theorem plat_2_ok : checkPerm 23 59 perm_2 = true := by decide +kernel

private def perm_3 : List ℕ :=[
  1, 2, 3, 21, 22, 4, 20, 6, 16, 9, 24, 12, 5, 26, 23, 25, 14, 13, 17, 8,
  15, 19, 7, 18, 11, 10
]
private theorem plat_3_ok : checkPerm 26 101 perm_3 = true := by decide +kernel

private def perm_4 : List ℕ :=[
  1, 26, 2, 12, 3, 4, 25, 6, 16, 11, 30, 5, 24, 17, 28, 23, 27, 13, 8, 21,
  7, 20, 29, 19, 10, 15, 22, 18, 14, 9
]
private theorem plat_4_ok : checkPerm 30 133 perm_4 = true := by decide +kernel

private def perm_5 : List ℕ :=[
  1, 42, 2, 3, 4, 31, 30, 6, 25, 5, 40, 15, 18, 39, 22, 8, 27, 26, 19, 16,
  28, 7, 14, 36, 37, 10, 23, 20, 29, 17, 34, 13, 38, 11, 35, 9, 12, 41, 24, 21,
  32, 33
]
private theorem plat_5_ok : checkPerm 42 173 perm_5 = true := by decide +kernel

private def perm_6 : List ℕ :=[
  1, 2, 25, 30, 3, 37, 4, 41, 6, 15, 5, 22, 18, 27, 29, 26, 28, 36, 19, 8,
  35, 23, 38, 34, 16, 14, 7, 20, 10, 17, 13, 33, 11, 32, 9, 31, 12, 42, 24, 21,
  39, 43, 40
]
private theorem plat_6_ok : checkPerm 43 175 perm_6 = true := by decide +kernel

private def perm_7 : List ℕ :=[
  1, 2, 30, 3, 4, 14, 44, 6, 5, 21, 37, 11, 32, 36, 19, 8, 25, 7, 40, 10,
  42, 24, 34, 27, 39, 43, 9, 20, 12, 15, 35, 18, 29, 28, 38, 22, 16, 33, 31, 23,
  13, 41, 26, 17
]
private theorem plat_7_ok : checkPerm 44 245 perm_7 = true := by decide +kernel

private def perm_8 : List ℕ :=[
  1, 2, 3, 4, 31, 6, 46, 23, 41, 28, 11, 24, 5, 43, 29, 42, 32, 38, 47, 8,
  45, 37, 20, 7, 48, 34, 36, 10, 39, 22, 15, 26, 33, 18, 25, 9, 12, 30, 16, 17,
  27, 13, 21, 19, 35, 40, 44, 14
]
private theorem plat_8_ok : checkPerm 48 269 perm_8 = true := by decide +kernel

private def perm_9 : List ℕ :=[
  1, 2, 15, 25, 58, 3, 4, 18, 6, 34, 5, 53, 27, 16, 56, 8, 39, 24, 13, 7,
  30, 32, 10, 28, 9, 12, 43, 50, 45, 57, 19, 22, 48, 46, 59, 33, 49, 44, 17, 40,
  20, 36, 35, 42, 21, 14, 23, 41, 29, 11, 37, 55, 31, 38, 26, 52, 51, 47, 54
]
private theorem plat_9_ok : checkPerm 59 379 perm_9 = true := by decide +kernel

private def perm_10 : List ℕ :=[
  1, 2, 13, 3, 4, 27, 6, 5, 37, 17, 42, 53, 64, 8, 56, 26, 69, 65, 67, 7,
  21, 10, 46, 51, 59, 9, 12, 68, 20, 35, 54, 60, 52, 36, 39, 49, 31, 61, 28, 14,
  62, 34, 11, 55, 30, 57, 40, 23, 66, 43, 58, 44, 19, 41, 24, 47, 15, 33, 18, 29,
  48, 63, 38, 50, 45, 16, 25, 32, 22
]
private theorem plat_10_ok : checkPerm 69 461 perm_10 = true := by decide +kernel

private def perm_11 : List ℕ :=[
  1, 2, 48, 3, 4, 6, 21, 36, 5, 40, 57, 62, 46, 8, 34, 41, 49, 68, 7, 60,
  10, 29, 54, 20, 38, 9, 12, 33, 28, 64, 51, 23, 47, 30, 56, 14, 32, 70, 25, 39,
  11, 19, 42, 61, 35, 27, 24, 58, 69, 63, 50, 15, 45, 31, 53, 18, 65, 59, 22, 37,
  16, 44, 67, 66, 43, 55, 13, 26, 17, 52
]
private theorem plat_11_ok : checkPerm 70 497 perm_11 = true := by decide +kernel

private def perm_12 : List ℕ :=[
  1, 20, 2, 3, 4, 6, 36, 68, 5, 49, 66, 43, 19, 8, 53, 52, 56, 7, 10, 54,
  70, 9, 12, 39, 46, 69, 42, 47, 58, 59, 24, 26, 57, 51, 32, 14, 40, 44, 22, 11,
  23, 67, 65, 29, 17, 72, 38, 15, 62, 18, 21, 28, 37, 25, 16, 35, 63, 27, 13, 50,
  48, 45, 31, 33, 71, 55, 41, 34, 60, 64, 30, 61
]
private theorem plat_12_ok : checkPerm 72 623 perm_12 = true := by decide +kernel

private def perm_13 : List ℕ :=[
  1, 2, 3, 4, 6, 5, 51, 56, 26, 23, 8, 33, 37, 39, 7, 65, 70, 10, 49, 68,
  24, 9, 12, 57, 25, 27, 22, 52, 34, 28, 44, 47, 60, 50, 72, 45, 14, 17, 11, 21,
  64, 55, 62, 15, 36, 18, 73, 16, 42, 71, 13, 40, 54, 67, 48, 58, 30, 66, 43, 29,
  35, 69, 38, 19, 41, 59, 31, 63, 20, 32, 46, 61, 53
]
private theorem plat_13_ok : checkPerm 73 709 perm_13 = true := by decide +kernel

private def perm_14 : List ℕ :=[
  1, 2, 50, 3, 45, 4, 29, 28, 6, 24, 42, 38, 65, 5, 39, 8, 36, 53, 56, 7,
  81, 10, 22, 83, 64, 9, 12, 57, 17, 61, 44, 63, 21, 70, 75, 73, 58, 54, 55, 67,
  72, 14, 77, 78, 11, 32, 86, 49, 76, 33, 15, 85, 18, 68, 30, 16, 82, 47, 52, 13,
  66, 62, 43, 19, 69, 46, 79, 59, 23, 37, 84, 48, 80, 34, 20, 26, 25, 51, 27, 60,
  35, 74, 41, 40, 31, 71
]
private theorem plat_14_ok : checkPerm 86 815 perm_14 = true := by decide +kernel

private def perm_15 : List ℕ :=[
  1, 2, 3, 67, 60, 4, 6, 22, 5, 33, 65, 8, 32, 17, 7, 75, 74, 10, 48, 63,
  21, 9, 85, 12, 86, 87, 64, 81, 50, 45, 14, 66, 43, 78, 11, 77, 84, 83, 68, 35,
  30, 34, 57, 15, 23, 55, 31, 18, 39, 19, 16, 54, 40, 76, 13, 72, 51, 25, 52, 70,
  29, 69, 38, 27, 44, 59, 26, 42, 20, 41, 49, 53, 36, 37, 82, 79, 28, 73, 46, 58,
  61, 62, 80, 71, 24, 47, 56, 88
]
private theorem plat_15_ok : checkPerm 88 893 perm_15 = true := by decide +kernel

private def perm_16 : List ℕ :=[
  1, 2, 59, 48, 3, 22, 87, 4, 32, 6, 91, 5, 66, 43, 55, 50, 57, 45, 82, 17,
  8, 7, 92, 10, 88, 21, 67, 9, 12, 72, 61, 81, 70, 35, 51, 14, 86, 80, 77, 54,
  39, 11, 31, 53, 30, 52, 34, 23, 40, 15, 19, 18, 79, 75, 65, 49, 16, 44, 29, 25,
  38, 13, 62, 74, 94, 41, 27, 58, 89, 26, 42, 47, 37, 20, 63, 46, 73, 56, 83, 36,
  28, 64, 90, 60, 85, 71, 84, 78, 76, 68, 24, 93, 69, 33
]
private theorem plat_16_ok : checkPerm 94 911 perm_16 = true := by decide +kernel

private def perm_17 : List ℕ :=[
  1, 2, 3, 4, 6, 88, 72, 5, 87, 84, 92, 8, 105, 97, 7, 10, 104, 50, 23, 45,
  9, 52, 12, 63, 95, 73, 61, 74, 99, 86, 98, 42, 41, 85, 89, 30, 70, 101, 25, 79,
  77, 27, 19, 14, 81, 11, 48, 69, 106, 68, 83, 54, 56, 59, 91, 15, 96, 76, 18, 26,
  16, 78, 36, 62, 13, 102, 64, 66, 33, 43, 49, 93, 82, 39, 53, 100, 28, 20, 75, 37,
  35, 47, 90, 32, 31, 51, 44, 71, 103, 60, 46, 55, 24, 80, 58, 65, 40, 22, 67, 57,
  17, 29, 34, 38, 94, 21
]
private theorem plat_17_ok : checkPerm 106 1033 perm_17 = true := by decide +kernel

private def perm_18 : List ℕ :=[
  1, 2, 3, 99, 4, 6, 107, 98, 5, 26, 70, 8, 68, 39, 7, 10, 9, 12, 101, 83,
  105, 34, 44, 28, 50, 45, 76, 14, 81, 90, 11, 55, 62, 71, 15, 18, 67, 74, 84, 16,
  42, 13, 54, 58, 66, 43, 35, 78, 41, 82, 104, 31, 20, 108, 93, 51, 56, 79, 65, 23,
  33, 37, 49, 97, 85, 57, 24, 91, 100, 25, 94, 27, 52, 88, 22, 47, 72, 106, 60, 17,
  102, 64, 96, 21, 73, 86, 92, 36, 80, 95, 75, 40, 87, 69, 48, 30, 29, 59, 103, 38,
  77, 63, 19, 61, 89, 32, 46, 53
]
private theorem plat_18_ok : checkPerm 108 1421 perm_18 = true := by decide +kernel

private def perm_19 : List ℕ :=[
  1, 2, 3, 4, 6, 80, 66, 5, 43, 61, 108, 69, 8, 83, 119, 7, 34, 10, 59, 110,
  9, 12, 41, 128, 57, 28, 54, 103, 49, 132, 129, 130, 67, 94, 51, 113, 14, 133, 72, 64,
  100, 11, 56, 47, 42, 35, 15, 18, 116, 73, 31, 16, 87, 105, 13, 37, 63, 53, 52, 121,
  97, 123, 76, 115, 82, 89, 20, 120, 92, 60, 33, 131, 118, 91, 23, 68, 90, 95, 135, 111,
  88, 102, 101, 25, 74, 112, 77, 24, 27, 70, 114, 98, 117, 122, 104, 22, 86, 93, 106, 17,
  134, 96, 84, 21, 127, 48, 36, 40, 79, 55, 65, 46, 29, 124, 109, 38, 62, 30, 107, 78,
  32, 19, 81, 85, 39, 71, 126, 99, 50, 125, 45, 75, 58, 44, 26
]
private theorem plat_19_ok : checkPerm 135 1481 perm_19 = true := by decide +kernel

private def perm_20 : List ℕ :=[
  1, 2, 48, 3, 4, 6, 5, 82, 57, 50, 45, 8, 96, 67, 7, 10, 143, 9, 12, 61,
  72, 81, 111, 124, 14, 54, 39, 11, 52, 105, 23, 40, 138, 15, 75, 18, 65, 49, 44, 16,
  29, 97, 25, 38, 13, 74, 89, 27, 95, 58, 130, 107, 98, 47, 109, 37, 20, 136, 145, 102,
  122, 118, 133, 36, 103, 90, 85, 60, 78, 112, 93, 141, 144, 24, 135, 69, 134, 146, 121, 87,
  126, 59, 123, 22, 32, 66, 43, 55, 140, 17, 92, 88, 114, 21, 113, 142, 120, 70, 104, 35,
  86, 51, 77, 80, 108, 129, 31, 53, 30, 34, 101, 79, 128, 106, 19, 137, 127, 110, 62, 94,
  99, 41, 139, 119, 26, 42, 63, 73, 46, 83, 56, 117, 115, 125, 64, 28, 131, 71, 84, 76,
  68, 116, 100, 132, 33, 91
]
private theorem plat_20_ok : checkPerm 146 1823 perm_20 = true := by decide +kernel

private def perm_21 : List ℕ :=[
  1, 2, 142, 3, 38, 4, 6, 100, 5, 123, 141, 8, 57, 80, 7, 10, 23, 9, 12, 109,
  71, 122, 72, 25, 112, 140, 14, 27, 146, 41, 150, 11, 121, 132, 101, 119, 15, 88, 18, 114,
  133, 16, 61, 56, 136, 13, 36, 137, 87, 86, 110, 78, 20, 76, 98, 134, 49, 105, 113, 81,
  32, 35, 120, 31, 148, 53, 47, 128, 99, 24, 143, 46, 95, 75, 135, 22, 145, 106, 17, 103,
  55, 58, 131, 83, 34, 138, 21, 126, 91, 107, 127, 97, 147, 65, 93, 115, 50, 45, 30, 42,
  116, 52, 108, 84, 19, 67, 118, 151, 139, 124, 63, 70, 48, 130, 74, 54, 26, 94, 144, 111,
  92, 152, 68, 33, 69, 62, 73, 59, 28, 66, 43, 39, 64, 77, 104, 37, 96, 85, 117, 44,
  79, 51, 102, 60, 90, 82, 129, 149, 125, 40, 89, 29
]
private theorem plat_21_ok : checkPerm 152 2047 perm_21 = true := by decide +kernel

private def perm_22 : List ℕ :=[
  1, 2, 3, 4, 149, 6, 135, 5, 125, 23, 111, 136, 8, 7, 56, 53, 10, 9, 12, 25,
  77, 49, 118, 27, 157, 65, 121, 14, 95, 134, 101, 11, 107, 47, 116, 130, 145, 15, 18, 36,
  160, 55, 16, 153, 13, 100, 99, 102, 147, 96, 156, 35, 58, 84, 74, 105, 20, 31, 32, 91,
  114, 46, 83, 71, 69, 106, 63, 110, 131, 129, 59, 115, 103, 146, 82, 87, 24, 122, 140, 70,
  142, 126, 68, 22, 128, 34, 52, 155, 17, 50, 151, 45, 21, 120, 98, 150, 93, 64, 148, 62,
  90, 137, 42, 88, 89, 113, 54, 158, 30, 48, 119, 109, 81, 80, 66, 19, 43, 86, 133, 26,
  141, 61, 33, 51, 127, 39, 37, 123, 154, 97, 152, 139, 161, 57, 28, 44, 60, 108, 104, 72,
  132, 76, 79, 40, 94, 124, 85, 144, 29, 38, 143, 138, 75, 159, 112, 41, 73, 67, 92, 78,
  117
]
private theorem plat_22_ok : checkPerm 161 2117 perm_22 = true := by decide +kernel

private def perm_23 : List ℕ :=[
  1, 2, 70, 3, 143, 4, 6, 5, 37, 88, 41, 123, 8, 98, 7, 152, 10, 9, 12, 32,
  142, 71, 58, 60, 86, 56, 141, 48, 151, 14, 62, 174, 11, 176, 53, 110, 116, 104, 121, 172,
  15, 18, 16, 165, 34, 167, 173, 13, 79, 119, 39, 80, 124, 113, 131, 158, 20, 171, 44, 42,
  82, 108, 78, 164, 57, 114, 75, 84, 24, 72, 145, 90, 137, 94, 169, 22, 67, 17, 33, 166,
  21, 138, 73, 76, 127, 126, 168, 150, 30, 103, 135, 81, 19, 112, 128, 111, 154, 118, 117, 105,
  175, 162, 40, 66, 43, 63, 87, 26, 29, 38, 139, 91, 163, 85, 102, 156, 52, 65, 155, 148,
  51, 28, 120, 68, 125, 55, 89, 132, 46, 97, 153, 93, 99, 49, 130, 109, 83, 69, 47, 100,
  157, 59, 92, 129, 140, 50, 45, 23, 35, 136, 144, 31, 146, 95, 149, 25, 77, 101, 159, 27,
  54, 115, 64, 61, 161, 134, 133, 147, 74, 36, 160, 170, 96, 107, 106, 122
]
private theorem plat_23_ok : checkPerm 176 2615 perm_23 = true := by decide +kernel

private def perm_24 : List ℕ :=[
  1, 2, 138, 3, 4, 6, 32, 48, 5, 173, 76, 8, 170, 182, 7, 148, 10, 153, 101, 9,
  12, 57, 97, 141, 198, 177, 202, 100, 137, 158, 72, 14, 11, 118, 39, 92, 34, 15, 18, 139,
  16, 44, 13, 196, 77, 154, 172, 144, 65, 42, 176, 104, 183, 199, 20, 171, 140, 162, 169, 79,
  178, 63, 209, 110, 191, 135, 168, 98, 24, 152, 184, 160, 33, 22, 146, 68, 17, 180, 89, 66,
  43, 69, 21, 71, 121, 55, 59, 130, 188, 161, 206, 208, 174, 204, 129, 96, 112, 88, 51, 61,
  30, 145, 122, 126, 52, 131, 19, 40, 149, 132, 114, 91, 203, 207, 181, 29, 86, 38, 151, 49,
  109, 190, 108, 186, 26, 103, 187, 74, 47, 193, 157, 46, 105, 28, 94, 185, 124, 64, 159, 201,
  99, 200, 73, 163, 165, 205, 95, 50, 156, 45, 133, 83, 128, 142, 85, 175, 194, 113, 189, 82,
  197, 35, 93, 87, 70, 166, 167, 67, 54, 31, 23, 80, 117, 81, 53, 164, 116, 107, 25, 120,
  136, 27, 119, 195, 41, 62, 75, 115, 58, 37, 155, 36, 56, 134, 179, 147, 143, 106, 111, 60,
  123, 125, 127, 90, 192, 102, 84, 150, 78
]
private theorem plat_24_ok : checkPerm 209 2719 perm_24 = true := by decide +kernel

private def perm_25 : List ℕ :=[
  1, 2, 3, 186, 4, 126, 6, 78, 5, 173, 236, 122, 8, 153, 124, 73, 7, 129, 10, 120,
  42, 62, 9, 12, 169, 138, 217, 191, 197, 218, 213, 14, 238, 205, 11, 163, 131, 175, 179, 15,
  18, 16, 33, 118, 13, 222, 162, 190, 193, 172, 200, 224, 116, 198, 58, 57, 20, 231, 74, 46,
  107, 72, 185, 63, 155, 105, 97, 24, 40, 239, 110, 165, 106, 22, 29, 133, 38, 141, 68, 17,
  132, 149, 50, 45, 176, 41, 21, 212, 199, 75, 147, 227, 188, 56, 144, 171, 146, 30, 54, 128,
  88, 93, 19, 189, 142, 157, 80, 139, 81, 111, 86, 221, 26, 135, 196, 55, 95, 37, 187, 125,
  167, 35, 233, 28, 100, 130, 109, 143, 119, 101, 31, 96, 60, 164, 210, 159, 170, 201, 121, 114,
  229, 91, 216, 76, 181, 123, 215, 168, 234, 151, 85, 152, 209, 178, 237, 145, 103, 127, 115, 180,
  23, 225, 67, 177, 140, 64, 92, 112, 219, 90, 98, 53, 25, 207, 184, 48, 182, 27, 49, 220,
  214, 66, 43, 77, 65, 117, 150, 47, 89, 203, 36, 195, 136, 211, 39, 51, 194, 161, 61, 148,
  183, 202, 113, 208, 44, 84, 134, 32, 206, 102, 99, 174, 228, 158, 232, 69, 108, 240, 59, 71,
  223, 226, 104, 166, 83, 137, 204, 160, 82, 156, 70, 154, 230, 34, 79, 192, 87, 94, 52, 235
]
private theorem plat_25_ok : checkPerm 240 3167 perm_25 = true := by decide +kernel

private def perm_26 : List ℕ :=[
  1, 2, 3, 214, 4, 212, 6, 5, 8, 7, 10, 9, 191, 12, 93, 127, 55, 158, 74, 194,
  84, 14, 107, 11, 82, 133, 144, 157, 124, 146, 58, 15, 18, 117, 16, 224, 228, 13, 183, 181,
  35, 201, 211, 141, 218, 31, 101, 233, 88, 20, 176, 138, 148, 142, 177, 86, 156, 229, 115, 52,
  24, 64, 192, 196, 80, 175, 22, 118, 17, 152, 162, 21, 184, 190, 119, 153, 61, 200, 210, 235,
  193, 48, 30, 226, 128, 206, 19, 238, 234, 139, 179, 122, 39, 26, 76, 67, 213, 168, 44, 125,
  28, 189, 227, 91, 221, 202, 150, 106, 147, 78, 166, 100, 41, 65, 217, 110, 159, 89, 165, 126,
  56, 102, 49, 182, 96, 23, 143, 87, 197, 185, 47, 241, 230, 25, 27, 136, 120, 167, 69, 59,
  236, 161, 98, 36, 186, 134, 63, 188, 129, 219, 155, 207, 203, 198, 46, 209, 32, 81, 68, 111,
  70, 132, 174, 145, 220, 90, 205, 104, 113, 242, 50, 45, 34, 62, 103, 79, 149, 108, 173, 112,
  85, 130, 137, 54, 66, 42, 109, 43, 195, 172, 178, 116, 94, 216, 131, 95, 223, 169, 239, 73,
  51, 204, 154, 57, 180, 140, 92, 37, 170, 33, 72, 237, 99, 222, 208, 199, 60, 171, 77, 123,
  75, 163, 121, 240, 83, 151, 232, 215, 105, 187, 40, 164, 53, 29, 38, 114, 225, 160, 231, 97,
  135, 71, 243
]
private theorem plat_26_ok : checkPerm 243 4297 perm_26 = true := by decide +kernel

private def perm_27 : List ℕ :=[
  1, 2, 76, 3, 4, 6, 48, 193, 5, 176, 8, 181, 7, 10, 57, 100, 178, 9, 12, 223,
  154, 206, 72, 14, 11, 39, 161, 15, 241, 18, 16, 205, 197, 44, 220, 13, 152, 65, 168, 160,
  218, 252, 276, 233, 229, 212, 151, 20, 277, 204, 237, 157, 261, 98, 131, 89, 24, 250, 130, 230,
  22, 69, 17, 238, 66, 43, 59, 55, 21, 268, 122, 112, 269, 109, 88, 126, 159, 270, 189, 51,
  114, 103, 194, 30, 248, 86, 19, 254, 179, 108, 273, 214, 26, 228, 133, 263, 94, 46, 166, 258,
  99, 28, 142, 173, 113, 199, 64, 73, 128, 225, 211, 236, 278, 164, 83, 209, 271, 50, 45, 82,
  117, 119, 67, 202, 116, 115, 54, 81, 147, 23, 127, 215, 25, 125, 210, 75, 27, 243, 58, 137,
  111, 198, 217, 275, 37, 264, 148, 150, 36, 139, 196, 158, 138, 235, 60, 226, 272, 102, 90, 97,
  78, 172, 32, 282, 118, 207, 244, 240, 184, 92, 208, 280, 187, 144, 34, 249, 188, 162, 255, 246,
  77, 140, 104, 135, 234, 219, 42, 149, 146, 79, 201, 185, 180, 121, 110, 63, 242, 145, 174, 260,
  129, 190, 163, 33, 68, 247, 274, 71, 256, 265, 186, 232, 216, 167, 96, 200, 279, 132, 61, 91,
  175, 52, 40, 227, 29, 165, 49, 38, 224, 105, 74, 124, 47, 262, 195, 156, 245, 95, 257, 85,
  155, 283, 231, 93, 107, 87, 143, 191, 136, 281, 266, 70, 35, 177, 31, 80, 192, 120, 53, 134,
  182, 222, 123, 62, 153, 41, 213, 267, 170, 106, 183, 169, 221, 141, 259, 56, 253, 251, 203, 101,
  239, 171, 84
]
private theorem plat_27_ok : checkPerm 283 5449 perm_27 = true := by decide +kernel

private def perm_28 : List ℕ :=[
  1, 2, 3, 4, 265, 6, 5, 211, 8, 7, 81, 10, 9, 262, 12, 88, 112, 63, 289, 58,
  122, 14, 303, 11, 86, 266, 135, 213, 85, 15, 18, 68, 16, 217, 220, 13, 177, 46, 293, 80,
  20, 245, 214, 99, 203, 174, 148, 188, 97, 50, 45, 283, 24, 219, 218, 92, 22, 83, 231, 297,
  17, 260, 195, 304, 193, 21, 113, 54, 67, 279, 77, 155, 232, 215, 76, 144, 298, 30, 196, 276,
  286, 19, 101, 126, 164, 182, 37, 115, 26, 250, 216, 60, 103, 111, 87, 71, 147, 102, 28, 65,
  53, 243, 154, 271, 229, 240, 127, 280, 294, 120, 252, 157, 288, 272, 132, 251, 277, 49, 269, 274,
  237, 82, 47, 235, 69, 169, 273, 59, 190, 23, 84, 130, 139, 25, 292, 192, 27, 172, 140, 95,
  153, 287, 36, 206, 253, 131, 239, 259, 70, 146, 256, 284, 163, 32, 150, 199, 52, 62, 107, 233,
  91, 167, 212, 159, 267, 208, 34, 281, 299, 258, 241, 142, 173, 152, 255, 149, 275, 89, 202, 234,
  42, 143, 57, 124, 225, 75, 100, 72, 114, 119, 236, 187, 238, 33, 285, 165, 200, 270, 109, 180,
  151, 138, 96, 247, 41, 40, 209, 29, 38, 98, 171, 145, 56, 118, 168, 128, 137, 133, 160, 55,
  123, 104, 194, 207, 116, 295, 191, 79, 254, 278, 161, 204, 141, 228, 108, 249, 185, 35, 244, 31,
  201, 90, 261, 94, 175, 64, 264, 61, 210, 227, 129, 73, 136, 179, 290, 226, 134, 106, 66, 43,
  223, 230, 296, 105, 248, 48, 224, 246, 166, 189, 117, 51, 205, 221, 170, 301, 162, 110, 268, 39,
  156, 282, 300, 197, 44, 257, 302, 93, 78, 184, 222, 125, 121, 291, 181, 176, 242, 183, 198, 178,
  158, 263, 74, 186
]
private theorem plat_28_ok : checkPerm 304 6521 perm_28 = true := by decide +kernel

private def perm_29 : List ℕ :=[
  1, 2, 3, 4, 103, 6, 5, 276, 8, 61, 7, 10, 37, 292, 9, 223, 202, 12, 168, 238,
  77, 70, 244, 233, 201, 252, 14, 247, 60, 11, 175, 130, 15, 18, 162, 16, 62, 88, 13, 291,
  167, 86, 20, 71, 106, 131, 184, 255, 240, 232, 24, 22, 57, 231, 245, 17, 101, 104, 21, 72,
  145, 310, 280, 90, 79, 218, 30, 211, 19, 114, 207, 67, 230, 146, 26, 123, 288, 199, 221, 264,
  28, 171, 277, 151, 52, 269, 192, 271, 293, 160, 55, 197, 153, 225, 147, 102, 262, 138, 105, 112,
  307, 133, 290, 281, 23, 206, 260, 194, 25, 118, 27, 220, 121, 155, 229, 282, 284, 200, 228, 93,
  36, 64, 132, 100, 89, 99, 203, 74, 159, 32, 41, 273, 83, 297, 135, 272, 210, 56, 279, 154,
  97, 34, 308, 95, 176, 299, 164, 98, 183, 42, 144, 181, 169, 80, 226, 302, 78, 149, 110, 236,
  125, 136, 177, 127, 215, 33, 82, 285, 122, 161, 266, 257, 265, 134, 108, 180, 116, 237, 137, 76,
  40, 94, 303, 209, 29, 38, 251, 66, 43, 73, 227, 243, 63, 212, 51, 186, 190, 142, 126, 193,
  68, 239, 65, 295, 205, 85, 304, 119, 174, 35, 217, 188, 178, 248, 274, 31, 91, 289, 69, 59,
  141, 111, 286, 249, 301, 234, 128, 191, 219, 195, 158, 48, 156, 96, 143, 58, 165, 224, 216, 53,
  39, 172, 140, 254, 44, 214, 253, 148, 305, 296, 179, 300, 261, 166, 189, 109, 84, 306, 258, 75,
  173, 185, 129, 115, 263, 163, 250, 270, 208, 157, 196, 241, 107, 268, 256, 283, 246, 204, 124, 213,
  81, 309, 198, 187, 46, 87, 170, 152, 139, 49, 182, 275, 50, 45, 294, 47, 120, 298, 150, 287,
  242, 113, 54, 222, 259, 235, 267, 278, 92, 117
]
private theorem plat_29_ok : checkPerm 310 7763 perm_29 = true := by decide +kernel

-- 6. Colliding pair witnesses for all m = 4 (mod 8) in [52, 7762] (964 values)
private def plateauBounds : List (ℕ × ℕ) :=[
  (11, 29), (14, 37), (16, 59), (24, 101), (27, 133), (31, 173),
  (43, 175), (44, 245), (45, 269), (49, 379), (60, 461), (70, 497),
  (71, 623), (73, 709), (74, 815), (87, 893), (89, 911), (95, 1033),
  (107, 1421), (109, 1481), (136, 1823), (147, 2047), (153, 2117), (162, 2615),
  (177, 2719), (210, 3167), (241, 4297), (244, 5449), (284, 6521), (305, 7763)
]

private def reqN (m : ℕ) : ℕ :=
  match plateauBounds.find? (fun p => m < p.2) with
  | some p => p.1
  | none => 0

private def checkPairAt (m : ℕ) (pr : ℕ × ℕ) : Bool :=
  1 ≤ pr.1 && pr.1 < pr.2 && pr.2 ≤ reqN m && (fTable.getD pr.1 0 % m == fTable.getD pr.2 0 % m)

private def checkPairsRange (startIdx cnt : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  match cnt, xs with
  | 0, _ => true
  | _, [] => false
  | c + 1, pr :: t => checkPairAt (8 * startIdx + 52) pr && checkPairsRange (startIdx + 1) c t

private theorem pair_of_checkPairsRange (startIdx cnt : ℕ) (xs : List (ℕ × ℕ))
    (h : checkPairsRange startIdx cnt xs = true) (idx : ℕ)
    (hlo : startIdx ≤ idx) (hhi : idx < startIdx + cnt) :
    ∃ pr, checkPairAt (8 * idx + 52) pr = true := by
  induction cnt generalizing startIdx xs with
  | zero => omega
  | succ c ih =>
    cases xs with
    | nil => simp [checkPairsRange] at h
    | cons pr t =>
      simp only [checkPairsRange, Bool.and_eq_true] at h
      by_cases hi : idx = startIdx
      · subst hi; exact ⟨pr, h.1⟩
      · exact ih (startIdx + 1) t h.2 (by omega) (by omega)

private def pairChunk_0 : List (ℕ × ℕ) :=[
  (1, 13), (4, 8), (6, 7), (8, 11), (9, 11), (3, 10), (1, 10), (5, 13), (5, 15), (3, 9),
  (1, 9), (4, 16), (12, 16), (1, 13), (11, 12), (14, 19), (8, 16), (3, 15), (5, 20), (13, 14),
  (3, 16), (11, 25), (8, 11), (9, 24), (1, 17), (4, 14), (12, 18), (15, 22), (13, 19), (10, 15),
  (3, 11), (1, 11), (3, 20), (8, 21), (8, 18), (12, 13), (1, 21), (5, 15), (14, 17), (3, 26),
  (4, 15), (1, 25), (3, 18), (8, 13), (16, 28), (28, 30), (4, 16), (4, 19), (10, 25), (9, 21),
  (8, 17), (3, 13), (1, 13), (5, 26), (3, 17), (9, 20), (11, 35), (13, 17), (14, 19), (10, 20),
  (8, 31), (11, 24), (1, 28), (24, 33)
]
private theorem pairChunk_0_ok : checkPairsRange 0 64 pairChunk_0 = true := by decide +kernel

private def pairChunk_1 : List (ℕ × ℕ) :=[
  (33, 34), (21, 37), (17, 18), (5, 20), (12, 36), (13, 25), (8, 19), (11, 22), (18, 25), (15, 21),
  (3, 19), (17, 25), (11, 25), (17, 28), (11, 17), (8, 31), (29, 48), (11, 44), (9, 24), (9, 25),
  (22, 28), (1, 26), (10, 24), (5, 25), (14, 21), (13, 30), (10, 28), (31, 36), (9, 22), (30, 33),
  (5, 24), (24, 29), (10, 22), (13, 19), (18, 30), (9, 17), (21, 51), (25, 31), (32, 33), (10, 17),
  (12, 21), (30, 35), (18, 19), (4, 22), (22, 32), (16, 25), (11, 30), (5, 17), (8, 21), (14, 29),
  (4, 17), (1, 31), (26, 45), (12, 29), (11, 19), (8, 29), (3, 21), (1, 21), (35, 37), (43, 49),
  (7, 23), (28, 35), (30, 48), (18, 26)
]
private theorem pairChunk_1_ok : checkPairsRange 64 64 pairChunk_1 = true := by decide +kernel

private def pairChunk_2 : List (ℕ × ℕ) :=[
  (52, 53), (40, 41), (16, 35), (9, 30), (28, 32), (7, 27), (17, 48), (10, 30), (1, 25), (32, 45),
  (17, 42), (9, 19), (31, 53), (33, 35), (19, 31), (10, 19), (3, 33), (16, 28), (4, 30), (2, 59),
  (13, 37), (14, 32), (45, 55), (5, 19), (11, 38), (26, 40), (4, 19), (9, 37), (21, 33), (12, 32),
  (51, 55), (9, 38), (9, 26), (24, 31), (12, 61), (5, 38), (10, 26), (3, 32), (14, 28), (66, 85),
  (19, 29), (19, 38), (20, 31), (16, 74), (5, 26), (30, 38), (13, 35), (4, 26), (12, 34), (18, 35),
  (16, 31), (9, 41), (15, 31), (11, 35), (12, 28), (13, 60), (3, 34), (14, 31), (41, 44), (22, 40),
  (17, 29), (17, 38), (8, 28), (21, 39)
]
private theorem pairChunk_2_ok : checkPairsRange 128 64 pairChunk_2 = true := by decide +kernel

private def pairChunk_3 : List (ℕ × ℕ) :=[
  (5, 35), (8, 31), (38, 41), (18, 33), (1, 31), (29, 45), (3, 28), (1, 28), (24, 55), (11, 33),
  (26, 35), (20, 56), (19, 57), (18, 48), (50, 61), (16, 56), (21, 37), (11, 48), (20, 29), (20, 38),
  (48, 62), (35, 61), (13, 39), (26, 51), (9, 48), (36, 37), (38, 44), (4, 33), (13, 25), (11, 39),
  (16, 29), (16, 38), (50, 72), (15, 29), (15, 38), (25, 37), (9, 39), (18, 25), (21, 64), (21, 41),
  (5, 39), (4, 39), (56, 57), (21, 56), (22, 35), (29, 66), (51, 65), (3, 44), (8, 40), (11, 25),
  (31, 82), (19, 58), (3, 40), (1, 60), (40, 51), (42, 45), (21, 34), (1, 29), (13, 36), (25, 41),
  (42, 70), (11, 56), (10, 41), (50, 52)
]
private theorem pairChunk_3_ok : checkPairsRange 192 64 pairChunk_3 = true := by decide +kernel

private def pairChunk_4 : List (ℕ × ℕ) :=[
  (25, 56), (31, 32), (16, 55), (18, 36), (33, 37), (26, 37), (9, 25), (6, 23), (58, 63), (21, 66),
  (10, 25), (8, 63), (13, 31), (19, 65), (29, 55), (11, 36), (7, 67), (25, 70), (5, 25), (45, 83),
  (34, 51), (4, 25), (22, 48), (13, 32), (13, 45), (6, 27), (75, 76), (18, 45), (19, 33), (12, 35),
  (31, 36), (24, 37), (18, 32), (9, 31), (28, 40), (10, 31), (30, 33), (3, 35), (9, 45), (5, 31),
  (10, 36), (68, 76), (5, 45), (28, 29), (11, 32), (28, 38), (28, 57), (24, 70), (5, 36), (22, 73),
  (15, 37), (4, 36), (26, 72), (41, 48), (25, 45), (14, 37), (38, 82), (13, 61), (14, 41), (21, 57),
  (25, 31), (13, 34), (12, 41), (8, 37)
]
private theorem pairChunk_4_ok : checkPairsRange 256 64 pairChunk_4 = true := by decide +kernel

private def pairChunk_5 : List (ℕ × ℕ) :=[
  (8, 41), (9, 32), (1, 37), (37, 41), (17, 33), (10, 32), (18, 34), (12, 48), (18, 57), (17, 63),
  (11, 57), (22, 33), (40, 52), (5, 32), (35, 70), (3, 48), (4, 32), (14, 39), (11, 34), (36, 60),
  (48, 72), (24, 33), (44, 69), (37, 56), (21, 52), (12, 39), (13, 42), (32, 69), (13, 74), (8, 39),
  (48, 61), (35, 41), (20, 51), (3, 39), (9, 44), (18, 42), (10, 44), (36, 68), (16, 51), (9, 34),
  (5, 44), (26, 45), (25, 68), (10, 34), (45, 58), (48, 55), (60, 68), (11, 42), (20, 33), (38, 61),
  (18, 52), (5, 34), (8, 53), (45, 57), (4, 34), (52, 65), (39, 66), (21, 29), (42, 84), (35, 37),
  (10, 84), (9, 52), (43, 49), (1, 77)
]
private theorem pairChunk_5_ok : checkPairsRange 320 64 pairChunk_5 = true := by decide +kernel

private def pairChunk_6 : List (ℕ × ℕ) :=[
  (21, 63), (5, 52), (4, 52), (32, 44), (28, 35), (12, 73), (10, 62), (41, 50), (16, 33), (33, 74),
  (23, 49), (22, 45), (21, 56), (18, 63), (15, 33), (11, 63), (40, 41), (31, 87), (21, 55), (4, 42),
  (12, 58), (26, 60), (8, 58), (74, 85), (3, 58), (40, 50), (40, 56), (32, 52), (58, 68), (14, 33),
  (11, 73), (39, 74), (36, 44), (37, 64), (26, 31), (13, 56), (11, 55), (41, 55), (18, 56), (13, 50),
  (52, 63), (10, 55), (11, 56), (1, 65), (18, 69), (12, 33), (49, 86), (32, 76), (2, 46), (9, 56),
  (4, 69), (44, 52), (14, 45), (8, 33), (4, 56), (19, 31), (72, 89), (47, 67), (5, 93), (42, 53),
  (12, 45), (3, 33), (13, 29), (30, 31)
]
private theorem pairChunk_6_ok : checkPairsRange 384 64 pairChunk_6 = true := by decide +kernel

private def pairChunk_7 : List (ℕ × ℕ) :=[
  (13, 38), (89, 95), (5, 50), (48, 57), (3, 45), (36, 88), (56, 64), (18, 29), (31, 62), (13, 37),
  (11, 40), (33, 45), (34, 41), (21, 82), (2, 49), (39, 58), (41, 64), (69, 90), (21, 35), (11, 29),
  (29, 37), (11, 38), (34, 56), (44, 55), (28, 48), (65, 73), (19, 69), (61, 66), (11, 66), (37, 40),
  (9, 37), (17, 31), (10, 37), (18, 51), (53, 55), (10, 40), (5, 37), (7, 43), (22, 31), (5, 66),
  (9, 29), (52, 55), (9, 38), (5, 40), (10, 29), (38, 51), (10, 38), (34, 61), (24, 31), (4, 51),
  (33, 63), (43, 67), (5, 29), (88, 89), (5, 38), (4, 29), (21, 58), (4, 38), (30, 52), (26, 73),
  (28, 39), (41, 61), (72, 110), (45, 63)
]
private theorem pairChunk_7_ok : checkPairsRange 448 64 pairChunk_7 = true := by decide +kernel

private def pairChunk_8 : List (ℕ × ℕ) :=[
  (8, 91), (13, 75), (39, 95), (45, 69), (11, 75), (19, 64), (18, 92), (30, 64), (37, 51), (63, 69),
  (17, 52), (20, 31), (15, 55), (3, 53), (16, 74), (13, 58), (82, 97), (34, 50), (18, 58), (57, 92),
  (43, 54), (55, 74), (11, 58), (13, 35), (1, 55), (72, 114), (51, 57), (61, 64), (21, 76), (9, 58),
  (42, 57), (31, 64), (18, 35), (33, 53), (4, 58), (16, 31), (26, 44), (50, 75), (21, 48), (16, 95),
  (32, 75), (15, 31), (24, 65), (11, 76), (11, 35), (13, 85), (18, 83), (15, 52), (30, 92), (50, 66),
  (24, 78), (50, 57), (32, 66), (31, 52), (33, 55), (32, 50), (14, 31), (19, 44), (19, 41), (41, 44),
  (40, 58), (15, 97), (30, 41), (1, 97)
]
private theorem pairChunk_8_ok : checkPairsRange 512 64 pairChunk_8 = true := by decide +kernel

private def pairChunk_9 : List (ℕ × ℕ) :=[
  (58, 76), (9, 35), (89, 93), (30, 68), (19, 56), (10, 35), (53, 72), (1, 52), (12, 31), (44, 75),
  (21, 39), (17, 68), (50, 51), (5, 35), (17, 41), (44, 56), (8, 31), (68, 75), (25, 103), (11, 99),
  (36, 50), (34, 37), (20, 68), (61, 91), (3, 31), (1, 31), (43, 46), (30, 93), (16, 68), (21, 70),
  (32, 76), (25, 51), (28, 61), (17, 44), (5, 63), (31, 75), (20, 41), (18, 91), (64, 83), (28, 72),
  (22, 44), (35, 63), (26, 57), (13, 48), (47, 67), (21, 61), (20, 56), (31, 68), (16, 41), (19, 57),
  (24, 44), (15, 41), (18, 48), (123, 129), (53, 96), (39, 62), (34, 58), (83, 89), (16, 56), (32, 37),
  (11, 61), (15, 56), (13, 83), (13, 62)
]
private theorem pairChunk_9_ok : checkPairsRange 576 64 pairChunk_9 = true := by decide +kernel

private def pairChunk_10 : List (ℕ × ℕ) :=[
  (11, 48), (21, 72), (4, 61), (4, 74), (24, 57), (70, 96), (11, 62), (4, 70), (19, 105), (48, 62),
  (66, 109), (1, 41), (35, 61), (20, 44), (9, 53), (13, 39), (73, 75), (5, 53), (26, 51), (30, 66),
  (82, 89), (9, 48), (26, 69), (15, 57), (36, 37), (10, 48), (4, 95), (37, 58), (14, 57), (53, 95),
  (43, 98), (11, 72), (45, 99), (5, 48), (56, 106), (17, 66), (11, 39), (16, 44), (9, 72), (1, 57),
  (42, 63), (1, 89), (5, 72), (15, 44), (56, 76), (56, 84), (55, 94), (85, 93), (69, 83), (15, 69),
  (53, 70), (35, 62), (22, 51), (18, 73), (25, 37), (41, 84), (57, 83), (9, 39), (14, 44), (50, 95),
  (62, 99), (10, 39), (40, 80), (21, 64)
]
private theorem pairChunk_10_ok : checkPairsRange 640 64 pairChunk_10 = true := by decide +kernel

private def pairChunk_11 : List (ℕ × ℕ) :=[
  (44, 109), (1, 109), (28, 45), (21, 75), (15, 82), (5, 39), (37, 96), (73, 88), (4, 39), (64, 75),
  (12, 44), (56, 57), (1, 82), (78, 87), (31, 57), (29, 70), (33, 52), (31, 56), (8, 44), (31, 69),
  (70, 73), (11, 75), (13, 64), (36, 74), (26, 50), (18, 64), (3, 44), (1, 44), (33, 76), (14, 51),
  (102, 136), (6, 43), (37, 63), (11, 118), (58, 61), (31, 82), (40, 62), (12, 51), (19, 58), (38, 144),
  (5, 64), (8, 51), (30, 58), (31, 147), (37, 74), (19, 50), (72, 102), (24, 61), (12, 96), (57, 82),
  (25, 104), (1, 113), (26, 63), (30, 50), (69, 92), (115, 118), (26, 74), (16, 114), (17, 58), (19, 63),
  (48, 117), (32, 53), (50, 94), (13, 78)
]
private theorem pairChunk_11_ok : checkPairsRange 704 64 pairChunk_11 = true := by decide +kernel

private def pairChunk_12 : List (ℕ × ℕ) :=[
  (44, 51), (42, 70), (50, 63), (22, 89), (1, 61), (29, 72), (11, 78), (15, 108), (85, 92), (22, 74),
  (12, 89), (32, 77), (14, 94), (49, 67), (24, 63), (21, 68), (21, 45), (65, 77), (4, 78), (51, 61),
  (74, 105), (17, 50), (54, 86), (20, 63), (50, 88), (61, 104), (28, 60), (3, 105), (26, 37), (17, 80),
  (105, 106), (15, 58), (34, 62), (15, 63), (26, 77), (53, 65), (46, 86), (58, 63), (24, 50), (59, 127),
  (20, 80), (18, 68), (100, 114), (61, 73), (20, 83), (47, 59), (8, 63), (48, 93), (10, 99), (19, 37),
  (77, 126), (32, 62), (19, 65), (37, 65), (38, 55), (29, 55), (5, 68), (30, 37), (74, 111), (1, 119),
  (3, 77), (7, 67), (37, 53), (28, 84)
]
private theorem pairChunk_12_ok : checkPairsRange 768 64 pairChunk_12 = true := by decide +kernel

private def pairChunk_13 : List (ℕ × ℕ) :=[
  (25, 70), (20, 50), (38, 93), (21, 82), (55, 101), (58, 87), (28, 114), (17, 53), (63, 95), (20, 65),
  (10, 76), (21, 69), (5, 76), (82, 117), (56, 61), (16, 65), (18, 116), (70, 101), (60, 100), (31, 124),
  (17, 115), (13, 45), (31, 88), (28, 106), (33, 41), (17, 37), (74, 77), (63, 80), (44, 63), (40, 113),
  (18, 45), (15, 50), (22, 37), (38, 64), (29, 64), (92, 118), (6, 46), (9, 100), (75, 93), (52, 57),
  (21, 60), (42, 55), (24, 37), (26, 110), (33, 56), (63, 97), (14, 50), (73, 128), (13, 84), (94, 128),
  (73, 96), (26, 70), (60, 96), (33, 88), (25, 72), (11, 84), (22, 99), (39, 76), (55, 91), (24, 75),
  (28, 95), (93, 150), (12, 50), (9, 45)
]
private theorem pairChunk_13_ok : checkPairsRange 832 64 pairChunk_13 = true := by decide +kernel

private def pairChunk_14 : List (ℕ × ℕ) :=[
  (50, 110), (68, 106), (31, 51), (10, 45), (9, 83), (20, 37), (8, 50), (31, 80), (68, 76), (119, 147),
  (32, 92), (5, 45), (53, 99), (14, 75), (4, 45), (1, 50), (78, 104), (12, 75), (30, 62), (44, 58),
  (42, 64), (22, 70), (13, 113), (28, 57), (13, 97), (36, 55), (24, 70), (77, 90), (73, 101), (16, 37),
  (77, 88), (68, 103), (63, 93), (35, 76), (17, 62), (15, 37), (40, 78), (28, 77), (48, 95), (65, 89),
  (25, 55), (26, 72), (6, 47), (10, 133), (57, 77), (13, 60), (30, 174), (44, 85), (100, 101), (66, 89),
  (14, 37), (31, 65), (84, 125), (38, 82), (18, 60), (35, 73), (13, 61), (37, 161), (44, 53), (68, 122),
  (1, 143), (56, 118), (21, 57), (18, 77)
]
private theorem pairChunk_14_ok : checkPairsRange 896 64 pairChunk_14 = true := by decide +kernel

private def pairChunk_15 : List (ℕ × ℕ) :=[
  (56, 89), (11, 77), (12, 37), (12, 103)
]
private theorem pairChunk_15_ok : checkPairsRange 960 4 pairChunk_15 = true := by decide +kernel

private theorem pair_exists {m : ℕ} (h52 : 52 ≤ m) (hlt : m < 7763) (hm8 : m % 8 = 4) :
    ∃ pr, checkPairAt m pr = true := by
  set idx := (m - 52) / 8
  have hmeq : 8 * idx + 52 = m := by omega
  rw [← hmeq]
  by_cases hc0 : idx ≤ 63
  · exact pair_of_checkPairsRange 0 64 pairChunk_0 pairChunk_0_ok idx (by omega) (by omega)
  by_cases hc1 : idx ≤ 127
  · exact pair_of_checkPairsRange 64 64 pairChunk_1 pairChunk_1_ok idx (by omega) (by omega)
  by_cases hc2 : idx ≤ 191
  · exact pair_of_checkPairsRange 128 64 pairChunk_2 pairChunk_2_ok idx (by omega) (by omega)
  by_cases hc3 : idx ≤ 255
  · exact pair_of_checkPairsRange 192 64 pairChunk_3 pairChunk_3_ok idx (by omega) (by omega)
  by_cases hc4 : idx ≤ 319
  · exact pair_of_checkPairsRange 256 64 pairChunk_4 pairChunk_4_ok idx (by omega) (by omega)
  by_cases hc5 : idx ≤ 383
  · exact pair_of_checkPairsRange 320 64 pairChunk_5 pairChunk_5_ok idx (by omega) (by omega)
  by_cases hc6 : idx ≤ 447
  · exact pair_of_checkPairsRange 384 64 pairChunk_6 pairChunk_6_ok idx (by omega) (by omega)
  by_cases hc7 : idx ≤ 511
  · exact pair_of_checkPairsRange 448 64 pairChunk_7 pairChunk_7_ok idx (by omega) (by omega)
  by_cases hc8 : idx ≤ 575
  · exact pair_of_checkPairsRange 512 64 pairChunk_8 pairChunk_8_ok idx (by omega) (by omega)
  by_cases hc9 : idx ≤ 639
  · exact pair_of_checkPairsRange 576 64 pairChunk_9 pairChunk_9_ok idx (by omega) (by omega)
  by_cases hc10 : idx ≤ 703
  · exact pair_of_checkPairsRange 640 64 pairChunk_10 pairChunk_10_ok idx (by omega) (by omega)
  by_cases hc11 : idx ≤ 767
  · exact pair_of_checkPairsRange 704 64 pairChunk_11 pairChunk_11_ok idx (by omega) (by omega)
  by_cases hc12 : idx ≤ 831
  · exact pair_of_checkPairsRange 768 64 pairChunk_12 pairChunk_12_ok idx (by omega) (by omega)
  by_cases hc13 : idx ≤ 895
  · exact pair_of_checkPairsRange 832 64 pairChunk_13 pairChunk_13_ok idx (by omega) (by omega)
  by_cases hc14 : idx ≤ 959
  · exact pair_of_checkPairsRange 896 64 pairChunk_14 pairChunk_14_ok idx (by omega) (by omega)
  exact pair_of_checkPairsRange 960 4 pairChunk_15 pairChunk_15_ok idx (by omega) (by omega)

private theorem kill_mod4 {n M nlo : ℕ} (hnlo : nlo ≤ n) (hnhi : n ≤ 310)
    (ha_le : a n ≤ M) (hMne : M % 8 ≠ 4)
    (hreq : ∀ m, m < M → reqN m ≤ nlo)
    (h52 : 52 ≤ a n) (hM7763 : M ≤ 7763)
    (hmod : a n % 8 = 4) : False := by
  have hltM : a n < M := by omega
  have hpos : 0 < a n := by omega
  obtain ⟨pr, hpr⟩ := pair_exists h52 (by omega) hmod
  simp only [checkPairAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
  rcases hpr with ⟨⟨⟨h1, h12⟩, h2req⟩, hfeq⟩
  have h2le : pr.2 ≤ n := (h2req.trans (hreq (a n) hltM)).trans hnlo
  have h1le : pr.1 ≤ n := by omega
  have hg := (good_of_pos hpos).2
  have heq_f : f pr.1 % a n = f pr.2 % a n := by
    rw [f_eq_fTable h1 (h1le.trans hnhi), f_eq_fTable (by omega) (h2le.trans hnhi)]
    exact hfeq
  have hmem1 : pr.1 ∈ (Finset.Icc 1 n : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h1le⟩)
  have hmem2 : pr.2 ∈ (Finset.Icc 1 n : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, h2le⟩)
  have := hg hmem1 hmem2 heq_f
  omega


private def checkPlatSorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (lo1, M1) :: (lo2, M2) :: t => (lo1 ≤ lo2 && M1 ≤ M2) && checkPlatSorted ((lo2, M2) :: t)

private theorem platSorted_ok : checkPlatSorted plateauBounds = true := by decide +kernel

private theorem reqN_le_of_mem_aux {m lo M : ℕ} :
    ∀ ps : List (ℕ × ℕ), checkPlatSorted ps = true → (lo, M) ∈ ps → m < M →
      match ps.find? (fun p => m < p.2) with | some p => p.1 ≤ lo | none => False
  | [], _, hm, _ => by cases hm
  | (lo0, M0) :: t, hs, hm, hlt => by
    rw [List.find?_cons]
    have hlo0 : lo0 ≤ lo := by
      induction t generalizing lo0 M0 with
      | nil => simp at hm; rcases hm with ⟨rfl, rfl⟩; exact le_rfl
      | cons q t' ih =>
        rcases q with ⟨lo1, M1⟩
        simp only [checkPlatSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hm with heq | ht'
        · rcases heq with ⟨rfl, rfl⟩; exact le_rfl
        · exact le_trans hs.1.1 (ih lo1 M1 hs.2 ht')
    by_cases h0 : m < M0
    · simp [h0, hlo0]
    · simp only [decide_eq_false h0]
      have hmem_t : (lo, M) ∈ t := by
        rcases List.mem_cons.mp hm with heq | ht
        · rcases heq with ⟨rfl, rfl⟩; exact (h0 hlt).elim
        · exact ht
      have hs_t : checkPlatSorted t = true := by
        cases t with | nil => rfl | cons q t' => simp only [checkPlatSorted, Bool.and_eq_true] at hs; exact hs.2
      exact reqN_le_of_mem_aux t hs_t hmem_t hlt

private theorem reqN_le_of_mem {m lo M : ℕ} (hm : (lo, M) ∈ plateauBounds) (hlt : m < M) :
    reqN m ≤ lo := by
  unfold reqN
  have h := reqN_le_of_mem_aux plateauBounds platSorted_ok hm hlt
  cases hf : plateauBounds.find? (fun p => m < p.2) with
  | none => rw [hf] at h; exact h.elim
  | some p => rw [hf] at h; exact h

private theorem evenCount_mono {n1 n2 : ℕ} (h : n1 ≤ n2) :
    ((Finset.Icc 1 n1).filter (fun k => Even (f k / 2))).card ≤
    ((Finset.Icc 1 n2).filter (fun k => Even (f k / 2))).card := by
  apply Finset.card_le_card
  intro k hk
  have hk' := Finset.mem_filter.mp hk
  have hI := Finset.mem_Icc.mp hk'.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans h⟩, hk'.2⟩

private theorem a_le_of_checkPerm_mono {n n_hi M : ℕ} {perm : List ℕ}
    (hn : n ≤ n_hi) (hnhi : n_hi ≤ 310) (h : checkPerm n_hi M perm = true) : a n ≤ M := by
  simp only [checkPerm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hMpos, hlen⟩, hrange⟩, hstrict⟩
  have hnodup : perm.Nodup := nodup_of_checkStrictMod perm hstrict
  have hsub : perm.toFinset ⊆ Finset.Icc 1 n_hi := by
    intro k hk
    have hm := List.mem_toFinset.mp hk
    have hr := List.all_eq_true.mp hrange k hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact Finset.mem_Icc.mpr hr
  have hcard : perm.toFinset.card = (Finset.Icc 1 n_hi).card := by
    rw [List.toFinset_card_of_nodup hnodup, hlen, Nat.card_Icc]; omega
  have heq : perm.toFinset = Finset.Icc 1 n_hi := Finset.eq_of_subset_of_card_le hsub (by omega)
  apply Nat.sInf_le
  refine ⟨hMpos, ?_⟩
  intro x hx y hy hxy
  have hxI := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
  have hyI := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
  have hx' : x ∈ perm := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨hxI.1, hxI.2.trans hn⟩)
  have hy' : y ∈ perm := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_Icc.mpr ⟨hyI.1, hyI.2.trans hn⟩)
  change f x % M = f y % M at hxy
  rw [f_eq_fTable hxI.1 ((hxI.2.trans hn).trans hnhi), f_eq_fTable hyI.1 ((hyI.2.trans hn).trans hnhi)] at hxy
  exact inj_of_checkStrictMod perm hstrict x hx' y hy' hxy

end OeisA263321R1H3R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a263321_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi hmin hmod
  change 4 * ((Finset.Icc 1 n).filter (fun k => Even (OeisA263321R1H3R1H1R1H1.f k / 2))).card ≤
      OMA.S_oeis_a263321.a n at hmin
  have hec_ge : ∀ m, m ≤ n → 4 * OeisA263321R1H3R1H1R1H1.evenTable.getD m 0 ≤ OMA.S_oeis_a263321.a n :=
    fun m hm => by
      have hmono := OeisA263321R1H3R1H1R1H1.evenCount_mono hm
      by_cases hmle : m ≤ 310
      · rw [OeisA263321R1H3R1H1R1H1.evenCount_eq_evenTable m hmle] at hmono; omega
      · omega
  by_cases hp0 : n ≤ 13
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp0 (by decide) OeisA263321R1H3R1H1R1H1.plat_0_ok
    have he := hec_ge 11 (by omega)
    have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 11 0 = 8 := rfl
    omega
  by_cases hp1 : n ≤ 15
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp1 (by decide) OeisA263321R1H3R1H1R1H1.plat_1_ok
    have he := hec_ge 14 (by omega)
    have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 14 0 = 11 := rfl
    omega
  by_cases hp2 : n ≤ 23
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp2 (by decide) OeisA263321R1H3R1H1R1H1.plat_2_ok
    have h16 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 16 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h16 (by decide) hmod
  by_cases hp3 : n ≤ 26
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp3 (by decide) OeisA263321R1H3R1H1R1H1.plat_3_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 24 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp4 : n ≤ 30
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp4 (by decide) OeisA263321R1H3R1H1R1H1.plat_4_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 27 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp5 : n ≤ 42
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp5 (by decide) OeisA263321R1H3R1H1R1H1.plat_5_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 31 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp6 : n ≤ 43
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp6 (by decide) OeisA263321R1H3R1H1R1H1.plat_6_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 43 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp7 : n ≤ 44
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp7 (by decide) OeisA263321R1H3R1H1R1H1.plat_7_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 44 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp8 : n ≤ 48
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp8 (by decide) OeisA263321R1H3R1H1R1H1.plat_8_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 45 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp9 : n ≤ 59
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp9 (by decide) OeisA263321R1H3R1H1R1H1.plat_9_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 49 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp10 : n ≤ 69
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp10 (by decide) OeisA263321R1H3R1H1R1H1.plat_10_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 60 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp11 : n ≤ 70
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp11 (by decide) OeisA263321R1H3R1H1R1H1.plat_11_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 70 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp12 : n ≤ 72
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp12 (by decide) OeisA263321R1H3R1H1R1H1.plat_12_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 71 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp13 : n ≤ 73
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp13 (by decide) OeisA263321R1H3R1H1R1H1.plat_13_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 73 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp14 : n ≤ 86
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp14 (by decide) OeisA263321R1H3R1H1R1H1.plat_14_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 74 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp15 : n ≤ 88
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp15 (by decide) OeisA263321R1H3R1H1R1H1.plat_15_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 87 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp16 : n ≤ 94
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp16 (by decide) OeisA263321R1H3R1H1R1H1.plat_16_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 89 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp17 : n ≤ 106
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp17 (by decide) OeisA263321R1H3R1H1R1H1.plat_17_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 95 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp18 : n ≤ 108
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp18 (by decide) OeisA263321R1H3R1H1R1H1.plat_18_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 107 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp19 : n ≤ 135
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp19 (by decide) OeisA263321R1H3R1H1R1H1.plat_19_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 109 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp20 : n ≤ 146
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp20 (by decide) OeisA263321R1H3R1H1R1H1.plat_20_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 136 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp21 : n ≤ 152
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp21 (by decide) OeisA263321R1H3R1H1R1H1.plat_21_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 147 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp22 : n ≤ 161
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp22 (by decide) OeisA263321R1H3R1H1R1H1.plat_22_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 153 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp23 : n ≤ 176
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp23 (by decide) OeisA263321R1H3R1H1R1H1.plat_23_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 162 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp24 : n ≤ 209
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp24 (by decide) OeisA263321R1H3R1H1R1H1.plat_24_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 177 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp25 : n ≤ 240
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp25 (by decide) OeisA263321R1H3R1H1R1H1.plat_25_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 210 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp26 : n ≤ 243
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp26 (by decide) OeisA263321R1H3R1H1R1H1.plat_26_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 241 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp27 : n ≤ 283
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp27 (by decide) OeisA263321R1H3R1H1R1H1.plat_27_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 244 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  by_cases hp28 : n ≤ 304
  · have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hp28 (by decide) OeisA263321R1H3R1H1R1H1.plat_28_ok
    have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
      have he := hec_ge 16 (by omega)
      have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
      omega
    exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 284 ≤ n) hhi ha (by decide)
      (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
      h52 (by decide) hmod
  have ha := OeisA263321R1H3R1H1R1H1.a_le_of_checkPerm_mono hhi (by decide) OeisA263321R1H3R1H1R1H1.plat_29_ok
  have h52 : 52 ≤ OMA.S_oeis_a263321.a n := by
    have he := hec_ge 16 (by omega)
    have hval : OeisA263321R1H3R1H1R1H1.evenTable.getD 16 0 = 13 := rfl
    omega
  exact OeisA263321R1H3R1H1R1H1.kill_mod4 (by omega : 305 ≤ n) hhi ha (by decide)
    (fun m hm => OeisA263321R1H3R1H1R1H1.reqN_le_of_mem (by simp [OeisA263321R1H3R1H1R1H1.plateauBounds]) hm)
    h52 (by decide) hmod
