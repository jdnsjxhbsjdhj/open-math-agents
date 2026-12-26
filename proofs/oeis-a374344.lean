import OMAStatements.S_oeis_a374344

/-!
# A practical number and two heptagonal numbers

Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers,
Journal of Integer Sequences 27 (2024), Article 24.5.1, Conjecture 14 at s = 7.
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf
https://oeis.org/A374344

The initial interval uses kernel-checked witnesses. For larger inputs,
first lift two odd-index terms modulo A, a power of two, maintaining a
ratio of slopes modulo 64. Adjust both indices by multiples of 2A to
obtain the desired sum modulo 64A. The positive difference is practical.
-/

-- Credit: @MonMothma1ABY

open OMA.S_oeis_a374344

/-- Subsets of the divisors of 2^k give every sum from zero through 2^(k+1) - 1. -/
private lemma binary_divisor_sum (k m : ℕ) (h : m < 2 * 2 ^ k) :
    ∃ S : Finset ℕ, S ⊆ (2 ^ k : ℕ).divisors ∧ (∑ d ∈ S, d) = m := by
  induction k generalizing m with
  | zero =>
    norm_num at h
    interval_cases m
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have he : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
    have hsub : (2 ^ k : ℕ).divisors ⊆ (2 ^ (k + 1) : ℕ).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp hd).1.trans (pow_dvd_pow 2 (Nat.le_succ k)), by positivity⟩
    by_cases hl : m < 2 ^ (k + 1)
    · obtain ⟨S, hS, hsum⟩ := ih m (by rwa [← he])
      exact ⟨S, hS.trans hsub, hsum⟩
    obtain ⟨S, hS, hsum⟩ := ih (m - 2 ^ (k + 1)) (by rw [← he]; omega)
    have hnew : 2 ^ (k + 1) ∉ S := by
      intro hs
      have hp : 0 < (2 : ℕ) ^ k := by positivity
      have := Nat.le_of_dvd hp (Nat.mem_divisors.mp (hS hs)).1
      omega
    refine ⟨insert (2 ^ (k + 1)) S, Finset.insert_subset ?_ (hS.trans hsub), ?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by positivity⟩
    · rw [Finset.sum_insert hnew, hsum]
      omega

private lemma practical_two_pow_mul_odd (k t : ℕ) (ht : 0 < t)
    (h : t ≤ 2 * 2 ^ k) (ho : Odd t) : IsPractical (2 ^ k * t) := by
  refine ⟨by positivity, ?_⟩
  intro m _ hm
  by_cases h1 : t = 1
  · subst t
    simp only [mul_one] at hm ⊢
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    exact binary_divisor_sum k m (by omega)
  have hq : m / t ≤ 2 ^ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  obtain ⟨S, hS, hs⟩ := binary_divisor_sum k (m % t) ((Nat.mod_lt _ ht).trans_le h)
  obtain ⟨T, hT, ht'⟩ := binary_divisor_sum k (m / t) (by omega)
  have hcop : t.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr ho).pow_right k
  have hdis : Disjoint S (T.image (t * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    exact h1 (hcop.eq_one_of_dvd
      ((Nat.dvd_mul_right t e).trans (Nat.mem_divisors.mp (hS hd)).1))
  refine ⟨S ∪ T.image (t * ·), ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by positivity⟩
    rcases Finset.mem_union.mp hd with hds | hdt
    · exact (Nat.mem_divisors.mp (hS hds)).1.trans (Nat.dvd_mul_right _ _)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdt
      rw [mul_comm (2 ^ k) t]
      exact mul_dvd_mul_left t (Nat.mem_divisors.mp (hT he)).1
  · rw [Finset.sum_union hdis, hs, Finset.sum_image, ← Finset.mul_sum, ht']
    · exact Nat.mod_add_div m t
    · exact fun _ _ _ _ he => Nat.mul_left_cancel ht he

/-- Absorb even factors of t into the power of two, then use the odd case. -/
theorem practical_two_pow_mul (k t : ℕ) (ht : 0 < t) (h : t ≤ 2 * 2 ^ k) :
    IsPractical (2 ^ k * t) := by
  induction t using Nat.strong_induction_on generalizing k with
  | h t ih =>
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ho
    · rw [show 2 ^ k * (u + u) = 2 ^ (k + 1) * u by ring]
      exact ih u (by omega) (k + 1) (by omega) (by rw [pow_succ]; omega)
    · exact practical_two_pow_mul_odd k t ht h ho

private def heptEval (x : ℕ) : ℕ := 5 * (x * (x - 1) / 2) + x

private lemma heptEval_eq (x : ℕ) : heptEval x = heptagonal x := by
  simp only [heptEval, heptagonal, Nat.choose_two_right]

private def allRows (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => test j && allRows test j

private lemma row_valid {test : ℕ → Bool} {n : ℕ} (h : allRows test n = true)
    (i : ℕ) (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ j ih =>
    obtain ⟨hj, hrest⟩ := (Bool.and_eq_true _ _).mp h
    by_cases he : i = j
    · exact he.symm ▸ hj
    · exact ih hrest (by omega)

/-- A positive difference divisible by M and at most 2M² is practical. -/
private lemma hept_of_row (n k x y : ℕ)
    (hpos : heptEval x + heptEval y < n)
    (hdvd : 2 ^ k ∣ n - (heptEval x + heptEval y))
    (hle : n - (heptEval x + heptEval y) ≤ 2 ^ k * (2 * 2 ^ k)) :
    ∃ p a b : ℕ, IsPractical p ∧ n = p + heptagonal a + heptagonal b := by
  let p := n - (heptEval x + heptEval y)
  have hp : 0 < p := Nat.sub_pos_of_lt hpos
  have ht : 0 < p / 2 ^ k :=
    Nat.div_pos (Nat.le_of_dvd hp hdvd) (by positivity)
  have hpr := practical_two_pow_mul k (p / 2 ^ k) ht (Nat.div_le_of_le_mul hle)
  have he : 2 ^ k * (p / 2 ^ k) = p := Nat.mul_div_cancel' hdvd
  rw [he] at hpr
  refine ⟨p, x, y, hpr, ?_⟩
  rw [← heptEval_eq, ← heptEval_eq]
  unfold p
  omega

/-- Direct rows for n = i+1. Each three-digit hexadecimal row stores k,x,y
from most to least significant digit. Row zero is at the low end. -/
private def directRow (table i : ℕ) : Bool :=
  let row := table >>> (12 * i)
  let k := row / 256 % 16
  let s := heptEval (row / 16 % 16) + heptEval (row % 16)
  decide (s < i + 1 ∧ (i + 1 - s) % (2 ^ k) = 0 ∧
    i + 1 - s ≤ 2 ^ k * (2 * 2 ^ k))

private lemma direct_sound (table n : ℕ) (h : allRows (directRow table) 512 = true)
    (hn : 0 < n) (hu : n ≤ 512) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + heptagonal x + heptagonal y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr := row_valid h i (by omega)
  simp only [directRow, decide_eq_true_eq] at hr
  exact hept_of_row _ _ _ _ hr.1 (Nat.dvd_of_mod_eq_zero hr.2.1) hr.2.2

/-- A residue row stores the two indices x,y in two bytes. The row index
is the residue of their sum modulo m. -/
private def residueRow (m table i : ℕ) : Bool :=
  let row := table >>> (16 * i)
  let s := heptEval (row / 256 % 256) + heptEval (row % 256)
  decide (s ≤ m * m / 2 ∧ s % m = i)

private lemma residue_sound (k table n : ℕ)
    (h : allRows (residueRow (2 ^ k) table) (2 ^ k) = true)
    (hl : 2 ^ k * 2 ^ k / 2 < n) (hu : n ≤ 2 * 2 ^ k * 2 ^ k) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + heptagonal x + heptagonal y := by
  have hr := row_valid h (n % 2 ^ k) (Nat.mod_lt _ (by positivity))
  simp only [residueRow, decide_eq_true_eq] at hr
  have hpos := hr.1.trans_lt hl
  have hdvd := (Nat.modEq_iff_dvd' hpos.le (n := 2 ^ k)).mp hr.2
  refine hept_of_row _ _ _ _ hpos hdvd ?_
  rw [mul_comm (2 ^ k) (2 * 2 ^ k)]
  exact (Nat.sub_le _ _).trans hu

private def directTable : ℕ := 0x2d61e42c81e42d61e42c80e40e42b92aa2e02d62b91c82e01c81e31c81e30c80c81d60e30e32b90d60d61e21b91e21b91e21b90e20b90b91e01aa1e00aa0aa0e02d43d13a71d52d41d53a81c72d40d50d51c72d40c70c72b82d32a92c62b82d32a92c62b81d42a91d41b81d41b80d40d42d30b80b82d22d31a91c61a91c61a91c60a90a90c60d30d32c52d12d01d22c51d22a81d22c50d20d21d11d01d11d00d10d00d01c51b71c50b70b70c53972c42a82993982c31a82991a82c31a81990a80a82b61992c20990990c40c42c31b62c01b62c31b62c00b60b62a71c32981c32a70c30c33882a72c01c23871a72c01a72b40c20c20a70a71b51c00c10c00b50b51982a60980984102a63933962972a63853a22971b43931b42971a63850b40b41a62b10a60a62882b12a52971b32b11b31971b31970b30b31880970971b21881b20880881a50b20b21b10a50a51b00b10b00b02962a32873822962a32873751961a41961a41961a40960960a42a31872a01872a31872a00870872951a32a21a32770a30a32861952941952861952940950950a20a21a11a01a11a00a10a00a0186366186177086086194177194077077094285291276292285291276292193284193292185284093093185284085085363192176192176092092191076076190091090090381184275184353084084266281280275266281280175183175183175166075075083166281066066273182265182273082082181174181174081080080074074273271165264165271165264065065173264173271073073255271270172255172270164255072072164155064064071070070055055261254262163261163262163261063063331261154162154162154162054054062161160161160061060060153243153252153144053053242144250044044152241152242052052151150143150051050050241043043233231230142233142222142133042042141133141033033040040211132200132211132200032032131130131122031030030122210022022121120121120021020020110100110011010000000

private theorem directTable_ok : allRows (directRow directTable) 512 = true := by
  decide +kernel

private def table32 : ℕ := 0x0904050209000a06080209090302050105000804080104030301030006000700090302020a040a0108050d050402020102000803080603030401010101000000

private theorem table32_ok : allRows (residueRow 32 table32) 32 = true := by
  decide +kernel

private def table64 : ℕ := 0x0a08050209000a061306090910060501050008040d04040306040a02070107000b06050509070a010a000c08040208080705080308060303040104001203070709040b000c020e0208020d02030206020c010c00080108000301030006000d09090302020a040e0508050d050503020102000c070e0704040d07010101000000

private theorem table64_ok : allRows (residueRow 64 table64) 64 = true := by
  decide +kernel

private def table128 : ℕ := 0x0a080d0a0a031008100d090913120c04070211091900090506040a02070107000b0605050f060a010a000c080e080c030e03150508060d06060320031b0a0707090414080c020e020a071307050406020c010c000b0513130f05060106000d09090322051108120908050d05050312111b060c070e0704041508150d07060b04130e050209000a061306110110060501050008040d04040318050b080d0b0b030f0d0f0309070c0c0e0c0e0e04020808070508030b02030304010400120316020b010b000f010f0008020d0203021b041904120208010800030103001a0b1201120002020a040e051d0010040b0a02010200100b150c08070d07010101000000

private theorem table128_ok : allRows (residueRow 128 table128) 128 = true := by
  decide +kernel

private def table256 : ℕ := 0x201513080a031008100d120a151418180e041901190009050e0b0a020f0e1105160c1c071f110a010a000c080d0c140b0e03140f08060d061a0720031b0a07070904230f170e0e020b0913070f091007110b0a0a0e001313331113101402101009032b001806120908050d051a0c12111f0d0c07170909021508150d07060e0a1e0409010900270f1306110110062a09160b08040d04221e18050b080d0b0f080f0d19111c150c0c16030e0e24050a09070508030d03110a1208060613051602100518041e00170808020d021600180f1510271b080108000d0007041a0b1c031a0f0b070c050f0718121004190806051409100b150c100f18020703221315060a080d0a180113031d07090913120c04070211091d130c0b06040f0c070107000b0605050f062817130113000e080c03180a1505120c200806032b081d0c1206191314080c021d060a071e09050406020c010c000b05261a0f05060106000d09280a22051108110d150f300305031a0e1b0612050e0704041f121d050c0a0b04130e0502100e0a061c090f0b180905010500150218110403220f141012040b0315000f030907160d0e0c1704040208080d080e060b020303040104001203140c0b010b000f010f001406150a03021b041904120218161b0b03010300190f1201120002020a040e051d0011060b0a020102001a0d1b1208070d07010101000000

private theorem table256_ok : allRows (residueRow 256 table256) 256 = true := by
  decide +kernel

private def table512 : ℕ := 0x20151308260f1902100d120a151428080e0419011900320e170a20040f0e2b04160c1c071f1114042d100c08321426020e03140f2f160d062e1c20031b0a1d0e380d230f1a130e020b0913072b1d3511110b0a0a0e00220933111310140220001c062b001806120914010d051a0c1211210c0c0717092c0b2301150d171125161914100c31082f0713062d053c0a2a09160b260e0d04221e18050b08262022160f0d2c171c151e1218150e0e29180a090c06241f0d03110a1208301313051c04140e18042f06170828050d021513180f230e271b2d030d010d0023201a0b1c031b160b070c051304270a1b081d1c190d2207100b150c160a18021a12241221120a081c00180113031a17090921170c04121011091d13260d1c190f0c130217100b062f042e172a21130113001b1a0c03211b1b0728012800200d3c081d0c120619131a0a0c02210a0a071e0917062d0e0c010c000b052925100a161109081f0f3022220511082018190c2b1825041c141b061205310f2922250f381b2f190b04130e1512271e0a061f020f0b22042b1317151e161f011413220f161612040b032409210909071a110e0c17041107080825000d0d0b02170f291b0a051203140c0b010b002a0425193301150a2c1a1b0422001202261f360a190b1b0f1c0d1201120009060a041a1624161106160717000f0a24081e1008073d172a0216103526260b1f140a0310082a001c182e0818181b011b00300909050e0b0a0227061105330e1e062d130a010a0016060d0c140b222018130806120e1a072407210707070904302c170e3209110424100f09100727052b17110f13133411180c23121010090328132e101e15080523172b2a16151f0d201b2a1409021508210607060e0a1e0409010900270f160411011006231b2d1f0804140a3810320819090d0b0f081e031911230a0c0c16031a052405210507050803251c1e02251806062701160210051e011e001c0b080216011600281f151033180801080021040704251332211a0f110e1c120f07181210041908060514091c171a03100f141107032213150623090d0a250c211d1d0710031312210207022c2026080c0b0604171307010700100205050f0628172b1e27140e081000180a1505120c200806032b083c0d1b13231e140819101d062316281b05040602381d2308130a261a0f05060106000d09280a25253801110d150f300305031a0e240e19060e0704041f121d050c0a200729030502100e0b0b1c091407180905010500150218110403270d14103203150115000f03120b160d43112310040242010d080e06341d030304010400200632011f0a12120f010f00140634000302260519041d1d18161b0b03010300190f1808110c0202221b0e051d0027130b0a020102001a0d1b12150e0d07010101000000

private theorem table512_ok : allRows (residueRow 512 table512) 512 = true := by
  decide +kernel

private def table1024 : ℕ := 0x4f2d1308260f2c0c100d120a151428082914270c2d24463a2d072f2c0f0e241c1a181c071f1114043623191932142e2d3a283109452b18102e1c43071b0a2511380d372c500e14034d10130744223727110b26191d14220933115317140251051c065428231d1209140114001a0c3818210c311e20192c0b230123001711332c2f1a100c3108351e13062d053c0a35164e44260e1c05221e1b092d15262022160f0d2c171c151e1222080e0e372116121f1a5f03200e110a1208380c13051c0443292b20321c1f102805251a1513180f291334182d0314141e1b3a121a0b1c031b16300c331a1304270a1b081d1c190d2207100b1c022d012d0033102412381f12071c00420c13031a17310621174602390311091d13260d38250f0c13021710281d2a1a450c2a21130113004b0a0e0d3c161b0728012800200d3c082b0d120630251a0a2709210a2e1b4c28630531154a381e115d13370f100a1611180e1f0f3f0a220511082018190c2b183e0f1c141b0612052d232922250f6a422f19231c2c161512271e291231030f0b2204340b260c330f450b1413302a4a4212041a09391421091b0523130e0c31011107664239230d0d1009170f291b221d120335013500220258012519491c1d1237261b0422001202261f4e32190b2724464012011200211e370e1a162e2c11061f0e1b030f0a2d2d1e10201f51132b1f16104a19260b5f131b02100833264430531518181b011b0030093a210e0b3b2f27061105330e200b2d132b0b312333200d0c15112d282911241a42091a07281c2107190a2f0d440f170e2a26110424100f09100727052b172c1513132c29180c23122a0e271528132e10260a110339392b2a2c041f0d4931322c1a06700a210674020e0a322738245f313807200a11011006231b341e410e160f3718341619090d0b0f08401234082c020c0c271d1a053e18210527022c00470e480725181a1527012115100526093806361a170d180b42243c14151033181a04531421040e0936103221511b19161c120f072b0910041908462232103f041a0318171411573322132f1f342e0d0a250c211d23111003131221022a183f0326080c0b1a001e0e21002c141002160e0f06371f2b1e27140e081000180a332f190720083b092b083e1f1b133725170c41185d21251f281b40113a0e381d370b440d2f170f051f0b26070d096a1f252538013800150f3003290f3531240e19060e074529301d24200c0a200730020f041a140b0b21142e0e180930001c113522231a33332321141055041e0d25170f03412f160d431123102d2c42010d080e06341d19150f0229192006733b1f0a12120f010f00340134001e18260519043814181632190c09250a402118084f0d2926221b0e05392c27130b0a401019034a2a1b12150e0d07290e51101d192015360e2b1519022b29302336202e0d0e0419011900320e170a20041f092b04160c2418322b18072d100c082f1e26020e03140f2f160d064321200326001d0e5e04230f1a130e020b0943102b1d351120020a0a0e0048403b291310200120002b012b00180628103d200d053127121142400c071709251e5208150d3e08251619142f242c222f071e0b4034490f2a09160b301c0d044f3718050b082f2e38281b1133083b025b0c1815372429180a090c06241f0d031f072623301317164d29140e18042f06170832180d0225242b14230e271b40190d010d0023203110240b2a080b070c052e253a17221a37061e0a1d18130f150c160a18021a12390f21120a083e06180118002f1509092f290c0412106824320c3c2c1c19111160013b140b062f042e1750281f0553271b1a0c03211b461937292d261f155f2b1d0c2e2a19131b100c023e150a071e0917062d0e0c010c000b0529251c0e462609082e0a3022201c150b2a06261337032504534b30121814310f6d26371d381b3c1a0b04130e2318320b0a061f02201325032b1317151e161f011f00220f16161e080b032409250209071a11120f17041d0b0808250045120b023b1c4c3e0a051110140c0b010b002a043a163301150a2c1a230c2c212d0d3d33360a1d171b0f1c0d341b170209060a0422192416320a1607170047052408381108073d172a02621435262d181f140a032a012a001c182e082622280d1d0a3a2409053a070a022514261235201e06352b0a010a0016062523140b222018130806120e7d172407391807070904302c2b1232091a10482c21103027261b4e26110f1c0c341117144701101009036814441d1e150805231744021615460c201b2a14090215082c0f0706130c1e0409010900270f1604280c6d0c32162d1f0804140a381032081f1c392f2f281e031911230a3a361603220d24051e1d07050803251c1e023c0e06062415160215071e011e001c0b080216011600281f3e13800c08010800221807042513430b1a0f110e210f392518123a021b0d060514091c175b15100f390b07032726150623092906241d4f001d07360624025b0407022c20270e2c2b06041713070107004a280505220c28173d0754001c0a1a191e141505120c2905060344403c0d3605231e140819101d06231629290504060237352308130a261a351f06010600390a280a32153a14110d221f3c1805031a0e310b210e3a2304041f121d0515032d0929030502100e24141c0914072c0d05010500150218110403270d23073203150115002901120b4413550f1f1b04023d29130932024c15030304010400280932012217562e1d0327181406352a03024c0417121d1d48261b0b03010300190f331b110c0202300e1d011d002a12480e020102001a0d2f11210d1613010101000000

private theorem table1024_ok : allRows (residueRow 1024 table1024) 1024 = true := by
  decide +kernel

/-- Finite initial interval covered by the direct and residue tables. -/
theorem hept_small (n : ℕ) (hn : 0 < n) (hu : n ≤ 2097152) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + heptagonal x + heptagonal y := by
  by_cases h₀ : n ≤ 512
  · exact direct_sound _ n directTable_ok hn h₀
  by_cases h₁ : n ≤ 2048
  · exact residue_sound 5 _ n table32_ok (by omega) h₁
  by_cases h₂ : n ≤ 8192
  · exact residue_sound 6 _ n table64_ok (by omega) h₂
  by_cases h₃ : n ≤ 32768
  · exact residue_sound 7 _ n table128_ok (by omega) h₃
  by_cases h₄ : n ≤ 131072
  · exact residue_sound 8 _ n table256_ok (by omega) h₄
  by_cases h₅ : n ≤ 524288
  · exact residue_sound 9 _ n table512_ok (by omega) h₅
  exact residue_sound 10 _ n table1024_ok (by omega) hu

/-- The heptagonal number of odd index 2x+1. -/
private def oddValue (x : ℕ) := 10 * x ^ 2 + 7 * x + 1

private lemma hept_odd (x : ℕ) : heptagonal (2 * x + 1) = oddValue x := by
  rw [heptagonal, Nat.choose_two_right, Nat.add_sub_cancel]
  rw [show (2 * x + 1) * (2 * x) = (2 * x + 1) * x * 2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  unfold oddValue
  ring

/-- The ratio of the two linear coefficients is chosen to cover all 64
residues by short steps in the last lift. -/
private def heptSlope (n : ℕ) := if n % 2 = 0 then 9 else 13

private lemma seed (n : ℕ) :
    ∃ x y : ℕ, x < 32 ∧ y < 32 ∧
      oddValue x + oddValue y ≡ n [MOD 32] ∧
      20 * x + 7 ≡ heptSlope n * (20 * y + 7) [MOD 64] := by
  have base : ∀ i : Fin 32, ∃ x y : Fin 32,
      (oddValue x.val + oddValue y.val) % 32 = i.val ∧
      (20 * x.val + 7) % 64 = (heptSlope i.val * (20 * y.val + 7)) % 64 := by
    decide +kernel
  obtain ⟨x,y,h,g⟩ := base ⟨n % 32, by omega⟩
  have he : heptSlope (n % 32) = heptSlope n := by
    unfold heptSlope
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)]
  refine ⟨x,y,x.isLt,y.isLt,h,?_⟩
  change (20 * x.val + 7) % 64 = (heptSlope (n % 32) * (20 * y.val + 7)) % 64 at g
  rw [he] at g
  exact g

/-- Lift by one binary digit, changing only y and keeping the slope ratio. -/
private lemma lift_pair (n k : ℕ) (hk : 5 ≤ k) :
    ∃ x y : ℕ, x < 2 ^ k ∧ y < 2 ^ k ∧
      oddValue x + oddValue y ≡ n [MOD 2 ^ k] ∧
      20 * x + 7 ≡ heptSlope n * (20 * y + 7) [MOD 64] := by
  induction k, hk using Nat.le_induction with
  | base => exact seed n
  | succ k hk ih =>
    obtain ⟨x,y,hx,hy,hs,hg⟩ := ih
    rw [pow_succ]
    let A := 2 ^ k
    have ha : 32 ∣ A := Nat.pow_dvd_pow 2 hk
    change x < A at hx
    change y < A at hy
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hs
    change (n : ℤ) - ↑(oddValue x + oddValue y) = (A : ℤ) * z at hz
    push_cast at hz
    rcases Int.even_or_odd z with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨x,y,by omega,by omega,?_,hg⟩
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨w, ?_⟩
      change (n : ℤ) - ↑(oddValue x + oddValue y) = ↑(A * 2) * w
      push_cast
      rw [hz,hw]
      ring
    · refine ⟨x,y+A,by omega,by omega,?_,?_⟩
      · have hstep : oddValue (y + A) = oddValue y + A * (20*y + 7 + 10*A) := by
          unfold oddValue
          ring
        rw [hstep, Nat.modEq_iff_dvd]
        refine ⟨w - (10 * y + 3 + 5 * (A : ℤ)), ?_⟩
        change (n : ℤ) - ↑(oddValue x + (oddValue y + A * (20*y + 7 + 10*A))) =
          ↑(A * 2) * (w - (10 * y + 3 + 5 * (A : ℤ)))
        push_cast
        rw [hw] at hz
        linear_combination hz
      · have ht : 20 * y + 7 ≡ 20 * (y + A) + 7 [MOD 64] := by
          obtain ⟨b,hb⟩ := ha
          unfold Nat.ModEq
          omega
        exact hg.trans (ht.mul_left _)

/-- Each linear coefficient is odd and therefore invertible modulo 64. -/
private lemma choose_digit (y w : ℕ) :
    ∃ d : ℕ, d < 64 ∧ (20 * y + 7) * d ≡ w [MOD 64] := by
  have base : ∀ z : Fin 64, ∃ u : Fin 64, ((20*z.val+7)*u.val) % 64 = 1 := by
    decide +kernel
  obtain ⟨u, hu⟩ := base ⟨y % 64, by omega⟩
  have e : (20 * (y % 64) + 7) * u.val ≡ 1 [MOD 64] := hu
  have h := (((Nat.mod_modEq y 64).symm.mul_left 20).add_right 7).mul_right u.val
  refine ⟨u.val * w % 64, by omega, ?_⟩
  apply ((Nat.mod_modEq (u.val*w) 64).mul_left (20*y+7)).trans
  rw [← mul_assoc]
  simpa only [one_mul] using (h.trans e).mul_right w

private lemma last_digit {A x y r i j w : ℕ} (ha : 32 ∣ A)
    (hs : 20*x+7 ≡ r * (20*y+7) [MOD 64])
    (hd : (20*y+7)*(r*i+j) ≡ w [MOD 64]) :
    oddValue (x+A*i) + oddValue (y+A*j) ≡
      oddValue x + oddValue y + A*w [MOD A*64] := by
  have hlin : (20*x+7)*i + (20*y+7)*j ≡ w [MOD 64] := by
    apply ((hs.mul_right i).add_right ((20*y+7)*j)).trans
    rw [show r * (20*y+7)*i + (20*y+7)*j = (20*y+7)*(r*i+j) by ring]
    exact hd
  have hquad : 10*A*(i^2+j^2) ≡ 0 [MOD 64] := by
    obtain ⟨u,hu⟩ := ha
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨5*u*(i^2+j^2), by rw [hu]; ring⟩
  have h := (hlin.add hquad).mul_left' A
  rw [add_zero] at h
  convert (h.add_left (oddValue x + oddValue y)) using 1
  unfold oddValue
  ring

private lemma odd_bound (x A i : ℕ) (hx : x < A) :
    oddValue (x+A*i) ≤ 10 * (i+1)^2 * A^2 := by
  have h : x+A*i+1 ≤ (i+1)*A := by rw [add_mul,one_mul,mul_comm i]; omega
  calc
    _ ≤ 10 * (x+A*i+1)^2 := by unfold oddValue; nlinarith
    _ ≤ 10 * ((i+1)*A)^2 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

/-- At scale A, both tested slopes give a square box small enough to leave
a positive multiple of 64A. -/
private lemma short_pair (n k : ℕ) (hk : 5 ≤ k)
    (hn : 2048 * (2^k)^2 < n) :
    ∃ x y : ℕ, oddValue x + oddValue y < n ∧
      oddValue x + oddValue y ≡ n [MOD 2^k * 64] := by
  let A := 2^k
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := lift_pair n k hk
  have hbase : oddValue x + oddValue y ≤ n := by
    have h₁ : oddValue x ≤ 10*A^2 := by simpa using odd_bound x A 0 hx
    have h₂ : oddValue y ≤ 10*A^2 := by simpa using odd_bound y A 0 hy
    change 2048 * A^2 < n at hn
    omega
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hbase).mp hxy
  have hw' : n = oddValue x + oddValue y + A*w := by dsimp [A]; omega
  obtain ⟨d,hd,hc⟩ := choose_digit y w
  let i := d / heptSlope n
  let j := d % heptSlope n
  have hij : heptSlope n * i + j = d := Nat.div_add_mod _ _
  have hbox : 10 * (i+1)^2 + 10 * (j+1)^2 ≤ 2048 := by
    dsimp [i, j, heptSlope]
    split
    · have h₁ := Nat.pow_le_pow_left (show d / 9 + 1 ≤ 8 by omega) 2
      have h₂ := Nat.pow_le_pow_left (show d % 9 + 1 ≤ 9 by omega) 2
      omega
    · have h₁ := Nat.pow_le_pow_left (show d / 13 + 1 ≤ 5 by omega) 2
      have h₂ := Nat.pow_le_pow_left (show d % 13 + 1 ≤ 13 by omega) 2
      omega
  refine ⟨x+A*i, y+A*j, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hn
    have h := Nat.mul_le_mul_right (A^2) hbox
    rw [add_mul] at h
    exact (Nat.add_le_add (odd_bound x A i hx) (odd_bound y A j hy)).trans h
  · have h := last_digit (A := A) (i := i) (j := j) (w := w)
      (Nat.pow_dvd_pow 2 hk) hs (by rw [hij]; exact hc)
    rwa [← hw'] at h

private lemma scale_exists (n : ℕ) (hn : 2097152 < n) :
    ∃ k : ℕ, 5 ≤ k ∧ 2048 * (2^k)^2 < n ∧ n ≤ 2 * (2^(k+6))^2 := by
  have hex : ∃ k : ℕ, n ≤ 2 * (2^(k+6))^2 := by
    refine ⟨n, ?_⟩
    have h := Nat.lt_two_pow_self (n := n + 6)
    have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (2^(n+6))
    omega
  let k := Nat.find hex
  have hhi : n ≤ 2 * (2^(k+6))^2 := Nat.find_spec hex
  have hk : 5 ≤ k := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+6 ≤ 10 by omega)
    have h₂ := Nat.pow_le_pow_left h₁ 2
    omega
  refine ⟨k,hk,?_,hhi⟩
  have hlo := lt_of_not_ge (Nat.find_min hex (show k - 1 < Nat.find hex by change k-1 < k; omega))
  rw [show k - 1 + 6 = k + 5 by omega, pow_add] at hlo
  rw [show 2048 * (2^k)^2 = 2 * (2^k * 2^5)^2 by ring]
  exact hlo

theorem hept_large (n : ℕ) (hn : 2097152 < n) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + heptagonal x + heptagonal y := by
  obtain ⟨k,hk,hl,hu⟩ := scale_exists n hn
  obtain ⟨x,y,hxy,he⟩ := short_pair n k hk hl
  have hp : 2^k * 64 = (2:ℕ)^(k+6) := by rw [pow_add]; rfl
  rw [hp] at he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hxy.le).mp he
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have ht₁ : t ≤ 2 * 2^(k+6) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+6) by positivity)
    rw [← ht, show 2^(k+6) * (2 * 2^(k+6)) = 2 * (2^(k+6))^2 by ring]
    omega
  refine ⟨_,2*x+1,2*y+1,practical_two_pow_mul (k+6) t ht₀ ht₁,?_⟩
  rw [hept_odd, hept_odd]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a374344.main := by
  intro n hn
  by_cases h : n ≤ 2097152
  · exact hept_small n hn h
  · exact hept_large n (by omega)
