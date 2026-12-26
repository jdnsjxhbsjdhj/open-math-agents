import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Per-exponent prime-order strip proof for mse-3534503.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1

For every P <= 6750 and nonempty Finset S of odd primes <= P, pick p in S minimizing
the 7-level DAG rank levelOf (levels 0..6). For every odd prime r < P:
- If 6750 <= 2 * r or no prime q <= 6750 satisfies 2 * r | q - 1, order theory plus
  lifting mod r^2 yields a prime factor q > 6750 >= P of sum_(i < r) p^i.
- Otherwise r appears in rTable with M_r = r * prod_(q <= 6750 prime, 2*r | q - 1) q.
  Stripping factors shared with M_r either leaves a cofactor > 1 coprime to M_r
  (giving a prime factor q > 6750 >= P) or matches an explicit witness (p, r, q) in
  smoothWits with levelOf q < levelOf p (so q not in S).
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

def isPrimeTrial (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 84).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isPrimeTrial_iff {q : ℕ} (hq : q ≤ 6750) : isPrimeTrial q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 84 := by nlinarith
    rcases h m hmB with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_contra hc
    simp only [not_or, not_lt, not_not] at hc
    obtain ⟨⟨hd2, hdq⟩, hmod⟩ := hc
    exact h d hd2 (Nat.le_sqrt.mpr hdq) (Nat.dvd_of_mod_eq_zero hmod)

def strip (M : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n =>
    match Nat.gcd n M with
    | 0 => n
    | 1 => n
    | g2 + 2 =>
      let g := g2 + 2
      match n / g with
      | 0 => 0
      | q1 + 1 => strip M k (q1 + 1)

lemma strip_dvd (M k n : ℕ) : strip M k n ∣ n := by
  induction k generalizing n with
  | zero => exact dvd_refl n
  | succ k ih =>
    unfold strip
    cases hgcd : Nat.gcd n M with
    | zero => exact dvd_refl n
    | succ g1 =>
      cases g1 with
      | zero => exact dvd_refl n
      | succ g2 =>
        dsimp only
        have hdvd_g : g2 + 2 ∣ n := by
          rw [← hgcd]
          exact Nat.gcd_dvd_left n M
        cases hdiv : n / (g2 + 2) with
        | zero =>
          have h0 : n = 0 := by
            have hm := Nat.div_mul_cancel hdvd_g
            rw [hdiv, zero_mul] at hm
            exact hm.symm
          rw [h0]
        | succ q1 =>
          have hq_dvd : q1 + 1 ∣ n := by
            rw [← hdiv]
            exact Nat.div_dvd_of_dvd hdvd_g
          exact dvd_trans (ih (q1 + 1)) hq_dvd

def lv1 : List ℕ := [41, 53, 71, 73, 89, 97, 101, 151, 179, 227, 281, 307, 311, 331, 337, 349, 353, 367, 449, 479, 491, 547, 557, 569, 577, 593, 617, 643, 719, 769, 797, 821, 823, 853, 929, 941, 953, 1033, 1087, 1103, 1231, 1237, 1259, 1279, 1283, 1291, 1327, 1429, 1453, 1493, 1567, 1597, 1601, 1663, 1693, 1697, 1823, 1831, 1867, 1871, 1979, 1999, 2017, 2027, 2053, 2081, 2113, 2153, 2243, 2267, 2293, 2311, 2347, 2351, 2389, 2459, 2591, 2683, 2689, 2699, 2713, 2749, 2837, 2927, 2939, 2999, 3089, 3109, 3253, 3257, 3313, 3323, 3347, 3373, 3389, 3461, 3539, 3581, 3607, 3623, 3673, 3701, 3769, 3793, 3877, 4111, 4133, 4219, 4253, 4271, 4327, 4423, 4457, 4481, 4523, 4621, 4637, 4643, 4651, 4691, 4783, 4793, 4969, 5077, 5261, 5273, 5279, 5419, 5441, 5479, 5527, 5581, 5639, 5749, 5779, 5801, 5807, 5821, 5827, 5861, 5869, 6037, 6079, 6229, 6323, 6421, 6427, 6449, 6581, 6607, 6637, 6659, 6701, 6703, 6733]
def lv2 : List ℕ := [17, 31, 61, 83, 127, 137, 197, 229, 257, 269, 283, 347, 373, 433, 463, 509, 571, 587, 619, 631, 787, 811, 829, 997, 1031, 1123, 1129, 1151, 1303, 1367, 1399, 1439, 1451, 1471, 1553, 1637, 1699, 1783, 2131, 2207, 2297, 2473, 2503, 2521, 2551, 2557, 2671, 2851, 2857, 2971, 3001, 3019, 3037, 3203, 3319, 3359, 3527, 3631, 3739, 4027, 4289, 4729, 4799, 4861, 4933, 4951, 5051, 5101, 5437, 5483, 5743, 5791, 6067, 6091, 6113, 6133, 6269, 6287]
def lv3 : List ℕ := [5, 13, 19, 43, 47, 67, 107, 109, 149, 191, 193, 211, 239, 251, 379, 397, 439, 461, 521, 947, 1301, 1459, 1511, 1543, 1721, 1789, 1873, 2393, 2609, 2801, 2819, 3229, 3779, 3917, 4073, 4283, 4561, 4903, 5099, 5381, 5659, 6277, 6317, 6353]
def lv4 : List ℕ := [7, 11, 29, 37, 79, 113, 139, 163, 263, 277, 431, 499, 647, 653, 809, 919, 967, 971, 991, 1049, 1069, 1109, 1153, 1571, 1913, 1987, 2039, 3467, 3541, 3571, 4657, 4909, 5711, 6737]
def lv5 : List ℕ := [3, 23, 59, 103, 181, 359, 877]
def lv6 : List ℕ := [313]

def levelOf (p : ℕ) : ℕ :=
  if lv1.contains p then 1 else
  if lv2.contains p then 2 else
  if lv3.contains p then 3 else
  if lv4.contains p then 4 else
  if lv5.contains p then 5 else
  if lv6.contains p then 6 else
  0

def smoothWits : List (ℕ × ℕ × ℕ) := [
  (3, 3, 13), (3, 5, 11), (3, 7, 1093), (3, 11, 3851), (5, 3, 31), (5, 5, 71), (7, 3, 19), (7, 5, 2801),
  (7, 7, 4733), (11, 3, 19), (11, 5, 3221), (13, 3, 61), (17, 3, 307), (19, 3, 127), (19, 5, 911), (23, 3, 7),
  (29, 3, 13), (31, 3, 331), (37, 3, 67), (37, 5, 41), (41, 3, 1723), (43, 3, 631), (47, 3, 61), (53, 3, 409),
  (53, 5, 131), (59, 3, 3541), (59, 5, 41), (59, 7, 757), (61, 3, 97), (67, 3, 31), (71, 3, 5113), (71, 5, 2221),
  (73, 3, 1801), (79, 3, 43), (79, 7, 1289), (83, 3, 367), (89, 5, 131), (97, 3, 3169), (101, 5, 1381), (103, 3, 3571),
  (107, 3, 127), (109, 3, 571), (113, 3, 13), (127, 3, 5419), (137, 3, 73), (139, 3, 13), (149, 3, 31), (149, 5, 691),
  (151, 3, 1093), (163, 3, 19), (163, 5, 1601), (179, 3, 4603), (181, 3, 79), (191, 3, 31), (193, 3, 1783), (197, 3, 2053),
  (197, 5, 661), (211, 3, 31), (227, 3, 709), (229, 3, 97), (239, 3, 3019), (251, 3, 1471), (257, 3, 1087), (263, 3, 13),
  (269, 3, 151), (277, 3, 19), (281, 3, 727), (283, 3, 73), (307, 3, 733), (307, 5, 1051), (311, 3, 5107), (313, 3, 3),
  (331, 3, 5233), (337, 3, 883), (347, 3, 1327), (349, 3, 2143), (353, 3, 6577), (359, 3, 7), (359, 7, 4019), (367, 3, 3463),
  (373, 3, 73), (379, 3, 61), (397, 3, 31), (431, 3, 67), (433, 3, 1693), (439, 3, 31), (449, 3, 2083), (461, 3, 373),
  (463, 3, 3769), (479, 3, 5347), (491, 3, 6529), (499, 3, 109), (509, 3, 6037), (521, 3, 31), (547, 3, 613), (557, 3, 6343),
  (569, 3, 6619), (571, 3, 151), (577, 3, 5851), (587, 3, 547), (593, 3, 2161), (617, 3, 3931), (619, 3, 6733), (631, 3, 307),
  (643, 3, 1423), (647, 3, 211), (653, 3, 13), (719, 3, 487), (769, 3, 6367), (787, 3, 151), (797, 3, 157), (809, 3, 13),
  (811, 3, 73), (821, 3, 421), (823, 3, 751), (829, 3, 1087), (853, 3, 5647), (877, 3, 7), (919, 3, 13), (929, 3, 157),
  (941, 3, 1093), (947, 3, 463), (953, 3, 5023), (953, 5, 2161), (967, 3, 67), (971, 3, 13), (991, 3, 13), (997, 3, 823),
  (1031, 3, 97), (1033, 3, 2677), (1049, 3, 13), (1069, 3, 13), (1087, 3, 199), (1103, 3, 2383), (1109, 3, 19), (1123, 3, 3313),
  (1129, 3, 769), (1151, 3, 3673), (1153, 3, 13), (1231, 3, 1051), (1237, 3, 457), (1259, 3, 937), (1279, 3, 2383), (1283, 3, 421),
  (1291, 3, 613), (1301, 3, 997), (1303, 3, 2293), (1327, 3, 2707), (1367, 3, 577), (1399, 3, 3607), (1429, 3, 751), (1439, 3, 3253),
  (1451, 3, 73), (1453, 3, 2719), (1459, 3, 283), (1471, 3, 823), (1493, 3, 541), (1511, 3, 61), (1543, 3, 127), (1553, 3, 6079),
  (1567, 3, 2161), (1571, 3, 109), (1597, 3, 271), (1601, 3, 673), (1637, 3, 1291), (1663, 3, 421), (1693, 3, 487), (1697, 5, 1021),
  (1699, 3, 2389), (1721, 3, 61), (1783, 3, 1279), (1789, 3, 1399), (1823, 3, 223), (1831, 3, 1201), (1867, 3, 3331), (1871, 3, 157),
  (1873, 3, 463), (1913, 3, 67), (1979, 3, 4129), (1987, 3, 19), (1999, 3, 3121), (2017, 3, 4099), (2027, 3, 1951), (2039, 3, 67),
  (2053, 3, 157), (2081, 3, 4099), (2113, 3, 1117), (2131, 3, 307), (2153, 3, 241), (2207, 3, 3607), (2243, 3, 757), (2267, 3, 1759),
  (2293, 3, 541), (2297, 3, 151), (2311, 3, 883), (2347, 3, 661), (2351, 3, 2269), (2389, 3, 2803), (2393, 3, 127), (2459, 3, 6217),
  (2473, 3, 73), (2503, 3, 1831), (2521, 3, 577), (2551, 3, 2113), (2557, 3, 97), (2591, 3, 1249), (2609, 3, 31), (2671, 3, 577),
  (2683, 3, 2467), (2689, 3, 487), (2699, 3, 2791), (2713, 3, 3853), (2749, 3, 3919), (2801, 3, 4933), (2819, 3, 61), (2837, 3, 859),
  (2851, 3, 5779), (2857, 3, 4621), (2927, 3, 1483), (2939, 3, 1321), (2971, 3, 97), (2999, 3, 613), (3001, 3, 73), (3019, 3, 367),
  (3037, 3, 643), (3089, 3, 1669), (3109, 3, 673), (3203, 3, 73), (3229, 3, 31), (3253, 3, 4051), (3257, 3, 1039), (3313, 3, 3931),
  (3319, 3, 2683), (3323, 3, 1753), (3347, 3, 421), (3359, 3, 97), (3373, 3, 1549), (3389, 3, 241), (3461, 3, 1489), (3467, 3, 13),
  (3527, 3, 97), (3539, 3, 4441), (3541, 3, 19), (3571, 3, 13), (3581, 3, 601), (3607, 3, 223), (3623, 3, 157), (3631, 3, 2347),
  (3673, 3, 1993), (3701, 3, 3433), (3739, 3, 2017), (3769, 3, 2287), (3779, 3, 2503), (3793, 3, 2251), (3877, 3, 5281), (3917, 3, 61),
  (4027, 3, 3373), (4073, 3, 61), (4111, 3, 3259), (4133, 3, 2833), (4219, 3, 4597), (4253, 3, 3361), (4271, 3, 199), (4283, 3, 31),
  (4289, 3, 823), (4327, 3, 6043), (4423, 3, 4603), (4457, 3, 541), (4481, 3, 709), (4523, 3, 1093), (4561, 3, 61), (4621, 3, 3583),
  (4637, 3, 487), (4643, 3, 223), (4651, 3, 421), (4657, 3, 13), (4691, 3, 2203), (4729, 3, 2683), (4783, 3, 601), (4793, 3, 5647),
  (4799, 3, 151), (4861, 3, 3793), (4903, 3, 31), (4909, 3, 19), (4909, 5, 1201), (4933, 3, 331), (4951, 3, 1429), (4969, 3, 613),
  (5051, 3, 1429), (5077, 3, 1609), (5099, 3, 127), (5101, 3, 73), (5261, 3, 3343), (5273, 3, 5851), (5279, 3, 4177), (5381, 3, 61),
  (5419, 3, 1009), (5437, 3, 4651), (5441, 3, 1753), (5479, 3, 199), (5483, 3, 73), (5527, 3, 241), (5581, 3, 1321), (5639, 3, 157),
  (5659, 3, 61), (5711, 3, 19), (5743, 3, 769), (5749, 3, 6373), (5779, 3, 409), (5791, 3, 769), (5801, 3, 673), (5807, 3, 457),
  (5821, 3, 157), (5827, 3, 2011), (5861, 3, 5521), (5869, 3, 2383), (6037, 3, 1861), (6067, 3, 73), (6079, 3, 2143), (6091, 3, 3373),
  (6113, 3, 6733), (6133, 3, 577), (6229, 3, 3217), (6269, 3, 73), (6277, 3, 229), (6287, 3, 1327), (6317, 3, 229), (6323, 3, 2203),
  (6353, 3, 631), (6421, 3, 2239), (6427, 3, 223), (6449, 3, 157), (6581, 3, 157), (6607, 3, 1741), (6637, 3, 5413), (6659, 3, 199),
  (6701, 3, 4813), (6703, 3, 2719), (6733, 3, 907), (6737, 3, 13)
]

def rTable : List (ℕ × ℕ) := [
  (3, 8085012258906442749707073137054894728381265511418129832080678090432432808538863567177874712983495037068698708857965561036221721034021390604637475490489799126844343436928036305057566821328765454412320980884745705118302017923755138950453943541334678341827096678413016818367552109850795726151563109718889076788636363661114199272808416981716054252261990037624251916403673714382884235462148243820940074160614924047260934437680269754905746277340282899106938301308689772050160832758668873294126708086265587875986090563372739650535762056893627800789017537315757606522292751210495570995471842602966891241756192361277662656076175573795607052766107599386987496190950030186491163940969016232664398515427259853758212308533801969320119439801049540405643995845499364657711553506031402122745956623871093297026074227616348972202026290091120119202702022098402539564241161521965336159432494601111645469063229990373976226812383270710755878580182094762504333683883355930576815865367916948795514521931815990062357471886064220913705578207490036167418711747305473694340475752713259102454181704384542594923558061140976295111507974557759983758544886161989903306910665801445849817088291378852188906036266161222459677240773450787014771438021264409337167654478506246159791444624891854829933980562977570231496395768036333109617153903820371450189322446829999331546878316792326588405152136574254939961736694994154048946162537582963755342055818057564368046578895696921),
  (5, 754907909235023324959724176666445263644390363587591664002770323979903395566528088281166400016004166949318126361250956418188129851456577937238254720576122435934776854041678222865714999570822640853607517731559098636317063424477975484256795525818567858580712992022636462169452402964357045614615637365558338329080386096515802670525811529977515514075282733605745970449926051260229203923795591060329622343186428308451844036186213951046234054995856836961496237699716359227931497272252636620853040663255497327369242006863222682827858832584525615916978952164637533309137096620698343264515875957670032115494519262883485213378052848578979872396930164598969234884949557156532405247118588687482911628370434418873893621591568785414309401805),
  (7, 7555598571790836595021686285654334199281400524914127602987457609582529104176633148213524984066360146130051494421558489797900782545587946467816876637699643470925092342695669536815506651579348877439458647791101109601026506192494061338324885999892903901743298132857876409700882044133129391500104148599740076804785370022387741872206859759638868663323827660364463611843663959249450618466845739526777662579807171716412268522276301487679232974910097555312396773055707713696356283),
  (11, 15206685177250506632353352636789325819347468248748040109602809120335439275288695122334496448724793759491412086104851525622181023816271821009463329299502901937299636407778099208327224381536450213353101058328999022603383030029421830394330966639742250678896181693778532269690737831722283861547287),
  (13, 11693292712961941647937042215814438499269969558216778026093535360965021619365142365885431291012242953261626390969614976881977478760885116662291996262696542125494367198832933821365735673657778329748006797494781573848639843),
  (17, 269672311780337230671658415226502013546811885610403433583101853297599345238446175282954901781595628971684732451269828475449304007840622428175483863241537326893096251287523949827794971077),
  (19, 136941236617145170875675664890905471850229309365463491690915434300944817109813810880817001630945669401337024636309845181533042305789),
  (23, 477354828663485593961620576033932854606386299538258130665369889199035762357271924596933405561727539980498618025940009055452311951769830809),
  (29, 25260805381094189671631952088168958953335416443645377322544524962260782642629426032511135997889),
  (31, 20097452297928467933667620860584616382560449465715708387926088427954953985693967702523002804709963),
  (37, 24423446577798419101081144945091491274224768832249695516488873525749184849743071),
  (41, 49817237585626724742762739023558594099754772237288127128719772361770456026159),
  (43, 20134132889167133482036664355501786836098106034439571565094981184331445047107),
  (47, 14304170663320723818924918281609900271190585780027931030988053672322409847),
  (53, 65881484162572946994754590134606551830699887151211867),
  (59, 2226060165280053223363264834160941723778380503237915390921331),
  (61, 29406540832818443832521307957086446096274275329967),
  (67, 505418810691496686357154047959152622751707262109663),
  (71, 59287196049801730824704052125634107),
  (73, 4034159007249809500288794867074539616712697963),
  (79, 37309155421395796467874978731089390758641041),
  (83, 153332107287727498253453562991903606337),
  (89, 904544099088078712059512668456500679),
  (97, 153979040323486558094805709712917),
  (101, 166142858825327709674875670189),
  (103, 40699086696330036681602216701),
  (107, 144771540944958040529397566051),
  (109, 458085069378918934811284057),
  (113, 706300894256871021914571385714519),
  (127, 47600776648147241960179),
  (131, 35993706853540484705731683919),
  (137, 672569134683622788219349322311),
  (139, 12602212016899469267),
  (149, 1780656602588933),
  (151, 659108067596664772172975271937),
  (157, 23106673405430863),
  (163, 10628039858934899),
  (167, 1957361743),
  (173, 13530891166872406116199),
  (179, 1416978773940241),
  (181, 18270028622342803021),
  (191, 19460849292192338039),
  (193, 33821506957253439883),
  (197, 3304431311),
  (199, 7565948813107453),
  (211, 2068089703),
  (223, 3994332961),
  (227, 7301556469),
  (229, 3172156319),
  (233, 425777769433),
  (239, 4205222182344067),
  (241, 19346128198004449),
  (251, 2864667818447),
  (257, 396551),
  (263, 2184772297),
  (269, 37907310019545331),
  (271, 16863971004678607),
  (277, 2547668589533),
  (281, 2699577099421),
  (283, 480817),
  (293, 6236137046504153),
  (307, 2085353681),
  (311, 13484128986541),
  (313, 2945928143),
  (331, 3483821009),
  (337, 37170043437937),
  (347, 12539093201119),
  (349, 1218359),
  (353, 1744879),
  (359, 258121),
  (367, 19609623378797),
  (373, 1246874471),
  (379, 1724071),
  (383, 1760651),
  (397, 6010262003),
  (401, 6193411717),
  (409, 13446043100227),
  (419, 2062491047),
  (421, 11943562447),
  (431, 1282865897),
  (433, 3899771633),
  (439, 1927649),
  (443, 6481081228157),
  (449, 10142546759),
  (461, 1275587),
  (463, 2572891),
  (467, 1309001),
  (479, 10555204243),
  (487, 4623372973),
  (491, 1896343637),
  (499, 996503),
  (503, 9167528609),
  (509, 2112546983),
  (523, 17172698201),
  (547, 2992637),
  (557, 8299161307),
  (571, 3260981),
  (577, 4613730659),
  (593, 2505148069),
  (599, 2871007),
  (601, 13030687877),
  (607, 2211301),
  (613, 3758303),
  (617, 3046129),
  (619, 1533263),
  (631, 3982241),
  (641, 3163784341),
  (653, 3344752849),
  (659, 4583402333),
  (661, 2622187),
  (673, 1812389),
  (677, 3667309),
  (683, 3827076439),
  (709, 2011433),
  (719, 1034641),
  (727, 9227060009),
  (739, 2185223),
  (743, 1104841),
  (751, 3384757),
  (761, 32230092042389),
  (773, 3585947),
  (787, 3717001),
  (797, 3812051),
  (809, 8478147683),
  (821, 5393149),
  (853, 14902888391),
  (863, 4469477),
  (883, 3119639),
  (887, 4721501),
  (907, 4936801),
  (911, 1660753),
  (919, 3379163),
  (937, 5268751),
  (941, 5313827),
  (947, 5381801),
  (953, 1817371),
  (971, 5658017),
  (997, 3977033),
  (1013, 12482320729),
  (1019, 2077741),
  (1031, 2126953),
  (1033, 26465942411),
  (1039, 4319123),
  (1049, 2201851),
  (1061, 6755387),
  (1063, 28839069881),
  (1087, 4727363),
  (1091, 7142777),
  (1093, 4779689),
  (1103, 16112770699),
  (1117, 7487251),
  (1123, 5045639),
  (1129, 5099693),
  (1223, 2992681),
  (1229, 3022111),
  (1289, 3324331),
  (1297, 6730133),
  (1327, 7045043),
  (1409, 3971971),
  (1423, 8101139),
  (1429, 8169593),
  (1439, 4142881),
  (1451, 4212253),
  (1453, 8446289),
  (1481, 4388203),
  (1499, 4495501),
  (1511, 4567753),
  (1543, 9524939),
  (1549, 9599153),
  (1559, 4862521),
  (1567, 9823523),
  (1579, 9974543),
  (1583, 5013361),
  (1597, 10203233),
  (1601, 5128003),
  (1663, 11063939),
  (1733, 6008311),
  (1811, 6561253),
  (1889, 7138531),
  (1901, 7229503),
  (1931, 7459453),
  (1973, 7787431),
  (2003, 8026021),
  (2039, 8317081),
  (2063, 8514001),
  (2069, 8563591),
  (2129, 9067411),
  (2141, 9169903),
  (2273, 10335331),
  (2339, 10944181),
  (2351, 11056753),
  (2393, 11455291),
  (2399, 11512801),
  (2459, 12095821),
  (2543, 12936241),
  (2549, 12997351),
  (2693, 14507191),
  (2699, 14571901),
  (2741, 15028903),
  (2753, 15160771),
  (2819, 15896341),
  (2903, 16857721),
  (2939, 17278381),
  (2963, 17561701),
  (2969, 17632891),
  (3023, 18280081),
  (3299, 21770101),
  (3329, 22167811),
  (3359, 22569121)
]

def checkEntry (p : ℕ) (e : ℕ × ℕ) : Bool :=
  let r := e.1
  let Mr := e.2
  match (p ^ r - 1) / (p - 1) with
  | 0 => false
  | n1 + 1 =>
    let n := n1 + 1
    match strip Mr 5 n with
    | 0 => false
    | 1 => smoothWits.any (fun w => w.1 == p && w.2.1 == r)
    | m2 + 2 => Nat.gcd (m2 + 2) Mr == 1

def checkP (p : ℕ) : Bool :=
  rTable.all (checkEntry p)

def c0 : List ℕ := [3, 139, 317, 521, 733, 953, 1181, 1429, 1627, 1889, 2137, 2383, 2663, 2887, 3181, 3449, 3677, 3931, 4219, 4493, 4783, 5023, 5333, 5591, 5857, 6151, 6397, 6709]
def c1 : List ℕ := [5, 149, 331, 523, 739, 967, 1187, 1433, 1637, 1901, 2141, 2389, 2671, 2897, 3187, 3457, 3691, 3943, 4229, 4507, 4787, 5039, 5347, 5623, 5861, 6163, 6421, 6719]
def c2 : List ℕ := [7, 151, 337, 541, 743, 971, 1193, 1439, 1657, 1907, 2143, 2393, 2677, 2903, 3191, 3461, 3697, 3947, 4231, 4513, 4789, 5051, 5351, 5639, 5867, 6173, 6427, 6733]
def c3 : List ℕ := [11, 157, 347, 547, 751, 977, 1201, 1447, 1663, 1913, 2153, 2399, 2683, 2909, 3203, 3463, 3701, 3967, 4241, 4517, 4793, 5059, 5381, 5641, 5869, 6197, 6449, 6737]
def c4 : List ℕ := [13, 163, 349, 557, 757, 983, 1213, 1451, 1667, 1931, 2161, 2411, 2687, 2917, 3209, 3467, 3709, 3989, 4243, 4519, 4799, 5077, 5387, 5647, 5879, 6199, 6451]
def c5 : List ℕ := [17, 167, 353, 563, 761, 991, 1217, 1453, 1669, 1933, 2179, 2417, 2689, 2927, 3217, 3469, 3719, 4001, 4253, 4523, 4801, 5081, 5393, 5651, 5881, 6203, 6469]
def c6 : List ℕ := [19, 173, 359, 569, 769, 997, 1223, 1459, 1693, 1949, 2203, 2423, 2693, 2939, 3221, 3491, 3727, 4003, 4259, 4547, 4813, 5087, 5399, 5653, 5897, 6211, 6473]
def c7 : List ℕ := [23, 179, 367, 571, 773, 1009, 1229, 1471, 1697, 1951, 2207, 2437, 2699, 2953, 3229, 3499, 3733, 4007, 4261, 4549, 4817, 5099, 5407, 5657, 5903, 6217, 6481]
def c8 : List ℕ := [29, 181, 373, 577, 787, 1013, 1231, 1481, 1699, 1973, 2213, 2441, 2707, 2957, 3251, 3511, 3739, 4013, 4271, 4561, 4831, 5101, 5413, 5659, 5923, 6221, 6491]
def c9 : List ℕ := [31, 191, 379, 587, 797, 1019, 1237, 1483, 1709, 1979, 2221, 2447, 2711, 2963, 3253, 3517, 3761, 4019, 4273, 4567, 4861, 5107, 5417, 5669, 5927, 6229, 6521]
def c10 : List ℕ := [37, 193, 383, 593, 809, 1021, 1249, 1487, 1721, 1987, 2237, 2459, 2713, 2969, 3257, 3527, 3767, 4021, 4283, 4583, 4871, 5113, 5419, 5683, 5939, 6247, 6529]
def c11 : List ℕ := [41, 197, 389, 599, 811, 1031, 1259, 1489, 1723, 1993, 2239, 2467, 2719, 2971, 3259, 3529, 3769, 4027, 4289, 4591, 4877, 5119, 5431, 5689, 5953, 6257, 6547]
def c12 : List ℕ := [43, 199, 397, 601, 821, 1033, 1277, 1493, 1733, 1997, 2243, 2473, 2729, 2999, 3271, 3533, 3779, 4049, 4297, 4597, 4889, 5147, 5437, 5693, 5981, 6263, 6551]
def c13 : List ℕ := [47, 211, 401, 607, 823, 1039, 1279, 1499, 1741, 1999, 2251, 2477, 2731, 3001, 3299, 3539, 3793, 4051, 4327, 4603, 4903, 5153, 5441, 5701, 5987, 6269, 6553]
def c14 : List ℕ := [53, 223, 409, 613, 827, 1049, 1283, 1511, 1747, 2003, 2267, 2503, 2741, 3011, 3301, 3541, 3797, 4057, 4337, 4621, 4909, 5167, 5443, 5711, 6007, 6271, 6563]
def c15 : List ℕ := [59, 227, 419, 617, 829, 1051, 1289, 1523, 1753, 2011, 2269, 2521, 2749, 3019, 3307, 3547, 3803, 4073, 4339, 4637, 4919, 5171, 5449, 5717, 6011, 6277, 6569]
def c16 : List ℕ := [61, 229, 421, 619, 839, 1061, 1291, 1531, 1759, 2017, 2273, 2531, 2753, 3023, 3313, 3557, 3821, 4079, 4349, 4639, 4931, 5179, 5471, 5737, 6029, 6287, 6571]
def c17 : List ℕ := [67, 233, 431, 631, 853, 1063, 1297, 1543, 1777, 2027, 2281, 2539, 2767, 3037, 3319, 3559, 3823, 4091, 4357, 4643, 4933, 5189, 5477, 5741, 6037, 6299, 6577]
def c18 : List ℕ := [71, 239, 433, 641, 857, 1069, 1301, 1549, 1783, 2029, 2287, 2543, 2777, 3041, 3323, 3571, 3833, 4093, 4363, 4649, 4937, 5197, 5479, 5743, 6043, 6301, 6581]
def c19 : List ℕ := [73, 241, 439, 643, 859, 1087, 1303, 1553, 1787, 2039, 2293, 2549, 2789, 3049, 3329, 3581, 3847, 4099, 4373, 4651, 4943, 5209, 5483, 5749, 6047, 6311, 6599]
def c20 : List ℕ := [79, 251, 443, 647, 863, 1091, 1307, 1559, 1789, 2053, 2297, 2551, 2791, 3061, 3331, 3583, 3851, 4111, 4391, 4657, 4951, 5227, 5501, 5779, 6053, 6317, 6607]
def c21 : List ℕ := [83, 257, 449, 653, 877, 1093, 1319, 1567, 1801, 2063, 2309, 2557, 2797, 3067, 3343, 3593, 3853, 4127, 4397, 4663, 4957, 5231, 5503, 5783, 6067, 6323, 6619]
def c22 : List ℕ := [89, 263, 457, 659, 881, 1097, 1321, 1571, 1811, 2069, 2311, 2579, 2801, 3079, 3347, 3607, 3863, 4129, 4409, 4673, 4967, 5233, 5507, 5791, 6073, 6329, 6637]
def c23 : List ℕ := [97, 269, 461, 661, 883, 1103, 1327, 1579, 1823, 2081, 2333, 2591, 2803, 3083, 3359, 3613, 3877, 4133, 4421, 4679, 4969, 5237, 5519, 5801, 6079, 6337, 6653]
def c24 : List ℕ := [101, 271, 463, 673, 887, 1109, 1361, 1583, 1831, 2083, 2339, 2593, 2819, 3089, 3361, 3617, 3881, 4139, 4423, 4691, 4973, 5261, 5521, 5807, 6089, 6343, 6659]
def c25 : List ℕ := [103, 277, 467, 677, 907, 1117, 1367, 1597, 1847, 2087, 2341, 2609, 2833, 3109, 3371, 3623, 3889, 4153, 4441, 4703, 4987, 5273, 5527, 5813, 6091, 6353, 6661]
def c26 : List ℕ := [107, 281, 479, 683, 911, 1123, 1373, 1601, 1861, 2089, 2347, 2617, 2837, 3119, 3373, 3631, 3907, 4157, 4447, 4721, 4993, 5279, 5531, 5821, 6101, 6359, 6673]
def c27 : List ℕ := [109, 283, 487, 691, 919, 1129, 1381, 1607, 1867, 2099, 2351, 2621, 2843, 3121, 3389, 3637, 3911, 4159, 4451, 4723, 4999, 5281, 5557, 5827, 6113, 6361, 6679]
def c28 : List ℕ := [113, 293, 491, 701, 929, 1151, 1399, 1609, 1871, 2111, 2357, 2633, 2851, 3137, 3391, 3643, 3917, 4177, 4457, 4729, 5003, 5297, 5563, 5839, 6121, 6367, 6689]
def c29 : List ℕ := [127, 307, 499, 709, 937, 1153, 1409, 1613, 1873, 2113, 2371, 2647, 2857, 3163, 3407, 3659, 3919, 4201, 4463, 4733, 5009, 5303, 5569, 5843, 6131, 6373, 6691]
def c30 : List ℕ := [131, 311, 503, 719, 941, 1163, 1423, 1619, 1877, 2129, 2377, 2657, 2861, 3167, 3413, 3671, 3923, 4211, 4481, 4751, 5011, 5309, 5573, 5849, 6133, 6379, 6701]
def c31 : List ℕ := [137, 313, 509, 727, 947, 1171, 1427, 1621, 1879, 2131, 2381, 2659, 2879, 3169, 3433, 3673, 3929, 4217, 4483, 4759, 5021, 5323, 5581, 5851, 6143, 6389, 6703]

def allP : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31

theorem chk0 : c0.all checkP = true := by decide +kernel
theorem chk1 : c1.all checkP = true := by decide +kernel
theorem chk2 : c2.all checkP = true := by decide +kernel
theorem chk3 : c3.all checkP = true := by decide +kernel
theorem chk4 : c4.all checkP = true := by decide +kernel
theorem chk5 : c5.all checkP = true := by decide +kernel
theorem chk6 : c6.all checkP = true := by decide +kernel
theorem chk7 : c7.all checkP = true := by decide +kernel
theorem chk8 : c8.all checkP = true := by decide +kernel
theorem chk9 : c9.all checkP = true := by decide +kernel
theorem chk10 : c10.all checkP = true := by decide +kernel
theorem chk11 : c11.all checkP = true := by decide +kernel
theorem chk12 : c12.all checkP = true := by decide +kernel
theorem chk13 : c13.all checkP = true := by decide +kernel
theorem chk14 : c14.all checkP = true := by decide +kernel
theorem chk15 : c15.all checkP = true := by decide +kernel
theorem chk16 : c16.all checkP = true := by decide +kernel
theorem chk17 : c17.all checkP = true := by decide +kernel
theorem chk18 : c18.all checkP = true := by decide +kernel
theorem chk19 : c19.all checkP = true := by decide +kernel
theorem chk20 : c20.all checkP = true := by decide +kernel
theorem chk21 : c21.all checkP = true := by decide +kernel
theorem chk22 : c22.all checkP = true := by decide +kernel
theorem chk23 : c23.all checkP = true := by decide +kernel
theorem chk24 : c24.all checkP = true := by decide +kernel
theorem chk25 : c25.all checkP = true := by decide +kernel
theorem chk26 : c26.all checkP = true := by decide +kernel
theorem chk27 : c27.all checkP = true := by decide +kernel
theorem chk28 : c28.all checkP = true := by decide +kernel
theorem chk29 : c29.all checkP = true := by decide +kernel
theorem chk30 : c30.all checkP = true := by decide +kernel
theorem chk31 : c31.all checkP = true := by decide +kernel

lemma all_app {α : Type} {f : α → Bool} {a b : List α}
    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem chk_allP : allP.all checkP = true := by
  unfold allP
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31)

theorem chk_completeP :
    ((List.range 6751).all fun p => !isPrimeTrial p || decide (p < 3) || allP.contains p) = true := by
  decide +kernel

theorem chk_wits :
    smoothWits.all (fun w =>
      decide (w.2.2 ≤ 6750) && isPrimeTrial w.2.2 &&
      decide (levelOf w.2.2 < levelOf w.1) &&
      ((w.1 ^ w.2.1 - 1) / (w.1 - 1)) % w.2.2 == 0) = true := by
  decide +kernel

def noModPrime (r : ℕ) : Bool :=
  (List.range (6750 / (2 * r) + 1)).all (fun k =>
    let q := 2 * r * k + 1
    !decide (0 < k) || !decide (q ≤ 6750) || !isPrimeTrial q)

def checkREntry (r M : ℕ) : Bool :=
  M % r == 0 &&
  (List.range (6750 / (2 * r) + 1)).all (fun k =>
    let q := 2 * r * k + 1
    !decide (0 < k) || !decide (q ≤ 6750) || !isPrimeTrial q || M % q == 0)

theorem chk_rTable :
    ((List.range (6750 / 2 + 1)).all fun r =>
      !decide (2 < r) || !decide (2 * r < 6750) || !isPrimeTrial r ||
      noModPrime r || rTable.any (fun e => e.1 == r && checkREntry r e.2)) = true := by
  decide +kernel

lemma geom_sum_mul_sub {p r : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range r, p ^ i) * (p - 1) = p ^ r - 1 := by
  rw [Nat.geomSum_eq hp]
  have hdvd : p - 1 ∣ p ^ r - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 r
  exact Nat.div_mul_cancel hdvd

lemma geom_sum_odd {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : r.Prime) (hr2 : 2 < r) :
    Odd (∑ i ∈ Finset.range r, p ^ i) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  rw [Nat.odd_iff]
  have hmod : (∑ i ∈ Finset.range r, p ^ i) % 2 = (∑ _i ∈ Finset.range r, 1) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : p ^ i % 2 = 1 := Nat.odd_iff.mp (hp_odd.pow)
    simp [hi]
  rw [hmod]
  simpa [Finset.sum_const, Finset.card_range] using Nat.odd_iff.mp hr_odd

lemma pow_pred_lt_geom_sum {p r : ℕ} (hr2 : 2 < r) :
    p ^ (r - 1) < ∑ i ∈ Finset.range r, p ^ i := by
  have hsub : ({0, r - 1} : Finset ℕ) ⊆ Finset.range r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ r - 1), pow_zero] at hle
  omega

lemma lt_pow_pred {p r : ℕ} (hp2 : 2 < p) (hr2 : 2 < r) : r < p ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  have hk : ∀ m : ℕ, m + 3 < p ^ (m + 2) := by
    intro m
    induction m with
    | zero =>
      have : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at this ⊢; omega
    | succ m ih =>
      have h1 : (m + 3) + 1 ≤ 3 * (m + 3) := by omega
      have h2 : 3 * (m + 3) < 3 * p ^ (m + 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      have h3 : 3 * p ^ (m + 2) ≤ p * p ^ (m + 2) := Nat.mul_le_mul_right _ (by omega)
      have h4 : p * p ^ (m + 2) = p ^ (m + 1 + 2) := (pow_succ' p (m + 2)).symm
      omega
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub]
  exact hk k

lemma dvd_sub_one_of_r_dvd_geom_sum {p r : ℕ} (hp2 : 2 < p) (hr : r.Prime)
    (h : r ∣ ∑ i ∈ Finset.range r, p ^ i) : r ∣ p - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hpr : r ∣ p ^ r - 1 := by
    rw [← geom_sum_mul_sub (by omega : 2 ≤ p)]
    exact dvd_mul_of_dvd_left h _
  have h1 : (p : ZMod r) ^ r = 1 := by
    have hmod : p ^ r ≡ 1 [MOD r] := (Nat.modEq_iff_dvd' (Nat.one_le_pow r p (by omega))).mpr hpr |>.symm
    have hcast : ((p ^ r : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  rw [ZMod.pow_card] at h1
  have hmod : p ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff p 1 r).mp (by simpa using h1)
  exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm

lemma pow_mod_sq_of_dvd {p r k : ℕ} (hp : p = 1 + r * k) (i : ℕ) :
    p ^ i ≡ 1 + i * r * k [MOD r ^ 2] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [pow_succ]
    have hmul : p ^ i * p ≡ (1 + i * r * k) * (1 + r * k) [MOD r ^ 2] := by
      have h1 : p ^ i * p ≡ (1 + i * r * k) * p [MOD r ^ 2] := ih.mul_right p
      calc p ^ i * p ≡ (1 + i * r * k) * p [MOD r ^ 2] := h1
        _ = (1 + i * r * k) * (1 + r * k) := by rw [hp]
    have hexp : (1 + i * r * k) * (1 + r * k) = 1 + (i + 1) * r * k + i * k ^ 2 * r ^ 2 := by ring
    rw [hexp] at hmul
    have hdrop : 1 + (i + 1) * r * k + i * k ^ 2 * r ^ 2 ≡ 1 + (i + 1) * r * k [MOD r ^ 2] := by
      simp [Nat.ModEq, Nat.add_mod]
    exact hmul.trans hdrop

lemma not_r_sq_dvd_geom_sum {p r : ℕ} (hp2 : 2 < p) (hr : r.Prime) (hr2 : 2 < r) :
    ¬ r ^ 2 ∣ ∑ i ∈ Finset.range r, p ^ i := by
  intro hsq
  have hr_dvd : r ∣ ∑ i ∈ Finset.range r, p ^ i := dvd_trans (dvd_pow_self r (by omega : 2 ≠ 0)) hsq
  have hdvd_p : r ∣ p - 1 := dvd_sub_one_of_r_dvd_geom_sum hp2 hr hr_dvd
  obtain ⟨k, hk⟩ := hdvd_p
  have hp_eq : p = 1 + r * k := by omega
  have hsum_mod : (∑ i ∈ Finset.range r, p ^ i) % r ^ 2 =
      (∑ i ∈ Finset.range r, (1 + i * r * k)) % r ^ 2 := by
    calc (∑ i ∈ Finset.range r, p ^ i) % r ^ 2
        = (∑ i ∈ Finset.range r, p ^ i % r ^ 2) % r ^ 2 := Finset.sum_nat_mod _ _ _
      _ = (∑ i ∈ Finset.range r, (1 + i * r * k) % r ^ 2) % r ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => pow_mod_sq_of_dvd hp_eq i
      _ = (∑ i ∈ Finset.range r, (1 + i * r * k)) % r ^ 2 := (Finset.sum_nat_mod _ _ _).symm
  have hsplit : ∑ i ∈ Finset.range r, (1 + i * r * k) =
      r + (∑ i ∈ Finset.range r, i) * r * k := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
  have hodd_r : Odd r := hr.odd_of_ne_two (by omega)
  have h2_dvd : 2 ∣ r - 1 := by
    obtain ⟨t, ht⟩ := hodd_r
    exact ⟨t, by omega⟩
  have htri : r ∣ ∑ i ∈ Finset.range r, i := by
    have h2s := Finset.sum_range_id_mul_two r
    obtain ⟨t, ht⟩ := h2_dvd
    refine ⟨t, ?_⟩
    have : 2 * (∑ i ∈ Finset.range r, i) = 2 * (r * t) := by
      calc 2 * (∑ i ∈ Finset.range r, i) = (∑ i ∈ Finset.range r, i) * 2 := mul_comm _ _
        _ = r * (r - 1) := h2s
        _ = r * (2 * t) := by rw [ht]
        _ = 2 * (r * t) := by ring
    omega
  obtain ⟨u, hu⟩ := htri
  have hmod2 : (r + (∑ i ∈ Finset.range r, i) * r * k) % r ^ 2 = r % r ^ 2 := by
    rw [hu, show r + r * u * r * k = r + (u * k) * r ^ 2 by ring, Nat.add_mul_mod_self_right]
  have hzero : (∑ i ∈ Finset.range r, p ^ i) % r ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hsq
  rw [hsum_mod, hsplit, hmod2] at hzero
  have hr_lt : r < r ^ 2 := by nlinarith
  rw [Nat.mod_eq_of_lt hr_lt] at hzero
  omega

lemma two_mul_dvd_sub_one_of_prime_dvd_geom_sum {p r q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) (hq : q.Prime) (hqd : q ∣ ∑ i ∈ Finset.range r, p ^ i)
    (hqne : q ≠ r) : 2 * r ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hodd := geom_sum_odd hp hp2 hr hr2
    rw [Nat.odd_iff] at hodd
    have := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hq_gt2 : 2 < q := by have := hq.two_le; omega
  have hq_ndvd_p1 : ¬ q ∣ p - 1 := by
    intro hd
    have hmod : p ≡ 1 [MOD q] := (Nat.modEq_iff_dvd' (by omega)).mpr hd |>.symm
    have hsum : (∑ i ∈ Finset.range r, p ^ i) % q = (∑ _i ∈ Finset.range r, 1) % q := by
      calc (∑ i ∈ Finset.range r, p ^ i) % q
          = (∑ i ∈ Finset.range r, p ^ i % q) % q := Finset.sum_nat_mod _ _ _
        _ = (∑ _i ∈ Finset.range r, 1 % q) % q := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : p ^ i ≡ 1 [MOD q] := by simpa using hmod.pow i
            exact hi
        _ = (∑ _i ∈ Finset.range r, 1) % q := (Finset.sum_nat_mod _ _ _).symm
    have h0 := Nat.mod_eq_zero_of_dvd hqd
    rw [hsum] at h0
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h0
    have hqr : q ∣ r := Nat.dvd_of_mod_eq_zero h0
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)
  have hq_dvd_pr : q ∣ p ^ r - 1 := by
    rw [← geom_sum_mul_sub (by omega : 2 ≤ p)]
    exact dvd_mul_of_dvd_left hqd _
  have : Fact q.Prime := ⟨hq⟩
  have hz_pr : (p : ZMod q) ^ r = 1 := by
    have hmod : p ^ r ≡ 1 [MOD q] := (Nat.modEq_iff_dvd' (Nat.one_le_pow r p (by omega))).mpr hq_dvd_pr |>.symm
    have hcast : ((p ^ r : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have hz_ne1 : (p : ZMod q) ≠ 1 := by
    intro heq
    have hmod : p ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using heq)
    exact hq_ndvd_p1 ((Nat.modEq_iff_dvd' (by omega)).mp hmod.symm)
  have hz_ne0 : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : r ≠ 0)] at hz_pr
    exact zero_ne_one hz_pr
  have hord_dvd : orderOf (p : ZMod q) ∣ r := orderOf_dvd_of_pow_eq_one hz_pr
  have hord_ne1 : orderOf (p : ZMod q) ≠ 1 := fun h1 => hz_ne1 (orderOf_eq_one_iff.mp h1)
  have hord_eq : orderOf (p : ZMod q) = r := by
    rcases hr.eq_one_or_self_of_dvd _ hord_dvd with h1 | hself
    · exact absurd h1 hord_ne1
    · exact hself
  have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne0
  have hr_dvd_q1 : r ∣ q - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h2_dvd_q1 : 2 ∣ q - 1 := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
    exact ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 r := (Nat.coprime_two_left).mpr (hr.odd_of_ne_two (by omega))
  exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd_q1 hr_dvd_q1

lemma exists_prime_dvd_geom_sum_ne_r {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ ∑ i ∈ Finset.range r, p ^ i ∧ 2 * r ∣ q - 1 := by
  set N := ∑ i ∈ Finset.range r, p ^ i
  have hN_gt_r : r < N := lt_trans (lt_pow_pred hp2 hr2) (pow_pred_lt_geom_sum hr2)
  have hnot_sq : ¬ r ^ 2 ∣ N := not_r_sq_dvd_geom_sum hp2 hr hr2
  set M' := if r ∣ N then N / r else N
  have hM_dvd : M' ∣ N := by
    dsimp [M']
    split_ifs with h
    · exact Nat.div_dvd_of_dvd h
    · exact dvd_refl N
  have hM_gt1 : 1 < M' := by
    dsimp [M']
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hk1 : 1 < k := by nlinarith
      rw [hk, Nat.mul_div_cancel_left k hr.pos]
      exact hk1
    · omega
  have hM_nr : ¬ r ∣ M' := by
    dsimp [M']
    split_ifs with h
    · intro hrM
      obtain ⟨k, hk⟩ := h
      rw [hk, Nat.mul_div_cancel_left k hr.pos] at hrM
      obtain ⟨m, hm⟩ := hrM
      apply hnot_sq
      exact ⟨m, by rw [hk, hm]; ring⟩
    · exact h
  set q := M'.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqM : q ∣ M' := Nat.minFac_dvd M'
  have hqN : q ∣ N := dvd_trans hqM hM_dvd
  have hqne : q ≠ r := fun heq => hM_nr (heq ▸ hqM)
  exact ⟨q, hq, hqN, two_mul_dvd_sub_one_of_prime_dvd_geom_sum hp hp2 hr hr2 hq hqN hqne⟩

lemma mem_allP {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpB : p ≤ 6750) : p ∈ allP := by
  have h := chk_completeP
  rw [List.all_eq_true] at h
  have h' := h p (List.mem_range.mpr (by omega))
  have ht : isPrimeTrial p = true := (isPrimeTrial_iff hpB).mpr hp
  simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h'
  rcases h' with hlt | hmem
  · omega
  · exact hmem

lemma noModPrime_gt {r q : ℕ} (hno : noModPrime r = true) (hq : q.Prime)
    (h2r : 2 * r ∣ q - 1) : 6750 < q := by
  by_contra hle
  have hqB : q ≤ 6750 := by omega
  obtain ⟨k, hk⟩ := h2r
  have hq2 := hq.two_le
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hq_eq : q = 2 * r * k + 1 := by omega
  have hr_pos : 0 < 2 * r := by
    by_contra h0
    have : 2 * r = 0 := by omega
    rw [this, zero_mul] at hk
    omega
  have hk_lt : k < 6750 / (2 * r) + 1 := by
    have : k ≤ 6750 / (2 * r) := (Nat.le_div_iff_mul_le hr_pos).mpr (by nlinarith)
    omega
  unfold noModPrime at hno
  rw [List.all_eq_true] at hno
  have hc := hno k (List.mem_range.mpr hk_lt)
  rw [← hq_eq] at hc
  have hqt : isPrimeTrial q = true := (isPrimeTrial_iff hqB).mpr hq
  simp only [hk_pos, hqB, hqt, decide_true, Bool.not_true, Bool.false_or] at hc
  cases hc

lemma checkREntry_dvd {r M q : ℕ} (hchk : checkREntry r M = true)
    (hq : q.Prime) (hqB : q ≤ 6750) (h2r : 2 * r ∣ q - 1) : q ∣ M := by
  obtain ⟨k, hk⟩ := h2r
  have hq2 := hq.two_le
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hq_eq : q = 2 * r * k + 1 := by omega
  have hr_pos : 0 < 2 * r := by
    by_contra h0
    have : 2 * r = 0 := by omega
    rw [this, zero_mul] at hk
    omega
  have hk_lt : k < 6750 / (2 * r) + 1 := by
    have : k ≤ 6750 / (2 * r) := (Nat.le_div_iff_mul_le hr_pos).mpr (by nlinarith)
    omega
  unfold checkREntry at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  have hc := hchk.2 k hk_lt
  rw [← hq_eq] at hc
  have hqt : isPrimeTrial q = true := (isPrimeTrial_iff hqB).mpr hq
  simp only [hk_pos, hqB, hqt, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  exact Nat.dvd_of_mod_eq_zero hc

lemma checkREntry_r_dvd {r M : ℕ} (hchk : checkREntry r M = true) : r ∣ M := by
  unfold checkREntry at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  exact Nat.dvd_of_mod_eq_zero hchk.1

lemma pair_witness {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpB : p ≤ 6750)
    (hr : r.Prime) (hr2 : 2 < r) (h2r : 2 * r < 6750) :
    ∃ q : ℕ, q.Prime ∧ q ∣ ∑ i ∈ Finset.range r, p ^ i ∧ (6750 < q ∨ levelOf q < levelOf p) := by
  have hrt := chk_rTable
  rw [List.all_eq_true] at hrt
  have hr' := hrt r (List.mem_range.mpr (by omega))
  have hrtrial : isPrimeTrial r = true := (isPrimeTrial_iff (by omega)).mpr hr
  simp only [hr2, h2r, hrtrial, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hr'
  rcases hr' with hno | ⟨e, he_mem, her, hchk⟩
  · obtain ⟨q, hqP, hqN, h2rq⟩ := exists_prime_dvd_geom_sum_ne_r hp hp2 hr hr2
    exact ⟨q, hqP, hqN, Or.inl (noModPrime_gt hno hqP h2rq)⟩
  · have hp_mem : p ∈ allP := mem_allP hp hp2 hpB
    have hok : checkEntry p e = true := by
      have h1 := chk_allP
      rw [List.all_eq_true] at h1
      have h2 := h1 p hp_mem
      unfold checkP at h2
      rw [List.all_eq_true] at h2
      exact h2 e he_mem
    unfold checkEntry at hok
    dsimp only at hok
    rw [her] at hok
    set N := ∑ i ∈ Finset.range r, p ^ i
    have hN_eq : (p ^ r - 1) / (p - 1) = N := (Nat.geomSum_eq hp.two_le r).symm
    rw [hN_eq] at hok
    cases hN : N with
    | zero => rw [hN] at hok; simp at hok
    | succ n1 =>
      rw [hN] at hok
      dsimp only at hok
      cases hm : strip e.2 5 (n1 + 1) with
      | zero => rw [hm] at hok; simp at hok
      | succ m1 =>
        cases m1 with
        | zero =>
          rw [hm] at hok
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨w, hw_mem, hwp, hwr⟩ := hok
          have hw := chk_wits
          rw [List.all_eq_true] at hw
          have hw' := hw w hw_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw'
          obtain ⟨⟨⟨hqB, hqt⟩, hlv⟩, hmod⟩ := hw'
          have hqP : w.2.2.Prime := (isPrimeTrial_iff hqB).mp hqt
          rw [hwp, hwr, hN_eq, hN] at hmod
          rw [hwp] at hlv
          exact ⟨w.2.2, hqP, Nat.dvd_of_mod_eq_zero hmod, Or.inr hlv⟩
        | succ m2 =>
          rw [hm] at hok
          simp only [beq_iff_eq] at hok
          set m := m2 + 2
          have hm_dvd : m ∣ n1 + 1 := by
            rw [← hm]
            exact strip_dvd e.2 5 (n1 + 1)
          set q := m.minFac
          have hqP : q.Prime := Nat.minFac_prime (by omega)
          have hqm : q ∣ m := Nat.minFac_dvd m
          have hqN : q ∣ n1 + 1 := dvd_trans hqm hm_dvd
          refine ⟨q, hqP, hqN, Or.inl ?_⟩
          by_contra hle
          have hqB : q ≤ 6750 := by omega
          have hqM : q ∣ e.2 := by
            by_cases hqr : q = r
            · rw [hqr]; exact checkREntry_r_dvd hchk
            · have hqN' : q ∣ ∑ i ∈ Finset.range r, p ^ i := by
                change q ∣ N; rw [hN]; exact hqN
              have h2rq := two_mul_dvd_sub_one_of_prime_dvd_geom_sum hp hp2 hr hr2 hqP hqN' hqr
              exact checkREntry_dvd hchk hqP hqB h2rq
          have h1 : q ∣ Nat.gcd m e.2 := Nat.dvd_gcd hqm hqM
          rw [hok] at h1
          exact hqP.one_lt.ne' (Nat.dvd_one.mp h1)

theorem finite_range :
    ∀ P : ℕ, P ≤ 6750 → ∀ S : Finset ℕ, S.Nonempty →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
      ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
        ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p ^ i) ∧ (P < q ∨ q ∉ S) := by
  intro P hPB S hS hSp
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image levelOf hS
  obtain ⟨hp, hp2, hpP⟩ := hSp p hpS
  refine ⟨p, hpS, fun r hr hr2 hrP => ?_⟩
  by_cases h2r : 2 * r < 6750
  · obtain ⟨q, hqP, hqN, hcase⟩ := pair_witness hp hp2 (by omega) hr hr2 h2r
    refine ⟨q, hqP, hqN, ?_⟩
    rcases hcase with hgt | hlv
    · exact Or.inl (by omega)
    · right
      intro hqS
      have := hmin q hqS
      omega
  · obtain ⟨q, hqP, hqN, h2rq⟩ := exists_prime_dvd_geom_sum_ne_r hp hp2 hr hr2
    have hq2 := hqP.two_le
    have hle : 2 * r ≤ q - 1 := Nat.le_of_dvd (by omega) h2rq
    exact ⟨q, hqP, hqN, Or.inl (by omega)⟩

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  fun P _ hPB _ => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.finite_range P hPB
