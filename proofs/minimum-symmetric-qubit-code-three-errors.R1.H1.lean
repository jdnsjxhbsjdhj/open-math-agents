import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Existence of a 37-Qubit Permutation-Invariant 3-Error-Correcting Code

Proves `OMA.R_minimum_symmetric_qubit_code_three_errors_R1.H1`: there exists an admissible
permutation-invariant 37-qubit code correcting three arbitrary single-qubit errors.

We use a real bit-flip-symmetric ansatz supported on even Hamming weights for `|0_L⟩` and odd
Hamming weights for `|1_L⟩`:
- `c 0 x = a (weight x)` with `a (2k) = y k / 2^(ek k)`, `a (2k + 1) = 0`,
- `c 1 x = c 0 (!x) = a (37 - weight x)`.

Four exact Pauli symmetries (`X⊗X + Y⊗Y + Z⊗Z = I⊗I` on symmetric states, bit-flip `x ↦ !x`,
Hermiticity + reality, and Hamming-weight parity) reduce the Knill–Laflamme conditions for all
`pauliWeight P ≤ 6` to a square `19 × 19` quadratic system `F y = 0` (18 Knill–Laflamme equations
plus 1 normalization equation). An exact pure-integer Banach contraction certificate on the
`ℓ^∞` closed ball `Metric.closedBall y0 (2^(-20))` in `Fin 19 → ℝ` proves existence of an exact
real root `y*`, and a combinatorial powerset decomposition identifies `F y* = 0` with the
vanishing of all 18 reduced Pauli matrix elements and normalization.
-/

namespace Qubit37Code

open OMA.S_minimum_symmetric_qubit_code_three_errors

/-! ### Part 1: Precomputed Pascal table and exact integer certificate data -/

private def pascalTable : Array (Array ℕ) :=
#[
  #[1],
  #[1, 1],
  #[1, 2, 1],
  #[1, 3, 3, 1],
  #[1, 4, 6, 4, 1],
  #[1, 5, 10, 10, 5, 1],
  #[1, 6, 15, 20, 15, 6, 1],
  #[1, 7, 21, 35, 35, 21, 7, 1],
  #[1, 8, 28, 56, 70, 56, 28, 8, 1],
  #[1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  #[1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
  #[1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
  #[1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1],
  #[1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1],
  #[1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1],
  #[1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1],
  #[1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1],
  #[1, 17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310, 19448, 12376, 6188, 2380, 680, 136, 17, 1],
  #[1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1],
  #[1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1],
  #[1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756, 167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1],
  #[1, 21, 210, 1330, 5985, 20349, 54264, 116280, 203490, 293930, 352716, 352716, 293930, 203490, 116280, 54264, 20349, 5985, 1330, 210, 21, 1],
  #[1, 22, 231, 1540, 7315, 26334, 74613, 170544, 319770, 497420, 646646, 705432, 646646, 497420, 319770, 170544, 74613, 26334, 7315, 1540, 231, 22, 1],
  #[1, 23, 253, 1771, 8855, 33649, 100947, 245157, 490314, 817190, 1144066, 1352078, 1352078, 1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1],
  #[1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144, 2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1],
  #[1, 25, 300, 2300, 12650, 53130, 177100, 480700, 1081575, 2042975, 3268760, 4457400, 5200300, 5200300, 4457400, 3268760, 2042975, 1081575, 480700, 177100, 53130, 12650, 2300, 300, 25, 1],
  #[1, 26, 325, 2600, 14950, 65780, 230230, 657800, 1562275, 3124550, 5311735, 7726160, 9657700, 10400600, 9657700, 7726160, 5311735, 3124550, 1562275, 657800, 230230, 65780, 14950, 2600, 325, 26, 1],
  #[1, 27, 351, 2925, 17550, 80730, 296010, 888030, 2220075, 4686825, 8436285, 13037895, 17383860, 20058300, 20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550, 2925, 351, 27, 1],
  #[1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105, 6906900, 13123110, 21474180, 30421755, 37442160, 40116600, 37442160, 30421755, 21474180, 13123110, 6906900, 3108105, 1184040, 376740, 98280, 20475, 3276, 378, 28, 1],
  #[1, 29, 406, 3654, 23751, 118755, 475020, 1560780, 4292145, 10015005, 20030010, 34597290, 51895935, 67863915, 77558760, 77558760, 67863915, 51895935, 34597290, 20030010, 10015005, 4292145, 1560780, 475020, 118755, 23751, 3654, 406, 29, 1],
  #[1, 30, 435, 4060, 27405, 142506, 593775, 2035800, 5852925, 14307150, 30045015, 54627300, 86493225, 119759850, 145422675, 155117520, 145422675, 119759850, 86493225, 54627300, 30045015, 14307150, 5852925, 2035800, 593775, 142506, 27405, 4060, 435, 30, 1],
  #[1, 31, 465, 4495, 31465, 169911, 736281, 2629575, 7888725, 20160075, 44352165, 84672315, 141120525, 206253075, 265182525, 300540195, 300540195, 265182525, 206253075, 141120525, 84672315, 44352165, 20160075, 7888725, 2629575, 736281, 169911, 31465, 4495, 465, 31, 1],
  #[1, 32, 496, 4960, 35960, 201376, 906192, 3365856, 10518300, 28048800, 64512240, 129024480, 225792840, 347373600, 471435600, 565722720, 601080390, 565722720, 471435600, 347373600, 225792840, 129024480, 64512240, 28048800, 10518300, 3365856, 906192, 201376, 35960, 4960, 496, 32, 1],
  #[1, 33, 528, 5456, 40920, 237336, 1107568, 4272048, 13884156, 38567100, 92561040, 193536720, 354817320, 573166440, 818809200, 1037158320, 1166803110, 1166803110, 1037158320, 818809200, 573166440, 354817320, 193536720, 92561040, 38567100, 13884156, 4272048, 1107568, 237336, 40920, 5456, 528, 33, 1],
  #[1, 34, 561, 5984, 46376, 278256, 1344904, 5379616, 18156204, 52451256, 131128140, 286097760, 548354040, 927983760, 1391975640, 1855967520, 2203961430, 2333606220, 2203961430, 1855967520, 1391975640, 927983760, 548354040, 286097760, 131128140, 52451256, 18156204, 5379616, 1344904, 278256, 46376, 5984, 561, 34, 1],
  #[1, 35, 595, 6545, 52360, 324632, 1623160, 6724520, 23535820, 70607460, 183579396, 417225900, 834451800, 1476337800, 2319959400, 3247943160, 4059928950, 4537567650, 4537567650, 4059928950, 3247943160, 2319959400, 1476337800, 834451800, 417225900, 183579396, 70607460, 23535820, 6724520, 1623160, 324632, 52360, 6545, 595, 35, 1],
  #[1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340, 94143280, 254186856, 600805296, 1251677700, 2310789600, 3796297200, 5567902560, 7307872110, 8597496600, 9075135300, 8597496600, 7307872110, 5567902560, 3796297200, 2310789600, 1251677700, 600805296, 254186856, 94143280, 30260340, 8347680, 1947792, 376992, 58905, 7140, 630, 36, 1],
  #[1, 37, 666, 7770, 66045, 435897, 2324784, 10295472, 38608020, 124403620, 348330136, 854992152, 1852482996, 3562467300, 6107086800, 9364199760, 12875774670, 15905368710, 17672631900, 17672631900, 15905368710, 12875774670, 9364199760, 6107086800, 3562467300, 1852482996, 854992152, 348330136, 124403620, 38608020, 10295472, 2324784, 435897, 66045, 7770, 666, 37, 1]
]

private def choose37 (n k : ℕ) : ℕ :=
  (pascalTable.getD n #[]).getD k 0

private lemma choose37_zero : ∀ k : Fin 38, choose37 0 k.val = if k.val = 0 then 1 else 0 := by
  decide +kernel

private lemma choose37_succ_zero : ∀ n : Fin 37, choose37 (n.val + 1) 0 = 1 := by
  decide +kernel

private lemma choose37_succ_succ :
    ∀ n : Fin 37, ∀ k : Fin 37,
      choose37 (n.val + 1) (k.val + 1) = choose37 n.val k.val + choose37 n.val (k.val + 1) := by
  decide +kernel

private lemma choose37_eq_choose : ∀ n ≤ 37, ∀ k ≤ 37, choose37 n k = Nat.choose n k := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    have h := choose37_zero ⟨k, by omega⟩
    cases k with
    | zero => simpa using h
    | succ k' => simpa using h
  | succ n ih =>
    intro hn k hk
    cases k with
    | zero =>
      simpa using choose37_succ_zero ⟨n, by omega⟩
    | succ k' =>
      rw [choose37_succ_succ ⟨n, by omega⟩ ⟨k', by omega⟩,
        ih (by omega) k' (by omega), ih (by omega) (k' + 1) (by omega), Nat.choose_succ_succ]

private def ek : Fin 19 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 11
  | ⟨4, _⟩ => 13
  | ⟨5, _⟩ => 14
  | ⟨6, _⟩ => 15
  | ⟨7, _⟩ => 16
  | ⟨8, _⟩ => 17
  | ⟨9, _⟩ => 17
  | ⟨10, _⟩ => 17
  | ⟨11, _⟩ => 17
  | ⟨12, _⟩ => 16
  | ⟨13, _⟩ => 15
  | ⟨14, _⟩ => 13
  | ⟨15, _⟩ => 12
  | ⟨16, _⟩ => 9
  | ⟨17, _⟩ => 6
  | ⟨18, _⟩ => 3
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private lemma ek_le_17 (i : Fin 19) : ek i ≤ 17 := by
  fin_cases i <;> decide

private def y0Int : Fin 19 → ℤ
  | ⟨0, _⟩ => 184437554
  | ⟨1, _⟩ => -190000789
  | ⟨2, _⟩ => 433058013
  | ⟨3, _⟩ => 181800719
  | ⟨4, _⟩ => 291474893
  | ⟨5, _⟩ => 126295772
  | ⟨6, _⟩ => -99155072
  | ⟨7, _⟩ => -238889002
  | ⟨8, _⟩ => 545816515
  | ⟨9, _⟩ => 42450005
  | ⟨10, _⟩ => -12136328
  | ⟨11, _⟩ => -127745036
  | ⟨12, _⟩ => -203915473
  | ⟨13, _⟩ => -160068480
  | ⟨14, _⟩ => -329161896
  | ⟨15, _⟩ => 364187881
  | ⟨16, _⟩ => 82774809
  | ⟨17, _⟩ => -138236428
  | ⟨18, _⟩ => -418981914
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private def BTable : Array (Array ℤ) :=
#[
  #[105908, -439093, 391729, 396236, -723733, 296756, 29323, 143549, -38896, 113388, 262311, 88896, -25744, 220169, -442497, -79726, 31902, -45054, 5629],
  #[-42134, 500725, -551059, 518459, -126330, 609434, -109269, 762761, -626184, -213708, 999472, -85887, 52374, 102495, -487887, 295634, 268975, 361607, -5798],
  #[-28217, 372041, -387199, 380436, -458765, 358096, -26668, 23055, -4884, -67365, 132588, -34945, 38727, 419, -140246, 189128, 58885, 192090, 13216],
  #[31159, 40073, -11071, -450711, 1002500, -497575, 104666, -737605, 615813, 132319, -736387, -3199, -48217, -70490, 270964, -332865, -707567, -453116, 5548],
  #[211377, -571292, 331973, 470779, -872759, 233718, 66227, 761532, -973068, 276643, 325409, 220294, -84220, 364384, -420827, -250626, 374038, -149948, 8895],
  #[75916, -152807, 85391, -73517, 309910, -30330, 82346, -350484, 377942, 233824, -143718, 168715, -92454, 152894, 42944, -498431, 1075872, -495912, 3854],
  #[30657, -67759, 82111, 363783, -36453, 551017, 33473, -556094, 569838, 213881, -816340, 216064, -39252, -145828, 342975, -195194, -3015, -167470, -3026],
  #[44166, 3322, -107490, 581586, -946824, 280170, -227440, 974392, -724455, -755066, 1481974, -559317, -27833, 188426, -302362, -16405, 251210, 76263, -7290],
  #[6090, 113581, -110813, 161385, 75492, 219820, -353993, 837925, -462449, -1076705, 1239719, -747798, 65094, -324899, 362351, 396486, -406198, 495380, 16657],
  #[62212, -39833, -15846, 420096, -189974, 439660, -187878, 454684, -187689, -291997, 521164, -43280, 69204, -401270, 439514, -29804, -64132, -261494, 1295],
  #[102701, -127270, 14851, 810196, -778223, 731583, -126931, 438936, -245571, -314594, 578504, -236747, 99955, -454646, 414737, 87640, -18517, 119347, -370],
  #[122019, -80680, -60774, 877895, -781100, 715957, -105250, 242498, 7312, -628306, 1027090, -446430, 134866, -582735, 536056, 345352, -217450, 356102, -3898],
  #[118219, -206348, 100758, 689013, -631968, 609352, -34186, -60121, 119994, -218233, 13871, -240162, 101751, -446817, 415351, 529878, -904215, 348305, -6223],
  #[177165, -395108, 178173, 454555, -811489, 60506, -62053, 495383, -434484, 70194, 434147, 156863, 38140, 49343, -191937, 431921, -169908, 656727, -4885],
  #[93960, -342285, 269555, -197266, 183829, -130306, 50116, -467102, 409697, 116088, -562879, 68713, -81561, 322992, -237192, -459827, 581971, -485112, -10045],
  #[74449, -401958, 429023, -383938, 850980, -369954, 145925, -1492608, 1341699, 268556, -1840323, 118604, -118249, 387161, -30226, -759048, 1246907, -894579, 11114],
  #[52886, 210, -127714, 907746, -1176781, 863151, -81325, 1052684, -955164, -77757, 1362200, 28577, 38646, 220643, -405328, 316551, 192246, 443160, 2526],
  #[-85184, 517425, -459264, 151868, 151612, 256797, -79843, 325292, -54261, -182490, 487698, -91820, 51672, -74107, 75381, 247987, 135492, 271201, -4219],
  #[-61474, 138577, 61612, -429054, 774272, -334723, -19981, 5074, -206079, -65061, -157838, -48623, -447, -115993, 278037, -26093, 69088, -41532, -12786]
]

private def BInt (k m : Fin 19) : ℤ :=
  (BTable.getD k.val #[]).getD m.val 0

private def F0Table : Array ℤ :=
  #[6761897984792246106, 5639038477831097762, 4294240912633726538, -1726508472335931816, -1207061655053991032, 987883055525289668, 3036283643582419452, 644423478070952492, 410491542487976188, -568148348176841456, -464126295090374520, -570819478612447026, 16735827651863397636, 4650821200406898132, 2112692795154272260, -3284132150362236472, -95840363844733792, 1891041033329738498, -12065112021547894838]

private def F0Int (m : Fin 19) : ℤ :=
  F0Table.getD m.val 0

private def J0Table : Array (Array ℤ) :=
#[
  #[6337226100673871872, -3786968921341427712, 11753094141939548160, 2339410488567398400, 3270138997168834560, 2587241854023766016, -2065193602605858816, -2838971424219321600, 1899408231974236500, 40551530406387000, 31302611614945440, 452627580981985920, 1727754432387429600, 1775445978584678400, 10766248782056570880, -4773399857883807744, -3451072108348440576, 7549068949837578240, 7872872079823994880],
  #[6337226100673871872, -2945420272154443776, 6827988025317261312, 958044295318077440, 861655672269883392, 369605979146252288, -98342552505040896, 63088253871540480, -126627215464949100, -3475845463404600, -2484334255154400, -21553694332475520, 16454804117975520, 163453756758589440, 2153249756411314176, -1591133285961269248, -1698146592996851712, 5104608527985410048, 6973115270701252608],
  #[6337226100673871872, -2205877519838609408, 3588479724009553920, 315376601132564480, 136105437139896320, 1976502562279424, 17354568089124864, 6185122928582400, 14220168581625300, 526643252031000, 346301138597280, 1267864372498560, -10999200613620000, -11825254883819520, 172720568696094720, -382893036728647680, -720132891918336000, 3235315264216104960, 6073358461578510336],
  #[-204011793742299136, 1576043296134791168, -2401280304187179008, 1092403286527950848, -394009846373896192, -654737528922616832, 616962968504892672, 2047982917551389280, -1426843265877868740, 361014781849813740, 90645001926117540, 83821173307432800, -264774540829205760, 1144559058380379456, -5108494887496704000, 2636608909241122816, 278940042110304256, -765048963973775360, -143741046226944000],
  #[-204011793742299136, 1299809605135630336, -1672408351666339840, 560009272794988544, -116999898597576704, -18882032858805248, 110915764148397312, -83881263060341280, 89287142842350780, -30110922083353140, -5825178545505900, 4556278909114080, 5815994182191360, 181638489750765888, -1327055373375692800, 867496227887415296, 362344261271027712, -428842207478284288, -180848604812935168],
  #[58124062597054464, -219256359881801728, 690968279116546048, -579801100557615104, 195817467816067072, 257073143858547712, 414738193718886336, -1593562393654841280, 1167651240598652640, -491588203393343640, 36719015038633140, -66784216496057760, 435315855537553920, -1305900406486436352, 3068997017360036096, -1340685551897640960, 735266415243689984, 51222563033972736, -58632886760243200],
  #[1799513618245484544, -563342701202767872, -3348080857318686720, -1883007855626354688, 8212888918495641600, -5329037983099944960, 1006343507611391040, -1829813544377049600, -1245162360125360160, -979163155154322600, -7247587026976827300, 9705680939931134400, -2430414691579123200, -3960906969741023232, -1472092288275220480, 1041099971121610752, -4441271218630557696, 8492706828134645760, -1710206334424580096],
  #[1799513618245484544, -653817746903007232, -2178153632976076800, -725849407652954112, 2580151478487891968, -1358598479944679424, -40747432842118080, -148366695616945920, -2815578822508320, 27313601012558520, 108089372993457900, 80612768835857280, -54105527592222720, -600809190450739200, -608866232397907968, 264264137138569216, -2829064246817718272, 6021206821623037952, -1608200437553430528],
  #[1799513618245484544, -707185234017255424, -1328859268371447808, -211709992150040576, 592536797615734784, -202108803152707584, -18888262513798080, 11399432425344000, 2611011601213920, -2422828352531880, -1911153318509700, -25060196893168320, 14479136349058560, -24974794594080768, -168228799426267136, 20659224995069952, -1645013205858385920, 4065702264323440640, -1506194540682280960],
  #[74215117171982336, -165241035128045568, 85009851151548416, 1557653016876875776, -3663871920191594496, 4836585208737628544, -2434836376381064448, 595935291116600640, -12277250896349340, -2125240802023333500, 6790225164751838700, -6626252792772255600, 3278317570918190400, 749157665566514688, -519029135486709760, -892858500454080512, 2097100781875494912, -1667458884100423680, 323531688690843648],
  #[74215117171982336, -115190672589324288, 109417382967771136, 604275410787172352, -1303415430484746240, 1318126598679867776, -387896904057331968, 48109388092480320, -11165475416974620, 49634198270907060, -78412981822942740, -56195748698192880, 29093759990155200, 149585073272047104, -2072301611446272, -445786831784960000, 1381525152693878784, -1375015705071583232, 294469657392316416],
  #[-5554923399806976, 3613885848354816, 324639050044538880, -944628938923769856, 1903804839336441600, -3318580396791115776, 2560355613399806976, -880193083930132800, -433453947581458500, 3209554083004775400, -6218202139761832800, 5093666739973692000, -3477594316658997600, 599655968279372544, 94275596726743040, 331471602240487424, -668874891295391744, 299051804902031360, -24127099396685824],
  #[-1799513618245484544, -3485562939849572352, -791731147430952960, 3928087623536541696, -1986715190821109760, -10537012853615001600, -7161222900038276160, -5709478524222643200, -1599925291761408480, 561795000288383400, 8707442121606759300, 2450531744703979200, -6401940850436544000, 148241857237899264, 7559720180095846400, 3941968976945184768, 8932939356679962624, 4476224638833131520, -125899809256112128],
  #[-1799513618245484544, -2945209489587961856, -660574598852247552, 1764620083416858624, -366400819759169536, -2267927425590165504, -740824553497803840, -234581472946848000, 2815578822508320, -16713774857233080, -145165057936440300, -80612768835857280, -394522055494287360, 116661239656691712, 2000324036242622464, 1507493711062958080, 5110546475668209664, 2871774755726295040, -23893912384962560],
  #[-1799513618245484544, -2441963597912342528, -505645659223490560, 674678139252703232, 11953271963598848, -260903528369455104, 13141409673063360, 26613804895326720, 2460445888780320, 1579660362903720, 4860355529883300, 3391368578310720, 30053748736734720, 21414883191183360, 345881500318205952, 463139625934290944, 2661843604311638016, 1681314424960319488, 78111984486187008],
  #[-74215117171982336, 232473113418268672, 347228899403628544, -1664345656900517888, 221763342506123264, 2214727310107934336, -1165210689694541568, 568426633885072320, -169119424334280420, 1787108624733167340, -3599905301694965340, -910191141918810960, 4057839895685920320, -424038953040840192, -1554807223252242432, 397341710418599936, -514725387117658112, -16908034347368448, 272528740255268864],
  #[-74215117171982336, 200976530172542976, 144524621116604416, -781059136654082048, 89585565737017344, 705429272806706816, -281728738380780288, -6657293618587200, -25330423256787300, -52148789019707940, 36851838699034020, -7113716464531920, 236832830597849280, 44061539646546432, -344493701455335424, 228943626487488512, -463755668874199040, -7964054142320640, 243466708956741632],
  #[5554923399806976, 26049740244254720, -347445849762037760, 492985118826102784, -203715773001332480, -804176926737807360, 1308646934599719936, -616292966545018560, 698972439266131140, -2150565726234452040, 1841258737309292640, 630491655900128160, -2261631064178447520, 1002794149243954944, 489984551697395712, -323323563563450368, 68922369324810240, 75580047127216128, -9596083747422208],
  #[6337226100673871872, -4245995457261600768, 14995327008681492480, 3462327523079749632, 5761673471202232320, 5631055799934078976, -5877858715108982784, -11671326966234988800, 14055620916609350100, 1500406625036319000, -386065543250993760, -2392460070904782720, -5811537636212263200, -4379433413842206720, -20965852891373322240, 7678947597465255936, 4729246963292307456, -9010179069160980480, -8322750484385366016]
]

private def J0Int (m j : Fin 19) : ℤ :=
  (J0Table.getD m.val #[]).getD j.val 0

private def eqSpec : Fin 18 → Bool × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (true, 0, 0, 1)
  | ⟨1, _⟩ => (true, 0, 0, 3)
  | ⟨2, _⟩ => (true, 0, 0, 5)
  | ⟨3, _⟩ => (true, 0, 2, 1)
  | ⟨4, _⟩ => (true, 0, 2, 3)
  | ⟨5, _⟩ => (true, 0, 4, 1)
  | ⟨6, _⟩ => (false, 0, 1, 0)
  | ⟨7, _⟩ => (false, 0, 1, 2)
  | ⟨8, _⟩ => (false, 0, 1, 4)
  | ⟨9, _⟩ => (false, 0, 3, 0)
  | ⟨10, _⟩ => (false, 0, 3, 2)
  | ⟨11, _⟩ => (false, 0, 5, 0)
  | ⟨12, _⟩ => (false, 1, 0, 0)
  | ⟨13, _⟩ => (false, 1, 0, 2)
  | ⟨14, _⟩ => (false, 1, 0, 4)
  | ⟨15, _⟩ => (false, 1, 2, 0)
  | ⟨16, _⟩ => (false, 1, 2, 2)
  | ⟨17, _⟩ => (false, 1, 4, 0)
  | ⟨_ + 18, h⟩ => absurd h (by omega)

/-- Exact integer coefficient of `a (2*i) * a (2*j)` in `I^(-nY) * ⟨c 0, P (c b)⟩`, where
`isDiag = true` corresponds to `b = 0` (`nX + nY` even) and `isDiag = false` to `b = 1`
(`nX + nY` odd). Uses the unique determination of `ry` and `ri` from `(i, j, rx, rz)`. -/
private def rawCoeff (isDiag : Bool) (nX nY nZ : ℕ) (i j : Fin 19) : ℤ :=
  let nI := 37 - nX - nY - nZ
  (List.range (nX + 1)).foldl (fun acc rx =>
    acc +
    (let cx : ℤ := (choose37 nX rx : ℤ)
     let lhs : ℕ := if isDiag then nX + nY + 2 * i.val else 2 * i.val + 2 * j.val + nX + nY
     let rhs : ℕ := if isDiag then 2 * j.val + 2 * rx else 37 + 2 * rx
     if rhs ≤ lhs ∧ (lhs - rhs) % 2 = 0 then
       let ry := (lhs - rhs) / 2
       if ry ≤ nY then
         let cy : ℤ := (choose37 nY ry : ℤ)
         (List.range (nZ + 1)).foldl (fun acc2 rz =>
           acc2 +
           (if rx + ry + rz ≤ 2 * i.val then
              let ri := 2 * i.val - (rx + ry + rz)
              if ri ≤ nI then
                let cz : ℤ := (choose37 nZ rz : ℤ)
                let ci : ℤ := (choose37 nI ri : ℤ)
                let sgn : ℤ := if (nY - ry + rz) % 2 = 1 then -1 else 1
                sgn * cx * cy * cz * ci
              else 0
            else 0)) 0
       else 0
     else 0)) 0

private def QMat (m i j : Fin 19) : ℤ :=
  let scale : ℤ := (2 : ℤ) ^ (34 - ek i - ek j)
  if hm : m.val < 18 then
    let spec := eqSpec ⟨m.val, hm⟩
    rawCoeff spec.1 spec.2.1 spec.2.2.1 spec.2.2.2 i j * scale
  else
    (if i = j then (choose37 37 (2 * i.val) : ℤ) else 0) * scale

private def sum19 (f : Fin 19 → ℤ) : ℤ :=
  (List.finRange 19).foldl (fun acc i => acc + f i) 0

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, add_assoc]

private lemma sum19_eq (f : Fin 19 → ℤ) : sum19 f = ∑ i : Fin 19, f i := by
  unfold sum19
  rw [foldl_add_eq, zero_add]
  have hto : (List.finRange 19).toFinset = (Finset.univ : Finset (Fin 19)) := by
    ext x; simp
  rw [← hto, List.sum_toFinset f (List.nodup_finRange 19)]

private def DEN_QZ : ℤ := (2 : ℤ) ^ 34
private def D_yZ : ℤ := (2 : ℤ) ^ 30
private def D_BZ : ℤ := (2 : ℤ) ^ 16

private lemma F0Int_eq :
    ∀ m : Fin 19,
      sum19 (fun i => sum19 (fun j => QMat m i j * y0Int i * y0Int j)) -
        (if m.val = 18 then DEN_QZ * D_yZ * D_yZ else 0) = F0Int m := by
  decide +kernel

private lemma J0Int_eq :
    ∀ m j : Fin 19,
      sum19 (fun i => (QMat m j i + QMat m i j) * y0Int i) = J0Int m j := by
  decide +kernel

private lemma Q_norm_bound :
    ∀ m : Fin 19,
      sum19 (fun i => sum19 (fun j => |QMat m i j|)) ≤ 20 * DEN_QZ := by
  decide +kernel

private lemma B_norm_bound :
    ∀ k : Fin 19, sum19 (fun m => |BInt k m|) ≤ 171 * D_BZ := by
  decide +kernel

private lemma eps0_bound :
    ∀ k : Fin 19,
      |sum19 (fun m => BInt k m * F0Int m)| * (2 : ℤ) ^ 21 ≤ D_BZ * DEN_QZ * D_yZ * D_yZ := by
  decide +kernel

private lemma alphaL_bound :
    ∀ k : Fin 19,
      sum19 (fun j =>
        |(if k = j then D_BZ * DEN_QZ * D_yZ else 0) -
          sum19 (fun m => BInt k m * J0Int m j)|) * 4 ≤ D_BZ * DEN_QZ * D_yZ := by
  decide +kernel

private lemma alphaR_bound :
    ∀ m : Fin 19,
      sum19 (fun n =>
        |(if m = n then D_BZ * DEN_QZ * D_yZ else 0) -
          sum19 (fun k => J0Int m k * BInt k n)|) * 4 ≤ D_BZ * DEN_QZ * D_yZ := by
  decide +kernel

/-! ### Part 2: Pure-algebra Banach contraction proof of `∃ y*, F y* = 0` -/

private noncomputable def DEN_QR : ℝ := (2 : ℝ) ^ 34
private noncomputable def D_yR : ℝ := (2 : ℝ) ^ 30
private noncomputable def D_BR : ℝ := (2 : ℝ) ^ 16
private noncomputable def ρ : ℝ := (1 : ℝ) / (2 : ℝ) ^ 20

private noncomputable def y0 : Fin 19 → ℝ := fun i => (y0Int i : ℝ) / D_yR
private noncomputable def BReal (k m : Fin 19) : ℝ := (BInt k m : ℝ) / D_BR
private noncomputable def J0Real (m j : Fin 19) : ℝ := (J0Int m j : ℝ) / (DEN_QR * D_yR)

private noncomputable def F (y : Fin 19 → ℝ) (m : Fin 19) : ℝ :=
  (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * y i * y j) / DEN_QR -
    if m.val = 18 then 1 else 0

private noncomputable def G (y : Fin 19 → ℝ) (k : Fin 19) : ℝ :=
  y k - ∑ m : Fin 19, BReal k m * F y m

private lemma F_y0_eq (m : Fin 19) : F y0 m = (F0Int m : ℝ) / (DEN_QR * D_yR * D_yR) := by
  have hZ := F0Int_eq m
  simp only [sum19_eq] at hZ
  have hR : ((∑ i : Fin 19, ∑ j : Fin 19, QMat m i j * y0Int i * y0Int j) -
      (if m.val = 18 then DEN_QZ * D_yZ * D_yZ else 0) : ℝ) = (F0Int m : ℝ) := by
    exact_mod_cast hZ
  have hQpos : (DEN_QR : ℝ) ≠ 0 := by unfold DEN_QR; positivity
  have hYpos : (D_yR : ℝ) ≠ 0 := by unfold D_yR; positivity
  have hcast_sum :
      ∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * y0 i * y0 j =
        (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * (y0Int i : ℝ) * (y0Int j : ℝ)) /
          (D_yR * D_yR) := by
    simp only [y0, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold F
  rw [hcast_sum, div_div, show D_yR * D_yR * DEN_QR = DEN_QR * D_yR * D_yR by ring]
  have hsub : (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * (y0Int i : ℝ) * (y0Int j : ℝ)) =
      (F0Int m : ℝ) + if m.val = 18 then DEN_QR * D_yR * D_yR else 0 := by
    have hZcast : (DEN_QZ : ℝ) = DEN_QR ∧ (D_yZ : ℝ) = D_yR := by
      unfold DEN_QZ DEN_QR D_yZ D_yR; norm_num
    push_cast at hR
    split_ifs at hR ⊢
    · simp only [hZcast.1, hZcast.2] at hR; linarith
    · linarith
  rw [hsub, add_div]
  split_ifs
  · have hne : DEN_QR * D_yR * D_yR ≠ 0 := by positivity
    rw [div_self hne]
    ring
  · simp [zero_div]

private lemma J0Real_eq (m j : Fin 19) :
    J0Real m j =
      (∑ i : Fin 19, ((QMat m j i : ℝ) + (QMat m i j : ℝ)) * y0 i) / DEN_QR := by
  have hZ := J0Int_eq m j
  simp only [sum19_eq] at hZ
  have hR : (∑ i : Fin 19, ((QMat m j i : ℝ) + (QMat m i j : ℝ)) * (y0Int i : ℝ)) =
      (J0Int m j : ℝ) := by
    exact_mod_cast hZ
  unfold J0Real
  rw [← hR]
  simp only [y0]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma F_sub (u v : Fin 19 → ℝ) (m : Fin 19) :
    F u m - F v m =
      (∑ j : Fin 19, J0Real m j * (u j - v j)) +
        (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
          (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
            (u i - v i) * ((u j - y0 j) + (v j - y0 j)))) / (2 * DEN_QR) := by
  have hQpos : (DEN_QR : ℝ) ≠ 0 := by unfold DEN_QR; positivity
  have hJsum :
      ∑ j : Fin 19, J0Real m j * (u j - v j) =
        (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
          (y0 i * (u j - v j) + (u i - v i) * y0 j)) / DEN_QR := by
    simp only [J0Real_eq, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    have hswap :
        ∑ x : Fin 19, ∑ i : Fin 19, (QMat m i x : ℝ) * y0 i * (u x - v x) =
          ∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * (y0 i * (u j - v j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdiag :
        ∑ x : Fin 19, ∑ i : Fin 19, (QMat m x i : ℝ) * y0 i * (u x - v x) =
          ∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * ((u i - v i) * y0 j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hJsum]
  unfold F
  have hcancel : (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * u i * u j) / DEN_QR -
      (if m.val = 18 then (1 : ℝ) else 0) -
      ((∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * v i * v j) / DEN_QR -
        if m.val = 18 then 1 else 0) =
      (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) * (u i * u j - v i * v j)) / DEN_QR := by
    rw [sub_sub_sub_cancel_right, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcancel]
  have hcomb :
      (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
        (y0 i * (u j - v j) + (u i - v i) * y0 j)) / DEN_QR +
      (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
        (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
          (u i - v i) * ((u j - y0 j) + (v j - y0 j)))) / (2 * DEN_QR) =
      (∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
        (2 * (y0 i * (u j - v j) + (u i - v i) * y0 j) +
          (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
            (u i - v i) * ((u j - y0 j) + (v j - y0 j))))) / (2 * DEN_QR) := by
    have hmul2 : ∀ X : ℝ, X / DEN_QR = (2 * X) / (2 * DEN_QR) := fun X => by field_simp
    rw [hmul2, ← add_div, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb]
  have h2 : ∀ X : ℝ, X / DEN_QR = (2 * X) / (2 * DEN_QR) := fun X => by field_simp
  rw [h2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma dist_G_y0 : dist (G y0) y0 ≤ ρ / 2 := by
  have hρ : 0 ≤ ρ / 2 := by unfold ρ; positivity
  rw [dist_pi_le_iff hρ]
  intro k
  rw [Real.dist_eq]
  unfold G
  rw [sub_sub_cancel_left, abs_neg]
  have hsum : ∑ m : Fin 19, BReal k m * F y0 m =
      (∑ m : Fin 19, (BInt k m : ℝ) * (F0Int m : ℝ)) / (D_BR * DEN_QR * D_yR * D_yR) := by
    simp only [BReal, F_y0_eq]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum, abs_div]
  have hden_pos : 0 < D_BR * DEN_QR * D_yR * D_yR := by unfold D_BR DEN_QR D_yR; positivity
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hZ := eps0_bound k
  simp only [sum19_eq] at hZ
  have hR : |∑ m : Fin 19, (BInt k m : ℝ) * (F0Int m : ℝ)| * (2 : ℝ) ^ 21 ≤
      D_BR * DEN_QR * D_yR * D_yR := by
    have hcast : (|(∑ m : Fin 19, BInt k m * F0Int m)| * (2 : ℤ) ^ 21 : ℝ) ≤
        ((D_BZ * DEN_QZ * D_yZ * D_yZ : ℤ) : ℝ) := by exact_mod_cast hZ
    have hD : (D_BZ : ℝ) = D_BR ∧ (DEN_QZ : ℝ) = DEN_QR ∧ (D_yZ : ℝ) = D_yR := by
      unfold D_BZ D_BR DEN_QZ DEN_QR D_yZ D_yR; norm_num
    push_cast at hcast
    rw [hD.1, hD.2.1, hD.2.2] at hcast
    exact hcast
  unfold ρ
  linarith

private lemma alphaL_real (k : Fin 19) :
    ∑ j : Fin 19, |(if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j| ≤
      1 / 4 := by
  have hZ := alphaL_bound k
  simp only [sum19_eq] at hZ
  have hden_pos : 0 < D_BR * DEN_QR * D_yR := by unfold D_BR DEN_QR D_yR; positivity
  have hR : (∑ j : Fin 19,
      |(if k = j then D_BR * DEN_QR * D_yR else 0) -
        ∑ m : Fin 19, (BInt k m : ℝ) * (J0Int m j : ℝ)|) * 4 ≤ D_BR * DEN_QR * D_yR := by
    have hcast : ((∑ j : Fin 19,
        |(if k = j then D_BZ * DEN_QZ * D_yZ else 0) -
          ∑ m : Fin 19, BInt k m * J0Int m j|) * 4 : ℝ) ≤ ((D_BZ * DEN_QZ * D_yZ : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hD : (D_BZ : ℝ) = D_BR ∧ (DEN_QZ : ℝ) = DEN_QR ∧ (D_yZ : ℝ) = D_yR := by
      unfold D_BZ D_BR DEN_QZ DEN_QR D_yZ D_yR; norm_num
    push_cast at hcast
    rw [hD.1, hD.2.1, hD.2.2] at hcast
    exact hcast
  have hrew : ∀ j : Fin 19,
      |(if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j| =
      |(if k = j then D_BR * DEN_QR * D_yR else 0) -
        ∑ m : Fin 19, (BInt k m : ℝ) * (J0Int m j : ℝ)| / (D_BR * DEN_QR * D_yR) := by
    intro j
    rw [← abs_of_pos hden_pos, ← abs_div]
    congr 1
    simp only [BReal, J0Real]
    have hsum : ∑ m : Fin 19, (BInt k m : ℝ) / D_BR * ((J0Int m j : ℝ) / (DEN_QR * D_yR)) =
        (∑ m : Fin 19, (BInt k m : ℝ) * (J0Int m j : ℝ)) / (D_BR * DEN_QR * D_yR) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum, sub_div]
    have hne : D_BR * DEN_QR * D_yR ≠ 0 := ne_of_gt hden_pos
    split_ifs
    · rw [abs_of_pos hden_pos, div_self hne]
    · rw [zero_div]
  simp_rw [hrew, ← Finset.sum_div]
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma alphaR_real (m : Fin 19) :
    ∑ n : Fin 19, |(if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n| ≤
      1 / 4 := by
  have hZ := alphaR_bound m
  simp only [sum19_eq] at hZ
  have hden_pos : 0 < D_BR * DEN_QR * D_yR := by unfold D_BR DEN_QR D_yR; positivity
  have hR : (∑ n : Fin 19,
      |(if m = n then D_BR * DEN_QR * D_yR else 0) -
        ∑ k : Fin 19, (J0Int m k : ℝ) * (BInt k n : ℝ)|) * 4 ≤ D_BR * DEN_QR * D_yR := by
    have hcast : ((∑ n : Fin 19,
        |(if m = n then D_BZ * DEN_QZ * D_yZ else 0) -
          ∑ k : Fin 19, J0Int m k * BInt k n|) * 4 : ℝ) ≤ ((D_BZ * DEN_QZ * D_yZ : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hD : (D_BZ : ℝ) = D_BR ∧ (DEN_QZ : ℝ) = DEN_QR ∧ (D_yZ : ℝ) = D_yR := by
      unfold D_BZ D_BR DEN_QZ DEN_QR D_yZ D_yR; norm_num
    push_cast at hcast
    rw [hD.1, hD.2.1, hD.2.2] at hcast
    exact hcast
  have hrew : ∀ n : Fin 19,
      |(if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n| =
      |(if m = n then D_BR * DEN_QR * D_yR else 0) -
        ∑ k : Fin 19, (J0Int m k : ℝ) * (BInt k n : ℝ)| / (D_BR * DEN_QR * D_yR) := by
    intro n
    rw [← abs_of_pos hden_pos, ← abs_div]
    congr 1
    simp only [BReal, J0Real]
    have hsum : ∑ k : Fin 19, (J0Int m k : ℝ) / (DEN_QR * D_yR) * ((BInt k n : ℝ) / D_BR) =
        (∑ k : Fin 19, (J0Int m k : ℝ) * (BInt k n : ℝ)) / (D_BR * DEN_QR * D_yR) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, sub_div]
    have hne : D_BR * DEN_QR * D_yR ≠ 0 := ne_of_gt hden_pos
    split_ifs
    · rw [abs_of_pos hden_pos, div_self hne]
    · rw [zero_div]
  simp_rw [hrew, ← Finset.sum_div]
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma Q_norm_real (m : Fin 19) :
    (∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)|) / DEN_QR ≤ 20 := by
  have hZ := Q_norm_bound m
  simp only [sum19_eq] at hZ
  have hden_pos : 0 < DEN_QR := by unfold DEN_QR; positivity
  have hR : ∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)| ≤ 20 * DEN_QR := by
    have hcast : ((∑ i : Fin 19, ∑ j : Fin 19, |QMat m i j| : ℤ) : ℝ) ≤
        ((20 * DEN_QZ : ℤ) : ℝ) := by exact_mod_cast hZ
    have hD : (DEN_QZ : ℝ) = DEN_QR := by unfold DEN_QZ DEN_QR; norm_num
    push_cast at hcast
    rw [hD] at hcast
    exact hcast
  exact (div_le_iff₀ hden_pos).mpr hR

private lemma B_norm_real (k : Fin 19) :
    ∑ m : Fin 19, |BReal k m| ≤ 171 := by
  have hZ := B_norm_bound k
  simp only [sum19_eq] at hZ
  have hden_pos : 0 < D_BR := by unfold D_BR; positivity
  have hR : ∑ m : Fin 19, |(BInt k m : ℝ)| ≤ 171 * D_BR := by
    have hcast : ((∑ m : Fin 19, |BInt k m| : ℤ) : ℝ) ≤ ((171 * D_BZ : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hD : (D_BZ : ℝ) = D_BR := by unfold D_BZ D_BR; norm_num
    push_cast at hcast
    rw [hD] at hcast
    exact hcast
  have hrew : ∑ m : Fin 19, |BReal k m| = (∑ m : Fin 19, |(BInt k m : ℝ)|) / D_BR := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => by simp [BReal, abs_div, abs_of_pos hden_pos]
  rw [hrew, div_le_iff₀ hden_pos]
  exact hR

private lemma G_lipschitz {u v : Fin 19 → ℝ}
    (hu : u ∈ Metric.closedBall y0 ρ) (hv : v ∈ Metric.closedBall y0 ρ) :
    dist (G u) (G v) ≤ (1 / 2) * dist u v := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * dist u v := by positivity
  rw [dist_pi_le_iff hnonneg]
  intro k
  rw [Real.dist_eq]
  have hGsub : G u k - G v k =
      (∑ j : Fin 19,
        ((if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j) * (u j - v j)) -
      ∑ m : Fin 19, BReal k m *
        ((∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
          (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
            (u i - v i) * ((u j - y0 j) + (v j - y0 j)))) / (2 * DEN_QR)) := by
    unfold G
    have hsubF : (∑ m : Fin 19, BReal k m * F u m) - (∑ m : Fin 19, BReal k m * F v m) =
        ∑ m : Fin 19, BReal k m * (F u m - F v m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hsplit : u k - ∑ m : Fin 19, BReal k m * F u m - (v k - ∑ m : Fin 19, BReal k m * F v m) =
        (u k - v k) - ∑ m : Fin 19, BReal k m * (F u m - F v m) := by linarith
    rw [hsplit]
    simp_rw [F_sub u v, mul_add, Finset.sum_add_distrib]
    have hlin : (u k - v k) - ∑ m : Fin 19, BReal k m * ∑ j : Fin 19, J0Real m j * (u j - v j) =
        ∑ j : Fin 19,
          ((if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j) *
            (u j - v j) := by
      have h1 : u k - v k = ∑ j : Fin 19, (if k = j then (1 : ℝ) else 0) * (u j - v j) := by
        simp
      have h2 : ∑ m : Fin 19, BReal k m * ∑ j : Fin 19, J0Real m j * (u j - v j) =
          ∑ j : Fin 19, (∑ m : Fin 19, BReal k m * J0Real m j) * (u j - v j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hGsub]
  have h1 : |∑ j : Fin 19,
      ((if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j) * (u j - v j)| ≤
      (1 / 4) * dist u v := by
    calc |∑ j : Fin 19,
            ((if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j) * (u j - v j)|
        ≤ ∑ j : Fin 19,
            |((if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j) *
              (u j - v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 19,
            |(if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j| *
              dist u v := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.dist_eq] using dist_le_pi_dist u v j
      _ = (∑ j : Fin 19,
            |(if k = j then (1 : ℝ) else 0) - ∑ m : Fin 19, BReal k m * J0Real m j|) *
            dist u v := by rw [Finset.sum_mul]
      _ ≤ (1 / 4) * dist u v := mul_le_mul_of_nonneg_right (alphaL_real k) dist_nonneg
  have hR_m : ∀ m : Fin 19,
      |(∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
        (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
          (u i - v i) * ((u j - y0 j) + (v j - y0 j)))) / (2 * DEN_QR)| ≤
      40 * ρ * dist u v := by
    intro m
    have hden_pos : 0 < 2 * DEN_QR := by unfold DEN_QR; positivity
    rw [abs_div, abs_of_pos hden_pos]
    have hterm : ∀ i j : Fin 19,
        |(QMat m i j : ℝ) *
          (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
            (u i - v i) * ((u j - y0 j) + (v j - y0 j)))| ≤
        |(QMat m i j : ℝ)| * (4 * ρ * dist u v) := by
      intro i j
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hui : |u i - y0 i| ≤ ρ := by
        simpa [Real.dist_eq] using le_trans (dist_le_pi_dist u y0 i) hu
      have hvi : |v i - y0 i| ≤ ρ := by
        simpa [Real.dist_eq] using le_trans (dist_le_pi_dist v y0 i) hv
      have huj : |u j - y0 j| ≤ ρ := by
        simpa [Real.dist_eq] using le_trans (dist_le_pi_dist u y0 j) hu
      have hvj : |v j - y0 j| ≤ ρ := by
        simpa [Real.dist_eq] using le_trans (dist_le_pi_dist v y0 j) hv
      have hdi : |u i - v i| ≤ dist u v := by
        simpa [Real.dist_eq] using dist_le_pi_dist u v i
      have hdj : |u j - v j| ≤ dist u v := by
        simpa [Real.dist_eq] using dist_le_pi_dist u v j
      have hs1 : |(u i - y0 i) + (v i - y0 i)| ≤ 2 * ρ := by
        linarith [abs_add_le (u i - y0 i) (v i - y0 i)]
      have hs2 : |(u j - y0 j) + (v j - y0 j)| ≤ 2 * ρ := by
        linarith [abs_add_le (u j - y0 j) (v j - y0 j)]
      have hp1 : |((u i - y0 i) + (v i - y0 i)) * (u j - v j)| ≤ (2 * ρ) * dist u v := by
        rw [abs_mul]; exact mul_le_mul hs1 hdj (abs_nonneg _) (by unfold ρ; positivity)
      have hp2 : |(u i - v i) * ((u j - y0 j) + (v j - y0 j))| ≤ dist u v * (2 * ρ) := by
        rw [abs_mul]; exact mul_le_mul hdi hs2 (abs_nonneg _) dist_nonneg
      linarith [abs_add_le (((u i - y0 i) + (v i - y0 i)) * (u j - v j))
        ((u i - v i) * ((u j - y0 j) + (v j - y0 j)))]
    let tm : Fin 19 → Fin 19 → ℝ := fun i j =>
      (QMat m i j : ℝ) *
        (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
          (u i - v i) * ((u j - y0 j) + (v j - y0 j)))
    have hsum_le :
        |∑ i : Fin 19, ∑ j : Fin 19, tm i j| ≤
        (∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)|) * (4 * ρ * dist u v) := by
      calc |∑ i : Fin 19, ∑ j : Fin 19, tm i j|
          ≤ ∑ i : Fin 19, |∑ j : Fin 19, tm i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 19, ∑ j : Fin 19, |tm i j| := Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)| * (4 * ρ * dist u v) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)|) * (4 * ρ * dist u v) := by
            simp_rw [← Finset.sum_mul]
    calc |∑ i : Fin 19, ∑ j : Fin 19, tm i j| / (2 * DEN_QR)
        ≤ ((∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)|) * (4 * ρ * dist u v)) /
            (2 * DEN_QR) := div_le_div_of_nonneg_right hsum_le (le_of_lt hden_pos)
      _ = ((∑ i : Fin 19, ∑ j : Fin 19, |(QMat m i j : ℝ)|) / DEN_QR) * (2 * ρ * dist u v) := by
            ring
      _ ≤ 20 * (2 * ρ * dist u v) := mul_le_mul_of_nonneg_right (Q_norm_real m) (by unfold ρ; positivity)
      _ = 40 * ρ * dist u v := by ring
  have h2 : |∑ m : Fin 19, BReal k m *
      ((∑ i : Fin 19, ∑ j : Fin 19, (QMat m i j : ℝ) *
        (((u i - y0 i) + (v i - y0 i)) * (u j - v j) +
          (u i - v i) * ((u j - y0 j) + (v j - y0 j)))) / (2 * DEN_QR))| ≤
      (1 / 4) * dist u v := by
    calc |∑ m : Fin 19, BReal k m * _|
        ≤ ∑ m : Fin 19, |BReal k m * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 19, |BReal k m| * (40 * ρ * dist u v) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hR_m m) (abs_nonneg _)
      _ = (∑ m : Fin 19, |BReal k m|) * (40 * ρ * dist u v) := by rw [Finset.sum_mul]
      _ ≤ 171 * (40 * ρ * dist u v) := mul_le_mul_of_nonneg_right (B_norm_real k) (by unfold ρ; positivity)
      _ ≤ (1 / 4) * dist u v := by
          have hconst : (171 : ℝ) * (40 * ρ) ≤ 1 / 4 := by unfold ρ; norm_num
          nlinarith [dist_nonneg (x := u) (y := v)]
  calc |(_) - (_)|
      ≤ |_| + |_| := abs_sub _ _
    _ ≤ (1 / 4) * dist u v + (1 / 4) * dist u v := add_le_add h1 h2
    _ = (1 / 2) * dist u v := by ring

private lemma G_maps_ball {u : Fin 19 → ℝ} (hu : u ∈ Metric.closedBall y0 ρ) :
    G u ∈ Metric.closedBall y0 ρ := by
  have hy0 : y0 ∈ Metric.closedBall y0 ρ := Metric.mem_closedBall_self (by unfold ρ; positivity)
  calc dist (G u) y0
      ≤ dist (G u) (G y0) + dist (G y0) y0 := dist_triangle _ _ _
    _ ≤ (1 / 2) * dist u y0 + ρ / 2 := add_le_add (G_lipschitz hu hy0) dist_G_y0
    _ ≤ (1 / 2) * ρ + ρ / 2 := by
        have : dist u y0 ≤ ρ := hu
        linarith
    _ = ρ := by ring

private lemma exists_root : ∃ yStar : Fin 19 → ℝ, ∀ m : Fin 19, F yStar m = 0 := by
  let seq : ℕ → (Fin 19 → ℝ) := fun n => G^[n] y0
  have hmem : ∀ n, seq n ∈ Metric.closedBall y0 ρ := by
    intro n
    induction n with
    | zero => exact Metric.mem_closedBall_self (by unfold ρ; positivity)
    | succ n ih =>
      show G^[n + 1] y0 ∈ Metric.closedBall y0 ρ
      rw [Function.iterate_succ_apply']
      exact G_maps_ball ih
  have hstep : ∀ n, dist (seq n) (seq (n + 1)) ≤ (ρ / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [seq, Function.iterate_zero_apply, pow_zero, mul_one]
      rw [Function.iterate_one, dist_comm]
      exact dist_G_y0
    | succ n ih =>
      have heq1 : seq (n + 1) = G (seq n) := Function.iterate_succ_apply' G n y0
      have heq2 : seq (n + 2) = G (seq (n + 1)) := Function.iterate_succ_apply' G (n + 1) y0
      rw [heq1, heq2]
      calc dist (G (seq n)) (G (seq (n + 1)))
          ≤ (1 / 2) * dist (seq n) (seq (n + 1)) := G_lipschitz (hmem n) (hmem (n + 1))
        _ ≤ (1 / 2) * ((ρ / 2) * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (ρ / 2) * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric (1 / 2) (ρ / 2) (by norm_num) hstep
  obtain ⟨yStar, hyStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hyStar_mem : yStar ∈ Metric.closedBall y0 ρ :=
    Metric.isClosed_closedBall.mem_of_tendsto hyStar (Filter.Eventually.of_forall hmem)
  have hG_tendsto : Filter.Tendsto (fun n => G (seq n)) Filter.atTop (nhds (G yStar)) := by
    rw [Metric.tendsto_atTop] at hyStar ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hyStar (2 * ε) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    calc dist (G (seq n)) (G yStar)
        ≤ (1 / 2) * dist (seq n) yStar := G_lipschitz (hmem n) hyStar_mem
      _ < (1 / 2) * (2 * ε) := mul_lt_mul_of_pos_left (hN n hn) (by norm_num)
      _ = ε := by ring
  have hshift : Filter.Tendsto (fun n => G (seq n)) Filter.atTop (nhds yStar) := by
    have heq : (fun n => G (seq n)) = fun n => seq (n + 1) := by
      funext n; exact (Function.iterate_succ_apply' G n y0).symm
    rw [heq]
    exact hyStar.comp (Filter.tendsto_add_atTop_nat 1)
  have hfix : G yStar = yStar := tendsto_nhds_unique hG_tendsto hshift
  have hBF : ∀ k : Fin 19, ∑ m : Fin 19, BReal k m * F yStar m = 0 := by
    intro k
    have hk : G yStar k = yStar k := congrFun hfix k
    unfold G at hk
    linarith
  -- Injectivity of B from `‖I - J0 * B‖_∞ ≤ 1 / 4`
  let w : Fin 19 → ℝ := F yStar
  have hnorm_w : dist w 0 ≤ (1 / 4) * dist w 0 := by
    rw [dist_pi_le_iff (by positivity)]
    intro m
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have hwm : w m =
        ∑ n : Fin 19,
          ((if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n) * w n := by
      have h0 : ∑ k : Fin 19, J0Real m k * ∑ n : Fin 19, BReal k n * w n = 0 := by
        have hBFw : ∀ k : Fin 19, ∑ n : Fin 19, BReal k n * w n = 0 := hBF
        simp_rw [hBFw, mul_zero, Finset.sum_const_zero]
      have h1 : w m = ∑ n : Fin 19, (if m = n then (1 : ℝ) else 0) * w n := by simp
      have h2 : ∑ n : Fin 19, (∑ k : Fin 19, J0Real m k * BReal k n) * w n = 0 := by
        calc ∑ n : Fin 19, (∑ k : Fin 19, J0Real m k * BReal k n) * w n
            = ∑ n : Fin 19, ∑ k : Fin 19, J0Real m k * (BReal k n * w n) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin 19, ∑ n : Fin 19, J0Real m k * (BReal k n * w n) := Finset.sum_comm
          _ = ∑ k : Fin 19, J0Real m k * ∑ n : Fin 19, BReal k n * w n := by
                refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
          _ = 0 := h0
      calc w m = w m - 0 := by ring
        _ = (∑ n : Fin 19, (if m = n then (1 : ℝ) else 0) * w n) -
            (∑ n : Fin 19, (∑ k : Fin 19, J0Real m k * BReal k n) * w n) := by rw [← h1, h2]
        _ = ∑ n : Fin 19,
              ((if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n) * w n := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ => by ring
    rw [hwm]
    calc |∑ n : Fin 19, _|
        ≤ ∑ n : Fin 19, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin 19,
            |(if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n| * dist w 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.dist_eq] using dist_le_pi_dist w 0 n
      _ = (∑ n : Fin 19,
            |(if m = n then (1 : ℝ) else 0) - ∑ k : Fin 19, J0Real m k * BReal k n|) * dist w 0 := by
          rw [Finset.sum_mul]
      _ ≤ (1 / 4) * dist w 0 := mul_le_mul_of_nonneg_right (alphaR_real m) dist_nonneg
  have hdist0 : dist w 0 = 0 := by linarith [dist_nonneg (x := w) (y := (0 : Fin 19 → ℝ))]
  have hw0 : w = 0 := dist_eq_zero.mp hdist0
  exact ⟨yStar, fun m => congrFun hw0 m⟩

/-! ### Part 3: Combinatorial powerset decomposition and the four Pauli symmetries -/

private def weight (x : Fin 37 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 37 => x i = true)).card

private lemma weight_le (x : Fin 37 → Bool) : weight x ≤ 37 := by
  unfold weight
  calc (Finset.univ.filter (fun i : Fin 37 => x i = true)).card
      ≤ (Finset.univ : Finset (Fin 37)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 37 := by rw [Finset.card_univ, Fintype.card_fin]

private lemma weight_comp_perm (σ : Equiv.Perm (Fin 37)) (x : Fin 37 → Bool) :
    weight (x ∘ σ) = weight x := by
  unfold weight
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i _ j _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

private lemma weight_not (x : Fin 37 → Bool) :
    weight (fun i => !x i) = 37 - weight x := by
  unfold weight
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin 37 => (!x i) = true))
      (Finset.univ.filter (fun i : Fin 37 => x i = true)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; simp [h2] at h1
  have hunion :
      (Finset.univ.filter (fun i : Fin 37 => (!x i) = true)) ∪
        (Finset.univ.filter (fun i : Fin 37 => x i = true)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  have hsum : (Finset.univ.filter (fun i : Fin 37 => (!x i) = true)).card +
      (Finset.univ.filter (fun i : Fin 37 => x i = true)).card = 37 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  exact Nat.eq_sub_of_add_eq hsum

private def cntPauli (P : Fin 37 → Pauli) (p : Pauli) : ℕ :=
  (Finset.univ.filter (fun i : Fin 37 => P i = p)).card

private lemma pauliWeight_eq_sum (P : Fin 37 → Pauli) :
    pauliWeight P = cntPauli P Pauli.X + cntPauli P Pauli.Y + cntPauli P Pauli.Z := by
  unfold pauliWeight cntPauli
  have h1 : Disjoint (Finset.univ.filter (fun i => P i = Pauli.X))
      (Finset.univ.filter (fun i => P i = Pauli.Y)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
  have h2 : Disjoint (Finset.univ.filter (fun i => P i = Pauli.X) ∪
        Finset.univ.filter (fun i => P i = Pauli.Y))
      (Finset.univ.filter (fun i => P i = Pauli.Z)) := by
    rw [Finset.disjoint_left]; intro i hi hz
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hz
    rcases hi with h | h <;> (rw [h] at hz; cases hz)
  have hu : Finset.univ.filter (fun i => P i ≠ Pauli.I) =
      (Finset.univ.filter (fun i => P i = Pauli.X) ∪
        Finset.univ.filter (fun i => P i = Pauli.Y)) ∪
      Finset.univ.filter (fun i => P i = Pauli.Z) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases P i <;> simp
  rw [hu, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]

private lemma pauliFlip_invol (p : Pauli) (b : Bool) : pauliFlip p (pauliFlip p b) = b := by
  cases p <;> cases b <;> rfl

private lemma pauliFlip_not (p : Pauli) (b : Bool) : pauliFlip p (!b) = !(pauliFlip p b) := by
  cases p <;> cases b <;> rfl

private lemma pauliPhase_not (p : Pauli) (b : Bool) :
    pauliPhase p (!b) = (if p = Pauli.Y ∨ p = Pauli.Z then (-1 : ℂ) else 1) * pauliPhase p b := by
  cases p <;> cases b <;> simp [pauliPhase]

private lemma star_pauliPhase (p : Pauli) (b : Bool) :
    star (pauliPhase p b) = pauliPhase p (pauliFlip p b) := by
  cases p <;> cases b <;> simp [pauliPhase, pauliFlip]

private lemma innerProd_hermitian (P : Fin 37 → Pauli) (u v : (Fin 37 → Bool) → ℂ) :
    innerProd v (applyPauli P u) = star (innerProd u (applyPauli P v)) := by
  unfold innerProd applyPauli
  rw [star_sum]
  let e : (Fin 37 → Bool) ≃ (Fin 37 → Bool) :=
    { toFun := fun x i => pauliFlip (P i) (x i)
      invFun := fun x i => pauliFlip (P i) (x i)
      left_inv := fun x => funext fun i => pauliFlip_invol (P i) (x i)
      right_inv := fun x => funext fun i => pauliFlip_invol (P i) (x i) }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, pauliFlip_invol, star_mul', star_star, star_prod, star_pauliPhase]
  ring

private lemma innerProd_bitflip (P : Fin 37 → Pauli) (u v : (Fin 37 → Bool) → ℂ) :
    innerProd (fun x => u (fun i => !x i)) (applyPauli P (fun x => v (fun i => !x i))) =
      (-1 : ℂ) ^ (cntPauli P Pauli.Y + cntPauli P Pauli.Z) * innerProd u (applyPauli P v) := by
  unfold innerProd applyPauli
  rw [Finset.mul_sum]
  let e : (Fin 37 → Bool) ≃ (Fin 37 → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  rw [← Equiv.sum_comp e]
  have hprod_sign :
      ∏ i : Fin 37, (if P i = Pauli.Y ∨ P i = Pauli.Z then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (cntPauli P Pauli.Y + cntPauli P Pauli.Z) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    unfold cntPauli
    have hdisj : Disjoint (Finset.univ.filter (fun i => P i = Pauli.Y))
        (Finset.univ.filter (fun i => P i = Pauli.Z)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, Bool.not_not, pauliFlip_not, pauliPhase_not, Finset.prod_mul_distrib,
    hprod_sign]
  ring

private lemma innerProd_real_phase (P : Fin 37 → Pauli)
    (u v : (Fin 37 → Bool) → ℂ)
    (hu : ∀ x, star (u x) = u x) (hv : ∀ x, star (v x) = v x) :
    star (innerProd u (applyPauli P v)) = (-1 : ℂ) ^ (cntPauli P Pauli.Y) *
      innerProd u (applyPauli P v) := by
  unfold innerProd applyPauli
  rw [star_sum, Finset.mul_sum]
  have hstar_phase : ∀ (p : Pauli) (b : Bool),
      star (pauliPhase p b) = (if p = Pauli.Y then (-1 : ℂ) else 1) * pauliPhase p b := by
    intro p b; cases p <;> cases b <;> simp [pauliPhase]
  have hprod_Y :
      ∏ i : Fin 37, (if P i = Pauli.Y then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (cntPauli P Pauli.Y) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul', hu, hv, star_prod, hstar_phase, Finset.prod_mul_distrib, hprod_Y]
  ring

private lemma weight_flip_mod_two (P : Fin 37 → Pauli) (x : Fin 37 → Bool) :
    (weight (fun i => pauliFlip (P i) (x i))) % 2 =
      (weight x + cntPauli P Pauli.X + cntPauli P Pauli.Y) % 2 := by
  unfold weight cntPauli
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have hsum_mod : ∀ (f g : Fin 37 → ℕ), (∀ i, f i % 2 = g i % 2) →
      (∑ i : Fin 37, f i) % 2 = (∑ i : Fin 37, g i) % 2 := by
    intro f g hfg
    have : ∀ s : Finset (Fin 37), (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have := hfg a
        omega
    exact this Finset.univ
  have hcomb :
      (∑ i : Fin 37, if x i = true then 1 else 0) +
      (∑ i : Fin 37, if P i = Pauli.X then 1 else 0) +
      (∑ i : Fin 37, if P i = Pauli.Y then 1 else 0) =
      ∑ i : Fin 37, ((if x i = true then 1 else 0) +
        (if P i = Pauli.X then 1 else 0) + (if P i = Pauli.Y then 1 else 0)) := by
    simp only [Finset.sum_add_distrib]
  rw [hcomb]
  refine hsum_mod _ _ fun i => ?_
  cases hP : P i <;> cases hx : x i <;> simp [hP, hx, pauliFlip]

/-- Two-qubit swap identity on symmetric vectors: `X⊗X + Y⊗Y + Z⊗Z = I⊗I` on `IsSymmetric u`. -/
private lemma applyPauli_XX_add_YY_add_ZZ (P : Fin 37 → Pauli) (i j : Fin 37) (hij : i ≠ j)
    (hiX : P i = Pauli.X) (hjX : P j = Pauli.X)
    (u : (Fin 37 → Bool) → ℂ) (hu : IsSymmetric u) (y : Fin 37 → Bool) :
    let P_I := Function.update (Function.update P i Pauli.I) j Pauli.I
    let P_Y := Function.update (Function.update P i Pauli.Y) j Pauli.Y
    let P_Z := Function.update (Function.update P i Pauli.Z) j Pauli.Z
    applyPauli P u y = applyPauli P_I u y - applyPauli P_Y u y - applyPauli P_Z u y := by
  intro P_I P_Y P_Z
  have hrest : ∀ (Q : Fin 37 → Pauli) (p : Pauli),
      Q i = p → Q j = p → (∀ k, k ≠ i → k ≠ j → Q k = P k) →
      applyPauli Q u y =
        (∏ k ∈ (Finset.univ.erase i).erase j, pauliPhase (P k) (pauliFlip (P k) (y k))) *
        (pauliPhase p (pauliFlip p (y i)) * pauliPhase p (pauliFlip p (y j))) *
        u (fun k => pauliFlip (Q k) (y k)) := by
    intro Q p hQi hQj hQrest
    unfold applyPauli
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hi_mem : i ∈ (Finset.univ : Finset (Fin 37)) := Finset.mem_univ i
    rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, hQi, hQj]
    have hprod_eq :
        ∏ k ∈ (Finset.univ.erase i).erase j, pauliPhase (Q k) (pauliFlip (Q k) (y k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, pauliPhase (P k) (pauliFlip (P k) (y k)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hQrest k hki hkj]
    rw [hprod_eq]; ring
  have hP := hrest P Pauli.X hiX hjX (fun _ _ _ => rfl)
  have hPI := hrest P_I Pauli.I (by simp [P_I, hij]) (by simp [P_I])
    (fun k hki hkj => by simp [P_I, hki, hkj])
  have hPY := hrest P_Y Pauli.Y (by simp [P_Y, hij]) (by simp [P_Y])
    (fun k hki hkj => by simp [P_Y, hki, hkj])
  have hPZ := hrest P_Z Pauli.Z (by simp [P_Z, hij]) (by simp [P_Z])
    (fun k hki hkj => by simp [P_Z, hki, hkj])
  have hflip_XY : (fun k => pauliFlip (P_Y k) (y k)) = (fun k => pauliFlip (P k) (y k)) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [P_Y, hjX, pauliFlip]
    · by_cases hki : k = i
      · subst hki; simp [P_Y, hij, hiX, pauliFlip]
      · simp [P_Y, hki, hkj]
  have hflip_IZ : (fun k => pauliFlip (P_Z k) (y k)) = (fun k => pauliFlip (P_I k) (y k)) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [P_Z, P_I, pauliFlip]
    · by_cases hki : k = i
      · subst hki; simp [P_Z, P_I, hij, pauliFlip]
      · simp [P_Z, P_I, hki, hkj]
  rw [hP, hPI, hPY, hPZ, hflip_XY, hflip_IZ]
  cases hyi : y i <;> cases hyj : y j
  · simp [pauliFlip, pauliPhase]
  · have hswap_u :
        u (fun k => pauliFlip (P k) (y k)) = u (fun k => pauliFlip (P_I k) (y k)) := by
      have heq : (fun k => pauliFlip (P k) (y k)) =
          (fun k => pauliFlip (P_I k) (y k)) ∘ Equiv.swap i j := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [P_I, hij, hjX, hyi, hyj, pauliFlip]
        · by_cases hki : k = i
          · subst hki; simp [P_I, hiX, hyi, hyj, pauliFlip]
          · simp [P_I, hki, hkj, Equiv.swap_apply_of_ne_of_ne]
      rw [heq, hu (Equiv.swap i j)]
    rw [hswap_u]; simp [pauliFlip, pauliPhase]
  · have hswap_u :
        u (fun k => pauliFlip (P k) (y k)) = u (fun k => pauliFlip (P_I k) (y k)) := by
      have heq : (fun k => pauliFlip (P k) (y k)) =
          (fun k => pauliFlip (P_I k) (y k)) ∘ Equiv.swap i j := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [P_I, hij, hjX, hyi, hyj, pauliFlip]
        · by_cases hki : k = i
          · subst hki; simp [P_I, hiX, hyi, hyj, pauliFlip]
          · simp [P_I, hki, hkj, Equiv.swap_apply_of_ne_of_ne]
      rw [heq, hu (Equiv.swap i j)]
    rw [hswap_u]; simp [pauliFlip, pauliPhase]
  · simp [pauliFlip, pauliPhase]

/-! ### Part 4: Combinatorial powerset reduction to `rawCoeff` -/

private lemma sum_bool_by_weight (f : ℕ → ℂ) :
    (∑ x : Fin 37 → Bool, f (weight x)) =
      ∑ r ∈ Finset.range 38, (Nat.choose 37 r : ℂ) * f r := by
  let e : (Fin 37 → Bool) ≃ Finset (Fin 37) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun s => by ext i; simp }
  have hw : ∀ x : Fin 37 → Bool, weight x = (e x).card := fun _ => rfl
  simp_rw [hw]
  rw [Equiv.sum_comp e (fun s => f s.card)]
  have huniv : (Finset.univ : Finset (Finset (Fin 37))) =
      (Finset.range 38).biUnion (fun r => Finset.univ.powersetCard r) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  rw [huniv, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin 37)).powersetCard r, f s.card = f r := by
      intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_powersetCard.mp hs1).2.symm.trans (Finset.mem_powersetCard.mp hs2).2)

set_option maxRecDepth 2048 in
private lemma innerProd_powerset_eval (P : Fin 37 → Pauli)
    (a : ℕ → ℝ) (ha_odd : ∀ w, w % 2 = 1 → a w = 0)
    (isDiag : Bool) :
    let nX := cntPauli P Pauli.X
    let nY := cntPauli P Pauli.Y
    let nZ := cntPauli P Pauli.Z
    innerProd (fun x => (a (weight x) : ℂ))
      (applyPauli P (fun x => (a (if isDiag then weight x else 37 - weight x) : ℂ))) =
      Complex.I ^ nY *
        ∑ i : Fin 19, ∑ j : Fin 19,
          (rawCoeff isDiag nX nY nZ i j : ℂ) *
            ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) := by
  intro nX nY nZ
  let SX := Finset.univ.filter (fun i : Fin 37 => P i = Pauli.X)
  let SY := Finset.univ.filter (fun i : Fin 37 => P i = Pauli.Y)
  let SZ := Finset.univ.filter (fun i : Fin 37 => P i = Pauli.Z)
  let SI := Finset.univ.filter (fun i : Fin 37 => P i = Pauli.I)
  have hcardX : SX.card = nX := rfl
  have hcardY : SY.card = nY := rfl
  have hcardZ : SZ.card = nZ := rfl
  have hdisjXY : Disjoint SX SY := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
  have hdisjXYZ : Disjoint (SX ∪ SY) SZ := by
    rw [Finset.disjoint_left]; intro i hi hz
    simp only [SX, SY, SZ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hz
    rcases hi with h | h <;> (rw [h] at hz; cases hz)
  have hdisjXYZI : Disjoint (SX ∪ SY ∪ SZ) SI := by
    rw [Finset.disjoint_left]; intro i hi hI
    simp only [SX, SY, SZ, SI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hI
    rcases hi with (h | h) | h <;> (rw [h] at hI; cases hI)
  have hunion : SX ∪ SY ∪ SZ ∪ SI = Finset.univ := by
    ext i; simp only [SX, SY, SZ, SI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases P i <;> tauto
  have hcardI : SI.card = 37 - nX - nY - nZ := by
    have htot : SX.card + SY.card + SZ.card + SI.card = 37 := by
      rw [← Finset.card_union_of_disjoint hdisjXY, ← Finset.card_union_of_disjoint hdisjXYZ,
        ← Finset.card_union_of_disjoint hdisjXYZI, hunion]
      simp
    omega
  have hXle : nX ≤ 37 := by
    calc nX = SX.card := rfl
      _ ≤ (Finset.univ : Finset (Fin 37)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 37 := by rw [Finset.card_univ, Fintype.card_fin]
  have hYle : nY ≤ 37 := by
    calc nY = SY.card := rfl
      _ ≤ (Finset.univ : Finset (Fin 37)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 37 := by rw [Finset.card_univ, Fintype.card_fin]
  have hZle : nZ ≤ 37 := by
    calc nZ = SZ.card := rfl
      _ ≤ (Finset.univ : Finset (Fin 37)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 37 := by rw [Finset.card_univ, Fintype.card_fin]
  have hIle : 37 - nX - nY - nZ ≤ 37 := by omega
  -- Bijection `(Fin 37 → Bool) ≃ SX.powerset × SY.powerset × SZ.powerset × SI.powerset`
  let S4 := ((SX.powerset ×ˢ SY.powerset) ×ˢ SZ.powerset) ×ˢ SI.powerset
  have hbij :
      innerProd (fun x => (a (weight x) : ℂ))
        (applyPauli P (fun x => (a (if isDiag then weight x else 37 - weight x) : ℂ))) =
      ∑ t ∈ S4,
        Complex.I ^ nY * (-1 : ℂ) ^ (nY - t.1.1.2.card + t.1.2.card) *
          ((a (t.1.1.1.card + t.1.1.2.card + t.1.2.card + t.2.card) : ℂ) *
            (a (if isDiag then (nX - t.1.1.1.card) + (nY - t.1.1.2.card) + t.1.2.card + t.2.card
                else 37 - ((nX - t.1.1.1.card) + (nY - t.1.1.2.card) + t.1.2.card + t.2.card)) : ℂ)) := by
    unfold innerProd applyPauli
    refine Finset.sum_bij
      (fun x _ => (((SX.filter (fun i => x i = true), SY.filter (fun i => x i = true)),
        SZ.filter (fun i => x i = true)), SI.filter (fun i => x i = true))) ?_ ?_ ?_ ?_
    · intro x _
      simp only [S4, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
        Finset.filter_subset _ _⟩, Finset.filter_subset _ _⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hz⟩, hI⟩
      funext i
      cases hPi : P i
      · have hiI : i ∈ SI := by simp [SI, hPi]
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.mp hI i
          simpa [hiI] using this
        cases hx' : x i <;> cases hy' : y i <;> simp_all
      · have hiX : i ∈ SX := by simp [SX, hPi]
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.mp hx i
          simpa [hiX] using this
        cases hx' : x i <;> cases hy' : y i <;> simp_all
      · have hiY : i ∈ SY := by simp [SY, hPi]
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.mp hy i
          simpa [hiY] using this
        cases hx' : x i <;> cases hy' : y i <;> simp_all
      · have hiZ : i ∈ SZ := by simp [SZ, hPi]
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.mp hz i
          simpa [hiZ] using this
        cases hx' : x i <;> cases hy' : y i <;> simp_all
    · rintro ⟨⟨⟨AX, AY⟩, AZ⟩, AI⟩ ht
      simp only [S4, Finset.mem_product, Finset.mem_powerset] at ht
      rcases ht with ⟨⟨⟨hAX, hAY⟩, hAZ⟩, hAI⟩
      let f0 : Fin 37 → Bool := fun i => decide (i ∈ AX ∨ i ∈ AY ∨ i ∈ AZ ∨ i ∈ AI)
      refine ⟨f0, Finset.mem_univ f0, ?_⟩
      dsimp only [f0]
      have hsub_disj : ∀ (A B : Finset (Fin 37)), Disjoint A B → ∀ (C : Finset (Fin 37)), C ⊆ B →
          ∀ i ∈ A, i ∉ C := fun A B hAB C hCB i hiA hiC =>
        (Finset.disjoint_left.mp hAB hiA) (hCB hiC)
      have hdisjXZ : Disjoint SX SZ := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hdisjYZ : Disjoint SY SZ := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hdisjXI : Disjoint SX SI := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hdisjYI : Disjoint SY SI := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hdisjZI : Disjoint SZ SI := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      simp only [Prod.mk.injEq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hiX, h | h | h | h⟩
          · exact h
          · exact absurd h (hsub_disj _ _ hdisjXY _ hAY i hiX)
          · exact absurd h (hsub_disj _ _ hdisjXZ _ hAZ i hiX)
          · exact absurd h (hsub_disj _ _ hdisjXI _ hAI i hiX)
        · intro hi; exact ⟨hAX hi, Or.inl hi⟩
      · ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hiY, h | h | h | h⟩
          · exact absurd h (hsub_disj _ _ hdisjXY.symm _ hAX i hiY)
          · exact h
          · exact absurd h (hsub_disj _ _ hdisjYZ _ hAZ i hiY)
          · exact absurd h (hsub_disj _ _ hdisjYI _ hAI i hiY)
        · intro hi; exact ⟨hAY hi, Or.inr (Or.inl hi)⟩
      · ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hiZ, h | h | h | h⟩
          · exact absurd h (hsub_disj _ _ hdisjXZ.symm _ hAX i hiZ)
          · exact absurd h (hsub_disj _ _ hdisjYZ.symm _ hAY i hiZ)
          · exact h
          · exact absurd h (hsub_disj _ _ hdisjZI _ hAI i hiZ)
        · intro hi; exact ⟨hAZ hi, Or.inr (Or.inr (Or.inl hi))⟩
      · ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hiI, h | h | h | h⟩
          · exact absurd h (hsub_disj _ _ hdisjXI.symm _ hAX i hiI)
          · exact absurd h (hsub_disj _ _ hdisjYI.symm _ hAY i hiI)
          · exact absurd h (hsub_disj _ _ hdisjZI.symm _ hAZ i hiI)
          · exact h
        · intro hi; exact ⟨hAI hi, Or.inr (Or.inr (Or.inr hi))⟩
    · intro x _
      dsimp only
      have hw1 : weight x =
          (SX.filter (fun i => x i = true)).card + (SY.filter (fun i => x i = true)).card +
          (SZ.filter (fun i => x i = true)).card + (SI.filter (fun i => x i = true)).card := by
        unfold weight
        rw [← hunion, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXYZI),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXYZ),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXY)]
      have hwf : weight (fun i => pauliFlip (P i) (x i)) =
          (nX - (SX.filter (fun i => x i = true)).card) +
          (nY - (SY.filter (fun i => x i = true)).card) +
          (SZ.filter (fun i => x i = true)).card + (SI.filter (fun i => x i = true)).card := by
        unfold weight
        rw [← hunion, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXYZI),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXYZ),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjXY)]
        have hFX : (SX.filter (fun i => pauliFlip (P i) (x i) = true)).card =
            nX - (SX.filter (fun i => x i = true)).card := by
          have heq : SX.filter (fun i => pauliFlip (P i) (x i) = true) =
              SX \ (SX.filter (fun i => x i = true)) := by
            ext i; simp only [SX, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hP, hf⟩; rw [hP] at hf; refine ⟨hP, fun ⟨_, ht⟩ => by simp [ht, pauliFlip] at hf⟩
            · rintro ⟨hP, hnt⟩; refine ⟨hP, ?_⟩
              cases hx : x i
              · simp [hP, pauliFlip]
              · exact absurd ⟨hP, hx⟩ hnt
          rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcardX]
        have hFY : (SY.filter (fun i => pauliFlip (P i) (x i) = true)).card =
            nY - (SY.filter (fun i => x i = true)).card := by
          have heq : SY.filter (fun i => pauliFlip (P i) (x i) = true) =
              SY \ (SY.filter (fun i => x i = true)) := by
            ext i; simp only [SY, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hP, hf⟩; rw [hP] at hf; refine ⟨hP, fun ⟨_, ht⟩ => by simp [ht, pauliFlip] at hf⟩
            · rintro ⟨hP, hnt⟩; refine ⟨hP, ?_⟩
              cases hx : x i
              · simp [hP, pauliFlip]
              · exact absurd ⟨hP, hx⟩ hnt
          rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcardY]
        have hFZ : SZ.filter (fun i => pauliFlip (P i) (x i) = true) =
            SZ.filter (fun i => x i = true) := by
          ext i; simp only [SZ, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> (rintro ⟨hP, h⟩; exact ⟨hP, by simpa [hP, pauliFlip] using h⟩)
        have hFI : SI.filter (fun i => pauliFlip (P i) (x i) = true) =
            SI.filter (fun i => x i = true) := by
          ext i; simp only [SI, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> (rintro ⟨hP, h⟩; exact ⟨hP, by simpa [hP, pauliFlip] using h⟩)
        rw [hFX, hFY, hFZ, hFI]
      have hphase : (∏ i : Fin 37, pauliPhase (P i) (pauliFlip (P i) (x i))) =
          Complex.I ^ nY * (-1 : ℂ) ^ (nY - (SY.filter (fun i => x i = true)).card +
            (SZ.filter (fun i => x i = true)).card) := by
        rw [← hunion, Finset.prod_union hdisjXYZI, Finset.prod_union hdisjXYZ,
          Finset.prod_union hdisjXY]
        have hpX : ∏ i ∈ SX, pauliPhase (P i) (pauliFlip (P i) (x i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hP : P i = Pauli.X := (Finset.mem_filter.mp hi).2
            simp [hP, pauliPhase]
        have hpI : ∏ i ∈ SI, pauliPhase (P i) (pauliFlip (P i) (x i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hP : P i = Pauli.I := (Finset.mem_filter.mp hi).2
            simp [hP, pauliPhase]
        have hpZ : ∏ i ∈ SZ, pauliPhase (P i) (pauliFlip (P i) (x i)) =
            (-1 : ℂ) ^ (SZ.filter (fun i => x i = true)).card := by
          have heq : ∏ i ∈ SZ, pauliPhase (P i) (pauliFlip (P i) (x i)) =
              ∏ i ∈ SZ, if x i = true then (-1 : ℂ) else 1 := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hP : P i = Pauli.Z := (Finset.mem_filter.mp hi).2
            cases x i <;> simp [hP, pauliFlip, pauliPhase]
          rw [heq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hpY : ∏ i ∈ SY, pauliPhase (P i) (pauliFlip (P i) (x i)) =
            Complex.I ^ nY * (-1 : ℂ) ^ (nY - (SY.filter (fun i => x i = true)).card) := by
          have heq : ∏ i ∈ SY, pauliPhase (P i) (pauliFlip (P i) (x i)) =
              ∏ i ∈ SY, (Complex.I * if x i = true then (1 : ℂ) else -1) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hP : P i = Pauli.Y := (Finset.mem_filter.mp hi).2
            cases x i <;> simp [hP, pauliFlip, pauliPhase]
          rw [heq, Finset.prod_mul_distrib, Finset.prod_const, hcardY, Finset.prod_ite,
            Finset.prod_const_one, one_mul, Finset.prod_const]
          refine congrArg (fun k => Complex.I ^ nY * (-1 : ℂ) ^ k) ?_
          have hdisjY : Disjoint (SY.filter (fun i => x i = true))
              (SY.filter (fun i => ¬ x i = true)) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
          have hunionY : SY.filter (fun i => x i = true) ∪
              SY.filter (fun i => ¬ x i = true) = SY := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hfc : (SY.filter (fun i => x i = true)).card +
              (SY.filter (fun i => ¬ x i = true)).card = SY.card := by
            rw [← Finset.card_union_of_disjoint hdisjY, hunionY]
          omega
        rw [hpX, hpI, hpZ, hpY, one_mul, mul_one, mul_assoc, ← pow_add]
      rw [hphase, hw1, hwf]
      have hstar : star (a ((SX.filter (fun i => x i = true)).card +
          (SY.filter (fun i => x i = true)).card +
          (SZ.filter (fun i => x i = true)).card +
          (SI.filter (fun i => x i = true)).card) : ℂ) =
          (a ((SX.filter (fun i => x i = true)).card +
          (SY.filter (fun i => x i = true)).card +
          (SZ.filter (fun i => x i = true)).card +
          (SI.filter (fun i => x i = true)).card) : ℂ) := by simp
      rw [hstar]
      ring
  -- Group each powerset by cardinality
  have hgroup : ∀ (A : Finset (Fin 37)) (g : ℕ → ℂ),
      (∑ s ∈ A.powerset, g s.card) =
        ∑ r ∈ Finset.range (A.card + 1), (Nat.choose A.card r : ℂ) * g r := by
    intro A g
    have hpow : A.powerset = (Finset.range (A.card + 1)).biUnion (fun r => A.powersetCard r) := by
      ext s
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hs; exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_card hs), hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩; exact hs
    rw [hpow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hc : ∀ s ∈ A.powersetCard r, g s.card = g r := fun s hs => by
        rw [(Finset.mem_powersetCard.mp hs).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      exact hne ((Finset.mem_powersetCard.mp hs1).2.symm.trans (Finset.mem_powersetCard.mp hs2).2)
  have h4sum :
      (∑ t ∈ S4,
        Complex.I ^ nY * (-1 : ℂ) ^ (nY - t.1.1.2.card + t.1.2.card) *
          ((a (t.1.1.1.card + t.1.1.2.card + t.1.2.card + t.2.card) : ℂ) *
            (a (if isDiag then (nX - t.1.1.1.card) + (nY - t.1.1.2.card) + t.1.2.card + t.2.card
                else 37 - ((nX - t.1.1.1.card) + (nY - t.1.1.2.card) + t.1.2.card + t.2.card)) : ℂ))) =
      Complex.I ^ nY *
      ∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
      ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
        ((-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
          (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)) *
          ((a (rx + ry + rz + ri) : ℂ) *
            (a (if isDiag then (nX - rx) + (nY - ry) + rz + ri
                else 37 - ((nX - rx) + (nY - ry) + rz + ri)) : ℂ)) := by
    dsimp only [S4]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    have step1 := fun (sx sy sz : Finset (Fin 37)) =>
      hgroup SI (fun ri =>
        Complex.I ^ nY * (-1 : ℂ) ^ (nY - sy.card + sz.card) *
          ((a (sx.card + sy.card + sz.card + ri) : ℂ) *
            (a (if isDiag then (nX - sx.card) + (nY - sy.card) + sz.card + ri
                else 37 - ((nX - sx.card) + (nY - sy.card) + sz.card + ri)) : ℂ)))
    simp_rw [step1]
    have step2 := fun (sx sy : Finset (Fin 37)) =>
      hgroup SZ (fun rz =>
        ∑ ri ∈ Finset.range (SI.card + 1), (Nat.choose SI.card ri : ℂ) *
          (Complex.I ^ nY * (-1 : ℂ) ^ (nY - sy.card + rz) *
            ((a (sx.card + sy.card + rz + ri) : ℂ) *
              (a (if isDiag then (nX - sx.card) + (nY - sy.card) + rz + ri
                  else 37 - ((nX - sx.card) + (nY - sy.card) + rz + ri)) : ℂ))))
    simp_rw [step2]
    have step3 := fun (sx : Finset (Fin 37)) =>
      hgroup SY (fun ry =>
        ∑ rz ∈ Finset.range (SZ.card + 1), (Nat.choose SZ.card rz : ℂ) *
          ∑ ri ∈ Finset.range (SI.card + 1), (Nat.choose SI.card ri : ℂ) *
            (Complex.I ^ nY * (-1 : ℂ) ^ (nY - ry + rz) *
              ((a (sx.card + ry + rz + ri) : ℂ) *
                (a (if isDiag then (nX - sx.card) + (nY - ry) + rz + ri
                    else 37 - ((nX - sx.card) + (nY - ry) + rz + ri)) : ℂ))))
    simp_rw [step3]
    rw [hgroup SX (fun rx =>
      ∑ ry ∈ Finset.range (SY.card + 1), (Nat.choose SY.card ry : ℂ) *
        ∑ rz ∈ Finset.range (SZ.card + 1), (Nat.choose SZ.card rz : ℂ) *
          ∑ ri ∈ Finset.range (SI.card + 1), (Nat.choose SI.card ri : ℂ) *
            (Complex.I ^ nY * (-1 : ℂ) ^ (nY - ry + rz) *
              ((a (rx + ry + rz + ri) : ℂ) *
                (a (if isDiag then (nX - rx) + (nY - ry) + rz + ri
                    else 37 - ((nX - rx) + (nY - ry) + rz + ri)) : ℂ))))]
    rw [hcardX, hcardY, hcardZ, hcardI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rx _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ry _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rz _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ri _ => ?_
    set A1 : ℂ := (a (rx + ry + rz + ri) : ℂ) *
      (a (if isDiag then (nX - rx) + (nY - ry) + rz + ri
          else 37 - ((nX - rx) + (nY - ry) + rz + ri)) : ℂ)
    set cI : ℂ := Complex.I ^ nY
    set cS : ℂ := (-1 : ℂ) ^ (nY - ry + rz)
    set cX : ℂ := (Nat.choose nX rx : ℂ)
    set cY : ℂ := (Nat.choose nY ry : ℂ)
    set cZ : ℂ := (Nat.choose nZ rz : ℂ)
    set cN : ℂ := (Nat.choose (37 - nX - nY - nZ) ri : ℂ)
    change cX * (cY * (cZ * (cN * (cI * cS * A1)))) =
      cI * (cS * cX * cY * cZ * cN * A1)
    ring
  refine hbij.trans (h4sum.trans (congrArg (Complex.I ^ nY * ·) ?_))
  -- Rewrite `rawCoeff` as the 4-fold sum filtered by `w1 = 2*i` and `w2 = 2*j`
  have hraw_eq : ∀ i j : Fin 19,
      (rawCoeff isDiag nX nY nZ i j : ℂ) =
      ∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
      ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
        if rx + ry + rz + ri = 2 * i.val ∧
            (if isDiag then (nX - rx) + (nY - ry) + rz + ri
             else 37 - ((nX - rx) + (nY - ry) + rz + ri)) = 2 * j.val then
          (-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
            (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)
        else 0 := by
    intro i j
    have hfold_range : ∀ (m : ℕ) (f : ℕ → ℤ),
        (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range m, f k := by
      intro m f
      rw [foldl_add_eq, zero_add]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ih, Finset.sum_range_succ]
    unfold rawCoeff
    dsimp only
    rw [hfold_range]
    push_cast
    refine Finset.sum_congr rfl fun rx hrx => ?_
    have hrx_le : rx ≤ nX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrx)
    have hcx : (choose37 nX rx : ℂ) = (Nat.choose nX rx : ℂ) := by
      exact_mod_cast choose37_eq_choose nX hXle rx (by omega)
    let lhs : ℕ := if isDiag then nX + nY + 2 * i.val else 2 * i.val + 2 * j.val + nX + nY
    let rhs : ℕ := if isDiag then 2 * j.val + 2 * rx else 37 + 2 * rx
    -- Inner sum over ry, rz, ri for fixed rx:
    have hcond_iff : ∀ ry ≤ nY, ∀ rz ≤ nZ, ∀ ri ≤ 37 - nX - nY - nZ,
        (rx + ry + rz + ri = 2 * i.val ∧
          (if isDiag then (nX - rx) + (nY - ry) + rz + ri
           else 37 - ((nX - rx) + (nY - ry) + rz + ri)) = 2 * j.val) ↔
        (rhs ≤ lhs ∧ (lhs - rhs) % 2 = 0 ∧ ry = (lhs - rhs) / 2 ∧
          rx + ry + rz ≤ 2 * i.val ∧ ri = 2 * i.val - (rx + ry + rz)) := by
      intro ry hry rz hrz ri hri
      have htot_le : nX + nY + nZ ≤ 37 := by
        have htot : SX.card + SY.card + SZ.card + SI.card = 37 := by
          rw [← Finset.card_union_of_disjoint hdisjXY, ← Finset.card_union_of_disjoint hdisjXYZ,
            ← Finset.card_union_of_disjoint hdisjXYZI, hunion]; simp
        omega
      cases isDiag <;> simp only [lhs, rhs, Bool.false_eq_true, ↓reduceIte] <;> omega
    by_cases h1 : rhs ≤ lhs ∧ (lhs - rhs) % 2 = 0
    · simp only [lhs, rhs] at h1
      rw [if_pos h1]
      set ry0 := (lhs - rhs) / 2
      by_cases hry0 : ry0 ≤ nY
      · rw [if_pos hry0, hfold_range]
        push_cast
        symm
        rw [Finset.sum_eq_single ry0]
        · symm
          have hcy : (choose37 nY ry0 : ℂ) = (Nat.choose nY ry0 : ℂ) := by
            exact_mod_cast choose37_eq_choose nY hYle ry0 (by omega)
          refine Finset.sum_congr rfl fun rz hrz => ?_
          have hrz_le : rz ≤ nZ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrz)
          by_cases hsum_le : rx + ry0 + rz ≤ 2 * i.val
          · rw [if_pos hsum_le]
            set ri0 := 2 * i.val - (rx + ry0 + rz)
            by_cases hri0 : ri0 ≤ 37 - nX - nY - nZ
            · rw [if_pos hri0, Finset.sum_eq_single ri0]
              · have hcond : rx + ry0 + rz + ri0 = 2 * i.val ∧
                    (if isDiag then (nX - rx) + (nY - ry0) + rz + ri0
                     else 37 - ((nX - rx) + (nY - ry0) + rz + ri0)) = 2 * j.val :=
                  (hcond_iff ry0 hry0 rz hrz_le ri0 hri0).mpr ⟨h1.1, h1.2, rfl, hsum_le, rfl⟩
                rw [if_pos hcond]
                have hcz : (choose37 nZ rz : ℂ) = (Nat.choose nZ rz : ℂ) := by
                  exact_mod_cast choose37_eq_choose nZ hZle rz (by omega)
                have hci : (choose37 (37 - nX - nY - nZ) ri0 : ℂ) =
                    (Nat.choose (37 - nX - nY - nZ) ri0 : ℂ) := by
                  exact_mod_cast choose37_eq_choose (37 - nX - nY - nZ) hIle ri0 (by omega)
                have hsgn : ((if (nY - ry0 + rz) % 2 = 1 then (-1 : ℤ) else 1) : ℂ) =
                    (-1 : ℂ) ^ (nY - ry0 + rz) := by
                  rcases Nat.even_or_odd' (nY - ry0 + rz) with ⟨t, ht | ht⟩
                  · rw [ht]; simp [pow_mul]
                  · rw [ht]; simp [pow_add, pow_mul]
                rw [hcx, hcy, hcz, hci]
                have hsgn' : (if (nY - ry0 + rz) % 2 = 1 then (-1 : ℂ) else 1) =
                    (-1 : ℂ) ^ (nY - ry0 + rz) := by simpa using hsgn
                rw [hsgn']
              · intro ri hri hne
                rw [if_neg]; intro hc
                have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
                exact hne ((hcond_iff ry0 hry0 rz hrz_le ri hri_le).mp hc).2.2.2.2
              · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hri0)) hmem
            · rw [if_neg hri0]
              symm; apply Finset.sum_eq_zero; intro ri hri
              rw [if_neg]; intro hc
              have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
              have hri_eq := ((hcond_iff ry0 hry0 rz hrz_le ri hri_le).mp hc).2.2.2.2
              omega
          · rw [if_neg hsum_le]
            symm; apply Finset.sum_eq_zero; intro ri hri
            rw [if_neg]; intro hc
            have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
            exact hsum_le ((hcond_iff ry0 hry0 rz hrz_le ri hri_le).mp hc).2.2.2.1
        · intro ry hry hne
          apply Finset.sum_eq_zero; intro rz hrz
          apply Finset.sum_eq_zero; intro ri hri
          rw [if_neg]; intro hc
          have hry_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hry)
          have hrz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrz)
          have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
          exact hne ((hcond_iff ry hry_le rz hrz_le ri hri_le).mp hc).2.2.1
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hry0)) hmem
      · rw [if_neg hry0]
        symm
        apply Finset.sum_eq_zero; intro ry hry
        apply Finset.sum_eq_zero; intro rz hrz
        apply Finset.sum_eq_zero; intro ri hri
        rw [if_neg]; intro hc
        have hry_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hry)
        have hrz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrz)
        have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
        have hry_eq := ((hcond_iff ry hry_le rz hrz_le ri hri_le).mp hc).2.2.1
        omega
    · rw [if_neg h1]
      symm
      apply Finset.sum_eq_zero; intro ry hry
      apply Finset.sum_eq_zero; intro rz hrz
      apply Finset.sum_eq_zero; intro ri hri
      rw [if_neg]; intro hc
      have hry_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hry)
      have hrz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrz)
      have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
      have h1' := (hcond_iff ry hry_le rz hrz_le ri hri_le).mp hc
      exact h1 ⟨h1'.1, h1'.2.1⟩
  -- Swap sums: `∑ rx, ry, rz, ri` equals `∑ i, j` of filtered terms because `a` vanishes on odd weights
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [hraw_eq, Finset.sum_mul]
  have hswap_all :
      (∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
       ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
        ((-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
          (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)) *
          ((a (rx + ry + rz + ri) : ℂ) *
            (a (if isDiag then (nX - rx) + (nY - ry) + rz + ri
                else 37 - ((nX - rx) + (nY - ry) + rz + ri)) : ℂ))) =
      ∑ j : Fin 19, ∑ i : Fin 19,
        ∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
        ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
          (if rx + ry + rz + ri = 2 * i.val ∧
              (if isDiag then (nX - rx) + (nY - ry) + rz + ri
               else 37 - ((nX - rx) + (nY - ry) + rz + ri)) = 2 * j.val then
            (-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
              (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)
          else 0) * ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) := by
    have hcomm6 :
        (∑ j : Fin 19, ∑ i : Fin 19,
          ∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
          ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
            (if rx + ry + rz + ri = 2 * i.val ∧
                (if isDiag then (nX - rx) + (nY - ry) + rz + ri
                 else 37 - ((nX - rx) + (nY - ry) + rz + ri)) = 2 * j.val then
              (-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
                (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)
            else 0) * ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ))) =
        ∑ rx ∈ Finset.range (nX + 1), ∑ ry ∈ Finset.range (nY + 1),
        ∑ rz ∈ Finset.range (nZ + 1), ∑ ri ∈ Finset.range (37 - nX - nY - nZ + 1),
          ∑ j : Fin 19, ∑ i : Fin 19,
            (if rx + ry + rz + ri = 2 * i.val ∧
                (if isDiag then (nX - rx) + (nY - ry) + rz + ri
                 else 37 - ((nX - rx) + (nY - ry) + rz + ri)) = 2 * j.val then
              (-1 : ℂ) ^ (nY - ry + rz) * (Nat.choose nX rx : ℂ) * (Nat.choose nY ry : ℂ) *
                (Nat.choose nZ rz : ℂ) * (Nat.choose (37 - nX - nY - nZ) ri : ℂ)
            else 0) * ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) := by
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
        arg 2; ext rx; rw [Finset.sum_comm]
        arg 2; ext ry; rw [Finset.sum_comm]
        arg 2; ext rz; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext rx; rw [Finset.sum_comm]
        arg 2; ext ry; rw [Finset.sum_comm]
        arg 2; ext rz; rw [Finset.sum_comm]
    rw [hcomm6]
    refine Finset.sum_congr rfl fun rx hrx => Finset.sum_congr rfl fun ry hry =>
      Finset.sum_congr rfl fun rz hrz => Finset.sum_congr rfl fun ri hri => ?_
    have hrx_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrx)
    have hry_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hry)
    have hrz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrz)
    have hri_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hri)
    have htot : SX.card + SY.card + SZ.card + SI.card = 37 := by
      rw [← Finset.card_union_of_disjoint hdisjXY, ← Finset.card_union_of_disjoint hdisjXYZ,
        ← Finset.card_union_of_disjoint hdisjXYZI, hunion]; simp
    set w1 := rx + ry + rz + ri
    set w2 := if isDiag then (nX - rx) + (nY - ry) + rz + ri
      else 37 - ((nX - rx) + (nY - ry) + rz + ri)
    have hw1_le : w1 ≤ 37 := by omega
    have hw2_le : w2 ≤ 37 := by cases isDiag <;> simp only [w2, Bool.false_eq_true, ↓reduceIte] <;> omega
    by_cases hev1 : w1 % 2 = 0
    · by_cases hev2 : w2 % 2 = 0
      · let i0 : Fin 19 := ⟨w1 / 2, by omega⟩
        let j0 : Fin 19 := ⟨w2 / 2, by omega⟩
        symm
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single i0]
          · have hi0 : w1 = 2 * i0.val := by dsimp [i0]; omega
            have hj0 : w2 = 2 * j0.val := by dsimp [j0]; omega
            rw [if_pos ⟨hi0, hj0⟩, ← hi0, ← hj0]
          · intro i _ hne
            rw [if_neg (by rintro ⟨hi, _⟩; exact hne (Fin.ext (by dsimp [i0]; omega))), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · intro j _ hne
          apply Finset.sum_eq_zero; intro i _
          rw [if_neg (by rintro ⟨_, hj⟩; exact hne (Fin.ext (by dsimp [j0]; omega))), zero_mul]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · have hodd2 : w2 % 2 = 1 := by omega
        rw [ha_odd w2 hodd2, Complex.ofReal_zero, mul_zero, mul_zero]
        symm; apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg (by rintro ⟨_, hj⟩; omega), zero_mul]
    · have hodd1 : w1 % 2 = 1 := by omega
      rw [ha_odd w1 hodd1, Complex.ofReal_zero, zero_mul, mul_zero]
      symm; apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro i _
      rw [if_neg (by rintro ⟨hi, _⟩; omega), zero_mul]
  exact hswap_all

/-! ### Part 5: Final assembly of `OMA.R_minimum_symmetric_qubit_code_three_errors_R1.H1` -/

private theorem admissible_37 : Admissible 37 := by
  obtain ⟨yStar, hyStar⟩ := exists_root
  let a : ℕ → ℝ := fun w =>
    if h : w % 2 = 0 ∧ w / 2 < 19 then
      yStar ⟨w / 2, h.2⟩ / (2 : ℝ) ^ (ek ⟨w / 2, h.2⟩)
    else 0
  have ha_odd : ∀ w, w % 2 = 1 → a w = 0 := by
    intro w hw; simp [a, hw]
  have ha_even : ∀ i : Fin 19, a (2 * i.val) = yStar i / (2 : ℝ) ^ (ek i) := by
    intro i
    have hcond : (2 * i.val) % 2 = 0 ∧ (2 * i.val) / 2 < 19 := ⟨by omega, by omega⟩
    simp only [a, hcond, and_self, ↓reduceDIte]
    have hidx : (⟨(2 * i.val) / 2, hcond.2⟩ : Fin 19) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
  let c : Fin 2 → (Fin 37 → Bool) → ℂ := fun b x =>
    if b = 0 then (a (weight x) : ℂ) else (a (37 - weight x) : ℂ)
  have hc0 : ∀ x, c 0 x = (a (weight x) : ℂ) := fun _ => rfl
  have hc1 : ∀ x, c 1 x = c 0 (fun i => !x i) := by
    intro x; simp [c, weight_not]
  have hc_real : ∀ b x, star (c b x) = c b x := by
    intro b x; fin_cases b <;> simp [c]
  have hsym : ∀ b : Fin 2, IsSymmetric (c b) := by
    intro b σ x; fin_cases b <;> simp [c, weight_comp_perm]
  -- Scaled quadratic identity linking `rawCoeff` sums to `F yStar m = 0`
  have hraw_zero : ∀ m : Fin 18,
      let spec := eqSpec m
      ∑ i : Fin 19, ∑ j : Fin 19,
        (rawCoeff spec.1 spec.2.1 spec.2.2.1 spec.2.2.2 i j : ℂ) *
          ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) = 0 := by
    intro m
    dsimp only
    have hm19 : (⟨m.val, by omega⟩ : Fin 19).val < 18 := m.2
    have hFm : F yStar ⟨m.val, by omega⟩ = 0 := hyStar ⟨m.val, by omega⟩
    unfold F at hFm
    have hne18 : ¬ (m.val = 18) := by omega
    simp only [hne18, ↓reduceIte, sub_zero] at hFm
    have hQpos : (DEN_QR : ℝ) ≠ 0 := by unfold DEN_QR; positivity
    have hsumR : ∑ i : Fin 19, ∑ j : Fin 19,
        (rawCoeff (eqSpec m).1 (eqSpec m).2.1 (eqSpec m).2.2.1 (eqSpec m).2.2.2 i j : ℝ) *
          (a (2 * i.val) * a (2 * j.val)) = 0 := by
      have heq : ∑ i : Fin 19, ∑ j : Fin 19,
          (rawCoeff (eqSpec m).1 (eqSpec m).2.1 (eqSpec m).2.2.1 (eqSpec m).2.2.2 i j : ℝ) *
            (a (2 * i.val) * a (2 * j.val)) =
          (∑ i : Fin 19, ∑ j : Fin 19,
            (QMat ⟨m.val, by omega⟩ i j : ℝ) * yStar i * yStar j) / DEN_QR := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hQij : QMat ⟨m.val, by omega⟩ i j =
            rawCoeff (eqSpec m).1 (eqSpec m).2.1 (eqSpec m).2.2.1 (eqSpec m).2.2.2 i j *
              (2 : ℤ) ^ (34 - ek i - ek j) := by
          unfold QMat; simp [hm19]
        rw [hQij, ha_even i, ha_even j]
        have heki := ek_le_17 i
        have hekj := ek_le_17 j
        have hpow : (2 : ℝ) ^ (34 - ek i - ek j) * ((2 : ℝ) ^ (ek i) * (2 : ℝ) ^ (ek j)) =
            DEN_QR := by
          unfold DEN_QR
          rw [← pow_add, ← pow_add]
          congr 1; omega
        push_cast
        have h2i : (2 : ℝ) ^ (ek i) ≠ 0 := by positivity
        have h2j : (2 : ℝ) ^ (ek j) ≠ 0 := by positivity
        field_simp
        rw [← hpow]
        ring
      rw [heq, hFm]
    exact_mod_cast hsumR
  have hraw_zero_of : ∀ (m : Fin 18) (b : Bool) (nx ny nz : ℕ),
      eqSpec m = (b, nx, ny, nz) →
      ∑ i : Fin 19, ∑ j : Fin 19,
        (rawCoeff b nx ny nz i j : ℂ) * ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) = 0 := by
    intro m b nx ny nz hspec
    have h0 := hraw_zero m
    dsimp only at h0
    rw [hspec] at h0
    exact h0
  -- Orthonormality
  have hnorm0 : innerProd (c 0) (c 0) = 1 := by
    have hinner : innerProd (c 0) (c 0) =
        ∑ x : Fin 37 → Bool, ((a (weight x) : ℂ) * (a (weight x) : ℂ)) := by
      unfold innerProd
      refine Finset.sum_congr rfl fun x _ => by simp [hc0]
    rw [hinner, sum_bool_by_weight (fun w => (a w : ℂ) * (a w : ℂ))]
    have hsumR : ∑ r ∈ Finset.range 38, (Nat.choose 37 r : ℝ) * (a r * a r) = 1 := by
      have hF18 : F yStar ⟨18, by omega⟩ = 0 := hyStar ⟨18, by omega⟩
      unfold F at hF18
      simp only [↓reduceIte] at hF18
      have h18 : (∑ i : Fin 19, ∑ j : Fin 19, (QMat ⟨18, by omega⟩ i j : ℝ) * yStar i * yStar j) /
          DEN_QR = 1 := by linarith
      have hdiag : (∑ i : Fin 19, ∑ j : Fin 19, (QMat ⟨18, by omega⟩ i j : ℝ) * yStar i * yStar j) /
          DEN_QR = ∑ i : Fin 19, (Nat.choose 37 (2 * i.val) : ℝ) * (a (2 * i.val) * a (2 * i.val)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner_j : ∑ j : Fin 19, (QMat ⟨18, by omega⟩ i j : ℝ) * yStar i * yStar j =
            (Nat.choose 37 (2 * i.val) : ℝ) * (2 : ℝ) ^ (34 - ek i - ek i) * yStar i * yStar i := by
          rw [Finset.sum_eq_single i]
          · have hQii : QMat ⟨18, by omega⟩ i i =
                (choose37 37 (2 * i.val) : ℤ) * (2 : ℤ) ^ (34 - ek i - ek i) := by
              unfold QMat; simp
            rw [hQii, choose37_eq_choose 37 le_rfl (2 * i.val) (by omega)]
            push_cast; ring
          · intro j _ hne
            have hQij : QMat ⟨18, by omega⟩ i j = 0 := by
              unfold QMat; simp [hne.symm]
            rw [hQij]; simp
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hinner_j, ha_even i]
        have heki := ek_le_17 i
        have hpow : (2 : ℝ) ^ (34 - ek i - ek i) * ((2 : ℝ) ^ (ek i) * (2 : ℝ) ^ (ek i)) =
            DEN_QR := by
          unfold DEN_QR
          rw [← pow_add, ← pow_add, show 34 - ek i - ek i + (ek i + ek i) = 34 by omega]
        have hQpos : (DEN_QR : ℝ) ≠ 0 := by unfold DEN_QR; positivity
        have h2i : (2 : ℝ) ^ (ek i) ≠ 0 := by positivity
        field_simp
        rw [← hpow]
        ring
      rw [← h18, hdiag]
      -- Match `range 38` sum against `Fin 19` sum since `a` vanishes on odd weights
      have hpair : ∑ r ∈ Finset.range 38, (Nat.choose 37 r : ℝ) * (a r * a r) =
          ∑ i ∈ Finset.range 19,
            ((Nat.choose 37 (2 * i) : ℝ) * (a (2 * i) * a (2 * i)) +
              (Nat.choose 37 (2 * i + 1) : ℝ) * (a (2 * i + 1) * a (2 * i + 1))) := by
        have hgen : ∀ (m : ℕ) (g : ℕ → ℝ),
            ∑ r ∈ Finset.range (2 * m), g r = ∑ i ∈ Finset.range m, (g (2 * i) + g (2 * i + 1)) := by
          intro m g
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih]
            ring
        exact hgen 19 (fun r => (Nat.choose 37 r : ℝ) * (a r * a r))
      rw [hpair]
      have hzero_odd : ∀ i ∈ Finset.range 19,
          (Nat.choose 37 (2 * i + 1) : ℝ) * (a (2 * i + 1) * a (2 * i + 1)) = 0 := by
        intro i _; rw [ha_odd (2 * i + 1) (by omega)]; ring
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_eq_zero hzero_odd, add_zero, ← Fin.sum_univ_eq_sum_range]
    exact_mod_cast hsumR
  have hortho : ∀ a1 a2 : Fin 2, innerProd (c a1) (c a2) = if a1 = a2 then 1 else 0 := by
    intro a1 a2
    fin_cases a1 <;> fin_cases a2
    · simpa using hnorm0
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      unfold innerProd
      apply Finset.sum_eq_zero; intro x _
      rw [hc0, hc1, hc0, weight_not]
      by_cases hev : weight x % 2 = 0
      · have hodd : (37 - weight x) % 2 = 1 := by have := weight_le x; omega
        rw [ha_odd _ hodd]; simp
      · have hodd : weight x % 2 = 1 := by omega
        rw [ha_odd _ hodd]; simp
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
      unfold innerProd
      apply Finset.sum_eq_zero; intro x _
      rw [hc0, hc1, hc0, weight_not]
      by_cases hev : weight x % 2 = 0
      · have hodd : (37 - weight x) % 2 = 1 := by have := weight_le x; omega
        rw [ha_odd _ hodd]; simp
      · have hodd : weight x % 2 = 1 := by omega
        rw [ha_odd _ hodd]; simp
    · simp only [Fin.mk_one, ↓reduceIte]
      have hI : innerProd (c 1) (c 1) = innerProd (c 0) (c 0) := by
        have h := innerProd_bitflip (fun _ => Pauli.I) (c 0) (c 0)
        have hP : applyPauli (fun _ : Fin 37 => Pauli.I) (c 0) = c 0 := by
          funext y; simp [applyPauli, pauliPhase, pauliFlip]
        have hP1 : applyPauli (fun _ : Fin 37 => Pauli.I) (fun x => c 0 (fun i => !x i)) =
            fun x => c 0 (fun i => !x i) := by
          funext y; simp [applyPauli, pauliPhase, pauliFlip]
        have hcntY : cntPauli (fun _ : Fin 37 => Pauli.I) Pauli.Y = 0 := by
          unfold cntPauli; simp
        have hcntZ : cntPauli (fun _ : Fin 37 => Pauli.I) Pauli.Z = 0 := by
          unfold cntPauli; simp
        rw [hP, hP1, hcntY, hcntZ] at h
        have hc1_fun : c 1 = fun x => c 0 (fun i => !x i) := funext hc1
        rw [hc1_fun, h]; simp
      rw [hI, hnorm0]
  -- Knill–Laflamme for all `P` with `pauliWeight P ≤ 6` by strong induction on `cntPauli P Pauli.X`
  have hKL : ∀ k : ℕ, ∀ P : Fin 37 → Pauli, cntPauli P Pauli.X = k → pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a1 a2 : Fin 2,
        innerProd (c a1) (applyPauli P (c a2)) = if a1 = a2 then lam else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro P hX hw
      by_cases hX2 : 2 ≤ k
      · -- Pick two distinct indices `i ≠ j` with `P i = X`, `P j = X`
        have hcardX : 2 ≤ (Finset.univ.filter (fun i : Fin 37 => P i = Pauli.X)).card := by
          change 2 ≤ cntPauli P Pauli.X; omega
        obtain ⟨i, hi, j, hj, hij⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun i : Fin 37 => P i = Pauli.X)).card)
        have hiX : P i = Pauli.X := (Finset.mem_filter.mp hi).2
        have hjX : P j = Pauli.X := (Finset.mem_filter.mp hj).2
        let P_I := Function.update (Function.update P i Pauli.I) j Pauli.I
        let P_Y := Function.update (Function.update P i Pauli.Y) j Pauli.Y
        let P_Z := Function.update (Function.update P i Pauli.Z) j Pauli.Z
        have hcntX_sub : ∀ (p : Pauli), p ≠ Pauli.X →
            cntPauli (Function.update (Function.update P i p) j p) Pauli.X = k - 2 := by
          intro p hp
          have hflt : Finset.univ.filter (fun t =>
              Function.update (Function.update P i p) j p t = Pauli.X) =
              ((Finset.univ.filter (fun t => P t = Pauli.X)).erase i).erase j := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            by_cases htj : t = j
            · subst htj; simp [hp]
            · by_cases hti : t = i
              · subst hti; simp [hij, hp]
              · simp [hti, htj]
          unfold cntPauli
          rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
            Finset.card_erase_of_mem hi]
          change cntPauli P Pauli.X - 1 - 1 = k - 2
          omega
        have hw_sub : ∀ (p : Pauli),
            pauliWeight (Function.update (Function.update P i p) j p) ≤ pauliWeight P := by
          intro p
          unfold pauliWeight
          refine Finset.card_le_card fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          by_cases htj : t = j
          · subst htj; simp [hjX]
          · by_cases hti : t = i
            · subst hti; simp [hiX]
            · simpa [hti, htj] using ht
        obtain ⟨lamI, hlamI⟩ := ih (k - 2) (by omega) P_I (hcntX_sub Pauli.I (by decide))
          (le_trans (hw_sub Pauli.I) hw)
        obtain ⟨lamY, hlamY⟩ := ih (k - 2) (by omega) P_Y (hcntX_sub Pauli.Y (by decide))
          (le_trans (hw_sub Pauli.Y) hw)
        obtain ⟨lamZ, hlamZ⟩ := ih (k - 2) (by omega) P_Z (hcntX_sub Pauli.Z (by decide))
          (le_trans (hw_sub Pauli.Z) hw)
        refine ⟨lamI - lamY - lamZ, fun a1 a2 => ?_⟩
        have hlin : innerProd (c a1) (applyPauli P (c a2)) =
            innerProd (c a1) (applyPauli P_I (c a2)) -
            innerProd (c a1) (applyPauli P_Y (c a2)) -
            innerProd (c a1) (applyPauli P_Z (c a2)) := by
          unfold innerProd
          have hpt : ∀ y, star (c a1 y) * applyPauli P (c a2) y =
              star (c a1 y) * applyPauli P_I (c a2) y -
              star (c a1 y) * applyPauli P_Y (c a2) y -
              star (c a1 y) * applyPauli P_Z (c a2) y := fun y => by
            rw [applyPauli_XX_add_YY_add_ZZ P i j hij hiX hjX (c a2) (hsym a2) y]; ring
          simp_rw [hpt, Finset.sum_sub_distrib]
        rw [hlin, hlamI a1 a2, hlamY a1 a2, hlamZ a1 a2]
        split_ifs <;> ring
      · -- Base cases: `nX ∈ {0, 1}`
        set nX := cntPauli P Pauli.X
        set nY := cntPauli P Pauli.Y
        set nZ := cntPauli P Pauli.Z
        have hsum_le : nX + nY + nZ ≤ 6 := by rw [← pauliWeight_eq_sum]; exact hw
        have hX_le1 : nX ≤ 1 := by omega
        -- Helper: parity vanishing
        have hpar_diag : (nX + nY) % 2 = 1 →
            innerProd (c 0) (applyPauli P (c 0)) = 0 := by
          intro hodd
          unfold innerProd applyPauli
          apply Finset.sum_eq_zero; intro x _
          simp only [hc0]
          by_cases hev : weight x % 2 = 0
          · have hwf_odd : weight (fun i => pauliFlip (P i) (x i)) % 2 = 1 := by
              have := weight_flip_mod_two P x; omega
            rw [ha_odd _ hwf_odd]; simp
          · have hx_odd : weight x % 2 = 1 := by omega
            rw [ha_odd _ hx_odd]; simp
        have hpar_off : (nX + nY) % 2 = 0 →
            innerProd (c 0) (applyPauli P (c 1)) = 0 := by
          intro heven
          unfold innerProd applyPauli
          apply Finset.sum_eq_zero; intro x _
          simp only [hc0, hc1, weight_not]
          by_cases hev : weight x % 2 = 0
          · have hwf_ev : weight (fun i => pauliFlip (P i) (x i)) % 2 = 0 := by
              have := weight_flip_mod_two P x; omega
            have h37_odd : (37 - weight (fun i => pauliFlip (P i) (x i))) % 2 = 1 := by
              have := weight_le (fun i => pauliFlip (P i) (x i)); omega
            rw [ha_odd _ h37_odd]; simp
          · have hx_odd : weight x % 2 = 1 := by omega
            rw [ha_odd _ hx_odd]; simp
        have hc1_fun : c 1 = fun x => c 0 (fun i => !x i) := funext hc1
        have hbit11 : innerProd (c 1) (applyPauli P (c 1)) =
            (-1 : ℂ) ^ (nY + nZ) * innerProd (c 0) (applyPauli P (c 0)) := by
          rw [hc1_fun]; exact innerProd_bitflip P (c 0) (c 0)
        have hbit01 : innerProd (c 0) (applyPauli P (c 1)) =
            (-1 : ℂ) ^ (nY + nZ) * innerProd (c 1) (applyPauli P (c 0)) := by
          have h := innerProd_bitflip P (c 1) (c 0)
          have hc1_not : (fun x => c 1 (fun i => !x i)) = c 0 := by
            funext x; simp [hc1]
          rw [hc1_not, ← hc1_fun] at h
          exact h
        by_cases hXY_ev : (nX + nY) % 2 = 0
        · -- Diagonal case: off-diagonals vanish by parity
          have hoff01 : innerProd (c 0) (applyPauli P (c 1)) = 0 := hpar_off hXY_ev
          have hoff10 : innerProd (c 1) (applyPauli P (c 0)) = 0 := by
            rw [innerProd_hermitian, hoff01, star_zero]
          by_cases hYZ_ev : (nY + nZ) % 2 = 0
          · refine ⟨innerProd (c 0) (applyPauli P (c 0)), fun a1 a2 => ?_⟩
            fin_cases a1 <;> fin_cases a2
            · simp
            · simpa using hoff01
            · simpa using hoff10
            · simp only [Fin.mk_one, ↓reduceIte]
              rw [hbit11]
              obtain ⟨t, ht⟩ := Nat.even_iff.mpr hYZ_ev
              rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num
          · -- `nY + nZ` odd: show `⟨c 0, P c 0⟩ = 0`
            have hdiag0 : innerProd (c 0) (applyPauli P (c 0)) = 0 := by
              by_cases hY_odd : nY % 2 = 1
              · -- Purely imaginary AND real => 0
                have hH := innerProd_hermitian P (c 0) (c 0)
                have hR := innerProd_real_phase P (c 0) (c 0) (hc_real 0) (hc_real 0)
                obtain ⟨t, ht⟩ := Nat.odd_iff.mpr hY_odd
                have hneg : (-1 : ℂ) ^ nY = -1 := by
                  rw [ht, pow_add, pow_mul]; norm_num
                rw [hneg] at hR
                have h2 : innerProd (c 0) (applyPauli P (c 0)) =
                    -innerProd (c 0) (applyPauli P (c 0)) := by
                  calc innerProd (c 0) (applyPauli P (c 0))
                      = star (innerProd (c 0) (applyPauli P (c 0))) := hH
                    _ = -innerProd (c 0) (applyPauli P (c 0)) := by simpa using hR
                have hadd : (2 : ℂ) * innerProd (c 0) (applyPauli P (c 0)) = 0 := by
                  linear_combination h2
                exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)
              · -- `nX = 0`, `nY` even, `nZ` odd: one of the 6 `diag` equations `m = 0..5`!
                have hX0 : nX = 0 := by omega
                have hY_ev : nY % 2 = 0 := by omega
                have hZ_odd : nZ % 2 = 1 := by omega
                have hpow := innerProd_powerset_eval P a ha_odd true
                have hc0_eq : (fun x => (a (weight x) : ℂ)) = c 0 := funext fun x => (hc0 x).symm
                simp only [↓reduceIte, hc0_eq] at hpow
                rw [hpow]
                suffices h0 : ∑ i : Fin 19, ∑ j : Fin 19,
                    (rawCoeff true nX nY nZ i j : ℂ) *
                      ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) = 0 by
                  rw [h0, mul_zero]
                have hYcases : nY = 0 ∨ nY = 2 ∨ nY = 4 := by omega
                rcases hYcases with h2 | h2 | h2
                · have hZcases : nZ = 1 ∨ nZ = 3 ∨ nZ = 5 := by omega
                  rcases hZcases with h3 | h3 | h3
                  · rw [hX0, h2, h3]; exact hraw_zero_of ⟨0, by decide⟩ true 0 0 1 rfl
                  · rw [hX0, h2, h3]; exact hraw_zero_of ⟨1, by decide⟩ true 0 0 3 rfl
                  · rw [hX0, h2, h3]; exact hraw_zero_of ⟨2, by decide⟩ true 0 0 5 rfl
                · have hZcases : nZ = 1 ∨ nZ = 3 := by omega
                  rcases hZcases with h3 | h3
                  · rw [hX0, h2, h3]; exact hraw_zero_of ⟨3, by decide⟩ true 0 2 1 rfl
                  · rw [hX0, h2, h3]; exact hraw_zero_of ⟨4, by decide⟩ true 0 2 3 rfl
                · have h3 : nZ = 1 := by omega
                  rw [hX0, h2, h3]; exact hraw_zero_of ⟨5, by decide⟩ true 0 4 1 rfl
            refine ⟨0, fun a1 a2 => ?_⟩
            fin_cases a1 <;> fin_cases a2
            · simpa using hdiag0
            · simpa using hoff01
            · simpa using hoff10
            · simp [hbit11, hdiag0]
        · -- Off-diagonal case (`nX + nY` odd): diagonals vanish by parity
          have hXY_odd : (nX + nY) % 2 = 1 := by omega
          have hdiag0 : innerProd (c 0) (applyPauli P (c 0)) = 0 := hpar_diag hXY_odd
          have hdiag1 : innerProd (c 1) (applyPauli P (c 1)) = 0 := by rw [hbit11, hdiag0, mul_zero]
          have hoff01 : innerProd (c 0) (applyPauli P (c 1)) = 0 := by
            by_cases hZ_odd : nZ % 2 = 1
            · -- Bit-flip + Hermiticity + reality => `⟨c 0, P c 1⟩ = (-1)^nZ ⟨c 0, P c 1⟩ = -⟨c 0, P c 1⟩`
              have hH := innerProd_hermitian P (c 0) (c 1)
              have hR := innerProd_real_phase P (c 0) (c 1) (hc_real 0) (hc_real 1)
              have hcomb : innerProd (c 0) (applyPauli P (c 1)) =
                  (-1 : ℂ) ^ (nY + nZ) * ((-1 : ℂ) ^ nY * innerProd (c 0) (applyPauli P (c 1))) := by
                calc innerProd (c 0) (applyPauli P (c 1))
                    = (-1 : ℂ) ^ (nY + nZ) * innerProd (c 1) (applyPauli P (c 0)) := hbit01
                  _ = (-1 : ℂ) ^ (nY + nZ) * star (innerProd (c 0) (applyPauli P (c 1))) := by
                      rw [hH]
                  _ = (-1 : ℂ) ^ (nY + nZ) *
                        ((-1 : ℂ) ^ nY * innerProd (c 0) (applyPauli P (c 1))) := by
                      rw [hR]
              have hpow_Z : (-1 : ℂ) ^ (nY + nZ) * (-1 : ℂ) ^ nY = -1 := by
                rw [← pow_add]
                obtain ⟨t, ht⟩ := Nat.odd_iff.mpr hZ_odd
                rw [show nY + nZ + nY = 2 * (nY + t) + 1 by omega, pow_add, pow_mul]; norm_num
              have hneg : innerProd (c 0) (applyPauli P (c 1)) =
                  -innerProd (c 0) (applyPauli P (c 1)) := by
                rw [← mul_assoc, hpow_Z] at hcomb; simpa using hcomb
              have hadd : (2 : ℂ) * innerProd (c 0) (applyPauli P (c 1)) = 0 := by
                linear_combination hneg
              exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)
            · -- `nZ` even, `nX + nY` odd, `nX ∈ {0, 1}`: one of the 12 `off` equations `m = 6..17`!
              have hZ_ev : nZ % 2 = 0 := by omega
              have hpow := innerProd_powerset_eval P a ha_odd false
              have hc0_eq : (fun x => (a (weight x) : ℂ)) = c 0 := funext fun x => (hc0 x).symm
              have hc1_eq : (fun x => (a (37 - weight x) : ℂ)) = c 1 := funext fun x => by
                rw [hc1, hc0, weight_not]
              simp only [Bool.false_eq_true, ↓reduceIte, hc0_eq, hc1_eq] at hpow
              rw [hpow]
              suffices h0 : ∑ i : Fin 19, ∑ j : Fin 19,
                  (rawCoeff false nX nY nZ i j : ℂ) *
                    ((a (2 * i.val) : ℂ) * (a (2 * j.val) : ℂ)) = 0 by
                rw [h0, mul_zero]
              rcases (show nX = 0 ∨ nX = 1 by omega) with h1 | h1
              · rcases (show nY = 1 ∨ nY = 3 ∨ nY = 5 by omega) with h2 | h2 | h2
                · rcases (show nZ = 0 ∨ nZ = 2 ∨ nZ = 4 by omega) with h3 | h3 | h3
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨6, by decide⟩ false 0 1 0 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨7, by decide⟩ false 0 1 2 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨8, by decide⟩ false 0 1 4 rfl
                · rcases (show nZ = 0 ∨ nZ = 2 by omega) with h3 | h3
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨9, by decide⟩ false 0 3 0 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨10, by decide⟩ false 0 3 2 rfl
                · have h3 : nZ = 0 := by omega
                  rw [h1, h2, h3]; exact hraw_zero_of ⟨11, by decide⟩ false 0 5 0 rfl
              · rcases (show nY = 0 ∨ nY = 2 ∨ nY = 4 by omega) with h2 | h2 | h2
                · rcases (show nZ = 0 ∨ nZ = 2 ∨ nZ = 4 by omega) with h3 | h3 | h3
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨12, by decide⟩ false 1 0 0 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨13, by decide⟩ false 1 0 2 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨14, by decide⟩ false 1 0 4 rfl
                · rcases (show nZ = 0 ∨ nZ = 2 by omega) with h3 | h3
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨15, by decide⟩ false 1 2 0 rfl
                  · rw [h1, h2, h3]; exact hraw_zero_of ⟨16, by decide⟩ false 1 2 2 rfl
                · have h3 : nZ = 0 := by omega
                  rw [h1, h2, h3]; exact hraw_zero_of ⟨17, by decide⟩ false 1 4 0 rfl
          have hoff10 : innerProd (c 1) (applyPauli P (c 0)) = 0 := by
            rw [innerProd_hermitian, hoff01, star_zero]
          refine ⟨0, fun a1 a2 => ?_⟩
          fin_cases a1 <;> fin_cases a2
          · simpa using hdiag0
          · simpa using hoff01
          · simpa using hoff10
          · simpa using hdiag1
  exact ⟨c, hortho, hsym, fun P hw => hKL (cntPauli P Pauli.X) P rfl hw⟩

end Qubit37Code

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1.H1 :=
  Qubit37Code.admissible_37
