import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1

/-!
A base-32 Harshad sequence from 1 has at most 32 steps. Each reachable
parent is below 32^50, which bounds its possible multipliers by 1643.
The search checks the width of every parent before using that bound and
finds an empty frontier at depth 33.

The two remaining ranges separate the bases covered by the source paper
from those beyond its table.
-/

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1

open OMA.S_harshad_quotient_sequences_from_one_terminate

private theorem pow_bound (j : ℕ) (hj : 3 ≤ j) :
    31 * (51 + j) < 32 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 3 ≤ j
    · have hs := ih h
      rw [pow_succ]
      omega
    · have he : j = 2 := by omega
      subst j
      decide

private theorem multiplier_bound {a k : ℕ} (ha : a < 32 ^ 50)
    (hk : 0 < k) (hs : digitSum 32 (a * k) = k) : k ≤ 1643 := by
  let j := Nat.log 32 k
  have hklo : 32 ^ j ≤ k := Nat.pow_log_le_self 32 hk.ne'
  have hkhi : k < 32 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hm : a * k < 32 ^ (50 + (j + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hkhi
  have hd := (Nat.digits_length_le_iff (by decide : 1 < 32) (a * k)).2 hm
  have hsum : digitSum 32 (a * k) ≤ (Nat.digits 32 (a * k)).length * 31 := by
    exact List.sum_le_card_nsmul _ _ fun i hi =>
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 32) hi)
  have hj : j < 3 := by
    by_contra! hj
    have hp := pow_bound j hj
    omega
  omega

private theorem multiplier_dvd {a k : ℕ} (ha : a % 31 ≠ 1)
    (hs : digitSum 32 (a * k) = k) : 31 ∣ k := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hmod := Nat.modEq_digits_sum 31 32 (by decide) (a * k)
  change a * k ≡ digitSum 32 (a * k) [MOD 31] at hmod
  rw [hs] at hmod
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  push_cast at hcast
  have hne : (a : ZMod 31) - 1 ≠ 0 := by
    intro h
    have ht : (a : ZMod 31) = (1 : ℕ) := by
      simpa using sub_eq_zero.mp h
    exact ha ((ZMod.natCast_eq_natCast_iff' a 1 31).1 ht)
  have hzero : ((a : ZMod 31) - 1) * (k : ZMod 31) = 0 := by
    rw [sub_mul, one_mul, hcast, sub_self]
  exact (ZMod.natCast_eq_zero_iff k 31).1 ((mul_eq_zero.mp hzero).resolve_left hne)

/-- Bounded digit-sum evaluator, using structural recursion for kernel reduction. -/
private def sum32 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 32 + sum32 fuel (n / 32)

private theorem sum32_eq (fuel n : ℕ) (hn : n < 32 ^ fuel) :
    sum32 fuel n = digitSum 32 n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rfl
  | succ fuel ih =>
    by_cases hz : n = 0
    · subst n
      rfl
    · rw [sum32, if_neg hz]
      unfold digitSum
      rw [Nat.digits_def' (by decide : 2 ≤ 32) (Nat.pos_of_ne_zero hz), List.sum_cons]
      rw [ih (n / 32) (by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2
        simpa only [pow_succ] using hn)]
      rfl

private def candidate (a k : ℕ) : Option ℕ :=
  if 2 ≤ k && sum32 53 (a * k) == k then some (a * k) else none

private def children (a : ℕ) : List ℕ :=
  if a % 31 = 1 then
    (List.range 1644).filterMap (candidate a)
  else
    (List.range 54).filterMap (fun j => candidate a (31 * j))

private theorem mem_children {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hw : a < 32 ^ 50) (hne : b ≠ a) (heq : b = a * digitSum 32 b) :
    b ∈ children a := by
  let k := digitSum 32 b
  change b = a * k at heq
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp_all
    · simp_all
  have hs : digitSum 32 (a * k) = k := by rw [← heq]
  have hcap : k ≤ 1643 := multiplier_bound hw (by omega) hs
  have hprod : a * k < 32 ^ 53 := by
    rw [show (53 : ℕ) = 50 + 3 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hw (by omega)
  have hc : candidate a k = some b := by
    unfold candidate
    rw [sum32_eq _ _ hprod, hs]
    simpa [hk] using congrArg some heq.symm
  unfold children
  split_ifs with hm
  · exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr (by omega), hc⟩
  · obtain ⟨j, hj⟩ := multiplier_dvd hm hs
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, ?_⟩
    · omega
    · simpa only [← hj] using hc

/-- An out-of-range parent makes the certificate fail. -/
private def advance (frontier : List ℕ) : Option (List ℕ) :=
  if frontier.all (· < 32 ^ 50) then some (frontier.flatMap children) else none

private def search : ℕ → List ℕ → Option (List ℕ)
  | 0, frontier => some frontier
  | n + 1, frontier => (advance frontier).bind (search n)

private theorem search_sound {a : ℕ → ℕ} (hs : IsInfiniteHarshadSeq 32 a)
    (hp : ∀ i, 0 < a i) (n i : ℕ) {frontier result : List ℕ}
    (hm : a i ∈ frontier) (hr : search n frontier = some result) :
    a (i + n) ∈ result := by
  induction n generalizing i frontier with
  | zero =>
    have he : frontier = result := Option.some.inj hr
    simpa [← he] using hm
  | succ n ih =>
    rw [search, advance] at hr
    split at hr
    next hw =>
      simp only [Option.bind_some] at hr
      have hbound : a i < 32 ^ 50 := of_decide_eq_true (List.all_eq_true.mp hw _ hm)
      have hnext := mem_children (hp i) (hp (i + 1)) hbound (hs i).1 (hs i).2
      have hm' := List.mem_flatMap.mpr ⟨a i, hm, hnext⟩
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact ih (i + 1) hm' hr
    next _ => contradiction

private def frontier3 : List ℕ :=
  [1922, 2883, 3844,
   4805, 5766, 6727,
   7688, 8649, 17298,
   9610, 19220, 10571,
   21142, 11532, 23064,
   12493, 24986, 13454,
   26908, 14415, 28830,
   15376, 32674, 48050,
   49972, 51894, 53816,
   55738, 57660, 59582]

private def frontier6 : List ℕ :=
  [515324718, 2061298872, 687099624,
   1374199248, 1717749060, 2576623590,
   4122597744, 2404848684, 2748398496,
   6183896616, 9275844924, 3435498120,
   8588745300, 2290332080, 6870996240,
   8245195488, 12367793232, 5954863408,
   4466147556, 8932295112, 13398442668,
   4809697368, 9619394736, 16032324560,
   14429092104, 12883117950, 10306494360,
   25766235900, 5496796992, 18551689848,
   31950132516, 53250220860]

private def frontier9 : List ℕ :=
  [2456326187830080, 3070407734787600, 2620081267018752,
   9211223204362800, 7368978563490240, 5158284994443168,
   5731427771603520, 7164284714504400, 22106935690470720,
   33160403535706080, 3684489281745120, 6140815469575200,
   10234692449292000, 1228163093915040, 4093876979716800,
   5117346224646000, 16375507918867200, 20469384898584000,
   29475914253960960, 10480325068075008, 15720487602112512,
   4912652375660160]

private def frontier12 : List ℕ :=
  [19757631634644396585600, 23050570240418462683200, 26892331947154873130400,
   11239897107708812279808, 13113213292326947659776, 14049871384636015349760,
   19669819938490421489664, 51633277338537356410368, 189673263692586207221760,
   252897684923448276295680, 32270798336585847756480, 21952924038493773984000,
   32929386057740660976000, 39515263269288793171200, 38417617067364104472000,
   53784663894309746260800, 76835234134728208944000, 102446978846304278592000,
   6146818730778256715520, 6402936177894017412000, 5488231009623443496000,
   10756932778861949252160, 13830342144251077609920, 87811696153975095936000,
   295047299077356322344960, 331928211462025862638080, 24977549128241805066240,
   37466323692362707599360, 43027731115447797008640, 57370308153930396011520]

private def frontier15 : List ℕ :=
  [196890491544622897257122955264, 221501802987700759414263324672, 164075409620519081047602462720,
   184584835823083966178552770560, 590671474633868691771368865792, 738339343292335864714211082240,
   5695760648255162384938199777280, 3691696716461679323571055411200, 4219081961670490655509777612800,
   4746467206879301987448499814400, 4882080555647282044232742666240, 251135831051814919970820096000,
   282527809933291784967172608000, 292991802893784073299290112000, 412019722819383853077126720000,
   1153655223894274788615954816000, 1730482835841412182923932224000, 598191597574809149652717312000,
   854559425106870213789596160000, 878975408681352219897870336000, 61802958422907577961569008000,
   47087968322215297494528768000, 988847334766521247385104128000, 1674238873678766133138800640000,
   1883518732888611899781150720000, 4430036059754015188285266493440, 5414488517477129674570881269760,
   214302575830882065041766481920, 285736767774509420055688642560, 375029507704043613823091343360,
   468786884630054517278864179200, 535756439577205162604416204800, 602725994524355807929968230400,
   669695549471506453255520256000, 492226228861557243142807388160, 562544261556065420734637015040]

private def frontier18 : List ℕ :=
  [5938884191525933991339286834773196800, 25550399543987129349406354026935353344, 14077355120654065757248679904647577600,
   242645839825202445931862290677876326400, 101809443283301725565816345738969088000, 135745924377735634087755127651958784000,
   153986782965993859918297222930190745600, 8977905051437541937020841775923200000, 10773486061725050324425010131107840000,
   9165879938452015471327215650606592000, 6912986889606907291506048167460864000, 8641233612008634114382560209326080000,
   52274553560827231486267680993576576000, 25923700836025902343147680627978240000, 28280400912028257101615651594158080000,
   2319876637314817965366908919833280000, 61723097228633100817018287209472000000, 7490897962917960916933537908444364800,
   8239987759209757008626891699288801280, 11060779023371051666409677067937382400, 9954701121033946499768709361143644160,
   10859673950218850727020410212156702720, 12066304389132056363356011346840780800, 6703502438406697979642228526022656000,
   10055253657610046969463342789033984000, 12289754470412279629344085631041536000, 7150402600967144511618377094424166400,
   10214860858524492159454824420605952000, 17955810102875083874041683551846400000, 15968999714991955843378971266834595840,
   17420726961809406374595241382001377280, 18872454208626856905811511497168158720]

private def frontier21 : List ℕ :=
  [233541394613668811387505076205041363746816000, 253003177498141212336463832555461477392384000, 553579602047214960325937958411949899251712000,
   754881275518929491353551761470840771706880000, 417656039044550572745908548980444343631872000, 281183289928744106832222455066387250413568000,
   294572970401541445252804476736215214718976000, 474496801754755680279375392924528485072896000, 556874718726067430327878065307259124842496000,
   664295522456657952391125550094339879102054400, 514038201900985320302656675668239192162304000, 565442022091083852332922343235063111378534400,
   785076526539686671007693831929674402575155200, 850499570417993893591668317923813936123084800, 393656605900241749565111437092942150578995200,
   383431758993741963862121529635982614200320000, 460118110792490356634545835563179137040384000, 575147638490612945793182294453973921300480000,
   474725034944632907638817131930264189009920000]

private def frontier24 : List ℕ :=
  [33445147167065642030865995934234210081776521445376000, 31056208083703810457232710510360337933078198484992000, 15445097115768885304126284772949513932579704668160000,
   48309657019094816266806438571671636784788308754432000, 58661726380329419752550675408458416095814374916096000, 83495926843653386049085038800850440553805721370624000,
   19866256165157728722432433789206312295780645129420800, 23478302740640952126511058114516550895013489698406400, 28896372603865787232628994602481908793862756551884800,
   32015867373601298354333261065249842129563849588736000, 39404144459816982589948629003384421082540122570752000, 39203102906450569413469299263571235260690428067840000]

private def frontier27 : List ℕ :=
  [5181094772121073217055950201359211033240262621971821363200000, 6217313726545287860467140241631053239888315146366185635840000, 6994477942363448843025532771834934894874354539661958840320000,
   6152550041893774445253940864114063101972811863591537868800000, 2996410028998525846967016753928486040083977997956784167321600, 3234220348760313612599319670906937313106515934302560688537600,
   3995213371998034462622689005237981386778637330609045556428800, 3424468604569743825105162004489698331524546283379181905510400, 3632012156361849511475171822943619442526033936917314142208000]

private def frontier30 : List ℕ :=
  [1246376204426790554590209035523189966321929859952137431616061440000000, 1371013824869469610049229939075508962954122845947351174777667584000000, 1455694090523172144787564729430172751842465727608805217925699993600000,
   485607318385989254278049514872582390253571329641990230780007153664000]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : search 3 [1] = some frontier3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : search 3 frontier3 = some frontier6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : search 3 frontier6 = some frontier9 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : search 3 frontier9 = some frontier12 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : search 3 frontier12 = some frontier15 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : search 3 frontier15 = some frontier18 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : search 3 frontier18 = some frontier21 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block21 : search 3 frontier21 = some frontier24 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block24 : search 3 frontier24 = some frontier27 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block27 : search 3 frontier27 = some frontier30 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem block30 : search 3 frontier30 = some [] := by
  decide +kernel

/-- Every base-32 Harshad sequence starting at 1 terminates. -/
theorem base_thirty_two :
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq 32 a := by
  rintro ⟨a, h0, hs⟩
  have hp (i : ℕ) : 0 < a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have he : a (i + 1) = 0 := by rw [(hs i).2, hz, zero_mul]
    exact (hs i).1 (he.trans hz.symm)
  have hm : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  have h3 : a 3 ∈ frontier3 := search_sound hs hp 3 0 hm block0
  have h6 : a 6 ∈ frontier6 := search_sound hs hp 3 3 h3 block3
  have h9 : a 9 ∈ frontier9 := search_sound hs hp 3 6 h6 block6
  have h12 : a 12 ∈ frontier12 := search_sound hs hp 3 9 h9 block9
  have h15 : a 15 ∈ frontier15 := search_sound hs hp 3 12 h12 block12
  have h18 : a 18 ∈ frontier18 := search_sound hs hp 3 15 h15 block15
  have h21 : a 21 ∈ frontier21 := search_sound hs hp 3 18 h18 block18
  have h24 : a 24 ∈ frontier24 := search_sound hs hp 3 21 h21 block21
  have h27 : a 27 ∈ frontier27 := search_sound hs hp 3 24 h24 block24
  have h30 : a 30 ∈ frontier30 := search_sound hs hp 3 27 h27 block27
  exact List.not_mem_nil (search_sound hs hp 3 30 h30 block30)

def H1 : Prop :=
  ∀ b : ℕ, 7 ≤ b → b ≤ 18 → b ≠ 8 → b ≠ 9 → b ≠ 10 →
    b ≠ 12 → b ≠ 14 → b ≠ 18 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

def H2 : Prop :=
  ∀ b : ℕ, 19 ≤ b → b ≠ 32 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

theorem main : H1 → H2 → OMA.R_harshad_quotient_sequences_from_one_terminate_R1.H3 := by
  intro h1 h2 b hb h8 h9 h10 h12 h14 h18
  by_cases hlow : b ≤ 18
  · exact h1 b hb hlow h8 h9 h10 h12 h14 h18
  by_cases h32 : b = 32
  · subst b
    exact base_thirty_two
  exact h2 b (by omega) h32

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1
