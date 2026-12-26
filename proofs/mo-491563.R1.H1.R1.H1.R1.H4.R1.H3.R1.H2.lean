import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H2.lean

/-!
Kernel check of `H2`: every index `3 ^ 16 + 2 * 3 ^ 15 ≤ n < 3 ^ 16 + 4 * 3 ^ 15` fails the local Lucas square test at one of the
sieve primes `5 ≤ p ≤ 139`.

The check is a packed sieve. By the digit product, the quadratic character of the Lucas product
at `q * p ^ k + r` is the product of the characters at `q` and at `r < p ^ k`. So for each `p` one
table of `p ^ k` bits for each sign, shifted to a window of `3 ^ 8` consecutive integers, removes
all failing indices of the window in one step. Here every integer of a window is a candidate, so
the start set of each window is `2 ^ 6561 - 1`. The kit is the one of the step `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1`, with the
ternary index map removed. The recurrence and `fastT` are adapted from the step
`mo-491563.R1.H1.R1.H1.R1.H2`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2

open OMA.S_mo_491563
open scoped BigOperators

private theorem binom_id (n i : ℕ) :
    ((n : ℤ) + 2) * ((n + 2).choose (i + 1) : ℤ) +
        4 * ((i : ℤ) + 2) * ((n + 1).choose (i + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) +
          ((i : ℤ) + 1) * ((n + 1).choose i : ℤ) := by
  by_cases hi : i ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have h1n : (n + 2).choose (i + 1) = (n + 1).choose i + (n + 1).choose (i + 1) :=
      Nat.choose_succ_succ (n + 1) i
    have h2n : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    have h3n : (n + 1) * n.choose (i + 1) = (n + 1).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq n (i + 1)
    have h4n : n.choose i * (n + 1) = (n + 1).choose i * d := by
      have h := Nat.choose_mul_succ_eq n i
      rw [show n + 1 - i = d by omega] at h
      exact h
    have h1 : ((n + 2).choose (i + 1) : ℤ) =
        ((n + 1).choose i : ℤ) + ((n + 1).choose (i + 1) : ℤ) := by exact_mod_cast h1n
    have h2 : ((n + 1).choose (i + 1) : ℤ) = (n.choose i : ℤ) + (n.choose (i + 1) : ℤ) := by
      exact_mod_cast h2n
    have h3 : ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) =
        ((n + 1).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by exact_mod_cast h3n
    have h4 : (n.choose i : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose i : ℤ) * (d : ℤ) := by
      exact_mod_cast h4n
    have h5 : (n : ℤ) + 1 = (i : ℤ) + (d : ℤ) := by exact_mod_cast hd
    linear_combination ((n : ℤ) + 2) * h1 - 4 * h3 - ((n : ℤ) + 1) * h2 +
      ((n + 1).choose i : ℤ) * h5 - h4
  · have hlt : n + 1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt (show n + 2 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i + 1 by omega),
      Nat.choose_eq_zero_of_lt hlt]
    simp

private def F (n k : ℕ) : ℤ := (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

private def G (n k : ℕ) : ℤ :=
  4 * (2 * (k : ℤ) + 1) * ((n + 1).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)

private theorem term_id (n k : ℕ) :
    ((n : ℤ) + 2) * F (n + 2) (k + 1) + G n (k + 1) =
      (2 * (n : ℤ) + 3) * F (n + 1) (k + 1) + 3 * ((n : ℤ) + 1) * F n (k + 1) + G n k := by
  have hb : ((n : ℤ) + 2) * ((n + 2).choose (2 * (k + 1)) : ℤ) +
        4 * (2 * (k : ℤ) + 3) * ((n + 1).choose (2 * (k + 1) + 1) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (2 * (k + 1)) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (2 * (k + 1)) : ℤ) +
          (2 * (k : ℤ) + 2) * ((n + 1).choose (2 * k + 1) : ℤ) := by
    have h := binom_id n (2 * k + 1)
    have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, e2] at h
    push_cast at h
    linear_combination h
  have hc : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  simp only [F, G]
  push_cast
  linear_combination ((2 * (k + 1)).choose (k + 1) : ℤ) * hb +
    2 * ((n + 1).choose (2 * k + 1) : ℤ) * hc

private theorem telescope (n N : ℕ) :
    ((n : ℤ) + 2) * ∑ k ∈ Finset.range (N + 1), F (n + 2) k + G n N =
      (2 * (n : ℤ) + 3) * ∑ k ∈ Finset.range (N + 1), F (n + 1) k +
        3 * ((n : ℤ) + 1) * ∑ k ∈ Finset.range (N + 1), F n k := by
  induction N with
  | zero =>
    have h0 : ∀ a : ℕ, F a 0 = 1 := fun a => by simp [F]
    have hG : G n 0 = 4 * ((n : ℤ) + 1) := by simp [G]
    simp only [zero_add, Finset.sum_range_one]
    rw [h0, h0, h0, hG]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have ht := term_id n N
    linear_combination ih + ht

private theorem sum_F (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    ∑ k ∈ Finset.range N, F n k = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  simp only [F]
  push_cast
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    have hlt : n < 2 * x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem recurrence (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  have h := telescope n (n / 2 + 1)
  rw [sum_F (n + 2) (n / 2 + 1 + 1) (by omega), sum_F (n + 1) (n / 2 + 1 + 1) (by omega),
    sum_F n (n / 2 + 1 + 1) (by omega)] at h
  have hlt : n + 1 < 2 * (n / 2 + 1) + 1 := by omega
  have hG : G n (n / 2 + 1) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hG, add_zero] at h
  exact_mod_cast h

def fastTAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | fuel + 1, k, a, b =>
      fastTAux fuel (k + 1) b (((2 * k + 3) * b + 3 * (k + 1) * a) / (k + 2))

def fastT (n : ℕ) : ℕ := fastTAux n 0 1 1

private lemma fastTAux_eq (fuel k : ℕ) :
    fastTAux fuel k (centralTrinomial k) (centralTrinomial (k + 1)) =
      centralTrinomial (k + fuel) := by
  induction fuel generalizing k with
  | zero => simp [fastTAux]
  | succ fuel ih =>
    have hrec := recurrence k
    have hdiv : ((2 * k + 3) * centralTrinomial (k + 1) + 3 * (k + 1) * centralTrinomial k) /
        (k + 2) = centralTrinomial (k + 2) := by
      rw [← hrec, mul_comm, Nat.mul_div_cancel _ (by omega)]
    simp only [fastTAux, hdiv]
    rw [ih (k + 1)]
    congr 1
    omega

lemma fastT_eq (n : ℕ) : fastT n = centralTrinomial n := by
  have h := fastTAux_eq n 0
  rw [OMA.R_mo_491563_R1_H1_R1.a_0, OMA.R_mo_491563_R1_H1_R1.a_1, zero_add] at h
  exact h


def TB : ℕ := 6138782277417356336246205035271812835221289971892005949530417497270051625128448529488637125322293954546339159002394974702642451427931848549299279378773041093143679319657782286437146822307173407469563165938898440415826689604635290887128552853796732124170166552529445804106640270283183528704773178369714092798002458154898246863195962952649956153515122254598643976174697876830145633499067060922830091575862873447612367929412029390758262573682588638209168368980112028908794269077672972556535288588568625707768513623010610518572677962638604670897444478610782673933340129769224651837839018600685974030131915736861635377334694527355057426729582952848215887291712581996306541400893937932054676474417754476463097224925297017428097983509567175225652525455163191007365168278564543982048997392183574290816800277124820830393757565324018978315405316475078979221233535472845472716228996771585256675148879094974088231326240336683875368286348427129933591062224274978606492928353831726953428078096094399202534285566889825085152159296894839224899972708067542924284902129638106772269052663652258492887743616024747474364772729401602832787524510249462289122507190570602882171384283105780220422508793610825813734675903137369636175511362911410572588259673437103331793090277312774870759031140113320293750564058853726286087727819545577877310455717734055735197671943548388543399468406607946024805720276351675239474499505357841446008948188931495191356414569238888902072897238562614562666198251023842041692485816829260389725353406000569210126992357640802098551774583174823959611692675262554791961577748922650540319808286558888992686253554463912220493825484852634190762490473888792381029240515519813625797549223527419963988746134543233719055011505000727234674141578982350972669511600267569191775340471476575819387207284266208517117737454423979270733317186044971989633880112489376603536846978897733132888917341380592829898710975460053251714638992771388515766129928197215099444106698637146474731331686858435460540984616729742005018753060339787399536798689685717724828578457871875471144711075808530024783878365124697050055195903815940215508266832772771354022534776124969276951163208317087832829335212235874245398185887197032759574843261255453198990442026213919256555473503053517807513321813847338537263972850820443232602723039972198089730996093415781362356116519738158635553634803901657130925974726081356445991842765544044713287284829672317870190443636745525826653728724103622197861466901105200957574014532025546628279847561139964304336445149303264366943673594434877563588002353440749511223057349726478005035656381888381396863706438720400059423142131577491160698451593536346674890569463974676699450655724711958574203909748557672749866471775570138564912413961913247125753183185393937613058888016060544389108951909759141613776492407133947874848974757827129423762408389210633832221843027806857429165725928023372312094790748364281438244157180233096739005108848574392122232915558277446073216969612197254584631083942882512869142779056756467640565375493994664018669922293687208582395143370800059112791128073834257520208250724150333523412039153911136630411578926708786658416328043410114020509087798719961587740685612155937080495374700416100271432670077635239029214988368068566534846035668674554287418456572549005491293303610648538534413084460497370562487590850711886072133716436729736343071595949721148407297615019387855347067522535207223396266814574478784067962756333491018218853793227870466463789899566507764109777536382611905407506423349175627217100457649323399266001486376770980540204781714742085536159496665036301901376095236341564916650940224131368234594572570201287287821272205933719224367522120747021207637389114826831543000486608048356436159086326970710629992439784851120791640187023178283398099123500826428039404897484715873025939586231553694303289112734328996543760643000458518814656777331964110223824642127583569790894563338310423152873527707818933514235179191359966128369061142103612438669830800603871551086680585638022290365273845299700411465929759604317719429093235215237649472968673771955612834394554946821128002739573694467791858301845826146543297629778114269650505503793152047033064302996791310403360663199375023091904635723564879445391124153822759961629644470866387428069852123242997785059637659627208538332583919589745013890399993936078302152226211960562020529380067263233322961602346686340014928730617190266577137371202573056742336539963576020825480914533085730291664015989633283251581746822145003514438156379349057502480070224376953496460060642259775805891292914856912663206311859513875117502948083658201734475605903614215729405858559384056389695172059840758682426758702053404326730989848809990754505306880684918805066857249947501682522696882456472992421048369646781205489035626701678449977038871279110251488480305750030647215133350120103410016503153120749338574710107046999290047911749912860990012283957673538025761755812118567118607931071888123688179601065500738162713632506670774285772569103571707505601559284936795442293723276899019224449384373511053331243826312560371851476979042720523919213559894139747895980770799478556194084307143328056203498716315028456982672793873358989486191793592020800040874204827003011374713233317452497258317236208013929861204688680146558716809311673242885106228610593903684688011966076205014209212839832410421223047867926028723945843175373073203808098604088059148662435249153361535019704572697935268355517366031708380125225851643494909685387807536363462355479748421835580606503242719518664276783533083262587182040533305133010375997363654649080801358440838281520550396390377923354237847550915509028004916991759797019929112491110131131686335940900915635348032591983275225875742851909140420783983041136506277770042165263722641328765983901508243661378026899430924520995424557902814375851212927227300801780654955280014577624715456503130806790724743797875648867797144719044181978206443544154942285611951578640525349762549286142178811628573611994321178881746764150545564937355591003031051690347498833368603517020246166607971017161556768795114666562954802017900404997617045070001667773025454115851578612862949408391500103403616408548392200944728458255773288179974227276406205731875120071556854870720006043557967112006036451168528015954489137410888521779885237413350929822319634060886522632952653921522063934272602508703600493363676494443483719098541314541359451678005221413994857205679974389836583041895044566556188229084112633876410098712161629263134460434805504943657651551703674714537992060769484877625413644458155885266425520041383926111156537240369660340071581305118619436788813478872549417870964128554065356504160899678084854225546110770279172178424446145720861690787739785049670462580763884560652698023668219721727453107253758049058588945387295427550902124638791047634303563726169698375768071404968453487559965536880237354076612950997870089170744188051658687233753590511968666991115348845422787659051749664953089808812117890393655130134829874899016557735284052006241058001090187295629986509792244687736184728850433602163315383393176994512480514234130952101212148496896835654321084204155718812166171629432037706716316160732149271365075552650433789479574844975872716065468707161292087314484505193593858388176121816797037786877992449602565345975975212690386000890158908276703151295132991546616631610900969548737655623375815781243566279393118067428717169107736958013499781184749048980217982586107073248258133249605844066697905537640141343072340615950510482438597595449022811119977236646539040220827144256538601582338002102670628498023943285084435198798536428570887982433719533331517751136730601938642134150585227152335709633132137235865711784364966708525401995267512733351490933110252683741400505697884953656159512721791204798068206160461360656108584878873931541759516753919887504126829944207541005263635506240904200092980507827400191141200863735920120108333587922499731479260910354546296447772077181645096733851479071153028749911712794283665040781958178461662655931403025700069784161953622859136377035998920686547797756843689230073386743288031494727012508244081018535486341284168199232509686884404594858256312775224841661402353938192558398431252974504991343051405125778162165356984514504802198866584614486084487315095637622467635534468871517520037408096641240221100469507877542995840408850095988581008352600882464489617642376231659424506914906370577152211622793906982773809966078642594463810346521422462135704541743724810764309592558874680893260628690964436398193298431288203194370569505403990250861808902310119890437180363030251230021161438870759836298978455938793410625749459198964373403352582044923012521871317683733870590864490815947732569516301047243704781254889485914795132059928676276846597765448502277273459962816115224908805181238185620888442472388344822543701486966588781904139735888178213273207651994555054849355436746501982117357080309462052633553317762678389563800401590334244642888316900564536697583579012058967895521012255744947078749550901927508047850511064632267513570973097595860454858983374849043754702031138999742014712607606300985217309478167870169430565539649160460892361917672638716920930299027457986425084305790224882720326498413499379693397515703701720481485418248206822503046008661945189001839959048946821741565034065062419316237958411777913803923206103264334004387679909870732679186118166517430141191078933551732323742353169112280566619575205881556228938670977645430785114764735662545409327044782117499463901815889216828661076043237999106595619899958539756229168138800050918309197043163343305481728027830026784384855504819252920259568098876342400987773025150330741586269069749673727421350366497187232226518512290213168339363971702703345011693720555324209420617215909980600874335488261211741500529467016123390403043774610100043934984173071334083095116471491649725992441908749295487623078158096157073563941891122741902200780668600572526617945991777927194801251069073483982999032997225670801109843807786833706716707116646501943969639737463090128687394931716327277197308272657658611266604502744302272495211893450702481143020499779510220762183502001205739032204845006841255178389442470284232616849405993226049152525441639344273178673610370966802446656947541236705117645096567383001381435848167078972264807686610461316825310661393439459244437980394048607026332510445144233667147435137168692447506830380270336021079891078765541185610309745286499065116099462000389584865379917640534856646823887996259118954451497796065692595380222511253092768104464616526205865056935083219651602889750067201581644385171726874254924775251662072486402159640390462638038075225338780700945888361830369365920413654171051741544601689582626965500622022866376440548785063231226912507918958286533457430604161460602703829220476899165145047145154928247738455951392232513208321

def tb (d : ℕ) : ℕ := (TB >>> (256 * d)) &&& (2 ^ 256 - 1)

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

private lemma tb_all : (List.range 140).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 140) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 139) (f : ℕ) :
    ∀ m a : ℕ, m < p ^ f →
      dpR p f m a % p = (a * ((Nat.digits p m).map centralTrinomial).prod) % p := by
  induction f with
  | zero =>
    intro m a hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [dpR]
  | succ f ih =>
    intro m a hm
    show (cond (Nat.beq m 0) a (dpR p f (m / p) (a * (tb (m % p) % p) % p))) % p = _
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hb : Nat.beq m 0 = false := by
        cases h : Nat.beq m 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hm0
      rw [hb, cond_false]
      have hlt_p : m % p < p := Nat.mod_lt m (by omega)
      have hts : tb (m % p) = centralTrinomial (m % p) := tb_eq (m % p) (by omega)
      have hdiv_lt : m / p < p ^ f := by
        have hmul : p * (m / p) ≤ m := Nat.mul_div_le m p
        have hpow : p ^ (f + 1) = p * p ^ f := by rw [pow_succ, mul_comm]
        rw [hpow] at hm
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hm)
      rw [ih (m / p) _ hdiv_lt, hts, Nat.digits_eq_cons_digits_div (by omega) hm0,
        List.map_cons, List.prod_cons]
      generalize centralTrinomial (m % p) = c
      generalize ((Nat.digits p (m / p)).map centralTrinomial).prod = P
      show Nat.ModEq p _ _
      calc a * (c % p) % p * P ≡ a * (c % p) * P [MOD p] := (Nat.mod_modEq _ p).mul_right _
        _ ≡ a * c * P [MOD p] := ((Nat.mod_modEq c p).mul_left a).mul_right P
        _ = a * (c * P) := by ring

lemma ternR_spec (f : ℕ) : ∀ m : ℕ, m < 2 ^ f → ternR f m = Nat.ofDigits 3 (Nat.digits 2 m) := by
  induction f with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [ternR]
  | succ f ih =>
    intro m hm
    show m % 2 + 3 * ternR f (m / 2) = _
    have hdiv : m / 2 < 2 ^ f := by
      rw [pow_succ] at hm
      omega
    rw [ih (m / 2) hdiv]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [Nat.digits_eq_cons_digits_div (by norm_num) hm0, Nat.ofDigits_cons]

/-- The Lucas digit product of `n` in base `p`. -/
def lp (p n : ℕ) : ℕ := ((Nat.digits p n).map centralTrinomial).prod

private lemma lp_zero (p : ℕ) : lp p 0 = 1 := by simp [lp]

private lemma lp_step {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    lp p m = centralTrinomial (m % p) * lp p (m / p) := by
  by_cases h : m = 0
  · subst h
    simp [lp, OMA.R_mo_491563_R1_H1_R1.a_0]
  · unfold lp
    rw [Nat.digits_eq_cons_digits_div (by omega) h, List.map_cons, List.prod_cons]

private lemma lp_split {p : ℕ} (hp : 2 ≤ p) (q k : ℕ) :
    ∀ r : ℕ, r < p ^ k → lp p (q * p ^ k + r) = lp p q * lp p r := by
  induction k with
  | zero =>
    intro r hr
    have h0 : r = 0 := by simpa using hr
    subst h0
    simp [lp_zero]
  | succ k ih =>
    intro r hr
    have hp0 : 0 < p := by omega
    have e : q * p ^ (k + 1) + r = p * (q * p ^ k) + r := by ring
    have h1 : (q * p ^ (k + 1) + r) % p = r % p := by rw [e, Nat.mul_add_mod]
    have h2 : (q * p ^ (k + 1) + r) / p = q * p ^ k + r / p := by
      rw [e, Nat.mul_add_div hp0]
    have h3 : r / p < p ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [pow_succ, mul_comm] at hr
      exact hr
    rw [lp_step hp (q * p ^ (k + 1) + r), h1, h2, ih _ h3, lp_step hp r]
    ring

/-- Euler power of the digit product. -/
def eu (p n : ℕ) : ZMod p := (lp p n : ZMod p) ^ (p / 2)

private lemma eu_split {p : ℕ} (hp : 2 ≤ p) (q k r : ℕ) (hr : r < p ^ k) :
    eu p (q * p ^ k + r) = eu p q * eu p r := by
  unfold eu
  rw [lp_split hp q k r hr, Nat.cast_mul, mul_pow]

def ev (p m : ℕ) : ℕ := (dpR p 17 m 1) ^ (p / 2) % p

private lemma ev_cast {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 139) (hm : m < p ^ 17) :
    ((ev p m : ℕ) : ZMod p) = eu p m := by
  have h := dpR_mod p hp hp' 17 m 1 hm
  rw [one_mul] at h
  have hc : ((dpR p 17 m 1 : ℕ) : ZMod p) = (lp p m : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  unfold ev eu
  rw [ZMod.natCast_mod, Nat.cast_pow, hc]

/-- `true` stands for the character value `-1` and `false` for `1`. -/
def sg (p : ℕ) (s : Bool) : ZMod p := cond s (-1) 1

def pick (p e : ℕ) (s : Bool) (t : Bool → ℕ) : ℕ :=
  cond (Nat.beq e 1) (t s) (cond (Nat.beq e (p - 1)) (t (!s)) 0)

private lemma pick_sound {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 139) (hm : m < p ^ 17)
    (s : Bool) (t : Bool → ℕ) (j : ℕ) (h : (pick p (ev p m) s t).testBit j = true) :
    ∃ s' : Bool, (t s').testBit j = true ∧ eu p m * sg p s' = sg p s := by
  have hc := ev_cast hp hp' hm
  unfold pick at h
  cases h1 : Nat.beq (ev p m) 1 with
  | true =>
    rw [h1, cond_true] at h
    refine ⟨s, h, ?_⟩
    rw [← hc, Nat.eq_of_beq_eq_true h1]
    simp
  | false =>
    rw [h1, cond_false] at h
    cases h2 : Nat.beq (ev p m) (p - 1) with
    | true =>
      rw [h2, cond_true] at h
      refine ⟨!s, h, ?_⟩
      rw [← hc, Nat.eq_of_beq_eq_true h2, Nat.cast_sub (by omega)]
      cases s <;> simp [sg]
    | false =>
      rw [h2, cond_false] at h
      simp at h

/-- Bit `i < p ^ k` of `tab p k s` is set if the character at `i` is the one of `s`. -/
def tab (p k : ℕ) : Bool → ℕ :=
  Nat.rec (fun s => cond s 0 1)
    (fun k ih s => Nat.rec 0
      (fun d acc => acc ||| (pick p (ev p d) s ih <<< (d * Nat.pow p k))) p) k

private lemma tab_sound {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 139) (k : ℕ) :
    ∀ (s : Bool) (i : ℕ), (tab p k s).testBit i = true → i < p ^ k ∧ eu p i = sg p s := by
  induction k with
  | zero =>
    intro s i h
    cases s with
    | true =>
      have h' : (0 : ℕ).testBit i = true := h
      simp at h'
    | false =>
      have h' : (1 : ℕ).testBit i = true := h
      have hi : i = 0 := by
        by_contra hne
        have := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hne)
        rw [this] at h'
        exact absurd h' (by decide)
      subst hi
      simp [eu, lp_zero, sg]
  | succ k ih =>
    intro s i h
    have key : ∀ D : ℕ, D ≤ p →
        (Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D).testBit i
            = true →
        ∃ d, d < p ∧ d * p ^ k ≤ i ∧
          (pick p (ev p d) s (tab p k)).testBit (i - d * p ^ k) = true := by
      intro D
      induction D with
      | zero =>
        intro _ h0
        have h0' : (0 : ℕ).testBit i = true := h0
        simp at h0'
      | succ D iD =>
        intro hD h0
        have h1 := h0
        change Nat.testBit ((Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D : ℕ) |||
            (pick p (ev p D) s (tab p k) <<< (D * p ^ k))) i = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact iD (by omega) h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨D, by omega, h1.1, h1.2⟩
    obtain ⟨d, hd, hle, hb⟩ := key p le_rfl h
    have hd17 : d < p ^ 17 := lt_of_lt_of_le hd (Nat.le_self_pow (by norm_num) p)
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' hd17 s (tab p k) _ hb
    obtain ⟨hj, hej⟩ := ih s' _ hs'
    have hi : i = d * p ^ k + (i - d * p ^ k) := by omega
    constructor
    · have h1 : (d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hd
      rw [pow_succ, mul_comm (p ^ k) p]
      rw [add_mul, one_mul] at h1
      omega
    · rw [hi, eu_split hp d k _ hj, hej, he]

/-- Bit `j` is set only if the character at `b + j` is `-1`. -/
def win (p k b : ℕ) : ℕ :=
  (pick p (ev p (b / Nat.pow p k)) true (tab p k) >>> (b % Nat.pow p k)) |||
    (pick p (ev p (b / Nat.pow p k + 1)) true (tab p k) <<< (Nat.pow p k - b % Nat.pow p k))

private lemma win_sound {p k b j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 139) (hb : b + 1 < p ^ 17)
    (h : (win p k b).testBit j = true) : eu p (b + j) = -1 := by
  have hw : 0 < p ^ k := Nat.pow_pos (by omega)
  have hq : b / p ^ k ≤ b := Nat.div_le_self _ _
  have hdm : b / p ^ k * p ^ k + b % p ^ k = b := Nat.div_add_mod' _ _
  have hlt : b % p ^ k < p ^ k := Nat.mod_lt _ hw
  unfold win at h
  change ((pick p (ev p (b / p ^ k)) true (tab p k) >>> (b % p ^ k)) |||
    (pick p (ev p (b / p ^ k + 1)) true (tab p k) <<< (p ^ k - b % p ^ k))).testBit j = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = b / p ^ k * p ^ k + (b % p ^ k + j) := by omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h2
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = (b / p ^ k + 1) * p ^ k + (j - (p ^ k - b % p ^ k)) := by
      rw [add_mul, one_mul]
      omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl

/-- Remove from the packed set `A` the indices that fail at the listed primes. -/
def kill (b : ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun A => Nat.beq A 0)
    (fun pk _ ih A => cond (Nat.beq A 0) true (ih (A ^^^ (A &&& win pk.1 pk.2 b)))) l

private lemma kill_sound (b j : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ pk ∈ l, 2 ≤ pk.1 ∧ pk.1 ≤ 139 ∧ b + 1 < pk.1 ^ 17) :
    ∀ A : ℕ, kill b l A = true → A.testBit j = true → ∃ pk ∈ l, eu pk.1 (b + j) = -1 := by
  induction l with
  | nil =>
    intro A h hA
    have h0 : A = 0 := Nat.eq_of_beq_eq_true h
    subst h0
    simp at hA
  | cons pk l ih =>
    intro A h hA
    have h' : cond (Nat.beq A 0) true (kill b l (A ^^^ (A &&& win pk.1 pk.2 b))) = true := h
    cases h0 : Nat.beq A 0 with
    | true =>
      have h1 : A = 0 := Nat.eq_of_beq_eq_true h0
      subst h1
      simp at hA
    | false =>
      rw [h0, cond_false] at h'
      cases hw : (win pk.1 pk.2 b).testBit j with
      | true =>
        obtain ⟨h1, h2, h3⟩ := hl pk List.mem_cons_self
        exact ⟨pk, List.mem_cons_self, win_sound h1 h2 h3 hw⟩
      | false =>
        have hA' : (A ^^^ (A &&& win pk.1 pk.2 b)).testBit j = true := by
          rw [Nat.testBit_xor, Nat.testBit_and, hw, hA]
          rfl
        obtain ⟨x, hx, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ h' hA'
        exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The sieve primes, with the digit length of the tables. -/
def sieve : List (ℕ × ℕ) :=
  [(5, 6), (7, 5), (11, 4), (13, 4), (19, 3), (23, 3), (17, 4), (29, 3), (31, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (113, 2), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3), (71, 3), (73, 3), (79, 3), (127, 2), (139, 2)]

private lemma sieve_spec :
    ∀ pk ∈ sieve, pk.1.Prime ∧ 5 ≤ pk.1 ∧ pk.1 ≤ 139 ∧ pk.1 % 2 = 1 := by
  decide +kernel

private lemma not_sq_of_eu {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (h : eu p n = -1) : ∀ x : ZMod p, x ^ 2 ≠ (lp p n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨by omega⟩
  intro x hx
  have h2 : 2 * (p / 2) = p - 1 := by omega
  unfold eu at h
  rw [← hx, ← pow_mul, h2] at h
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at h
    exact absurd h.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at h
    exact ZMod.neg_one_ne_one h.symm

private lemma ternR_add (a c : ℕ) : ∀ m : ℕ,
    ternR (a + c) m = 3 ^ a * ternR c (m / 2 ^ a) + ternR a m := by
  induction a with
  | zero =>
    intro m
    simp [ternR]
  | succ a ih =>
    intro m
    have e : a + 1 + c = (a + c) + 1 := by omega
    rw [e]
    change m % 2 + 3 * ternR (a + c) (m / 2) = _ + (m % 2 + 3 * ternR a (m / 2))
    rw [ih (m / 2), Nat.div_div_eq_div_mul, pow_succ 2 a, mul_comm (2 ^ a) 2, pow_succ 3 a]
    ring

private lemma ternR_low (a : ℕ) : ∀ m : ℕ, ternR a (m % 2 ^ a) = ternR a m := by
  induction a with
  | zero => intro m; rfl
  | succ a ih =>
    intro m
    change (m % 2 ^ (a + 1)) % 2 + 3 * ternR a (m % 2 ^ (a + 1) / 2) = m % 2 + 3 * ternR a (m / 2)
    rw [pow_succ, mul_comm (2 ^ a) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

/-- All integers of a window of `3 ^ 8` integers. -/
def MASK : ℕ := 2 ^ 6561 - 1

private lemma mask_mem (j : ℕ) (hj : j < 6561) : MASK.testBit j = true := by
  unfold MASK
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

def chk (lo len : ℕ) : Bool :=
  Nat.rec true (fun i acc => kill (6561 * (lo + i)) sieve MASK && acc) len

private lemma chk_sound (lo len : ℕ) (h : chk lo len = true) :
    ∀ i, i < len → kill (6561 * (lo + i)) sieve MASK = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (kill (6561 * (lo + len)) sieve MASK && chk lo len) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi
      exact h'.1

set_option maxHeartbeats 0 in
private theorem c_0 : chk 10935 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_1 : chk 10989 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_2 : chk 11043 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_3 : chk 11097 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_4 : chk 11151 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_5 : chk 11205 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_6 : chk 11259 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_7 : chk 11313 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_8 : chk 11367 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_9 : chk 11421 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_10 : chk 11475 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_11 : chk 11529 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_12 : chk 11583 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_13 : chk 11637 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_14 : chk 11691 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_15 : chk 11745 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_16 : chk 11799 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_17 : chk 11853 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_18 : chk 11907 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_19 : chk 11961 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_20 : chk 12015 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_21 : chk 12069 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_22 : chk 12123 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_23 : chk 12177 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_24 : chk 12231 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_25 : chk 12285 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_26 : chk 12339 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_27 : chk 12393 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_28 : chk 12447 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_29 : chk 12501 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_30 : chk 12555 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_31 : chk 12609 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_32 : chk 12663 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_33 : chk 12717 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_34 : chk 12771 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_35 : chk 12825 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_36 : chk 12879 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_37 : chk 12933 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_38 : chk 12987 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_39 : chk 13041 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_40 : chk 13095 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_41 : chk 13149 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_42 : chk 13203 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_43 : chk 13257 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_44 : chk 13311 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_45 : chk 13365 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_46 : chk 13419 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_47 : chk 13473 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_48 : chk 13527 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_49 : chk 13581 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_50 : chk 13635 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_51 : chk 13689 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_52 : chk 13743 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_53 : chk 13797 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_54 : chk 13851 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_55 : chk 13905 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_56 : chk 13959 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_57 : chk 14013 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_58 : chk 14067 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_59 : chk 14121 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_60 : chk 14175 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_61 : chk 14229 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_62 : chk 14283 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_63 : chk 14337 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_64 : chk 14391 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_65 : chk 14445 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_66 : chk 14499 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_67 : chk 14553 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_68 : chk 14607 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_69 : chk 14661 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_70 : chk 14715 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_71 : chk 14769 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_72 : chk 14823 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_73 : chk 14877 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_74 : chk 14931 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_75 : chk 14985 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_76 : chk 15039 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_77 : chk 15093 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_78 : chk 15147 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_79 : chk 15201 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_80 : chk 15255 54 = true := by decide +kernel

private lemma all_windows (t : ℕ) (hlo : 10935 ≤ t) (hhi : t < 15309) :
    kill (6561 * t) sieve MASK = true := by
  obtain ⟨c, hc⟩ : ∃ c, c = (t - 10935) / 54 := ⟨_, rfl⟩
  have hc' : c < 81 := by omega
  have ht : t = (10935 + 54 * c) + (t - 10935) % 54 := by omega
  have hr : (t - 10935) % 54 < 54 := by omega
  rw [ht]
  refine chk_sound (10935 + 54 * c) 54 ?_ _ hr
  clear ht hr hc
  interval_cases c
  · exact c_0
  · exact c_1
  · exact c_2
  · exact c_3
  · exact c_4
  · exact c_5
  · exact c_6
  · exact c_7
  · exact c_8
  · exact c_9
  · exact c_10
  · exact c_11
  · exact c_12
  · exact c_13
  · exact c_14
  · exact c_15
  · exact c_16
  · exact c_17
  · exact c_18
  · exact c_19
  · exact c_20
  · exact c_21
  · exact c_22
  · exact c_23
  · exact c_24
  · exact c_25
  · exact c_26
  · exact c_27
  · exact c_28
  · exact c_29
  · exact c_30
  · exact c_31
  · exact c_32
  · exact c_33
  · exact c_34
  · exact c_35
  · exact c_36
  · exact c_37
  · exact c_38
  · exact c_39
  · exact c_40
  · exact c_41
  · exact c_42
  · exact c_43
  · exact c_44
  · exact c_45
  · exact c_46
  · exact c_47
  · exact c_48
  · exact c_49
  · exact c_50
  · exact c_51
  · exact c_52
  · exact c_53
  · exact c_54
  · exact c_55
  · exact c_56
  · exact c_57
  · exact c_58
  · exact c_59
  · exact c_60
  · exact c_61
  · exact c_62
  · exact c_63
  · exact c_64
  · exact c_65
  · exact c_66
  · exact c_67
  · exact c_68
  · exact c_69
  · exact c_70
  · exact c_71
  · exact c_72
  · exact c_73
  · exact c_74
  · exact c_75
  · exact c_76
  · exact c_77
  · exact c_78
  · exact c_79
  · exact c_80

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro n hlo hhi
  have hlo' : 71744535 ≤ n := by
    have e1 : (3 : ℕ) ^ 16 + 2 * 3 ^ 15 = 71744535 := by norm_num
    omega
  have hhi' : n < 100442349 := by
    have e2 : (3 : ℕ) ^ 16 + 4 * 3 ^ 15 = 100442349 := by norm_num
    omega
  have hk := all_windows (n / 6561) (by omega) (by omega)
  have hdec : 6561 * (n / 6561) + n % 6561 = n := Nat.div_add_mod n 6561
  have hbig : ∀ pk ∈ sieve, 2 ≤ pk.1 ∧ pk.1 ≤ 139 ∧ 6561 * (n / 6561) + 1 < pk.1 ^ 17 := by
    intro pk hpk
    obtain ⟨_, h5, hpm, _⟩ := sieve_spec pk hpk
    refine ⟨by omega, hpm, ?_⟩
    have h1 : (5 : ℕ) ^ 17 ≤ pk.1 ^ 17 := Nat.pow_le_pow_left h5 17
    have h3 : 100442349 + 1 < 5 ^ 17 := by norm_num
    omega
  obtain ⟨pk, hpk, he⟩ := kill_sound _ (n % 6561) sieve hbig MASK hk
    (mask_mem _ (Nat.mod_lt _ (by norm_num)))
  obtain ⟨hp, h5, hpm, hodd⟩ := sieve_spec pk hpk
  rw [hdec] at he
  exact ⟨pk.1, hp, by omega, not_sq_of_eu hp h5 hodd he⟩
