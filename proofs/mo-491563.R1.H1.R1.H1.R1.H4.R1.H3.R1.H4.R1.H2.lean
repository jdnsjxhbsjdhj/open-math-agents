import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H2`: every index `3 ^ 17 + 2 * 3 ^ 15 ≤ n < 3 ^ 17 + 4 * 3 ^ 15` fails the local Lucas square test at one of the
sieve primes `5 ≤ p ≤ 163`.

The check is a packed sieve. By the digit product, the quadratic character of the Lucas product
at `q * p ^ k + r` is the product of the characters at `q` and at `r < p ^ k`. So for each `p` one
table of `p ^ k` bits for each sign, shifted to a window of `3 ^ 8` consecutive integers, removes
all failing indices of the window in one step. Here every integer of a window is a candidate, so
the start set of each window is `2 ^ 6561 - 1`. The kit is the one of the step `mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H1`, which extends to `p ≤ 163` the one of the step `mo-491563.R1.H1.R1.H1.R1.H4.R1.H2`, which is the one of the step `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1`, with the
ternary index map removed. The recurrence and `fastT` are adapted from the step
`mo-491563.R1.H1.R1.H1.R1.H2`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2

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


def TB : ℕ := 11959152940019076675354344782195742718266945907591320758938667367572787398472487217070613811868391654105408637245317054960051769657407036155950180656700268883642344667544500086505436332850782295841356091322212842141513483743574345971731773901185708432448817883760094073284635959298729882883702599681439524615089971835806817956634908830001609225278436327189081212086432302632511234426805979207914930386820635951638562352452296087896858555510622677942061758829353257548981239842308679226568096492637700874652745657421811308547175300550314769317764149298741123734221394220952846298734246206907016975928560394619585280047408843013356326997613612297783684618417610465232026112535685167181719526835340533194942923769475125139268472506062992430228919248137748834472228464271594737264333379032421709780099967271336263638113383367270035382052829462946360762914187250330879251564309292273394990081718238401231611340124641078223491566916380220532319162856789146455276393604687028731518519395520151924713195019009034407554836671732245401341079977846321554877285672959863876461573867762130012633707212848319347685509330736880024730424765619287840386102804970614780017578908077376449307102707991643660217081201110700540738706876555178147195377260274713282824058768239531285832478131451502053532722595628443068216373449113898076341558529260133170191471239277042080424780138479101001222194349071568422498837710693400278158798174251220005906453994167530051733294960938659542144837406820068789581441314110422723076030458468077045713065923978683274377951262857714362577783256806764159624464658679391860529113313469960133603849886094270233178319040689961373492677315523258828494810133123201374993974639870154927720232384376530092120834468557937785543030159979996410092846994262952350069891877496039150994597838807813271494697430652996905010771808726028626469537498111719351875054188721800856749765999368007561439815687267542012416331112732787185194037865296650513983400223945329385360932346981415904903269247454799427845086042159555561416809406989617331744148290307905847280075735065902578836830458674892592021284377733309710682779415570239454291826529172577840925337448236664877538700545239949174698028227578757711947092932918730374242905215617546250068727523139097755166777929262030017257821506919389186786499194363072198730614836305201202643353174488684305635522492990087147496005374133414752379149147674600074771424485241551965486020246205918757637350931728270603393165669517434763700606629720827365645731967915940437559762061755854804003721489528922735452388051577385095180763554670909611532787299851163739744940750967769169699123239022669577451107515239098169236147692940821749424073006050814717510402636726693816273111982963078706766781935051221287515036743457023888142470148067982325790821358403133247224175859735036258860313949976052827460044896123660594899815377947485992910988366248235396292879322547597076565546299252006303707628992993026529407199015526686944396121454158372666954744734878418901320715951788643171466900573457913773238802703046922004349376591840303200405329786338651876882633826134500744464333203475041475341814724913175458981948613090592618921530170493513057442235087911839542639810753940315352387151957443578724545729008934276479056274362136078320078148616373040371629023785452489150903897725979980357550239985400836268265591852019189790679748898002676856486002548272721882364876600066135280906618099610222192447267212933433446017624866610387532943434419242098236264484734051492684015896044916343942111509334618289735949183575070468292653546301151022884082789950076210087504766145064106819130625813923819824201636165046705627147565564091002906563159018026259190148363202834364541560866959507104834557237469251551891704703579421114833355081727291462707631651603029407463782019853343609916118653934841215438896543143849542040801559687719141603282862148549831131184179461520715249329554559699352948922561799995918422991852098614840561893685856480310686331163909173359358193761333120629850446720152381996901352993904024146341367404533017355834928435313049147886538113980554461186988215612061766724135209429551571528111239000662390670198970933518957309756296183031384346771262586328124981214156323212077184294394909103325593408151682819680720422668927991367476465315201679824994365790153264894591843119527552763853515818837152023171421232091942434595460418485718276699065665022301444635941873091302102586079209635474395051847851396771407389476040579484815756637563417710311404674413876431515073452163179010163756174985472704726608907067971072443065646135216698809603813318161095819780303449667768662032896207694415225335690053873553929422036196514925189849003644260921133797856910354792542267501502947370074280713411862303786973799404212738641168596665095130628664847291330129640222286038933460441271277694894700414792750765240324246426747868203043501317916861323314184910082505055568513476989266257577687529778650563391197536941440120783953220663240134371180073992988618599497251111692907206267538022448308890580744623944643040298949056751815172942495744943056528953788435455724296179054887318386680578086553158638096106463786940625615434305256014356647698469045714558274654362306864641781674708332505183334571640909439820973020957813829255723813447000093680318939730800271811295079713191427828817145317123827303587925248889136652465167648198507069482790115489564623204983181543151544640519655261770180026830476989689306124376640278341016115630317742262712328314182761796000036744562725723461948945971968550937462493762799762843153389023664980197701433747395779963629385440961063285908856220886661946939886425669791035646598182462601686773270653349303972132057144623469371146315143177346540364925417342814128686588374072086211924545493424394792185672622695125471938903806431798059086285450405272647434327111820791624864797973690528633033871636879071446741919325844168077949557203655914097441236694471859683119055731965756249958368054069919291429532723733137340223806229664193714719907100153813747321506759982790837776417305460785608948656892115170321131855270768220313027555875636323003126473043390773877201761440299757560683146863354571735781596814163264075820279866499890418776897037546562131910019977593243889258895998018227959110549052090779730519354217569746902343573412132828718016618088111078603395612226906821431861782505680541048685580863337936854429379973776599089938801482667717470864614811956518453196890460850307531428604288596273910747189069480709042065051258964118724345464538056480665792211723848256561008994996288918418608658309312120690625393677766350798430571972221004817658477571158853202249405020256372283502494127451097738168790717696944712410619347887112536527729467641940845865511627867656523026490802842173038371347205130812083080108257413555398048210669759447225727474285121392521001813797313648118133405177886621546729760982273328219241378192333631610792450604686262149984847500809244256337673168592795713866309505813527707722411735096725195182170492867326291935518107070748136060167795748873571020347996427085013264768354826581810993561947060092702681886530435653150257524200975897484067760699942207198422412381961243766122518092651569237351114982656008544352100569010219634344044090356966868027075732447858260431852488396567929587195951502910401563950458266556319160365103460108433456702579685469911596758433784191164091974131595483820778576349618749654125154808199393084785498152845687860361727238500711273165671338452050718457319043609679735635295773113567098102017429610704924541570026404949038722753438312240982240477320049397694452321773079076412753418177140859152166769414065117971456587296847900590893737850039006086974082289969249296829503022979702389573500610533178143319859370311474270258955648032803678361134365366083924838762956438024089754908608362926857158253738423998048883108571315830403426146289243093128960446523651535384119595511724523394305381028656067196108034057471291911245782763429955865896553876946587932915783269866496625718847386935017068221560027427356145179869629876022476274655455136295358366689800080044448080566208943803743626775956605537770852369597595416440991855869656914907504938070210648199727530587209393868316175580403817163979980997143375369336869087155289684977248942567670700822321268491005719442359209248652954540220809164841515195478134546072818279960409439626362564697786684077177229864806186292523022612905601224407856090030461759728872343704039250418210810343879829738821642759670616467182606130878958898248618606691000417101674617472763268453692521725772575729503215528134965430963195361112344496923388265373628775112754538438753981629748064204302224227699603255058062390880415029344837444339425740695248409283692242835512853012433991490022064642406723793002022196114819671155026722660708521354195969277826689830258277110510771558802625937468517873659235468480455101730832564964538240151811791403992124049489462636137158720819367397140763520769946866898278597425991440529083312493537965704588288577027003541852112168163103871199365004632254289688035340267466996076436311942158394220247992088762510428589021993683338554710736493020845108841928645431379168091296629977351488951687426003288303472975126316402479676745999236057309570418225259190477559836972078877456548187807607721942274646426375810412218208618575891927160719955472001978226736383072287645086221720438893481659283377866492076545606747053837133882097959635683933667907476273084304037874027363739911678085922370267806738021789530443236841781842263037984992249587271990297416278349955854205366959726576305016594871551907756195499092225856828728446380328894237165010600556096597832390184527741310886011654010432400553644933644600321544647884684975087639874575434338521670976323482196591246407979874421145109556177354936029394106255379888455750631547575390933521700512267685818281067680751073749920466604750947408419658108582773537907555826571180936340610041028188949963883638556830339202472131314903000753842405977161411491908138105324643333625914960355587325096939916369523105178883211803268416040402318916472316309218331769957712184901176563384497523097837220336732258003278199687196239856848751375410114242600945549645157419350841128114226351613595730069226875464562237393214537061482227180405218485742063488210821893829495036049184272355220511440904913470615841739910437832798494537203828687785328045546690127588921990370915279676021625842221169762281306320661299764017884317233038001436501494496078969768262028836086681831922777472359561700887222793641713756015993831005197551204095668104414624521514866949841319152165204903207627190258270853684017338689307810359093704958640115238453869705424935863202017601238535997681290497433039982788610005309481131334387171780334686416414756659342940505495202102834114192816049595186290275721365156151761338027141344502173591147838268250333801365345952665790675953602946792431759211829161042345604720054901829983632803504043069661790349597410294271835897982895365293290228098366911572172738141292551602327237811364531945739331904202603884636413705156210764819590365770467010440383037095960537653927478342541013598816084284275904059431040668845395012619129548212489604544075665455228346907881839257373240898041439806427934638204165196955593180263655556154058451222260577187243734404658173782169749489420814614834364359175302291992554057602965986666389375840372927540369912491577030837983895192422422038669107059525445798477209546448069944835866360715991880706260715044286452989141049994534634873063610882956565688109627267228484121859659292160324293457827788383329046946809049752235077643114114526311810501607204088671856893272516761043018604204497167871416606733082651460642599503347264352540609138640874465410534633862504736326203935200764420035356645435650382229553037923049954777041187686720574377246748105656826168632471374051807180720931747515937810645001051171169741519907319087790998109675074568775347694204015897329630460682048799122370375840651146476317471964726178145592597775522473710710766729965057751994881796957253078430450728491380528437212582740749952086332654358892801668730170464822837984149736296003103792463857791540375098924310313448490205565753541361206364536502217456045315428081531496091621611260999094655010317440511474246245224140980361642455702250700222476955387598728066777901403313030162009021809889292392654795396272353104507175690275735469610436150104493774473060885481670738516374117381924892524821601985733747943042218359290031145166226813329793188139010915433902542097621812425511671474637757233575091955311787153506522441218866331432759588380544114456208555242160907487428073972493731567023863998123335459487461335169205949536586812186401432122197702593228970571372849518594001021181263527801329639399713439809573662765476742981531173926879922179713411038792617460574586607023655412142612845871863803719801288211849821025318337497449585493612216445582959704506792260987615589915796865631659375489165438392752330455226154935391237383519291846953288185900758643929130122718481348287754725546164849486212697879077493657194168956036984493520635911116557057171251226367673046373716683843255064467549817077527562628597243421928273274722895906416877105725626276193860486406746706232338340021610586944894635124290189879660572568168356323531091565909326250329238049151826636945448063783258731881046297652785222687516493844895306322742607927370552738389321359361523936280770087957920179691727546550983754929286965077378888817592644435062439503517983797878888942812016580596314965595155344691950010602526989901918989807024813741907700248960225956499818647183290609181563522083342783907993628022619408084738635113956523883323357438397369858096320727607947995090251029105628881912732443326295613195254796587052825885328423956531128546806675455550311432280017110454211324833497790959192924692069872283360365798088519628873455936627323739812049461538484220910001473428572894207431618411894646040212806838710158019813523839407744600175332973568006242229462503367565232470630669360508799567669864576466141868089870660361060869033837470490207980012759498974330859711728506903686174144284420041040085817912540578162994731312934422586740617621327583423932865163797655439773249818189991299938565056931997405023983214731328488548008312363871814230954862001144277471334881291383320424435381343352851388069875799590243353869518199747075419033018726075974415444253282448686620051718675114867732826856777365676184073419274024253270248136997508626932411692820601725305294157174525364253254844126434773023995674933521089637196041944901932261427999331982507719781890085735994005996513614796436622568162005098977895671280995692593274898726254158738673586886872574269017056413646214885450219709477144786428887776385586311101180853771943456380277489259396013288402406659845165147648883535906142072357457125933203526863379274713109091969420555599896038997558639056242395372897450305649953814407156859618306223631292786538451469382155772696357132967100493149597180397057311998339897355789536503933649731994737421235463472695672567463918565362035745631575332207187213123062905933777859233596078971191822772518786850269382334834922703810105836394563001689934043337226630835306044296809320164101007745059152924996021055839719482725074149778916075358804197297104581782921754085976903280935542377075675677818998457929429304473613394217254369238815177010187122960254215649414131033372429354782178624833384829871403200959762928053690558794218007493684148994808028453556712948048053402627154910597981218984118678903018199571140870111487870399239929193811061616447084399353276320577860600904711100501494379510831885143889383881854061505053536095026538160436622641377056456052754930224846393571373927452351541117819142980139734226330854948157425562232618018501730153022474247391626960383846753369063425

def tb (d : ℕ) : ℕ := (TB >>> (320 * d)) &&& (2 ^ 320 - 1)

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

private lemma tb_all : (List.range 164).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 164) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 163) (f : ℕ) :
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

private lemma ev_cast {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hm : m < p ^ 17) :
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

private lemma pick_sound {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hm : m < p ^ 17)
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

private lemma tab_sound {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (k : ℕ) :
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

private lemma win_sound {p k b j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hb : b + 1 < p ^ 17)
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
    (hl : ∀ pk ∈ l, 2 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ b + 1 < pk.1 ^ 17) :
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
  [(5, 6), (7, 5), (11, 4), (13, 4), (19, 3), (23, 3), (17, 4), (29, 3), (31, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (113, 2), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3), (71, 3), (73, 3), (79, 3), (127, 2), (131, 2), (137, 2), (139, 2), (149, 2), (151, 2), (157, 2), (163, 2)]

private lemma sieve_spec :
    ∀ pk ∈ sieve, pk.1.Prime ∧ 5 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ pk.1 % 2 = 1 := by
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
private theorem c_0 : chk 24057 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_1 : chk 24111 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_2 : chk 24165 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_3 : chk 24219 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_4 : chk 24273 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_5 : chk 24327 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_6 : chk 24381 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_7 : chk 24435 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_8 : chk 24489 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_9 : chk 24543 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_10 : chk 24597 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_11 : chk 24651 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_12 : chk 24705 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_13 : chk 24759 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_14 : chk 24813 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_15 : chk 24867 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_16 : chk 24921 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_17 : chk 24975 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_18 : chk 25029 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_19 : chk 25083 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_20 : chk 25137 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_21 : chk 25191 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_22 : chk 25245 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_23 : chk 25299 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_24 : chk 25353 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_25 : chk 25407 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_26 : chk 25461 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_27 : chk 25515 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_28 : chk 25569 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_29 : chk 25623 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_30 : chk 25677 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_31 : chk 25731 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_32 : chk 25785 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_33 : chk 25839 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_34 : chk 25893 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_35 : chk 25947 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_36 : chk 26001 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_37 : chk 26055 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_38 : chk 26109 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_39 : chk 26163 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_40 : chk 26217 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_41 : chk 26271 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_42 : chk 26325 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_43 : chk 26379 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_44 : chk 26433 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_45 : chk 26487 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_46 : chk 26541 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_47 : chk 26595 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_48 : chk 26649 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_49 : chk 26703 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_50 : chk 26757 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_51 : chk 26811 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_52 : chk 26865 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_53 : chk 26919 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_54 : chk 26973 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_55 : chk 27027 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_56 : chk 27081 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_57 : chk 27135 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_58 : chk 27189 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_59 : chk 27243 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_60 : chk 27297 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_61 : chk 27351 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_62 : chk 27405 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_63 : chk 27459 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_64 : chk 27513 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_65 : chk 27567 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_66 : chk 27621 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_67 : chk 27675 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_68 : chk 27729 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_69 : chk 27783 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_70 : chk 27837 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_71 : chk 27891 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_72 : chk 27945 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_73 : chk 27999 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_74 : chk 28053 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_75 : chk 28107 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_76 : chk 28161 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_77 : chk 28215 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_78 : chk 28269 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_79 : chk 28323 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_80 : chk 28377 54 = true := by decide +kernel

private lemma all_windows (t : ℕ) (hlo : 24057 ≤ t) (hhi : t < 28431) :
    kill (6561 * t) sieve MASK = true := by
  obtain ⟨c, hc⟩ : ∃ c, c = (t - 24057) / 54 := ⟨_, rfl⟩
  have hc' : c < 81 := by omega
  have ht : t = (24057 + 54 * c) + (t - 24057) % 54 := by omega
  have hr : (t - 24057) % 54 < 54 := by omega
  rw [ht]
  refine chk_sound (24057 + 54 * c) 54 ?_ _ hr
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

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro n hlo hhi
  have hlo' : 157837977 ≤ n := by first | omega | simpa using hlo
  have hhi' : n < 186535791 := by first | omega | simpa using hhi
  have hk := all_windows (n / 6561) (by omega) (by omega)
  have hdec : 6561 * (n / 6561) + n % 6561 = n := Nat.div_add_mod n 6561
  have hbig : ∀ pk ∈ sieve, 2 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ 6561 * (n / 6561) + 1 < pk.1 ^ 17 := by
    intro pk hpk
    obtain ⟨_, h5, hpm, _⟩ := sieve_spec pk hpk
    refine ⟨by omega, hpm, ?_⟩
    have h1 : (5 : ℕ) ^ 17 ≤ pk.1 ^ 17 := Nat.pow_le_pow_left h5 17
    have h3 : 186535791 + 1 < 5 ^ 17 := by norm_num
    omega
  obtain ⟨pk, hpk, he⟩ := kill_sound _ (n % 6561) sieve hbig MASK hk
    (mask_mem _ (Nat.mod_lt _ (by norm_num)))
  obtain ⟨hp, h5, hpm, hodd⟩ := sieve_spec pk hpk
  rw [hdec] at he
  exact ⟨pk.1, hp, by omega, not_sq_of_eu hp h5 hodd he⟩
