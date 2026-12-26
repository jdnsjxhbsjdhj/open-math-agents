import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1
-- Credit: @OllyJohnston

/-!
# Primes just above y for 6034256 <= y <= 468991631

`P` is lcm(1, ..., 21660), so a number q with 1 < q < 21661^2 and gcd(q, P) = 1 is prime.
The range is cut into 90 blocks [a, U). In each, the kernel walks from a to U through primes
whose steps are at most 2 h, where 2 h (log U)^3 <= 0.087 a. The idea of testing primality with one
gcd is also used in the accepted proof of the sibling step H1.
-/

namespace PG

/-- lcm(1, ..., 21660) -/
def P : ℕ := 3673949473308056434306208904310958233202530443756775262411089928037250213842813809592610587446027988723186535905091019394107343050867038401083442455543219288326040080180066436665481031339284139060463454608000616581205411597960463421247026600385942902457716591169691888013482393516389143479637982994414864786630514542656062920710953957831530515284613079577201440150565720447585406283692618109248087002804015869303769886292599159104840318921025977884580880261425537683879185750636694858736333235750978110136278060940466639105349638477041661844696893001984446303950277168636462605101382505783324346152018489656337005268630846427714884528271147147610039308191716303120418757103122240828410621652164149123135410359990688258890437356659708067773984458584855093090548056117994235082404374140683023778372063888884571099674408365891676029425394282527422970047726693225753197188349680331865012898759126079300547053192767900811535824304306536780329895294323056467992152733017486701919854973826090094173510799613919946259695622607217919142465436465554222492841599511652062570426713611396754783084490952543269221436108193550322896580734910136378284490490229549649978044734921910461234406171324373481497640655681980540717221471835549174980743519668362112800639840844063487426200158990670920851843632089155964998749144575672189548221751390606064636376224215152047758203324060061331848632251235181678002047640250873032633684123792063286353215619847473015617082382165655854448634831551386332410726437842869517538789469743273876402938151467813449564205700043416007587572131383170624097628840480381176783514211320790221281199716911328449991632136555302565954161518268181119378195892540154429553598132760088996935361318241256833010113251507435225970593853539469688452613156169153595297863644356957153801546797217139999862283056487435279290942661150498873666963834188243823673929306547718608750808631700139185668918742261197213980338396762038676908259125965902369086899697095591315283029199874513382616882148069556261475377430970625620076288856630188303029256936430828397840064657718657295938151074218085761580190728412502260057928546631120832005680139054025311179044427375848897537506398204280404833707143055237295891618692676039494368018585295801426381276748197758553042078097479952770001914261439870759227515873767599363916330740816855090346030132214566267137939046253764149334431040416315578908434713154303621194120251433062181038354109640567351134328632314036256648737429819865026723633050314522232122228606355852652863482000846063776986273366565883757647008980084633577377145771244957103727725158333513964428581556050265569791303932226329962746494136746120591190553773548768805315910042538954757814836479546076552015067070550685863310272698219975992951267892653684257189474524781253801754535768660022271232568633831449152805313287760394956269862129286951831024732025313665182809933580280328290126465503342042693369849629694697666321557417905138663039387170416157050269153890258172925021179805449891324779241253453930372372309279845628276737973186378677080128534926891730129651056331730380941940395726922315100290166026107759020648354616974845424010402927801795357252083404863729600459481692704316982337191424483403393352001201821059883073588777444413674088257114866831852764704397499952752663890677437115738324812083039942445778979915834695497281020614485081522436614539665500594342547050742890885697171676237914218805684515554125777208654348777452602921950119753817324820583285373782228988272468713716741516536504477308008057387104045556995805931505722371344488234170421977857462176318002529449545807015666350705694586573210535947781717623060016698522096021866730420156179336777260378128890241907123124897575817895539819491949114957820024511043384830564083376142498754695711821726666071836914921638774030615084375690381574385864725066502846544599287351713575360163219679108946680245317481038155785915273074825235545657640888965738484729468433351622223247777874307918396589344621520904632081297507750097199558467467374464283584853673699993971921776949422409415089265224628205991492639348927565529671276381469623718570053336483256302928378368991386501976349259559134054329604668088227669414705164415024833092991816880117074437929859358928553656078807729787814386299402744067833174131249790580340956319952082747462817399368908660986444141133956887279209352170813662869533318065916064937918254365185573149148163079800613966157082234901582866319987013202305526545377289722250021353720461260152558250618775018574976916379475599276241485589461182277446695225303861614981872324552652215015671606874723101135661663556101631808299627686372393091762959380743875551007630374084525837510436086557535450821135249577858540544429897373323550269904428102280730563742393329001269894383851154756770197147352986367231291783173172246497441386985049662423863089935778298208656765275576987791409562827788553513283319457331740007500133733668536831036505272648687873942026526350394101456841393407430684445562459462182582914750336859809453082677214722365444856786224354903830173744064319805863010060782043868188992844478560082231286703874918700104544446326289985489711234630109516809163106226899925568358548632910116701598363104564693281197284583420414850686828598556356299987373791321863868630232957668551985548108540140107694680915283137206660067372752765578568620650061631657085962582254756052696200530626100168935789322546058861739686520825474725974570019028921412256621160662201816973206589403954812759483024262916732908961972566935792288971019211718154322775654738456222770007264470225551491307822342407306316729066424237358368780570529294969144751619717766603965865306549565032146678839690850997171866078479363646871508650205571480216284975372431575311350999829976086987510714671758335802735026152876017576467399071120084485111750622896681145044762728669240850581752635092638403710005851071596035149967151436863088451679601338791161021866083502149196001472771545730007245178275781795110973134382743219889939939823948961253152918408805890813583125405415804379259017796937976175726037981876410326931484470062824480480573462955957708972674902698853017598727753206877998590374496550836743255926162425969627759442565852429686213315938432198633245396702087533990894407797231832307358896187601330302154636392865825515164080254146540465497921370067803662993515002674103105971913201047925055009677354932262311325296059488768943651791099219754015789523621438616862652187937980628020965970423435380033163493379778909753857957013180478666145606981922098396157556984048407560346472322429164479294442965314047401095925156658053491705379186941423987763698202839842475502807844925150291769581602168146559990098279458039095454834855459379808016226311539823337454919681107940540999740939492872145293870286617956930234447334885829574755504614412592875786557920587313872399264523446380045815202132402621526549166150303837319847527217339435165728444595061579045221016196895639013676244582602803374625382035455745936530616880396573120731881062393862418099647597281428528960466590192586453723890625026934728059593982298370460883132183263709229899347792278501763553120748123841354115361875689947170578952993672648442373836917855392722513573707694344293627984726283719221984892152285992258632249784391934146524692112515979585535268374555285517046734919330275688564058343751373442073559421188301241847460895503881657446639196711522913636843547107320515685977569763325389115799055112617850015601065852897894233787825798180890848439549243392547878230715640479143717736689171896467870377536391454588890226423197598152712308268543781931436085935397412982915798263457693326664579704748964964687964081890816001827317179478464304942197817189990574021471139590808174290879784217926019069414108985899250853795383889363223295974332744471129634790611934631091778526204800885059119880699432676386877979765446948575943424088537519028250283474940460549946140339193388837610638588063855696311393068696310745261504924287285279449236720110940894549883281794336494241856240479400257816829369209500666136501734154120058260310359264236471462967265311061908297240020237241769280723021589913132478542945426397292045797849633117417057719885600200438855215345673457084978103040108854999997622970617023939780531333661162025481628198094085760694649062406236663708038445278752307045486000712837489345443557005440240405764220317631713820590600622995448268806894874386243381178589543535118972782244476654780088342282271740065754214724720541885677702156363139374328316115142211523758355385408765029270151328152263570462900248190781942496580705767314206772242943081258686473314638737852077181764173589235761098288244973164327460933518188401439262444329138044123004796919357987252363826337260600505992508164517723224712591831720518300763718454544935241105404362813469832882434497388690667433312226287455885237106248938802008189824933409819914277938471856586203638822894756375570632600825422693829277751833371632036813264606867977933837322368612778094413066505355897698595353877566026212143914660685937163066782838160460140196277741595489239595114192094046873714023462739240695834340449176142970355715052143148458636533277524320676915503782638669103928002800711797899521314147443729373197863065241419220245377520285144965015973033148055023788708216558582943835053957791406746895420180880815734443207789842892797471960759975527433401086352753515827104331590383482748005414069065843085068109056000000
def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n
def find (p h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun m ih => cond (Nat.beq (Nat.gcd (p + 2*(m+1)) P) 1) (p + 2*(m+1)) ih) h
def walk (U h n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun p => Nat.ble U p)
    (fun _ ih p => cond (Nat.ble U p) true (force (find p h) ih)) n
def allDvd (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun m ih => cond (Nat.beq (P % (m+1)) 0) ih false) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

theorem allDvd_sound : ∀ n, allDvd n = true → ∀ i, 0 < i → i ≤ n → i ∣ P
  | 0, _, i, h0, h => by omega
  | n+1, hc, i, h0, h => by
    change cond (Nat.beq (P % (n+1)) 0) (allDvd n) false = true at hc
    cases e : Nat.beq (P % (n+1)) 0 with
    | false => rw [e] at hc; exact absurd hc (by simp)
    | true =>
      rw [e] at hc
      rcases Nat.lt_or_ge i (n+1) with h1 | h1
      · exact allDvd_sound n hc i h0 (by omega)
      · have : i = n+1 := by omega
        subst this
        exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true e)

set_option maxRecDepth 1000000 in
theorem dvd_P : ∀ i, 0 < i → i ≤ 21660 → i ∣ P :=
  allDvd_sound 21660 (by decide +kernel)

/-- Below `21661 ^ 2` a number coprime to `P` is prime. -/
theorem prime_of_gcd {q : ℕ} (h1 : 1 < q) (h2 : q < 21661 * 21661) (h3 : Nat.gcd q P = 1) :
    q.Prime := by
  by_contra hnp
  have hp : (q.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : q.minFac < 21661 := by
    by_contra hge
    have : 21661 * 21661 ≤ q.minFac * q.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (dvd_P _ hp.pos (by omega))
  rw [h3] at hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

theorem find_sound (p : ℕ) : ∀ h, find p h = 0 ∨
    (Nat.gcd (find p h) P = 1 ∧ p < find p h ∧ find p h ≤ p + 2 * h)
  | 0 => Or.inl rfl
  | h+1 => by
    have hd : find p (h+1) = cond (Nat.beq (Nat.gcd (p + 2*(h+1)) P) 1) (p + 2*(h+1)) (find p h) :=
      rfl
    rw [hd]
    cases e : Nat.beq (Nat.gcd (p + 2*(h+1)) P) 1 with
    | true =>
      right
      rw [cond_true]
      exact ⟨Nat.eq_of_beq_eq_true e, by omega, le_rfl⟩
    | false =>
      rw [cond_false]
      rcases find_sound p h with h0 | ⟨h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, h2, by omega⟩

/-- Some prime lies in `(n, n + G]`. -/
def Good (G n : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ n < r ∧ r ≤ n + G

theorem walk_sound {U h : ℕ} (hU : U + 2 * h < 21661 * 21661) : ∀ n p, walk U h n p = true →
    ∀ m, 0 < m → p ≤ m → m < U → Good (2 * h) m
  | 0, p, hw, m, hm0, h0, h1 => by
    have : U ≤ p := Nat.le_of_ble_eq_true hw
    omega
  | n+1, p, hw, m, hm0, h0, h1 => by
    change cond (Nat.ble U p) true (force (find p h) (walk U h n)) = true at hw
    cases e : Nat.ble U p with
    | true =>
      have : U ≤ p := Nat.le_of_ble_eq_true e
      omega
    | false =>
      rw [e, cond_false, force_eq] at hw
      by_cases hm : find p h ≤ m
      · exact walk_sound hU n _ hw m hm0 hm h1
      · rcases find_sound p h with hz | ⟨hg, hl, hu⟩
        · omega
        · exact ⟨find p h, prime_of_gcd (by omega) (by omega) hg, by omega, by omega⟩

/-- The conclusion for all real `y` in `[6034256, U)`. -/
def Cov (U : ℕ) : Prop := ∀ y : ℝ, 6034256 ≤ y → y < U →
  ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*(Real.log y)^3 ≤ (87/1000)*y

/-- `log U ≤ (j / 128) log 2` and `G (log U) ^ 3 ≤ 0.087 a`, in integers. -/
def side (a U G j : ℕ) : Bool :=
  Nat.ble (U ^ 128) (2 ^ j) &&
    Nat.ble (G * (j * 6931471808) ^ 3 * 1000) (87 * a * (128 * 10 ^ 10) ^ 3)

theorem adv {a U G j : ℕ} (hs : side a U G j = true) (hg : ∀ m, a ≤ m → m < U → Good G m)
    (hc : Cov a) : Cov U := by
  intro y hy hyU
  by_cases hya : y < a
  · exact hc y hy hya
  rw [not_lt] at hya
  have hy0 : (0:ℝ) < y := by linarith
  simp only [side, Bool.and_eq_true] at hs
  have hpow : U ^ 128 ≤ 2 ^ j := Nat.le_of_ble_eq_true hs.1
  have hnum : G * (j * 6931471808) ^ 3 * 1000 ≤ 87 * a * (128 * 10 ^ 10) ^ 3 :=
    Nat.le_of_ble_eq_true hs.2
  obtain ⟨r, hr, h1, h2⟩ := hg ⌊y⌋₊ (Nat.le_floor hya) ((Nat.floor_lt hy0.le).mpr hyU)
  have hyr : y < r := (Nat.floor_lt hy0.le).mp h1
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  have h2' : (r:ℝ) ≤ (⌊y⌋₊ : ℝ) + G := by exact_mod_cast h2
  have hgap : (r:ℝ) - y ≤ G := by linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog : Real.log y ≤ (j * 6931471808 : ℝ) / (128 * 10 ^ 10) := by
    have hp : y ^ 128 ≤ (2:ℝ) ^ j :=
      (pow_le_pow_left₀ hy0.le hyU.le 128).trans (by exact_mod_cast hpow)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hl
    have h2l := Real.log_two_lt_d9
    have hj : (j:ℝ) * Real.log 2 ≤ j * 0.6931471808 :=
      mul_le_mul_of_nonneg_left h2l.le (Nat.cast_nonneg j)
    rw [le_div_iff₀ (by positivity)]
    push_cast at hl
    linarith
  have hcube : (Real.log y) ^ 3 ≤ ((j * 6931471808 : ℝ) / (128 * 10 ^ 10)) ^ 3 :=
    pow_le_pow_left₀ hlog0 hlog 3
  have hnum' : (G:ℝ) * (j * 6931471808) ^ 3 * 1000 ≤ 87 * a * (128 * 10 ^ 10) ^ 3 := by
    exact_mod_cast hnum
  have hG : (G:ℝ) * ((j * 6931471808 : ℝ) / (128 * 10 ^ 10)) ^ 3 ≤ (87/1000) * a := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨r, hr, hyr, ?_⟩
  calc ((r:ℝ)-y)*(Real.log y)^3 ≤ G * (Real.log y)^3 :=
        mul_le_mul_of_nonneg_right hgap (pow_nonneg hlog0 3)
    _ ≤ G * ((j * 6931471808 : ℝ) / (128 * 10 ^ 10)) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg G)
    _ ≤ (87/1000) * a := hG
    _ ≤ (87/1000) * y := by linarith

theorem start : Cov 6034256 := fun y h1 h2 => absurd h2 (not_lt.mpr (by exact_mod_cast h1))

/-- The tightest place: `6034256` itself, followed by the prime `6034393`. -/
theorem v0 : Cov 6034393 :=
  adv (a := 6034256) (G := 137) (j := 2884) (by decide +kernel)
    (fun m h0 h1 => ⟨6034393, prime_of_gcd (by decide) (by decide) (by decide +kernel), h1,
      by omega⟩) start

theorem block {a U h j : ℕ} (n : ℕ) (ha : 0 < a) (hU : U + 2 * h < 21661 * 21661)
    (hs : side a U (2 * h) j = true) (hw : walk U h n a = true) (hc : Cov a) : Cov U :=
  adv hs (fun m h0 h1 => walk_sound hU n a hw m (ha.trans_le h0) h0 h1) hc

set_option maxRecDepth 1000000 in
theorem v1 : Cov 6336113 :=
  block (a := 6034393) (h := 68) (j := 2893) 2454 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v0

set_option maxRecDepth 1000000 in
theorem v2 : Cov 6652919 :=
  block (a := 6336113) (h := 71) (j := 2902) 2445 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v1

set_option maxRecDepth 1000000 in
theorem v3 : Cov 6985565 :=
  block (a := 6652919) (h := 73) (j := 2911) 2495 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v2

set_option maxRecDepth 1000000 in
theorem v4 : Cov 7334843 :=
  block (a := 6985565) (h := 76) (j := 2920) 2502 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v3

set_option maxRecDepth 1000000 in
theorem v5 : Cov 7701585 :=
  block (a := 7334843) (h := 79) (j := 2929) 2525 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v4

set_option maxRecDepth 1000000 in
theorem v6 : Cov 8086665 :=
  block (a := 7701585) (h := 83) (j := 2938) 2521 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v5

set_option maxRecDepth 1000000 in
theorem v7 : Cov 8490999 :=
  block (a := 8086665) (h := 86) (j := 2947) 2543 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v6

set_option maxRecDepth 1000000 in
theorem v8 : Cov 8915549 :=
  block (a := 8490999) (h := 90) (j := 2956) 2524 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v7

set_option maxRecDepth 1000000 in
theorem v9 : Cov 9361327 :=
  block (a := 8915549) (h := 93) (j := 2965) 2568 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v8

set_option maxRecDepth 1000000 in
theorem v10 : Cov 9829393 :=
  block (a := 9361327) (h := 97) (j := 2974) 2590 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v9

set_option maxRecDepth 1000000 in
theorem v11 : Cov 10320863 :=
  block (a := 9829393) (h := 101) (j := 2983) 2603 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v10

set_option maxRecDepth 1000000 in
theorem v12 : Cov 10836907 :=
  block (a := 10320863) (h := 105) (j := 2992) 2594 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v11

set_option maxRecDepth 1000000 in
theorem v13 : Cov 11378753 :=
  block (a := 10836907) (h := 109) (j := 3001) 2648 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v12

set_option maxRecDepth 1000000 in
theorem v14 : Cov 11947691 :=
  block (a := 11378753) (h := 114) (j := 3010) 2644 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v13

set_option maxRecDepth 1000000 in
theorem v15 : Cov 12545075 :=
  block (a := 11947691) (h := 118) (j := 3019) 2687 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v14

set_option maxRecDepth 1000000 in
theorem v16 : Cov 13172329 :=
  block (a := 12545075) (h := 123) (j := 3028) 2688 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v15

set_option maxRecDepth 1000000 in
theorem v17 : Cov 13830945 :=
  block (a := 13172329) (h := 128) (j := 3037) 2722 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v16

set_option maxRecDepth 1000000 in
theorem v18 : Cov 14522493 :=
  block (a := 13830945) (h := 134) (j := 3046) 2717 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v17

set_option maxRecDepth 1000000 in
theorem v19 : Cov 15248617 :=
  block (a := 14522493) (h := 139) (j := 3055) 2747 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v18

set_option maxRecDepth 1000000 in
theorem v20 : Cov 16011047 :=
  block (a := 15248617) (h := 145) (j := 3064) 2757 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v19

set_option maxRecDepth 1000000 in
theorem v21 : Cov 16811599 :=
  block (a := 16011047) (h := 151) (j := 3073) 2771 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v20

set_option maxRecDepth 1000000 in
theorem v22 : Cov 17652179 :=
  block (a := 16811599) (h := 157) (j := 3082) 2798 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v21

set_option maxRecDepth 1000000 in
theorem v23 : Cov 18534787 :=
  block (a := 17652179) (h := 163) (j := 3091) 2826 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v22

set_option maxRecDepth 1000000 in
theorem v24 : Cov 19461527 :=
  block (a := 18534787) (h := 170) (j := 3100) 2838 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v23

set_option maxRecDepth 1000000 in
theorem v25 : Cov 20434603 :=
  block (a := 19461527) (h := 177) (j := 3109) 2855 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v24

set_option maxRecDepth 1000000 in
theorem v26 : Cov 21456333 :=
  block (a := 20434603) (h := 184) (j := 3118) 2883 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v25

set_option maxRecDepth 1000000 in
theorem v27 : Cov 22529149 :=
  block (a := 21456333) (h := 192) (j := 3127) 2896 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v26

set_option maxRecDepth 1000000 in
theorem v28 : Cov 23655607 :=
  block (a := 22529149) (h := 200) (j := 3136) 2920 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v27

set_option maxRecDepth 1000000 in
theorem v29 : Cov 24838387 :=
  block (a := 23655607) (h := 208) (j := 3145) 2943 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v28

set_option maxRecDepth 1000000 in
theorem v30 : Cov 26080307 :=
  block (a := 24838387) (h := 216) (j := 3154) 2971 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v29

set_option maxRecDepth 1000000 in
theorem v31 : Cov 27384323 :=
  block (a := 26080307) (h := 225) (j := 3163) 2984 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v30

set_option maxRecDepth 1000000 in
theorem v32 : Cov 28753539 :=
  block (a := 27384323) (h := 235) (j := 3172) 3001 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v31

set_option maxRecDepth 1000000 in
theorem v33 : Cov 30191215 :=
  block (a := 28753539) (h := 244) (j := 3181) 3037 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v32

set_option maxRecDepth 1000000 in
theorem v34 : Cov 31700775 :=
  block (a := 30191215) (h := 254) (j := 3190) 3059 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v33

set_option maxRecDepth 1000000 in
theorem v35 : Cov 33285813 :=
  block (a := 31700775) (h := 265) (j := 3199) 3073 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v34

set_option maxRecDepth 1000000 in
theorem v36 : Cov 34950103 :=
  block (a := 33285813) (h := 276) (j := 3208) 3089 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v35

set_option maxRecDepth 1000000 in
theorem v37 : Cov 36697609 :=
  block (a := 34950103) (h := 287) (j := 3217) 3123 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v36

set_option maxRecDepth 1000000 in
theorem v38 : Cov 38532489 :=
  block (a := 36697609) (h := 299) (j := 3226) 3147 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v37

set_option maxRecDepth 1000000 in
theorem v39 : Cov 40459113 :=
  block (a := 38532489) (h := 311) (j := 3235) 3172 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v38

set_option maxRecDepth 1000000 in
theorem v40 : Cov 42482069 :=
  block (a := 40459113) (h := 324) (j := 3244) 3194 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v39

set_option maxRecDepth 1000000 in
theorem v41 : Cov 44606173 :=
  block (a := 42482069) (h := 338) (j := 3253) 3215 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v40

set_option maxRecDepth 1000000 in
theorem v42 : Cov 46836481 :=
  block (a := 44606173) (h := 352) (j := 3262) 3235 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v41

set_option maxRecDepth 1000000 in
theorem v43 : Cov 49178305 :=
  block (a := 46836481) (h := 366) (j := 3271) 3262 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v42

set_option maxRecDepth 1000000 in
theorem v44 : Cov 51637221 :=
  block (a := 49178305) (h := 381) (j := 3280) 3288 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v43

set_option maxRecDepth 1000000 in
theorem v45 : Cov 54219083 :=
  block (a := 51637221) (h := 397) (j := 3289) 3315 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v44

set_option maxRecDepth 1000000 in
theorem v46 : Cov 56930037 :=
  block (a := 54219083) (h := 414) (j := 3298) 3331 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v45

set_option maxRecDepth 1000000 in
theorem v47 : Cov 59776539 :=
  block (a := 56930037) (h := 431) (j := 3307) 3363 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v46

set_option maxRecDepth 1000000 in
theorem v48 : Cov 62765365 :=
  block (a := 59776539) (h := 449) (j := 3316) 3389 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v47

set_option maxRecDepth 1000000 in
theorem v49 : Cov 65903633 :=
  block (a := 62765365) (h := 467) (j := 3325) 3416 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v48

set_option maxRecDepth 1000000 in
theorem v50 : Cov 69198815 :=
  block (a := 65903633) (h := 487) (j := 3334) 3438 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v49

set_option maxRecDepth 1000000 in
theorem v51 : Cov 72658755 :=
  block (a := 69198815) (h := 507) (j := 3343) 3460 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v50

set_option maxRecDepth 1000000 in
theorem v52 : Cov 76291693 :=
  block (a := 72658755) (h := 528) (j := 3352) 3489 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v51

set_option maxRecDepth 1000000 in
theorem v53 : Cov 80106277 :=
  block (a := 76291693) (h := 550) (j := 3361) 3516 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v52

set_option maxRecDepth 1000000 in
theorem v54 : Cov 84111591 :=
  block (a := 80106277) (h := 573) (j := 3370) 3543 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v53

set_option maxRecDepth 1000000 in
theorem v55 : Cov 88317171 :=
  block (a := 84111591) (h := 597) (j := 3379) 3566 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v54

set_option maxRecDepth 1000000 in
theorem v56 : Cov 92733029 :=
  block (a := 88317171) (h := 622) (j := 3388) 3596 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v55

set_option maxRecDepth 1000000 in
theorem v57 : Cov 97369681 :=
  block (a := 92733029) (h := 648) (j := 3397) 3620 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v56

set_option maxRecDepth 1000000 in
theorem v58 : Cov 102238165 :=
  block (a := 97369681) (h := 675) (j := 3406) 3647 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v57

set_option maxRecDepth 1000000 in
theorem v59 : Cov 107350073 :=
  block (a := 102238165) (h := 703) (j := 3415) 3678 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v58

set_option maxRecDepth 1000000 in
theorem v60 : Cov 112717577 :=
  block (a := 107350073) (h := 732) (j := 3424) 3705 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v59

set_option maxRecDepth 1000000 in
theorem v61 : Cov 118353455 :=
  block (a := 112717577) (h := 763) (j := 3433) 3732 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v60

set_option maxRecDepth 1000000 in
theorem v62 : Cov 124271127 :=
  block (a := 118353455) (h := 795) (j := 3442) 3757 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v61

set_option maxRecDepth 1000000 in
theorem v63 : Cov 130484683 :=
  block (a := 124271127) (h := 828) (j := 3451) 3786 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v62

set_option maxRecDepth 1000000 in
theorem v64 : Cov 137008917 :=
  block (a := 130484683) (h := 862) (j := 3460) 3819 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v63

set_option maxRecDepth 1000000 in
theorem v65 : Cov 143859363 :=
  block (a := 137008917) (h := 899) (j := 3469) 3845 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v64

set_option maxRecDepth 1000000 in
theorem v66 : Cov 151052331 :=
  block (a := 143859363) (h := 936) (j := 3478) 3874 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v65

set_option maxRecDepth 1000000 in
theorem v67 : Cov 158604947 :=
  block (a := 151052331) (h := 975) (j := 3487) 3903 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v66

set_option maxRecDepth 1000000 in
theorem v68 : Cov 166535195 :=
  block (a := 158604947) (h := 1016) (j := 3496) 3934 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v67

set_option maxRecDepth 1000000 in
theorem v69 : Cov 174861955 :=
  block (a := 166535195) (h := 1059) (j := 3505) 3961 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v68

set_option maxRecDepth 1000000 in
theorem v70 : Cov 183605053 :=
  block (a := 174861955) (h := 1103) (j := 3514) 3995 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v69

set_option maxRecDepth 1000000 in
theorem v71 : Cov 192785305 :=
  block (a := 183605053) (h := 1150) (j := 3523) 4020 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v70

set_option maxRecDepth 1000000 in
theorem v72 : Cov 202424571 :=
  block (a := 192785305) (h := 1198) (j := 3532) 4051 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v71

set_option maxRecDepth 1000000 in
theorem v73 : Cov 212545799 :=
  block (a := 202424571) (h := 1248) (j := 3541) 4081 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v72

set_option maxRecDepth 1000000 in
theorem v74 : Cov 223173089 :=
  block (a := 212545799) (h := 1301) (j := 3550) 4112 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v73

set_option maxRecDepth 1000000 in
theorem v75 : Cov 234331743 :=
  block (a := 223173089) (h := 1356) (j := 3559) 4140 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v74

set_option maxRecDepth 1000000 in
theorem v76 : Cov 246048331 :=
  block (a := 234331743) (h := 1413) (j := 3568) 4171 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v75

set_option maxRecDepth 1000000 in
theorem v77 : Cov 258350747 :=
  block (a := 246048331) (h := 1472) (j := 3577) 4203 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v76

set_option maxRecDepth 1000000 in
theorem v78 : Cov 271268285 :=
  block (a := 258350747) (h := 1534) (j := 3586) 4234 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v77

set_option maxRecDepth 1000000 in
theorem v79 : Cov 284831699 :=
  block (a := 271268285) (h := 1599) (j := 3595) 4264 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v78

set_option maxRecDepth 1000000 in
theorem v80 : Cov 299073283 :=
  block (a := 284831699) (h := 1666) (j := 3604) 4296 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v79

set_option maxRecDepth 1000000 in
theorem v81 : Cov 314026947 :=
  block (a := 299073283) (h := 1737) (j := 3613) 4326 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v80

set_option maxRecDepth 1000000 in
theorem v82 : Cov 329728295 :=
  block (a := 314026947) (h := 1810) (j := 3622) 4358 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v81

set_option maxRecDepth 1000000 in
theorem v83 : Cov 346214709 :=
  block (a := 329728295) (h := 1886) (j := 3631) 4391 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v82

set_option maxRecDepth 1000000 in
theorem v84 : Cov 363525445 :=
  block (a := 346214709) (h := 1966) (j := 3640) 4422 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v83

set_option maxRecDepth 1000000 in
theorem v85 : Cov 381701717 :=
  block (a := 363525445) (h := 2047) (j := 3650) 4460 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v84

set_option maxRecDepth 1000000 in
theorem v86 : Cov 400786803 :=
  block (a := 381701717) (h := 2134) (j := 3659) 4491 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v85

set_option maxRecDepth 1000000 in
theorem v87 : Cov 420826143 :=
  block (a := 400786803) (h := 2224) (j := 3668) 4524 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v86

set_option maxRecDepth 1000000 in
theorem v88 : Cov 441867451 :=
  block (a := 420826143) (h := 2318) (j := 3677) 4557 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v87

set_option maxRecDepth 1000000 in
theorem v89 : Cov 463960823 :=
  block (a := 441867451) (h := 2416) (j := 3686) 4589 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v88

set_option maxRecDepth 1000000 in
theorem v90 : Cov 468991633 :=
  block (a := 463960823) (h := 2533) (j := 3688) 998 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v89

end PG

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1.H2 := fun y h1 h2 =>
  PG.v90 y h1 (lt_of_le_of_lt h2 (by norm_num))
