import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-
# The branch with 103, 607 and 751 but without 6143

We use the split of @PastaPastaPasta. Two further primes are forced by
successor divisibility. Removing the six specified primes leaves only
11, 103, 607 and 751 as possible factors greater than three outside the
remaining set. At most one further factor of three is available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace SixPrimes

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p &&
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381].contains p)) &&
  screen 406386973348493881095858264026098853290351626697621206819284563427347332955444770249574604340061988434018381817174816087024515596363603832276959399824051288774388426595497343487386320287875653515676476574085384038991381974899511509660383298512282923722054461226615354246945927422905039680047255035482884420922281020138372290451947673104544836921680082354159996190453109215577667187737545592435541854367137222606367915336594844346623366864260232642842300423926697063099200174804487081817533002106349722839213791743475379628976330244128635959711015438056734898399834088734032703975259835804875946089388006983416839088104737613827509890975406139469639457372376152866815942880916418683128621194813744370988048911499542452831635311796303810544372517865487135558784494335226145938550901121693267879379501807790600077831262814540155910585515184395406774559055523569981215168859612000973688475913654091047678171543959911881437546407139843311566384650137180212144229979631784899801245997820841735514973116977117195850700708487184467464225225419066392448085611187741225510946917249518771595602070176331940418314664532259818752476417721227971285187902294122945787535847902245903837727376178069218580133587968324345426263897805166716505057412530209719341880739560982148503074741853519007692578614377722299660374873773656428784051233607492246545729040331722941429976637277279171480934290188080252548505148936852303590242982076621991962196842020906082709976289126071147255685665207093174273332375928235131067693337288443816130840356253138824407351046578943696903544180889707283810684233161537967334064375165476958594057909714048928800993719182815734831518412093436231372604470803986696040093780443534162196297384122959998714564038195531118971063851592609308027257545602566685464861499659455752983534684557997715550732963773303958120999182845754946095464259110444138387373477478991261711086349722026679548648340634152417927839247858937436747083517622066828028645732501809896354753728692823778649884324086513415028727285352162729190629346943255356902243212542044612494700773812681065222644515836695388059890724537444930831403036970419410185812673041576306929321112377110834254755523689798959363177600224701511167675038480519196521994508909696433028706169051364092571166785494142657741581077861456897820695159758597176427886416797674803969265457924636866209999535339992787715248259688084755946651042942015301322522033119968124291374560928530325183710952243897614417671783236027625282946171174074025443004446606575283819998383698963673330123901478673264912574566072601532748998342615157363165757940946124701665887042444328107910108309743374284121313102451524313219446037911532390744038923826779643380889939390703593577666772605329242723031911883406138623132711679017625937690872010463787460086464184668354677927173410719407005422452450467995555285763288714454065599969938693201696892246610912296779007464782242532466342389084333607318282469290408682288706921211110316153197640030364494859597520207449796808071400927117404585626808508224993109916610771794512558326268741750621566496645527884030644306196757985913429954771353392540150301980100226752306143854336295557773915018224071255464663588014668707149157155269761694309767288809487035713568411728062487788363284279949042173643365020734460730469179818736816048601708701380265986904343529865673591649852420864347252133677066596572875008467584941944305806876229337757159537221846136707922559472571762778052248803808339927004845558333471271904782107663998815729277480785949043577173598392140645081662980028502624746931304123006627989513098975613555770908242097879221475996492767904369279555723880584325990005881971766716372665723088887585955822575938410412259011764715614395515721374147259593945799277255992888098356501801034497001322884211926926633767801867958580844635288816924972799976861700109909397829442596994432357704682163730154173633748384482174930292077798578181678196697694855319148794406757919008305425524082767462034692532463162185103814467124718204822759330028181216420154111001213724079273298033312231429496399297345246888378787998334101820235880185618818026038886875308542244755220052486463180405543575290386643300497755947482671720658119297120622888144847127794141136228268043740694055658006878864930879139404013984315207659160321908972894221650903054926966281304085524741248681373824101071097146186298759671956048042531674395270960266892167685267279170760536979518391643169059801904573099215842109562681974404801246043117373061682939747245214873854212339519331006019231669420434635872882994124252413283080875199288048909236563801909542088785206654092937052459225982135156391257101213830332506435371988234368517840054968600075518261349557473791824789717531767420239952474853770853944502797760898343095149794351325138752301520685246643974391864646140368677557763169270858961633872968960610573038523956481397495516525403636721043429274904757614960737839229116661525686211354415557071347107192455911080380542717766500207882955851848107907299817964773395974000945718130357912233315512063176116991599212029851121022697148899652597379840301927847772062473981213574075401226500773962259318816173180674374857309136325302229796932245033107690349500783403188287202626623207931432076992279257521783443471895154041347612268996133231639478153469362227653812094009495594339012871424431915244072023014878972358160837285142343942531233512767501571909437209437890732236793482972400194908860169748422598779303029474758188026654902155885332432494314479577458422053228815867356733085447011769930112666886016874082282376728744227630978189797255143680149369071121416533751228547266857209627621595742802015854495877406657477211823350603628048363188215803142336853749134713998881179669167192915336140250368983237329025011623331351024082900602546655226405145714074581707156435927146708432654982474959902365839506932269738916936969889487554875748273353958481031949934537191411077721644518789978435468311555160490990734163148069489212983622561603132511596766923499243867916752488047400194159415097598388959454820760827973399945821234592245349169636958403674638029852129279577479124633829436709198517400713149705321153557794902512933131136755236157947147050136019985219477375802363046593507368941945827660500637110164009913606064458096103506903988644555899058641197899913174233918738249116863217516724160522595474161343861956890264736908201984872599041691103940352163889894615246305932892502316474302791972126202953396527141805875793368309834314081833991166052304617113872034760918239295751598344092300019814955139138731875761456371598731884380771633509287999831055221720388574435269961683282404719946939524258660618357047702163887108200714102392381320293052191079829073851620591060051515606874963923554244563949299404005265059672541257809405212887489716868885710625076071622793196525311611667281609986858632933796899199236122210761296293357805758223548886446136889722404793046348774429614771851228903079348795826155925088501333266062813976330450116954791449033334717 p &&
  screen 1227666352568721141874424021005928608723003558669749171308772647597708923004729941094186095687231651182562363813215823847540805428595121132541740505653726226138347473757754404994148252523418531847144839729602825130333758783396627429515421574932149553834155 p &&
  screen 6493662271162276091 p

private def mult (j p : ℕ) : ℕ :=
  cond (keep (2*p-1)) 2 <| cond (keep (4*p-1)) 4 <| cond (j == 0)
    (cond (keep (8*p-1)) 8 10) 6

private def fee (j u n : ℕ) : ℕ :=
  forceNat (mult j (n-1)) fun k =>
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], v, l => emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l))))))
  | h :: H, v, l =>
    walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l)

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble y x) (x :: y :: ys) (y :: place x ys)

private def decreasing : List ℕ → List ℕ
  | [] => []
  | x :: xs => place x (decreasing xs)

private def discard (j u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | g, n :: ns => forceNat (fee j u n) fun d =>
    cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      · exact le_trans (ge z mem) le
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      refine List.pairwise_cons.mpr ⟨?_,ih sorted⟩
      intro z hz
      rcases (mem_place _ _ _).mp hz with rfl|mem
      · exact le_of_not_ge le
      · exact ge z mem

private lemma sorted_decreasing (l : List ℕ) : (decreasing l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [decreasing]
  | cons x l ih => exact place_sorted x ih

private lemma discard_mem {n j u g : ℕ} {l : List ℕ} (order : l.Pairwise (· ≥ ·)) (mem : n ∈ l)
    (ge : g ≤ ((l.filter (fun x => n ≤ x)).map (fee j u)).sum) : n ∈ discard j u g l := by
  induction l generalizing g with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp order
    have nx : n ≤ x := (List.mem_cons.mp mem).elim (fun e => e.le) (bound n)
    rw [discard,forceNat_eq]
    by_cases done : g ≤ fee j u x
    · rw [Nat.ble_eq.mpr done,cond_true]
      exact mem
    rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp done),cond_false]
    simp [nx] at ge
    apply ih sorted _ (by omega)
    by_contra no
    have e := (List.mem_cons.mp mem).resolve_right no
    have empty : (l.filter fun y => n ≤ y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,le⟩ := List.mem_filter.mp hy
      have yn := bound y my
      have : n = y := le_antisymm (of_decide_eq_true le) (e.symm ▸ yn)
      exact no (this.symm ▸ my)
    simp [empty] at ge
    exact done ge

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen,forceNat_eq] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381] : List ℕ).contains p = false := by simpa using out
  simp only [keep,forceNat_eq,screen_ok _ hp,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit,forceNat_eq,cond_eq_ite]
  split_ifs <;> (repeat' apply layer_old h) <;> exact h

set_option maxHeartbeats 1500000 in
private lemma emit_new {x i v lo u : ℕ} (l : List ℕ)
    (e : x = 2^i * v) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) : x ∈ emit lo u v l := by
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  let r := cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0
  have rv : r ≤ i := by
    unfold r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true]
      exact (Nat.log2_lt (Nat.div_pos le pos).ne').mpr ((Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      omega
  let n := v <<< r
  have high : lo < n := by
    unfold n r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true,Nat.shiftLeft_eq,mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.log2_lt (Nat.div_pos le pos).ne').mp (by omega))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false,Nat.shiftLeft_zero]
      omega
  have rep : x = 2^(i-r) * n := by
    rw [show n = v <<< r from rfl,Nat.shiftLeft_eq,mul_comm v,← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  have cap : i-r ≤ 5 := by
    by_contra! bad
    have : 2^6*n ≤ x := by rw [rep]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    omega
  rw [emit,forceNat_eq,forceNat_eq]
  generalize hn : v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0) = y
  change n = y at hn
  subst y
  simp only [cond_eq_ite,beq_iff_eq]
  split_ifs <;> simp only [mem_layer,allowed,and_true] <;>
    interval_cases i-r <;> norm_num at rep <;> omega

private lemma walk_old {x : ℕ} {l : List ℕ} (mem : x ∈ l) (j lo u : ℕ) (H : List ℕ) (v : ℕ) :
    x ∈ walk j lo u H v l := by
  induction H generalizing v l with
  | nil =>
    rw [walk]
    apply emit_old
    cases (j == 0) <;> simp only [cond_true,cond_false]
    · apply emit_old
      cases (j == 1) <;> simp only [cond_true,cond_false]
      · apply emit_old
        cases (j == 2) <;> simp only [cond_true,cond_false]
        · exact emit_old mem _ _ _
        · exact mem
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 3)
    (good : ∀ h ∈ H, Nat.Prime h) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) (l : List ℕ) {b v i : ℕ}
    (rep : x = 2^i * (b*v)) (dv : v ∣ 3^j * H.prod) : x ∈ walk j lo u H b l := by
  induction H generalizing v b l with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨k,le',rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    rw [walk]
    by_cases zero : k = 0
    · apply emit_new _ (i := i) _ lt le small allowed res
      simpa [zero] using rep
    · rw [show (j == 0) = false by simp; omega,cond_false]
      apply emit_old
      by_cases one : k = 1
      · apply emit_new _ (i := i) _ lt le small allowed res
        simpa [one,mul_comm b] using rep
      · rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        by_cases two : k = 2
        · apply emit_new _ (i := i) _ lt le small allowed res
          rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
          exact rep
        · have three : k = 3 := by omega
          rw [show (j == 2) = false by simp; omega,cond_false]
          apply emit_old
          apply emit_new _ (i := i) _ lt le small allowed res
          rw [three,show (3:ℕ)^3 = 27 by decide,mul_comm b] at rep
          exact rep
  | cons h H ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ H, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * H.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    rw [walk]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {j n : ℕ} {H : List ℕ}
    (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) :
    ∃ v, v ∣ 3^j * H.prod ∧ ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ 3^j * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp.2 p hp (dvd_trans pi dv) with rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small := ((hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)).trans supp.1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ))
    (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (small : u < 64 * (lo+1)) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part (by omega) even supp
  have res : (p+1)%3 ≠ 1 := by
    intro h
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  exact walk_new cap good lt le small (by simpa using keep_ok hp out) res [] e hv

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  high : ∀ h, h ∈ P ∨ h ∈ H → 3 < h
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {j lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State (left j (p+1)) (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · have := s.cap
    unfold left
    split_ifs <;> omega
  · have t := s.ternary
    rw [← add_sum_erase P _ hp] at t
    have := s.cap
    unfold left
    split_ifs with full nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero full
      have ge := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero nine
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero three
      have ge := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1 ≠ 0) div
      omega
    · omega
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · intro h hh
    apply s.high
    rcases hh with x | y
    · exact Or.inl (mem_of_mem_erase x)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at y
      rcases y with rfl | ⟨mem,_⟩
      · exact Or.inl hp
      · exact Or.inr mem
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported j H (p+1) := by
  refine ⟨(single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans s.ternary,?_⟩
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma mult_ge (j p : ℕ) : 2 ≤ mult j p := by
  simp only [mult,cond_eq_ite]
  split_ifs <;> decide

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ))
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : keep (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    exact keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 5 → v = 1 ∨ v = 2 ∨ v = 4 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 3) : ¬t ∣ v := by
      intro dv
      have dp : t ∣ p+1 := eq.symm ▸ dvd_mul_of_dvd_right dv _
      rcases s.support p hp t pr dp with rfl | rfl | ⟨h,_⟩
      · omega
      · have := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans s.ternary
        have := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
        omega
      · have := s.high t h; omega
    have h3 := miss 3 (by decide) (by decide) (by decide)
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4
  · rcases h with rfl|rfl|rfl <;> norm_num at live <;>
      simp only [mult,cond_eq_ite,live] <;> split_ifs <;> omega
  · simp only [mult,cond_eq_ite,beq_iff_eq]
    split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  let k : ℚ := mult j (n-1)
  (k+2)/(k*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have big : (2 : ℚ) ≤ mult j (n-1) := by exact_mod_cast mult_ge _ _
  have kp : (0 : ℚ) < mult j (n-1) := by linarith
  simp only [loss,W]
  field_simp
  linarith

private lemma weight_pos (j p : ℕ) (hp : 2 ≤ p) : 0 < 1 - loss j (p+1) := by
  have small := le_W j (p+1) (by omega)
  have h : W (p+1) < 1 := by
    rw [W,div_lt_one (by positivity)]
    exact_mod_cast show 2 < p+1 by omega
  linarith

private lemma le_weight (j p : ℕ) (hp : 2 ≤ p) : A p ≤ weight j p := by
  have pos : 0 < p := by omega
  rw [weight,le_inv_comm₀ (by unfold A; positivity) (weight_pos j p hp)]
  have eq : (A p)⁻¹ = 1 - 1 / ((p : ℚ)+1) := by unfold A; field_simp; ring
  rw [eq]
  have kp : (0 : ℚ) < mult j p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c) (step : mult j c * c ≤ p+1) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have kp : (0 : ℚ) < mult j c := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - 2 / ((mult j c : ℚ) * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  refine sub_le_sub_left ((le_W j (p+1) (by omega)).trans ?_) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast step)

private lemma path_loss (j : ℕ) (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, loss j (q+1)) ≤ (∏ q ∈ Q, weight j q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp := high p (mem_insert_self p Q)
    have eq : (weight j p)⁻¹ = 1 - loss j (p+1) := inv_inv _
    have pos := (weight_pos j p hp).le
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; dsimp only; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; dsimp only; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ)) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, loss j n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, weight j q := by
    refine path_bound f (weight j) P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => le_weight j p (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact weight_step (high p hp) (high _ h) (s.successor hp h (out p hp) ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss j Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, weight j q := by
      apply prod_pos
      intro q hq
      exact inv_pos.mpr (weight_pos j q (high q (mem_filter.mp hq).1))
    have loss : (∏ q ∈ Q, weight j q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * v) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private def debit (u n : ℕ) : ℚ :=
  if n = 1 <<< n.log2 then (if u < n then W n else 0) else 2 / (u : ℚ)

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ (2*((H.length : ℚ)+j) + 4) / (u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have ok : ∀ n ∈ F, ∃ h ∈ H, h ∣ n := fun _ hn => (mem_filter.mp hn).2
    choose! f mem dv using ok
    refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
    · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
    · intro x hx y hy e
      obtain ⟨p,hp,px,_⟩ := prop x (sub (mem_filter.mp hx).1)
      obtain ⟨q,hq,qy,_⟩ := prop y (sub (mem_filter.mp hy).1)
      subst x y
      exact congrArg (· + 1) (s.unique p hp q hq (f _) (Or.inr (mem _ hx)) (dv _ hx) (e.symm ▸ dv _ hy))
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc d
        rcases supp.2 c pc d with h | rfl | ⟨h,_⟩
        · exact Or.inl h
        · exact (fail d).elim
        · exact (no ⟨c,h,d⟩).elim
      obtain ⟨v,hv,i,eq⟩ := odd_part (by omega) (s.even hp) pure
      simp at hv
      subst v
      rw [mul_one,← pow_succ] at eq
      have bad := (mem_filter.mp mem).2
      exact bad (by rw [eq,Nat.shiftLeft_eq,one_mul,Nat.log2_two_pow])
    let D := P.filter fun p => 3 ∣ p+1
    have card : G.card ≤ D.card := by
      refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
      · intro n hn
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        simpa using (show p ∈ D from mem_filter.mpr ⟨hp,div _ hn⟩)
      · intro n hn m hm e
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        obtain ⟨q,hq,rfl,_⟩ := prop m (sub (mem_filter.mp hm).1)
        simpa using congrArg Nat.succ e
    refine card.trans (le_trans ?_ s.ternary)
    calc D.card = ∑ _p ∈ D, 1 := by simp
         _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
           exact sum_le_sum fun p hp => (by decide : Nat.Prime 3).factorization_pos_of_dvd
             (by omega) (mem_filter.mp hp).2
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have len : X.card ≤ H.length+j := by
    have eq : F.card + G.card = X.card := card_filter_add_card_filter_not _
    omega
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2),add_div]
  apply add_le_add
  · change ∑ n ∈ X, debit u n ≤ _
    calc ∑ n ∈ X, debit u n = ∑ _n ∈ X, 2/(u : ℚ) := by
           exact sum_congr rfl fun n hn => if_neg (mem_filter.mp hn).2
         _ = 2*(X.card : ℚ)/u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr; exact_mod_cast len
  · simp only [not_ne_iff]
    let Y := T.filter fun n => n = 1 <<< n.log2
    calc ∑ n ∈ Y, debit u n = ∑ n ∈ Y, if u < n then W n else 0 := by
           exact sum_congr rfl fun n hn => if_pos (mem_filter.mp hn).2
         _ ≤ _ := by
           rw [← sum_filter]
           apply dyad_sum (v := 1) hu _ (fun n hn => (mem_filter.mp hn).2.le)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := mult j (n-1)
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  have raw : loss j n * (M : ℚ) ≤ (↑((k+2)*M/(k*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (k+2)*M) (mul_pos kp hn))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,forceNat_eq,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,forceNat_eq,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (k+2)*M/(k*n)+1 ≤ (k+2)*M/(k*n)+1 - 2*M/u + 2*M/u by omega)

private lemma list_cost (j : ℕ) {u : ℕ} (hu : 0 < u) (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n ∧ n ≤ u) :
    (∑ n ∈ X, (loss j n - debit u n)) * (M : ℚ) ≤ ((l.map fun n => fee j u n).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X (fun n => loss j n - debit u n) h,add_mul]
      refine add_le_add ?_ key
      exact short_bound j hu (pos n h).1 (pos n h).2
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ))
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss out
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  let V := fun n => loss j n - debit u n
  have ht := credit_sum s prop hu
  have decomp : (a : ℚ) / b ≤ 1 / (M : ℚ) + (∑ n ∈ T, debit u n) + ∑ n ∈ T.filter (fun n => ¬u < n), V n := by
    refine hLoss.trans ?_
    rw [add_assoc,add_le_add_iff_left]
    have eq : (∑ n ∈ T, loss j n) = (∑ n ∈ T, debit u n) + ∑ n ∈ T, V n := by
      simp [V,sum_sub_distrib]
    rw [eq,add_le_add_iff_left,← sum_filter_add_sum_filter_not T (fun n => u < n)]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    apply sub_nonpos.mpr
    refine le_trans (le_W j n (by omega)) ?_
    unfold debit
    split
    · simp
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast big.le)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), V n) * (M : ℚ) ≤
      ((l.map fun n => fee j u n).sum : ℕ) := by
    apply list_cost j hu
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      exact ⟨by omega,le_of_not_gt (mem_filter.mp hn).2⟩
  have tf : ((2*((H.length : ℚ)+j) + 4) / u) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := (2*(H.length+j)+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  have hl := mul_le_mul_of_nonneg_right decomp (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 e.2.2.1 X →
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at check
    obtain ⟨⟨hu,_⟩,low⟩ := check
    have small : u < 64 * (max lo (b/a)+1) := by
      have pos := s.pos.1
      have high : b < (max lo (b/a)+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [mul_assoc]
      omega
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le small

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold out hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp : p ∈ P := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported j H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have retained : p+1 ∈ discard j u (a*M/b-tail j u H) (decreasing l) := by
      apply discard_mem (sorted_decreasing l) ((mem_decreasing _ _).mpr mem)
      have lb := s.threshold out hu ((decreasing l).filter (fun n => p+1 ≤ n)) (by
        intro r hr sp le
        exact List.mem_filter.mpr ⟨(mem_decreasing _ _).mpr (inside r hr sp le),
          decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩)
      exact Nat.sub_le_iff_le_add'.mpr lb
    have branch := List.all_eq_true.mp branches (p+1) retained
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,13,19,47,103,607,751,6143,37,16381} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass
private def e0 : Entry := (262112,480754045894155374878200438047984808735,237683329571381436224071688851559030264656671,0,[262111,131071,6007,1951,1213,823,191,43])
private def e1 : Entry := (52322,338762788233886286135355336011,16808073781633713678156706610767179,1,[52321,31231,8191,43,607,751])
private def e2 : Entry := (131072,664924403959536511367008152699,33055301767995587434421675330301051,0,[131071,33023,19423,8191,127,61,103,751])
private def e3 : Entry := (1048574,77624503084756323180145996252758545195356687900509046759,147649547317214261114944244320583065178291870266840285677979623,1,[1048573,262111,210943,155383,131071,31231,127,43,751])
private def e4 : Entry := (262112,909595489725421607738591428841393214687751501,268574242668676087780444081044285750372357995965773,1,[262111,210943,155383,131071,31231,127,43,751])
private def e5 : Entry := (210944,7379493910946139950341814078005040891987,1024658418260493026925402142772664063592745043,1,[210943,155383,131071,31231,8191,127,43,751])
private def e6 : Entry := (190754,6208258063267162715523393148599290657357,926585225669701418701266384475019261708171853,1,[190753,155383,131071,31231,8191,43,103])
private def e7 : Entry := (262112,10347784938882638571004962275916552927923,1273207656422237702983479333489548126140037811,1,[262111,155383,131071,31231,127,43,103,751])
private def e8 : Entry := (155384,58010690821147956157425504180572077,4857513253630094513330151475861555318701,1,[155383,131071,31231,8191,127,43,103,751])
private def e9 : Entry := (210944,3886019205500503859473822985582894755485,768492165094142061092948324541925126808645277,0,[210943,131071,116537,31231,8191,127,43,751])
private def e10 : Entry := (81001472,46686316710391824697280609375369931787835260243419,27526480651981932233445346655959899171918304670272445976027,0,[81001471,524287,262111,131071,31231,19423,127,43,751])
private def e11 : Entry := (524222,4689486150690551449469292914882584660878255,339784143847053615604427488298873714399099705828271,0,[524221,131071,79103,31231,19423,127,43,751])
private def e12 : Entry := (155384,725333088840555794546914553939,37060167799361372945427680233320531,1,[155383,31231,8191,127,43,103,751])
private def e13 : Entry := (116538,484372689146455645287486391965,27795066222393545747870137475466909,0,[116537,31231,8191,127,43,103,751])
private def e14 : Entry := (131072,574526590427258084903831161211,31261548905801114107271396973037947,1,[131071,31231,19423,8191,127,43,103,751])
private def e15 : Entry := (79104,252170876806730963534476202619,18866738661455131411429601626280571,0,[79103,31231,19423,8191,127,43,751])
private def e16 : Entry := (3401312,1070993845459210662498122246505790405308423749392455,5286591895684844874988190594001070912836351103339422177351,0,[3401311,1048573,131071,19423,8191,127,61,751])
private def e17 : Entry := (3401312,1070259324487923055266002661670975276803894772028397,5285956641316425804065852795855549203870911996821305873389,0,[3401311,1048447,524287,131071,19423,127,61,751])
private def e18 : Entry := (4194272,1682084151068640326502672754352651815603977819220077,6518290931917394961426664151536231239915683667803295672429,0,[4194271,1048447,524287,106291,19423,127,61,751])
private def e19 : Entry := (1048574,771841719443145667278346984100571099693041433,1554280656983394013363726690679291282930714393167641,0,[1048573,131071,106291,19423,8191,127,61,751])
private def e20 : Entry := (131072,9492754588792505154369796518877107,2827233526473661098677359812720836384691,0,[131071,106291,19423,8191,127,61,751])
private def e21 : Entry := (313932,11145446856044840213037740758447062523353,2154757461846328932736994139597804118988299737,0,[313931,262111,131071,19423,61,43,751])
private def e22 : Entry := (288384,9679842633307702296789482609978733770133,1979401273272247330176034163429650290179061141,0,[288383,262111,131071,26161,19423,61,43])
private def e23 : Entry := (528384,2183911195253463764827512659564866101223165923,1127198417311039461399256645193120139737519506657251,0,[528383,524287,155383,131071,26161,8191,61,751])
private def e24 : Entry := (4194272,1570551761084519131790881751233465547239272413085390506705470391,9829913188400206900649648449974694477825484978234930323811568710763447,1,[4194271,2096893,524287,499711,155383,26161,43,751])
private def e25 : Entry := (1048448,978067885433883548425298491477082192942852385779357,1117678572291941115548890782524383806647621069145174421149,1,[1048447,524287,499711,155383,131071,26161,43,751])
private def e26 : Entry := (524288,8311750519147776286475040673530812560260163,559160882087072945698140474860496861077553546214467,1,[524287,262111,155383,131071,26161,61,43,751])
private def e27 : Entry := (196584,520316829200354664570848132719182856917,799886566405032287041319884891353507490153173,0,[196583,155383,131071,26161,61,43,751])
private def e28 : Entry := (262112,2050072724741891162414254265439524275133,1066516778190328857473369499645226490600670141,1,[262111,155383,131071,26161,61,43,751])
private def e29 : Entry := (499712,7596861895488275484957187013796762722333,2033299501914331804834115874714208006701555741,1,[499711,155383,131071,26161,8191,43,751])
private def e30 : Entry := (524288,8170590391533154024985870158677349810205,2133298038186390291510621358357706700892192797,1,[524287,155383,131071,26161,8191,61,43,751])
private def e31 : Entry := (155384,23345072267451112468615036819685347,4068950857424254828959370265441841397731,1,[155383,131071,26161,8191,61,43,751])
private def e32 : Entry := (2096894,893828220066085575706936919585087523405095649170265,3517504137590912898982273800257917885876431084100642165593,0,[2096893,524287,131071,116537,26161,61,43,751])
private def e33 : Entry := (1048448,1226247997104312358979704488851579973820942989,1677483847573964383963451544860857414220196778805901,0,[1048447,524287,131071,116537,26161,61,43,751])
private def e34 : Entry := (524288,2695620663515954004110032999490905111539,1599970096317662584721451389398660508561898483,0,[524287,131071,116537,26161,8191,61,43,751])
private def e35 : Entry := (116538,261268677088444697203154418675,23282851251770277938907837292936179,0,[116537,26161,8191,61,43,751])
private def e36 : Entry := (52322,7211612944341921604801218731,10453178478456393351824716227496107,1,[52321,19423,8191,61,43,751])
private def e37 : Entry := (131072,318769383614394456461695364981,26186589636087955754229035772522357,1,[131071,26161,19423,8191,61,43,751])
private def e38 : Entry := (131072,57564094289540833567537741139,21003524725126469767630742617439571,1,[131071,20983,19423,8191,127,103,751])
private def e39 : Entry := (167864,118703368019362067479850667179,26899273454340812190368573887368363,1,[167863,19423,8191,127,103,751])
private def e40 : Entry := (33024,6997057087582220619813765,252193862624040309713221653381,0,[33023,19423,8191,127,61,103,751])
private def e41 : Entry := (26162,3956289151365746474373259,199789348033416665427356438667,1,[26161,19423,8191,61,43,751])
private def e42 : Entry := (26574,4138859304341728308812415,202935757245211614632511855231,0,[26573,19423,8191,127,61,751])
private def e43 : Entry := (31232,6202965548424552058369669,238508509935844802490798093957,1,[31231,19423,8191,127,43,103,751])
private def e44 : Entry := (20984,1661754558866634972611245,160245399250226745562563363501,1,[20983,19423,8191,127,103,751])
private def e45 : Entry := (33024,2954290734605290472039175,201165603338014545558716113671,0,[33023,15493,8191,103,607,751])
private def e46 : Entry := (524222,17107874432248002493791924556490982409233,5439696589777087616116544106178859761930716177,0,[524221,131071,58271,13183,127,61,43,751])
private def e47 : Entry := (1048448,8705614613766073960352928419438994568221416793,5072256234983576140467435862570987172330393105194329,0,[1048447,524287,233083,131071,13183,127,61,43,751])
private def e48 : Entry := (524288,12917655702575904863509011481226516795175,4837875672288228341983367650029984512646221607,0,[524287,233083,131071,13183,8191,127,61,43,751])
private def e49 : Entry := (233084,42238595680149933212691761466798297,9227533149378543320706726754678228742361,0,[233083,131071,13183,8191,127,61,43,751])
private def e50 : Entry := (1048448,19580700111566656883472488420559552974555988115,9741724571178239071066527157508609338769069410369683,1,[1048447,524287,499711,131071,52201,13183,127,751])
private def e51 : Entry := (7995392,2901518244510357735697854395614515704891132923122599,40859597176260692789593086567359833330426654674486116258727,1,[7995391,1048573,262111,131071,52201,13183,127,751])
private def e52 : Entry := (6152192,1054509815849607337490501692439592876118674341720999,31440119190095449720207489645213356091897305716315989308327,1,[6152191,1048573,262111,131071,52201,13183,127,61])
private def e53 : Entry := (1048574,1002066204785563367082982152330144763873946713,5110393872702497324970484441268705099028509634423897,1,[1048573,262111,131071,52201,13183,127,61,751])
private def e54 : Entry := (288384,34821392601270921452071891403570067,10227536116441974042069676390463969459091,0,[288383,131071,52201,13183,8191,127,61])
private def e55 : Entry := (316392,41647653735892363368789620177765595,11220843043512247979750772350850382169307,0,[316391,131071,52201,8191,127,61,751])
private def e56 : Entry := (374784,55879267566684109884106016156872467,13291722009717883361394394006051874991891,0,[374783,131071,52201,13183,8191,127,751])
private def e57 : Entry := (499712,86327394924081549750276839503869715,17722307834662012984595763476887128028947,1,[499711,131071,52201,13183,8191,127,751])
private def e58 : Entry := (262112,28418238769195281562182996432288115,9295796628153262356452790034020387813747,1,[262111,131071,52201,13183,127,61,751])
private def e59 : Entry := (1048448,6016248738386884068380487685382298897605275749,9100873204778628470310939060367087826358713586626661,0,[1048447,524287,499711,131071,48767,13183,43,607,751])
private def e60 : Entry := (91622,10801113923791176546709159,474909610604073495735219842727,1,[91621,13183,8191,127,43,607])
private def e61 : Entry := (33024,578008221786789545484645,171171893681342913193090720101,0,[33023,13183,8191,127,61,607,751])
private def e62 : Entry := (58272,4982816794847418969815109,302042740414424276857783646277,0,[58271,13183,8191,127,61,43,751])
private def e63 : Entry := (48768,3324732959360718159896037,252779569971173117151302278629,0,[48767,13183,8191,61,43,607,751])
private def e64 : Entry := (31232,265372885802765150348389,161883215079248418433619485797,1,[31231,13183,8191,127,43,607,751])
private def e65 : Entry := (52202,3923834378874747051022099,270579415015588571952655079187,1,[52201,13183,8191,127,61,751])
private def e66 : Entry := (4194272,1079223756256003961186141633691,2137121991687929184250585876170308763,0,[4194271,9887,8191,127,61,43,607,751])
private def e67 : Entry := (262112,4644005257033833032287077,1018946683742564552998322275173,0,[262111,9887,127,61,43,607,751])
private def e68 : Entry := (26162,733243108735393255637,10286224992710532123119829,1,[26161,8191,61,43,607,751])
private def e69 : Entry := (13184,174461683026799327643,5183414398490231450597787,1,[13183,8191,127,61,43,607,751])
private def e70 : Entry := (20984,510298878320914957043,8250290853638817152991987,1,[20983,8191,127,103,607,751])
private def e71 : Entry := (9888,32548939989696107835,3887462501545393184560443,0,[9887,8191,127,61,43,607,751])
private def e72 : Entry := (19424,443131439262091831163,7636915562609100012513147,1,[19423,8191,127,61,43,103,751])
private def e73 : Entry := (7995392,15964891193726531321101909244822749,413617667649135233773362495154283598103773,1,[7995391,131071,52321,6007,43,607])
private def e74 : Entry := (52322,3075820426240855272375517,394686944952576213104750544093,1,[52321,6007,61,43,607])
private def e75 : Entry := (210944,453327913921143779520400378475,183572370149992507077135806363912811,1,[210943,155383,6007,127,61,43])
private def e76 : Entry := (699008,720561771968755615423988101610524333,269027032944171003978569363345246644653741,1,[699007,524287,131071,19423,6007,61,103])
private def e77 : Entry := (1153344,66782747040173792389279862977760095409109165255,232589690835242230628686121138648263813021457935459527,0,[1153343,1048573,499711,131071,19423,127,43,103])
private def e78 : Entry := (576672,41452645216893833738360259137088877572339,110907628352804476256975363013733897121515254003,0,[576671,524287,499711,131071,19423,127,43,103])
private def e79 : Entry := (1048574,232756591940165351929498667573733699259001,201665671734464275266495848276400224229064084089,1,[1048573,499711,131071,19423,6007,127,43,103])
private def e80 : Entry := (566912,37496047194382528387788507234486952893779,109030546875283720595136845829734627458386730323,1,[566911,524287,499711,131071,19423,6007,127])
private def e81 : Entry := (524288,1581429784431233523954304792787,384870298786952067688262582985930963,1,[524287,131071,19423,6007,127,61,43,103])
private def e82 : Entry := (374784,921146774027605414544647590099,275121918320061830227356611243872467,0,[374783,131071,19423,6007,127,43,103])
private def e83 : Entry := (499712,1472890111488171368982854293715,366829469121161891667291738316003539,1,[499711,131071,19423,6007,127,43,103])
private def e84 : Entry := (210944,197548954407191048068310929619,154849720548127323420884313444356307,1,[210943,131071,19423,6007,127,61,43])
private def e85 : Entry := (116538,3305733377125845608115195,652683342219643336072100523003,0,[116537,6007,127,61,43,103])
private def e86 : Entry := (155384,6274528960759535639907733,870246323177315706504296451477,1,[155383,6007,127,61,43,103])
private def e87 : Entry := (131072,4416490598269130654762797,734083238354092448769972520749,1,[131071,19423,6007,127,61,43,103])
private def e88 : Entry := (19424,76424743439059106003,5600653373775224487262419,1,[19423,6007,127,61,43,103])
private def e89 : Entry := (31232,298175114808205066355,9005509216721105697456243,1,[31231,6007,127,43,103,607])
private def e90 : Entry := (20984,105721032339454405643,6050481889611570582105099,1,[20983,6007,127,103,607])
private def e91 : Entry := (31232,147399229223198139803,8249927953989719436174747,1,[31231,5503,127,103,607,751])
private def e92 : Entry := (8192,43056050678732773,393189289121613551589,1,[8191,127,61,43,103,607,751])
private def e93 : Entry := (9012,52170808101572193,432551420372953206369,0,[9011,127,61,43,103,607])
private def e94 : Entry := (5504,13177431224351845,264158302775758683237,1,[5503,127,61,103,607,751])
private def e95 : Entry := (6008,18779672372048269,288351612715606471053,1,[6007,127,61,43,103,607])
private def e96 : Entry := (4944,6952718838022485,237276847287038918997,0,[4943,127,61,43,607,751])
private def e97 : Entry := (192,205659947327835,72192885241078107,0,[191,61,43,103,607,751])
private def e98 : Entry := (4,353406533,4648373829,1,[11,103,607,751])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 [e3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 [e5,e6,e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, b6, b7, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 [e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 [e10,e11]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, b11, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 [e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 [e17,e18,e19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b17, b18, b19, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 [e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b24, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 [e26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 [e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 [e23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 [e27,e28,e29,e30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b27, b28, b29, b30, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 [e32]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b32, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 [e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 [e34]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b34, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 [e21,e22,e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b21, b22, b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 [e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e35,e36,e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b35, b36, b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 [e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 [e12,e13,e14,e15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b12, b13, b14, b15, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e38,e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b38, b39, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 [e47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b47, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 [e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e51,e52]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b51, b52, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 [e53]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 [e46,e49]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b46, b49, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 [e59]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b59, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 [e54,e55,e56,e57,e58]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b54, b55, b56, b57, b58, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 [e1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 [e60,e61,e62,e63,e64,e65]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b60, b61, b62, b63, b64, b65, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 [e66,e67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b66, b67, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 [e40,e41,e42,e43,e44]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, b41, b42, b43, b44, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 [e73]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b73, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 [e77]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b77, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b76, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 [e78,e79,e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b78, b79, b80, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 [e75]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b75, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b87 : excluded e87 := by
  apply exclude e87 [e81,e82,e83,e84]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b81, b82, b83, b84, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b88 : excluded e88 := by
  apply exclude e88 [e85,e86,e87]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b85, b86, b87, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b89 : excluded e89 := by
  apply exclude e89 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b90 : excluded e90 := by
  apply exclude e90 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b91 : excluded e91 := by
  apply exclude e91 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b92 : excluded e92 := by
  apply exclude e92 [e45,e68,e69,e70,e71,e72]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b45, b68, b69, b70, b71, b72, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b93 : excluded e93 := by
  apply exclude e93 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b94 : excluded e94 := by
  apply exclude e94 [e91]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b91, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b95 : excluded e95 := by
  apply exclude e95 [e74,e88,e89,e90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, b88, b89, b90, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b96 : excluded e96 := by
  apply exclude e96 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b97 : excluded e97 := by
  apply exclude e97 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e98 := by
  apply exclude e98 [e92,e93,e94,e95,e96,e97]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b92, b93, b94, b95, b96, b97, by simp⟩

private def baseSet : Finset ℕ := {13,19,47,103,607,751}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 11 baseSet)
    (odd : Odd a)
    (balance : (2^a + 1)*4294967296*(∏ p ∈ X, (p+1)) = 2^a*4648373829*(∏ p ∈ X, p)) :
    State 1 [11,103,607,751] 4 353406533 4648373829 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [11,103,607,751] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*1549457943 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*1549457943*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*1549457943*(∏ q ∈ X,q)) = 2^a*4648373829*(∏ q ∈ X,q) by ring, ← balance]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left d3 _) dvd_rfl
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero nz (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul nz (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have value : Nat.factorization (2^a*1549457943) c = if c = 3 then 1 else if c ∈ [11,103,607,751] then 1 else 0 := by
      rw [show (1549457943:ℕ) = 11*103*607*751*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 11).factorization,(by norm_num : Nat.Prime 103).factorization,
        (by norm_num : Nat.Prime 607).factorization,(by norm_num : Nat.Prime 751).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [11,103,607,751] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*4294967296*(∏ p ∈ X, A p) = 2^a*4648373829 := by
    have h : ((2:ℚ)^a + 1)*4294967296*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*4648373829*(∏ p ∈ X,(p:ℚ)) := by
      have z := congrArg (Nat.cast : ℕ → ℚ) balance
      push_cast at z
      exact z
    have pp : (∏ p ∈ X, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast (prime p hp).1.ne_zero)
    apply mul_right_cancel₀ pp
    rw [mul_assoc,← prod_mul_distrib]
    refine Eq.trans ?_ h
    congr 1
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 1 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [11,103,607,751] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    obtain ⟨pp,gt,_⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := supply c (by omega)
      by_contra h
      rw [if_neg h] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt,_⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
        rcases h with rfl|rfl|rfl|rfl <;> norm_num
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro p hp
    rcases hp with mem | mem
    · have := (prime p mem).2.1
      omega
    · simp at mem
      omega
  · decide
  · have hp : 0 < ∏ p ∈ X, A p := prod_pos (fun p _ => by unfold A; positivity)
    have eq : (2:ℚ)^a * (4294967296 * ∏ p ∈ X, A p) < 2^a*4648373829 := by
      rw [← cross]
      linarith
    have le := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp eq
    norm_num
    linarith
  · have big : (M:ℚ) ≤ (2:ℚ)^a := by
      calc
        _ ≤ (2:ℚ)^150 := by norm_num [M]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ∏ p ∈ X, A p := prod_nonneg (fun p _ => by unfold A; positivity)
    have mp : (0:ℚ) < M := by norm_num [M]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp
    have aux := mul_nonneg (sub_nonneg.mpr big) hp
    norm_num [M] at aux
    unfold M
    push_cast
    linarith only [aux,cross]

private lemma force_prime {R : Finset ℕ} {e p q : ℕ}
    (prime : ∀ x ∈ R, Nat.Prime x)
    (balance : (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x))
    (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬ q ∣ 10395) (div : q ∣ p+1) : q ∈ R := by
  have d : q ∣ 2^e*10395*(∏ x ∈ R, x) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hp)) _
  rcases pr.dvd_mul.mp d with left | right
  · rcases pr.dvd_mul.mp left with pow | bad
    · exact (high (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two |>.mp (pr.dvd_of_dvd_pow pow))).elim
    · exact (miss bad).elim
  · have nz : ∀ r ∈ R, r ≠ 0 := fun r hr => (prime r hr).ne_zero
    have pos := pr.factorization_pos_of_dvd (prod_ne_zero_iff.mpr nz) right
    rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply] at pos
    by_contra out
    have zero : (∑ x ∈ R, x.factorization q) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(prime x hx).factorization]
      simp [show x ≠ q from fun e => out (e ▸ hx)]
    exact (ne_of_gt pos) zero

end SixPrimes

open SixPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h103 h751 h607 h16381 h6143
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h13 := f 103 13 h103 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := f 607 19 h607 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h13,h19,h47,h103,h607,h751]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*4294967296*(∏ p ∈ X, (p+1)) =
      2^(e+13)*4648373829*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 11 baseSet := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 11 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₃ : p ≠ 6143 := fun e => h6143 (e ▸ mem)
  have absent : p ≠ 37 := fun e => h37 (e ▸ mem)
  have absent₂ : p ≠ 16381 := fun e => h16381 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
