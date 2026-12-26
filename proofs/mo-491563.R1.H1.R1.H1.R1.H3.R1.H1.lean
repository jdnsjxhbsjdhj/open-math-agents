import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1
import Mathlib
section
namespace OMA
namespace R_mo_491563_R1_H1_R1_H1_R1_H4_R1
open OMA.S_mo_491563
def _oma_src_core_cda52c170d : Prop := ∀ n : ℕ, 20000 < n → n < 3 ^ 15 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)



end R_mo_491563_R1_H1_R1_H1_R1_H4_R1
end OMA
end
def _oma_src_stmt : Prop := OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1._oma_src_core_cda52c170d


-- Credit: @bigdegenenergy

/-!
Kernel check of `H1`: every index `20000 < n < 3 ^ 15` fails the local Lucas square test at one of the
sieve primes `5 ≤ p ≤ 113`.

The check is a packed sieve. By the digit product, the quadratic character of the Lucas product
at `q * p ^ k + r` is the product of the characters at `q` and at `r < p ^ k`. So for each `p` one
table of `p ^ k` bits for each sign, shifted to a window of `3 ^ 8` consecutive integers, removes
all failing indices of the window in one step. Here every integer of a window is a candidate, so
the start set of each window is `2 ^ 6561 - 1`. The kit is the one of the step `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1`, with the
ternary index map removed. The recurrence and `fastT` are adapted from the step
`mo-491563.R1.H1.R1.H1.R1.H2`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H1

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


def TB : ℕ := 52866801305949397812431028255776686954127866029632635004380929643235403432497792477159185136489610573556873091883017190894027828167787666327725460722157083808528430775419054844972979058486361825962199321317819826235465861671342345826116849397096269731588556335381655336703297659984371231829015141382882138868603326103440028112784333393110379298776942675686970930379703841794922526149505319282681468240110340304824271157045528567167816310299890774814432158624702156988844947641192971235261345749055601670887995781422572441989208604601119308039815141715155077372010077999284675029176208858825424057488640197898065103768014747634793912737372061835515894697286032745988043891826927024984065213363131096820357272126418292283514274241796306397946422063129718216860924144733975393262880407217299552110298486642059007271495771876052592158257402542991806250300477798600709295280293614264116851007863457311399857438293006828919770338214858215584025802926703588512737068728072820914995562419904938765204640796924037859898574699005437672212807718453684607009980695253436233287434069581348476533967107884124265195096621716247300096345387869982245409868317901491777490034118731457210115984016773941618664455270998720709098040007176777460468501866031323023038652832647678630408179029540194881266280769458529751767454153939806241092528583722306636708956617340082076570807520933210148543546408255060499237926207696596366907531196154783101758068720779648013614675480687952704401340666775841575261900335881127931760786754548178794087720456544543550736541394865535979804417373918568644386159993271222193507221008860295909092111199020079130126902220246226460558841681994621993280650503752592715102159978055627587741486152683056649204135324914687504682023759690217742004220921896411353767121392155987762901842508261463392617886354093804554197295664792511952904937507156486375900118755707601962491286799487045913273968701306112757465600457935741878396805296678767329619929425856731366893633480990716338695058641179533527623999957444817781200515209726472214439188712348611678194240163934310949320996639627824630569106746022144926794031317084942678085808775469374183022569435786699955552377091761981006643612138106301761222228211017041075939612962744334851913785599353626323274407850270516456548368635854607886251630222235819607060474533200518605298890614033329395457223256298523382043398062998838160634423896000859690336300742079743348583330893073446904897791683622288101492728493626834068199584633223379337729937289283656318277800989909482592774867830627926998255440015967321828231356065110988730721942289228992391517872791908163575060420950801875030825601205495538550744957772338094557973086725168696110334352083229175862217297680430891490932339110265756867229665032679776723550691380602219790202824341344130360771592739816720351028469899694393786720792640711055642341508737608864634452002008122089963706320033099775534466055585322508493690148366830238971031605595623061546347152251977158778064736469178697425573972815883021996063799976455983349904195543180343018291114967444162832959359091971131876957031752071155125266223332774901878301445059580727629190318182016857398560249019043395259364376740090834248761172642536353188984635142810786329608563795585935352535711726269479773795911214364848571172278576571870400776367867911501009567312321184329073907894383194899149875185035245715285316334180168114581251550596549350562637444440831280122667180211555869280637564553731242405846636888006172661316472538249421513240813661476156032127917266003244870845967765494111204850372714989273582979572870944919191332782474019336076729333537282800711768956239734322501034956231388197453854854574548057714104510460072673844723815112000339768045384617075311333515638343507174199799272519033874878186425549998910018007371497283812147374852772808305571557836971875678868431472657821131671850091427156678486137842459843427797725244650989529707877470085902320189887481124195886771113301928952664880872721595824466465065928758144494877187433766591013293906985828395642915446572940563346947142983035767015193655908135697404216334734593766609795260938909542240511655068603404116360313834711896244259809267936071147620186357571227428136761621642716710630024291888312582209253236829584872800131231717919989751466700131562854866964455635671526188282853848710492155187657949473257306165006764544500579298348474296185422362399629871820978366833807538064372113479212962319320061366961683594742159697601627149207547767336280814006493969941971775857808167286614508091630229448559006008206571614395781555220212500736985836928406765034734672896853080187366698118761021189753438089251661103973226809714120284444384072212303169804157918351365082108916653037895223300950606704177884171957835537719557454046946686693130508056299616208028924349358948141096885875586502492968949657481187632170741711184090707888561433452194519352613666930699661056533360747594033576544829729191021971153733393398424626437801981487948517802854353207536996436011553146749571396247217667049432315104590060781310630287587975091320342012142149330839387244879883999168570635375824832755316221134753450207290200334342398455054556332342266850723794116816132878382855022431575848885642904224703721820471158222759410324905258579214878784015925362865460030775327244405708850094495394296970053600855787084492830964729465802607576626959187800325127540106157540614364719347788809362979706608114999922400640938372929755675190726045597904377979306973481493368184344322552217630057314254365526536308896787411660876767671622022797341852500684151136206408112674237816624804409400239269231198046690503100550240996225257936649147996920615512651987471218610252184830300249980057692943961607134530681988363622148736321836513439207552252910178896720547924543094529483751658408864183411149124010905285868660182489813466288147760519621864606610192260944435344034285802059950999447519934585164033805939620309038138913739216848133912748849502964578880893057900767505912452796143848379140158813912552208949717861619955474026959568987791111041464049334361850350499633243976161549011843402052064674587041658736513364824129107000948626840287028468518058240868060759687733253651515153783644802613023125782747384603640337957723271894940340595199265131968020946504966337313431504912112783890010748430281056629136370005423624033036856895865127374563300000509891291000745585639249450729412180658754300664873235838632344708017687655611755104023286624227011205644650670022495975317132664790823060801298261321546305178622403989160691676841420215010128772946763894069012586347879911263135907140599809

def tb (d : ℕ) : ℕ := (TB >>> (192 * d)) &&& (2 ^ 192 - 1)

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

private lemma tb_all : (List.range 114).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 114) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 113) (f : ℕ) :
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

def ev (p m : ℕ) : ℕ := (dpR p 18 m 1) ^ (p / 2) % p

private lemma ev_cast {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hm : m < p ^ 18) :
    ((ev p m : ℕ) : ZMod p) = eu p m := by
  have h := dpR_mod p hp hp' 18 m 1 hm
  rw [one_mul] at h
  have hc : ((dpR p 18 m 1 : ℕ) : ZMod p) = (lp p m : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  unfold ev eu
  rw [ZMod.natCast_mod, Nat.cast_pow, hc]

/-- `true` stands for the character value `-1` and `false` for `1`. -/
def sg (p : ℕ) (s : Bool) : ZMod p := cond s (-1) 1

def pick (p e : ℕ) (s : Bool) (t : Bool → ℕ) : ℕ :=
  cond (Nat.beq e 1) (t s) (cond (Nat.beq e (p - 1)) (t (!s)) 0)

private lemma pick_sound {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hm : m < p ^ 18)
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

private lemma tab_sound {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (k : ℕ) :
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
    have hd17 : d < p ^ 18 := lt_of_lt_of_le hd (Nat.le_self_pow (by norm_num) p)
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

private lemma win_sound {p k b j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hb : b + 1 < p ^ 18)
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
    (hl : ∀ pk ∈ l, 2 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ b + 1 < pk.1 ^ 18) :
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
  [(5, 6), (7, 5), (11, 4), (13, 4), (19, 3), (23, 3), (17, 4), (29, 3), (31, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (113, 2), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3), (71, 3), (73, 3), (79, 3)]

private lemma sieve_spec :
    ∀ pk ∈ sieve, pk.1.Prime ∧ 5 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ pk.1 % 2 = 1 := by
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
private theorem c_0 : chk 3 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_1 : chk 67 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_2 : chk 131 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_3 : chk 195 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_4 : chk 259 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_5 : chk 323 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_6 : chk 387 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_7 : chk 451 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_8 : chk 515 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_9 : chk 579 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_10 : chk 643 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_11 : chk 707 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_12 : chk 771 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_13 : chk 835 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_14 : chk 899 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_15 : chk 963 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_16 : chk 1027 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_17 : chk 1091 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_18 : chk 1155 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_19 : chk 1219 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_20 : chk 1283 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_21 : chk 1347 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_22 : chk 1411 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_23 : chk 1475 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_24 : chk 1539 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_25 : chk 1603 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_26 : chk 1667 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_27 : chk 1731 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_28 : chk 1795 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_29 : chk 1859 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_30 : chk 1923 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_31 : chk 1987 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_32 : chk 2051 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_33 : chk 2115 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_34 : chk 2179 64 = true := by decide +kernel

private lemma all_windows (t : ℕ) (hlo : 3 ≤ t) (hhi : t < 2243) :
    kill (6561 * t) sieve MASK = true := by
  obtain ⟨c, hc⟩ : ∃ c, c = (t - 3) / 64 := ⟨_, rfl⟩
  have hc' : c < 35 := by omega
  have ht : t = (3 + 64 * c) + (t - 3) % 64 := by omega
  have hr : (t - 3) % 64 < 64 := by omega
  rw [ht]
  refine chk_sound (3 + 64 * c) 64 ?_ _ hr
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

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H1

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H1 in
theorem oma_aux_cda52c170d : _oma_src_stmt := by
  intro n hlo hhi
  have hlo' : 20001 ≤ n := by first | omega | simpa using hlo
  have hhi' : n < 14348907 := by first | omega | simpa using hhi
  have hk := all_windows (n / 6561) (by omega) (by omega)
  have hdec : 6561 * (n / 6561) + n % 6561 = n := Nat.div_add_mod n 6561
  have hbig : ∀ pk ∈ sieve, 2 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ 6561 * (n / 6561) + 1 < pk.1 ^ 18 := by
    intro pk hpk
    obtain ⟨_, h5, hpm, _⟩ := sieve_spec pk hpk
    refine ⟨by omega, hpm, ?_⟩
    have h1 : (5 : ℕ) ^ 18 ≤ pk.1 ^ 18 := Nat.pow_le_pow_left h5 18
    have h3 : 14348907 + 1 < 5 ^ 18 := by norm_num
    omega
  obtain ⟨pk, hpk, he⟩ := kill_sound _ (n % 6561) sieve hbig MASK hk
    (mask_mem _ (Nat.mod_lt _ (by norm_num)))
  obtain ⟨hp, h5, hpm, hodd⟩ := sieve_spec pk hpk
  rw [hdec] at he
  exact ⟨pk.1, hp, by omega, not_sq_of_eu hp h5 hodd he⟩

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1.H1]
  intros
  have aux2 := oma_aux_cda52c170d
  dsimp only [_oma_src_stmt] at aux2
  apply aux2
  all_goals assumption
