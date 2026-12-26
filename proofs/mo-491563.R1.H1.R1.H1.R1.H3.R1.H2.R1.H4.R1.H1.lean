import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H1`: every `3 ^ 18 ≤ n < 3 ^ 19` with `n % 3 = 0` and no ternary digit `2` fails
the local Lucas square test at one of 25 primes `5 ≤ p ≤ 103`. The `2 ^ 17` indices are
enumerated by binary masks `m` with `2 ^ 18 ≤ m < 2 ^ 19` and `m % 2 = 0`, read in base `3`;
Euler's criterion certifies the non-residue. The recurrence, `fastT` and the checker are adapted
from the steps `mo-491563.R1.H1.R1.H1.R1.H2` and `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1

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


def TB : ℕ := 63032370925944059535290490645339214296536826806318568680201398459664546958031527269637494693378815601713785658620753074744800641240677041310925942177631801021629753472540079331833711352050334315022490441304039356943516863711244086600433454112615563716595484820516393461782616064405184136630486887846162484100733272799830216360785693398863154261472176763430755840285276222421804027386981720819228031782192658120798085020798130784646306933659524161880315220874393450913759502415477460234692515612287822670645482268991159370033703911122286229500056627432422234304530378519141897833190428075224246471337593242103929669873584698637269034384162468339130523581940539689119404754969167896518148321431187794267430265394063243914473562685076167006161153134250280429435293627829171951248615946101603227735253073497363255968896466288206908007621322859247564557452615309147599085059798747986315701268210191878995758266901595684104711959328674058964129520326689098005552972027574637802539419584184108400012717102049329398819690881693243965155807558277112982687907958778216209603882608197360715658299506555219415455186171263221723079771379397707403540526544791373735958760188294101481674780721995252182375906219071558420251008227005857146771316715726530468306314851373512347560974181952381133527036669310774807070122451694029149341550818665477866920160268441378360680576664958882297031772884435813829838188834320303715144698932258297065662075266507300195605150179659758582653312259973082396323745309697397603598052353049580596487278429851089519018477735874522835087991699474387312595085335731567150136034955787006775824792302802071756153101037455814500649687830350941576966458548584680427165548810469801207455743109511918593206696727236189689910477281475531610970355561085115855312203507397957699888387571978110125046916200893488818666381699956890169435407538038720876870866489044591063537288767598536665120647884626093288870304833387332602650075570594959910800944969865145103371599072646973998115576261553519883388513349634530567165235724529351491098881906679464277232523336637407003689285617691498804568480208220717847602727595069259936438448032237854549028913659469889041388591711925452445120045206782283195983545322755760209428567115890708169619609509400532790872746059035233632434962109087367117515792235550479878561009201266926945859002822861846804933955631671057469331240294702826995176798144167970749339884853776069329826002815285349466041769047187286486709028872792883340465946760964898664974337557501045595075625905548643063048908841352610269422559563350912097912365431417311904639755710739679461320477840665495053358891912560509563643516294013370787365789669486720849700500914408988171556668412455963223412518841645463065822186861664636955548516065342993472250344197258363059783839847024061647400321257664527759546007275036199755610185556871537171839311537054129186093501382406111395105681552328327258531210180700697176100599510648878289310833421520941840782542181627163075927573025300498491867315173797017147393912000928067515092958989179366042558489972426582448306933213264473887765903060311368188255902493433014159871098985594624915293865788943654907770230607482244453741282105198774548623688925323018818476750602498006020853250221393442211129780797986547083968165071822613380054647813848604633179854854621023064331497880077417041980250558970377604357526998128339245210224423459807315962938325242838221442487087287103230317789154087251014663714167913177828942998300950167705002210554934623224596875437781456269121799343524152331203369931914975165244135030341253307843756554640784764814924308161422858886520993667043148835174465877897624233764854331163988176917138860104069049268865174965820541356296614304922439246916992181522673854263544024805199558854223207615923224653395900469268983327983890796706841197871927795462343088986013036443733427886316022607547683111405644543060725558348222807091661669719429664452081835935624734997547028634760122787869383642351580210896190715926264606382282306718159121590398434347615451298545282145878895782739813074219163315296839636883747181259243134980944182781079404327363619717164508757081688102239348044577757764248167259257453804568334531628397902333635386271450289709080212506599517824943757087830864668726389559069204535128317927667662869084750967629043643189521420000321695955611440471741145080184606357360112576715859952034262266620331935701668661507389946468901875223751649282439147107279600973506659964397033211575230488895079439634049441380282617062333558124501862616530822746510018453912405918511021571427100857572858405344691049069896074911074731233724203413558211620034232568033027021786053577446340068620203098727033879085837585065455523358328608760468255860533387498995752798032949311455390153507757935133197222758441281632895548514732528676175922426151528393598667375774098469149498339909321622615620407462456568224831009511542012875911337985397605736998405256406239406918410442612977483791268870039572149313178462157689215866134924122001290632857181487105

def PL : ℕ := 38834329586983358772332056189486705732333700418552709

def tb (d : ℕ) : ℕ := (TB >>> (160 * d)) &&& (2 ^ 160 - 1)

def pr (i : ℕ) : ℕ := (PL >>> (7 * i)) &&& 127

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def failsAt (n p : ℕ) : Bool :=
  Nat.ble p n && Nat.beq ((dpR p 17 n 1) ^ (p / 2) % p) (p - 1)

def hasWk (n k : ℕ) : Bool := Nat.rec false (fun i acc => acc || failsAt n (pr i)) k

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

def okM (n : ℕ) : Bool := hasWk n 25

def chk (lo len : ℕ) : Bool := Nat.rec true (fun i acc => okM (ternR 19 (lo + 2 * i)) && acc) len

private lemma tb_all : (List.range 104).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 104) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

def witnessPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private lemma witnessPrimes_spec :
    ∀ p ∈ witnessPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 103 ∧ p % 2 = 1 := by
  decide +kernel

private lemma pr_mem : ∀ i, i < 25 → pr i ∈ witnessPrimes := by
  decide +kernel

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 103) (f : ℕ) :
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

private lemma not_sq_of_euler {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (heul : (a ^ (p / 2)) % p = p - 1) :
    ∀ x : ZMod p, x ^ 2 ≠ (a : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2div : 2 * (p / 2) = p - 1 := by omega
  intro x hx
  have hcast : ((a ^ (p / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [heul, Nat.mod_eq_of_lt (by omega)])
  have hpow : ((a ^ (p / 2) : ℕ) : ZMod p) = x ^ (p - 1) := by
    push_cast
    rw [← hx, ← pow_mul, h2div]
  rw [hpow] at hcast
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at hcast
    have h0 : (0 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 0 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at hcast
    have h1 : (1 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 1 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega


lemma failsAt_sound {n p : ℕ} (hp : p ∈ witnessPrimes) (hn : n < 3 ^ 19)
    (hf : failsAt n p = true) :
    p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) := by
  obtain ⟨hp_prime, hp5, hp83, hp_odd⟩ := witnessPrimes_spec p hp
  simp only [failsAt, Bool.and_eq_true] at hf
  obtain ⟨hpn, heul⟩ := hf
  have hpn' : p ≤ n := Nat.le_of_ble_eq_true hpn
  have heul' : (dpR p 17 n 1) ^ (p / 2) % p = p - 1 := Nat.eq_of_beq_eq_true heul
  have hn_pow : n < p ^ 17 := by
    have h1 : (5 : ℕ) ^ 17 ≤ p ^ 17 := Nat.pow_le_pow_left hp5 17
    have h2 : (3 : ℕ) ^ 19 < 5 ^ 17 := by norm_num
    omega
  have hdp := dpR_mod p (by omega) hp83 17 n 1 hn_pow
  rw [one_mul] at hdp
  have hcast : ((dpR p 17 n 1 : ℕ) : ZMod p) =
      ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hdp
  refine ⟨hp_prime, hpn', ?_⟩
  rw [← hcast]
  exact not_sq_of_euler hp_prime hp5 hp_odd heul'

lemma hasWk_sound (n : ℕ) (k : ℕ) (hk : k ≤ 25) (h : hasWk n k = true) :
    ∃ i, i < k ∧ failsAt n (pr i) = true := by
  induction k with
  | zero => exact absurd h (by simp [hasWk])
  | succ k ih =>
    have h' : (hasWk n k || failsAt n (pr k)) = true := h
    rcases Bool.or_eq_true_iff.mp h' with h1 | h1
    · obtain ⟨i, hi, hf⟩ := ih (by omega) h1
      exact ⟨i, by omega, hf⟩
    · exact ⟨k, by omega, h1⟩

lemma chk_sound (lo len : ℕ) (h : chk lo len = true) :
    ∀ i, i < len → okM (ternR 19 (lo + 2 * i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (okM (ternR 19 (lo + 2 * len)) && chk lo len) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi
      exact h'.1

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

set_option maxHeartbeats 0 in
private def c128 : {_u : Unit // chk 262144 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c129 : {_u : Unit // chk 264192 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c130 : {_u : Unit // chk 266240 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c131 : {_u : Unit // chk 268288 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c132 : {_u : Unit // chk 270336 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c133 : {_u : Unit // chk 272384 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c134 : {_u : Unit // chk 274432 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c135 : {_u : Unit // chk 276480 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c136 : {_u : Unit // chk 278528 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c137 : {_u : Unit // chk 280576 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c138 : {_u : Unit // chk 282624 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c139 : {_u : Unit // chk 284672 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c140 : {_u : Unit // chk 286720 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c141 : {_u : Unit // chk 288768 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c142 : {_u : Unit // chk 290816 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c143 : {_u : Unit // chk 292864 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c144 : {_u : Unit // chk 294912 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c145 : {_u : Unit // chk 296960 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c146 : {_u : Unit // chk 299008 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c147 : {_u : Unit // chk 301056 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c148 : {_u : Unit // chk 303104 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c149 : {_u : Unit // chk 305152 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c150 : {_u : Unit // chk 307200 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c151 : {_u : Unit // chk 309248 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c152 : {_u : Unit // chk 311296 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c153 : {_u : Unit // chk 313344 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c154 : {_u : Unit // chk 315392 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c155 : {_u : Unit // chk 317440 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c156 : {_u : Unit // chk 319488 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c157 : {_u : Unit // chk 321536 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c158 : {_u : Unit // chk 323584 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c159 : {_u : Unit // chk 325632 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c160 : {_u : Unit // chk 327680 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c161 : {_u : Unit // chk 329728 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c162 : {_u : Unit // chk 331776 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c163 : {_u : Unit // chk 333824 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c164 : {_u : Unit // chk 335872 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c165 : {_u : Unit // chk 337920 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c166 : {_u : Unit // chk 339968 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c167 : {_u : Unit // chk 342016 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c168 : {_u : Unit // chk 344064 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c169 : {_u : Unit // chk 346112 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c170 : {_u : Unit // chk 348160 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c171 : {_u : Unit // chk 350208 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c172 : {_u : Unit // chk 352256 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c173 : {_u : Unit // chk 354304 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c174 : {_u : Unit // chk 356352 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c175 : {_u : Unit // chk 358400 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c176 : {_u : Unit // chk 360448 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c177 : {_u : Unit // chk 362496 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c178 : {_u : Unit // chk 364544 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c179 : {_u : Unit // chk 366592 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c180 : {_u : Unit // chk 368640 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c181 : {_u : Unit // chk 370688 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c182 : {_u : Unit // chk 372736 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c183 : {_u : Unit // chk 374784 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c184 : {_u : Unit // chk 376832 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c185 : {_u : Unit // chk 378880 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c186 : {_u : Unit // chk 380928 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c187 : {_u : Unit // chk 382976 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c188 : {_u : Unit // chk 385024 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c189 : {_u : Unit // chk 387072 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c190 : {_u : Unit // chk 389120 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c191 : {_u : Unit // chk 391168 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c192 : {_u : Unit // chk 393216 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c193 : {_u : Unit // chk 395264 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c194 : {_u : Unit // chk 397312 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c195 : {_u : Unit // chk 399360 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c196 : {_u : Unit // chk 401408 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c197 : {_u : Unit // chk 403456 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c198 : {_u : Unit // chk 405504 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c199 : {_u : Unit // chk 407552 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c200 : {_u : Unit // chk 409600 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c201 : {_u : Unit // chk 411648 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c202 : {_u : Unit // chk 413696 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c203 : {_u : Unit // chk 415744 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c204 : {_u : Unit // chk 417792 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c205 : {_u : Unit // chk 419840 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c206 : {_u : Unit // chk 421888 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c207 : {_u : Unit // chk 423936 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c208 : {_u : Unit // chk 425984 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c209 : {_u : Unit // chk 428032 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c210 : {_u : Unit // chk 430080 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c211 : {_u : Unit // chk 432128 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c212 : {_u : Unit // chk 434176 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c213 : {_u : Unit // chk 436224 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c214 : {_u : Unit // chk 438272 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c215 : {_u : Unit // chk 440320 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c216 : {_u : Unit // chk 442368 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c217 : {_u : Unit // chk 444416 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c218 : {_u : Unit // chk 446464 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c219 : {_u : Unit // chk 448512 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c220 : {_u : Unit // chk 450560 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c221 : {_u : Unit // chk 452608 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c222 : {_u : Unit // chk 454656 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c223 : {_u : Unit // chk 456704 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c224 : {_u : Unit // chk 458752 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c225 : {_u : Unit // chk 460800 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c226 : {_u : Unit // chk 462848 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c227 : {_u : Unit // chk 464896 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c228 : {_u : Unit // chk 466944 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c229 : {_u : Unit // chk 468992 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c230 : {_u : Unit // chk 471040 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c231 : {_u : Unit // chk 473088 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c232 : {_u : Unit // chk 475136 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c233 : {_u : Unit // chk 477184 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c234 : {_u : Unit // chk 479232 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c235 : {_u : Unit // chk 481280 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c236 : {_u : Unit // chk 483328 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c237 : {_u : Unit // chk 485376 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c238 : {_u : Unit // chk 487424 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c239 : {_u : Unit // chk 489472 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c240 : {_u : Unit // chk 491520 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c241 : {_u : Unit // chk 493568 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c242 : {_u : Unit // chk 495616 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c243 : {_u : Unit // chk 497664 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c244 : {_u : Unit // chk 499712 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c245 : {_u : Unit // chk 501760 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c246 : {_u : Unit // chk 503808 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c247 : {_u : Unit // chk 505856 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c248 : {_u : Unit // chk 507904 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c249 : {_u : Unit // chk 509952 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c250 : {_u : Unit // chk 512000 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c251 : {_u : Unit // chk 514048 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c252 : {_u : Unit // chk 516096 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c253 : {_u : Unit // chk 518144 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c254 : {_u : Unit // chk 520192 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c255 : {_u : Unit // chk 522240 1024 = true} := ⟨(), by decide +kernel⟩

lemma all_masks (m : ℕ) (hlo : 2 ^ 18 ≤ m) (hm : m < 2 ^ 19) (hr : m % 2 = 0) :
    okM (ternR 19 m) = true := by
  have hj : m / 2048 < 256 := by
    have : (2 : ℕ) ^ 19 = 524288 := by norm_num
    omega
  have hj' : 128 ≤ m / 2048 := by
    have : (2 : ℕ) ^ 18 = 262144 := by norm_num
    omega
  have hm' : m = (2048 * (m / 2048) + 0) + 2 * (m % 2048 / 2) := by omega
  have hi : m % 2048 / 2 < 1024 := by omega
  rw [hm']
  refine chk_sound (2048 * (m / 2048) + 0) 1024 ?_ (m % 2048 / 2) hi
  generalize m / 2048 = j at hj hj'
  interval_cases j
  · exact c128.2
  · exact c129.2
  · exact c130.2
  · exact c131.2
  · exact c132.2
  · exact c133.2
  · exact c134.2
  · exact c135.2
  · exact c136.2
  · exact c137.2
  · exact c138.2
  · exact c139.2
  · exact c140.2
  · exact c141.2
  · exact c142.2
  · exact c143.2
  · exact c144.2
  · exact c145.2
  · exact c146.2
  · exact c147.2
  · exact c148.2
  · exact c149.2
  · exact c150.2
  · exact c151.2
  · exact c152.2
  · exact c153.2
  · exact c154.2
  · exact c155.2
  · exact c156.2
  · exact c157.2
  · exact c158.2
  · exact c159.2
  · exact c160.2
  · exact c161.2
  · exact c162.2
  · exact c163.2
  · exact c164.2
  · exact c165.2
  · exact c166.2
  · exact c167.2
  · exact c168.2
  · exact c169.2
  · exact c170.2
  · exact c171.2
  · exact c172.2
  · exact c173.2
  · exact c174.2
  · exact c175.2
  · exact c176.2
  · exact c177.2
  · exact c178.2
  · exact c179.2
  · exact c180.2
  · exact c181.2
  · exact c182.2
  · exact c183.2
  · exact c184.2
  · exact c185.2
  · exact c186.2
  · exact c187.2
  · exact c188.2
  · exact c189.2
  · exact c190.2
  · exact c191.2
  · exact c192.2
  · exact c193.2
  · exact c194.2
  · exact c195.2
  · exact c196.2
  · exact c197.2
  · exact c198.2
  · exact c199.2
  · exact c200.2
  · exact c201.2
  · exact c202.2
  · exact c203.2
  · exact c204.2
  · exact c205.2
  · exact c206.2
  · exact c207.2
  · exact c208.2
  · exact c209.2
  · exact c210.2
  · exact c211.2
  · exact c212.2
  · exact c213.2
  · exact c214.2
  · exact c215.2
  · exact c216.2
  · exact c217.2
  · exact c218.2
  · exact c219.2
  · exact c220.2
  · exact c221.2
  · exact c222.2
  · exact c223.2
  · exact c224.2
  · exact c225.2
  · exact c226.2
  · exact c227.2
  · exact c228.2
  · exact c229.2
  · exact c230.2
  · exact c231.2
  · exact c232.2
  · exact c233.2
  · exact c234.2
  · exact c235.2
  · exact c236.2
  · exact c237.2
  · exact c238.2
  · exact c239.2
  · exact c240.2
  · exact c241.2
  · exact c242.2
  · exact c243.2
  · exact c244.2
  · exact c245.2
  · exact c246.2
  · exact c247.2
  · exact c248.2
  · exact c249.2
  · exact c250.2
  · exact c251.2
  · exact c252.2
  · exact c253.2
  · exact c254.2
  · exact c255.2

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi hr3 h2
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact absurd hlo (by norm_num)
  set L := Nat.digits 3 n with hL
  have hl2 : ∀ l ∈ L, l < 2 := by
    intro l hl
    have h3 : l < 3 := Nat.digits_lt_base (by norm_num) hl
    have hne : l ≠ 2 := by
      rintro rfl
      exact h2 hl
    omega
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := fun h => Nat.getLast_digit_ne_zero 3 hn0
  have hdig : Nat.digits 2 (Nat.ofDigits 2 L) = L := Nat.digits_ofDigits 2 (by norm_num) L hl2 hlast
  have hlen : L.length ≤ 19 := (Nat.digits_length_le_iff (by norm_num) n).mpr hhi
  have hlen' : ¬ L.length ≤ 18 := by
    intro h
    have := (Nat.digits_length_le_iff (by norm_num) n).mp h
    omega
  have hmlt : Nat.ofDigits 2 L < 2 ^ 19 := by
    have h1 := Nat.ofDigits_lt_base_pow_length (b := 2) (by norm_num) hl2
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hlen'
    simp at hlen'
  have hM0 : Nat.ofDigits 2 L ≠ 0 := by
    intro h
    rw [h] at hdig
    simp at hdig
    exact hLne hdig
  have hmge : 2 ^ 18 ≤ Nat.ofDigits 2 L := by
    have hb := Nat.base_pow_length_digits_le 2 (Nat.ofDigits 2 L) (by norm_num) hM0
    rw [hdig] at hb
    have hp : 2 ^ 19 ≤ 2 ^ L.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hp
    omega
  have hn_eq : ternR 19 (Nat.ofDigits 2 L) = n := by
    rw [ternR_spec 19 _ hmlt, hdig, hL, Nat.ofDigits_digits]
  have hpar : Nat.ofDigits 2 L % 2 = 0 := by
    have e : ternR 19 (Nat.ofDigits 2 L) =
        Nat.ofDigits 2 L % 2 + 3 * ternR 18 (Nat.ofDigits 2 L / 2) := rfl
    omega
  have hok := all_masks _ hmge hmlt hpar
  rw [hn_eq] at hok
  simp only [okM] at hok
  obtain ⟨i, hi, hf⟩ := hasWk_sound n 25 le_rfl hok
  obtain ⟨hp, hpn, hns⟩ := failsAt_sound (pr_mem i hi) hhi hf
  exact ⟨pr i, hp, hpn, hns⟩
