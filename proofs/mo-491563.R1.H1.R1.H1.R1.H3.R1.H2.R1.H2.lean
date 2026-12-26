import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H2`: every `3 ^ 16 ≤ n < 3 ^ 17` without a ternary digit `2` fails the local
Lucas square test at one of 21 primes `5 ≤ p ≤ 83`. The `2 ^ 16` indices are enumerated by
binary masks `m` with `2 ^ 16 ≤ m < 2 ^ 17` read in base `3`; Euler's criterion certifies the
non-residue. The recurrence, `fastT` and the checker are adapted from the merged steps
`mo-491563.R1.H1.R1.H1.R1.H2` and `mo-491563.R1.H1.R1.H1.R1.H3.R1.H1`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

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


def TB : ℕ := 198631602176108366787451331111134963954979923916502898939896977173988029102014223235246693234754043988265804847573044610502546440623917616180223421433552854996931800865185482561880651047733563802854553472767157474583491907852097620801028905706272044809845590094695926274760801292244127257400311762835317172909557502319919797153028220371710712734261179167242526532225707941636728623473528279500523580348191266454504495327090911211815180299247047295389674094201863788574707158504782634576820423049303193943045975747094067266439801349502898474709595731163767284049643268710052996945466354716031081185210489060254437640143122636822893198693105953987256066238889843108631415669164064263668697420775829480969540653648698024050482113593105761454001084009830206153022951662983917272180393059005339756302677334426385749623014321069623551255191472433999206752436794697997007475691947991825821620355903741674682237620277769786537739268973998802208011633240854492829025980704092408603110527038567150615248737239692856332543483057836592721104698674558372771108218038072664504656628517184246919339639402280980719827057484653655831579691344186722618298428633505406109379275176898678312822222191206836824170908908966421488463725910139171474293064610803409309009825644637250312026250975176379655416637346184925863067430986398103720267026457598268234559793615779263851339722716395342259562546841262659848482118928802871322765357657931298377312100993209090897239276501301064875634357398894898353979556320186294954699771193852425378199087580436143616855443960853387868602662048682085207550176621944006776280080512147556195360749190722196177304913339980695528534325879304889971752472309362426311682586163297525283759809602028541257710974066811748196990937123787176502968338857434914980803958672842169350338908479887321467555113650718737434942839801614585746772263726296344825750845867762274632468802994813531130441337392031077434228311519464359288310033787599077325663308840554022690153201653523353863076950472358139882301813325948090690962181021890985814188568956517754736437361107597512820419212258758311354114894076107783710876725022215800211355907735387160005135658587816978807138537402667249650619343337851541018871689670807618285108380287844041931161269066476546726705963620224450452648780066762522090791586983651137975188736837898895492389937235089958291278712427145778957791181863013824285220577091546624423460159161391709527523363588422172916217198394415053316182578972623088591058082192418179681565098935873092419974269680847899051585508987726582222110332967486999863765443641683278266684457908240593239144493195254169698120672242409649462396450055248110917156616522021858796388806658343026476052237166295008062695255398046860397818461208127389849828685993732862562129872820081737060918521990741730741746583753080907292206317360573827130731063885910255964166896359991108080224621695293025151568512714927682056828170894551301519396301046584655552579509868926434832622462177850150934542983821272722965576394223351237641145432178080825277856486294336510079118846307118646926252878975173277735245077518349686886917545349044869333545651547232672511291013506435614817492696236813530587040463163873467340487342701190602593189160814929265411661456381360004803992240917999338372876793943090507096298253090642730699043355165740062909332221183944401200555300257915820726896527014490155106530477591941027095193983837632927671028587443486425484072051719029588825960818973277070076668572524450154379822464065522194471332565543186980713956527226969475241738240001

def PL : ℕ := 116551607232121070950959070157990514470863749

def tb (d : ℕ) : ℕ := (TB >>> (140 * d)) &&& (2 ^ 140 - 1)

def pr (i : ℕ) : ℕ := (PL >>> (7 * i)) &&& 127

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def failsAt (n p : ℕ) : Bool :=
  Nat.ble p n && Nat.beq ((dpR p 17 n 1) ^ (p / 2) % p) (p - 1)

def hasWk (n k : ℕ) : Bool := Nat.rec false (fun i acc => acc || failsAt n (pr i)) k

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

def okM (n : ℕ) : Bool := hasWk n 21

def chk (lo len : ℕ) : Bool := Nat.rec true (fun i acc => okM (ternR 17 (lo + i)) && acc) len

private lemma tb_all : (List.range 84).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 84) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

def witnessPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private lemma witnessPrimes_spec :
    ∀ p ∈ witnessPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 83 ∧ p % 2 = 1 := by
  decide +kernel

private lemma pr_mem : ∀ i, i < 21 → pr i ∈ witnessPrimes := by
  decide +kernel

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 83) (f : ℕ) :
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


lemma failsAt_sound {n p : ℕ} (hp : p ∈ witnessPrimes) (hn : n < 3 ^ 18)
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
    have h2 : (3 : ℕ) ^ 18 < 5 ^ 17 := by norm_num
    omega
  have hdp := dpR_mod p (by omega) hp83 17 n 1 hn_pow
  rw [one_mul] at hdp
  have hcast : ((dpR p 17 n 1 : ℕ) : ZMod p) =
      ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hdp
  refine ⟨hp_prime, hpn', ?_⟩
  rw [← hcast]
  exact not_sq_of_euler hp_prime hp5 hp_odd heul'

lemma hasWk_sound (n : ℕ) (k : ℕ) (hk : k ≤ 21) (h : hasWk n k = true) :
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
    ∀ i, i < len → okM (ternR 17 (lo + i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (okM (ternR 17 (lo + len)) && chk lo len) = true := h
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
private def c64 : {_u : Unit // chk 65536 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c65 : {_u : Unit // chk 66560 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c66 : {_u : Unit // chk 67584 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c67 : {_u : Unit // chk 68608 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c68 : {_u : Unit // chk 69632 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c69 : {_u : Unit // chk 70656 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c70 : {_u : Unit // chk 71680 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c71 : {_u : Unit // chk 72704 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c72 : {_u : Unit // chk 73728 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c73 : {_u : Unit // chk 74752 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c74 : {_u : Unit // chk 75776 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c75 : {_u : Unit // chk 76800 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c76 : {_u : Unit // chk 77824 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c77 : {_u : Unit // chk 78848 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c78 : {_u : Unit // chk 79872 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c79 : {_u : Unit // chk 80896 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c80 : {_u : Unit // chk 81920 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c81 : {_u : Unit // chk 82944 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c82 : {_u : Unit // chk 83968 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c83 : {_u : Unit // chk 84992 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c84 : {_u : Unit // chk 86016 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c85 : {_u : Unit // chk 87040 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c86 : {_u : Unit // chk 88064 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c87 : {_u : Unit // chk 89088 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c88 : {_u : Unit // chk 90112 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c89 : {_u : Unit // chk 91136 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c90 : {_u : Unit // chk 92160 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c91 : {_u : Unit // chk 93184 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c92 : {_u : Unit // chk 94208 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c93 : {_u : Unit // chk 95232 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c94 : {_u : Unit // chk 96256 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c95 : {_u : Unit // chk 97280 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c96 : {_u : Unit // chk 98304 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c97 : {_u : Unit // chk 99328 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c98 : {_u : Unit // chk 100352 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c99 : {_u : Unit // chk 101376 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c100 : {_u : Unit // chk 102400 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c101 : {_u : Unit // chk 103424 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c102 : {_u : Unit // chk 104448 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c103 : {_u : Unit // chk 105472 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c104 : {_u : Unit // chk 106496 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c105 : {_u : Unit // chk 107520 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c106 : {_u : Unit // chk 108544 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c107 : {_u : Unit // chk 109568 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c108 : {_u : Unit // chk 110592 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c109 : {_u : Unit // chk 111616 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c110 : {_u : Unit // chk 112640 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c111 : {_u : Unit // chk 113664 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c112 : {_u : Unit // chk 114688 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c113 : {_u : Unit // chk 115712 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c114 : {_u : Unit // chk 116736 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c115 : {_u : Unit // chk 117760 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c116 : {_u : Unit // chk 118784 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c117 : {_u : Unit // chk 119808 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c118 : {_u : Unit // chk 120832 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c119 : {_u : Unit // chk 121856 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c120 : {_u : Unit // chk 122880 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c121 : {_u : Unit // chk 123904 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c122 : {_u : Unit // chk 124928 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c123 : {_u : Unit // chk 125952 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c124 : {_u : Unit // chk 126976 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c125 : {_u : Unit // chk 128000 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c126 : {_u : Unit // chk 129024 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c127 : {_u : Unit // chk 130048 1024 = true} := ⟨(), by decide +kernel⟩

lemma all_masks (m : ℕ) (hlo : 2 ^ 16 ≤ m) (hm : m < 2 ^ 17) : okM (ternR 17 m) = true := by
  have hj : m / 1024 < 128 := by
    have : (2 : ℕ) ^ 17 = 131072 := by norm_num
    omega
  have hj' : 64 ≤ m / 1024 := by
    have : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  have hm' : m = 1024 * (m / 1024) + m % 1024 := (Nat.div_add_mod m 1024).symm
  have hi : m % 1024 < 1024 := Nat.mod_lt m (by norm_num)
  rw [hm']
  refine chk_sound (1024 * (m / 1024)) 1024 ?_ (m % 1024) hi
  generalize m / 1024 = j at hj hj'
  interval_cases j
  · exact c64.2
  · exact c65.2
  · exact c66.2
  · exact c67.2
  · exact c68.2
  · exact c69.2
  · exact c70.2
  · exact c71.2
  · exact c72.2
  · exact c73.2
  · exact c74.2
  · exact c75.2
  · exact c76.2
  · exact c77.2
  · exact c78.2
  · exact c79.2
  · exact c80.2
  · exact c81.2
  · exact c82.2
  · exact c83.2
  · exact c84.2
  · exact c85.2
  · exact c86.2
  · exact c87.2
  · exact c88.2
  · exact c89.2
  · exact c90.2
  · exact c91.2
  · exact c92.2
  · exact c93.2
  · exact c94.2
  · exact c95.2
  · exact c96.2
  · exact c97.2
  · exact c98.2
  · exact c99.2
  · exact c100.2
  · exact c101.2
  · exact c102.2
  · exact c103.2
  · exact c104.2
  · exact c105.2
  · exact c106.2
  · exact c107.2
  · exact c108.2
  · exact c109.2
  · exact c110.2
  · exact c111.2
  · exact c112.2
  · exact c113.2
  · exact c114.2
  · exact c115.2
  · exact c116.2
  · exact c117.2
  · exact c118.2
  · exact c119.2
  · exact c120.2
  · exact c121.2
  · exact c122.2
  · exact c123.2
  · exact c124.2
  · exact c125.2
  · exact c126.2
  · exact c127.2

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi h2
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
  have hlen : L.length ≤ 17 := (Nat.digits_length_le_iff (by norm_num) n).mpr hhi
  have hlen' : ¬ L.length ≤ 16 := by
    intro h
    have := (Nat.digits_length_le_iff (by norm_num) n).mp h
    omega
  have hmlt : Nat.ofDigits 2 L < 2 ^ 17 := by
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
  have hmge : 2 ^ 16 ≤ Nat.ofDigits 2 L := by
    have hb := Nat.base_pow_length_digits_le 2 (Nat.ofDigits 2 L) (by norm_num) hM0
    rw [hdig] at hb
    have hp : 2 ^ 17 ≤ 2 ^ L.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hp
    omega
  have hok := all_masks _ hmge hmlt
  rw [ternR_spec 17 _ hmlt, hdig, hL, Nat.ofDigits_digits] at hok
  simp only [okM] at hok
  obtain ⟨i, hi, hf⟩ := hasWk_sound n 21 le_rfl hok
  have hn18 : n < 3 ^ 18 := lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  obtain ⟨hp, hpn, hns⟩ := failsAt_sound (pr_mem i hi) hn18 hf
  exact ⟨pr i, hp, hpn, hns⟩
