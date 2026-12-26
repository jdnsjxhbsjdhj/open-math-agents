import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
Finite witness sieve for the last third of the band in PR #372251 by @bigdegenenergy.
Z.-W. Sun's problem: https://mathoverflow.net/questions/491563 .
The prime range comes from the parent reduction. This file verifies only the local test.
In each digit table x marks nonzero residues and y marks residues with Euler power -1.
The masks store a bit per index. Intersection tests nonvanishing of all digits,
and exclusive or tracks the parity of negative signs. A set bit in the union
of the resulting masks therefore rules out a square modulo one of the primes.
-/
namespace Trinomial

def ones (w : ℕ) : ℕ := 2 ^ w - 1

def repeatBlock (m w : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 =>
    let v := repeatBlock m w t
    v ||| (v <<< (w*2^t))

lemma repeat_zero (m w t j : ℕ) (hm : ∀ i, w ≤ i → m.testBit i = false)
    (hj : w*2^t ≤ j) : (repeatBlock m w t).testBit j = false := by
  induction t generalizing j with
  | zero => simpa [repeatBlock] using hm j (by simpa using hj)
  | succ t ih =>
    rw [pow_succ,← mul_assoc] at hj
    rw [repeatBlock,Nat.testBit_or,Nat.testBit_shiftLeft,ih j (by omega),ih _ (by omega)]
    simp

lemma repeat_bit (m w t i : ℕ) (_hw : 0 < w) (hm : ∀ j, w ≤ j → m.testBit j = false)
    (hi : i < w*2^t) : (repeatBlock m w t).testBit i = m.testBit (i%w) := by
  induction t generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [repeatBlock,Nat.mod_eq_of_lt hi]
  | succ t ih =>
    rw [pow_succ,← mul_assoc] at hi
    rw [repeatBlock,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : i < w*2^t
    · rw [ih i h]
      simp [show ¬i ≥ w*2^t from by omega]
    · rw [repeat_zero m w t i hm (by omega),ih _ (by omega)]
      have hd : (i-w*2^t)%w = i%w := by
        have he := Nat.add_sub_of_le (by omega : w*2^t ≤ i)
        conv => rhs; rw [← he]
        simp [Nat.add_mod]
      simp [hd,show i ≥ w*2^t from by omega]

def blocks (p q z a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if z.testBit ((a+k)%p) then ones q <<< (q*k) else 0) ||| blocks p q z a k

lemma block_bit (p q z a k i : ℕ) (hq : 0 < q) :
    (blocks p q z a k).testBit i =
      (decide (i < q*k) && z.testBit ((a+i/q)%p)) := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks,Nat.testBit_or,ih,mul_add,mul_one]
    by_cases h : i < q*k
    · split <;> simp [Nat.testBit_shiftLeft, h,show ¬i ≥ q*k by omega,show i < q*k+q by omega]
    · by_cases h' : i < q*k+q
      · have hd : i/q = k := by
          exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul,one_mul,mul_comm k]; omega)
        rw [hd]
        split <;> simp [Nat.testBit_shiftLeft,ones,Nat.testBit_two_pow_sub_one,
          show i ≥ q*k by omega,show i-q*k < q by omega, *]
      · split <;> simp [Nat.testBit_shiftLeft,ones,Nat.testBit_two_pow_sub_one,h,h',
          show ¬i-q*k < q by omega]


def digitMask (p q z s w : ℕ) : ℕ :=
  let a := s/q
  let r := s%q
  if w ≤ q then
    let l := min w (q-r)
    (if z.testBit (a%p) then ones l else 0) |||
      (if z.testBit ((a+1)%p) then ones (w-l) <<< l else 0)
  else
    let k := min p (w/q+2)
    let b := blocks p q z a k
    let v := if k = p then repeatBlock b (q*p) (w/(q*p) + 1).log2.succ else b
    (v >>> r) % 2^w

lemma digit_bit (p q z s w i : ℕ) (hp : 0 < p) (hq : 0 < q) (hi : i < w) :
    (digitMask p q z s w).testBit i = z.testBit (((s+i)/q)%p) := by
  let a := s/q
  let r := s%q
  have hr : r < q := Nat.mod_lt s hq
  have hd : (s+i)/q = a+(i+r)/q := by
    have he : s+i = (i+r)+a*q := by
      have ht := Nat.mod_add_div s q
      dsimp [a,r]
      rw [mul_comm] at ht
      omega
    rw [he,Nat.add_mul_div_right _ _ hq,add_comm]
  unfold digitMask
  dsimp only
  rw [hd]
  change (if w ≤ q then
    (if z.testBit (a%p) then ones (min w (q-r)) else 0) |||
      (if z.testBit ((a+1)%p) then ones (w-min w (q-r)) <<< min w (q-r) else 0)
    else _).testBit i = _
  split
  · rename_i h
    rw [Nat.testBit_or]
    by_cases hs : i < q-r
    · rw [Nat.div_eq_of_lt (show i+r < q by omega),add_zero]
      split <;> split <;> simp [ones,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
        show i < min w (q-r) by omega,show ¬i ≥ min w (q-r) by omega, *]
    · have he : (i+r)/q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [he]
      split <;> split <;> simp [ones,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
        show ¬i < min w (q-r) by omega,show i ≥ min w (q-r) by omega,
        show i-min w (q-r) < w-min w (q-r) by omega, *]
  · rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,add_comm (s%q) i]
    change (if min p (w/q+2) = p then
      repeatBlock (blocks p q z a (min p (w/q+2))) (q*p) (w/(q*p)+1).log2.succ
      else blocks p q z a (min p (w/q+2))).testBit (i+r) = _
    split
    · rename_i h
      rw [h]
      have hqp : 0 < q*p := by positivity
      have hv : i+r < q*p*2^(w/(q*p)+1).log2.succ := by
        have hh := Nat.lt_log2_self (n := w/(q*p)+1)
        have hmul := Nat.mul_le_mul_left (q*p) (show w/(q*p)+2 ≤ 2^(w/(q*p)+1).log2.succ by omega)
        have hr' := Nat.mod_add_div w (q*p)
        have hlt := Nat.mod_lt w hqp
        rw [mul_add,mul_two] at hmul
        have : q ≤ q*p := Nat.le_mul_of_pos_right _ hp
        omega
      rw [repeat_bit _ _ _ _ hqp (fun j hj => by rw [block_bit _ _ _ _ _ _ hq]; simp [hj]) hv]
      rw [block_bit _ _ _ _ _ _ hq,decide_eq_true (Nat.mod_lt _ hqp),Bool.true_and]
      rw [Nat.mod_mul_right_div_self, Nat.add_mod_mod]
    · rename_i h
      rw [min_eq_right (by omega : w/q+2 ≤ p)]
      rw [block_bit _ _ _ _ _ _ hq]
      have hd' := Nat.mod_add_div w q
      have hf := Nat.mod_lt w hq
      rw [mul_add,mul_two,decide_eq_true (by omega : i+r < q*(w/q)+ (q+q)),Bool.true_and]

end Trinomial
namespace Trinomial
abbrev ct := OMA.S_mo_491563.centralTrinomial
def fast (n : ℕ) : ℕ :=
  (List.range (n / 2 + 1)).foldr (fun k s => Nat.fast_choose n (2*k) * Nat.fast_choose (2*k) k + s) 0
lemma fast_eq (n : ℕ) : fast n = ct n := by
  unfold fast ct OMA.S_mo_491563.centralTrinomial
  rw [Nat.choose_eq_fast_choose]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  induction List.range (n/2+1) with
  | nil => rfl
  | cons a l ih => simp [ih]

def entry (p x y d : ℕ) : Bool :=
  let t := (fast d ^ ((p-1)/2)) % p
  if x.testBit d then
    if y.testBit d then t == p-1 else t == 1
  else t == 0

def tableOK (p x y : ℕ) : Bool := (List.range p).all (entry p x y)
def value (p x y d : ℕ) : ZMod p :=
  if x.testBit d then (if y.testBit d then -1 else 1) else 0

lemma entry_eq (p x y d : ℕ) (hp : 2 < p) (h : entry p x y d = true) :
    (ct d : ZMod p) ^ ((p-1)/2) = value p x y d := by
  unfold entry at h
  dsimp only at h
  rw [← fast_eq, ← Nat.cast_pow, ← ZMod.natCast_mod]
  unfold value
  split at h
  · split at h
    · rw [beq_iff_eq] at h
      rw [h,Nat.cast_sub (by omega : 1 ≤ p)]
      simp_all
    · rw [beq_iff_eq] at h
      simp_all
  · rw [beq_iff_eq] at h
    simp_all

lemma table_eq (p x y d : ℕ) (hp : 2 < p) (hk : tableOK p x y = true) (hd : d < p) :
    (ct d : ZMod p) ^ ((p-1)/2) = value p x y d :=
  entry_eq p x y d hp (List.all_eq_true.mp hk d (List.mem_range.mpr hd))

end Trinomial
namespace Trinomial

def masks (p x y s w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (ones w,0)
  | d+1 =>
    let v := masks p x y s w d
    let q := p^d
    if s+w ≤ q then v else
    (v.1 &&& digitMask p q x s w, v.2 ^^^ digitMask p q y s w)

def sieve (s w : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  l.foldr (fun t m =>
    let v := masks t.1 t.2.1 t.2.2 s w 12
    (v.1 &&& v.2) ||| m) 0

def tables : List (ℕ × ℕ × ℕ) := [
(5,31,12),
(7,119,20),
(11,2047,1464),
(13,8191,856),
(17,128991,50764),
(19,507887,80100),
(23,8388607,5993016),
(29,536870911,262966292),
(31,2147483647,297828804),
(37,137438953471,7127524016),
(41,2194711445247,931271474332),
(43,8787503087103,2148375290236),
(47,139637968338879,88005544410384),
(53,9007199254740991,4295323447165684),
(59,576460752303423487,381861875316456640),
(61,2305843009213693951,183450750341331496),
(67,147573952589676412927,31926223801816729324),
(71,2361183241434822606847,1734932020938666216808),
(73,9434915118551622475263,857106622722292243688),
(79,604462909807314587353087,116542490806017953225356),
(83,9671406556917033397649407,6066518960603437645921360),
(89,618970019642690137449562111,256498142743199798015886076),
(97,158456325028528675187087900671,18411802052065540437472935352),
(101,2535301200456458802993406410751,971721308957337903862095074028),
(103,10141204801825835211973625643007,1493837051738679012552992468388),
(107,162259275620287543776948768473087,121424773356617011422116425079976),
(109,649037107316851147582565339103231,36788669650326537851276983353712),
(113,10383326066469427027659495955230719,5064257348504227806292457818505620),
(127,170141183460469231731687303715884105727,37192907928377273985578799841800384492),
(131,2711625111401228380723766402971902934911,1753838823714009496760366090160547373680),
(137,174224571863520493293247799005065324265471,77054895206990082603581998409614299870756),
(139,696898287454081973172991196020261297061887,118569067356390351770000488417543966716372),
(149,713623846352979940529142984724747568191373311,321241218540443473915629090952825845777962596),
(151,2854495385411919762116571938898990272765493247,606070778183363828360116966332354269480311404),
(157,182687704666362864775460604089535377456991567871,12543520265547852797354581034453052854345386376),
(163,11692013098647223345629478661730264157247460343807,2729807728246268288604289693847055818978271732700)]
end Trinomial
namespace Trinomial
def score (p n : ℕ) : ℕ → ZMod p
  | 0 => 1
  | d+1 => score p n d * (ct (n / p^d % p) : ZMod p) ^ ((p-1)/2)

lemma score_eq (p n d : ℕ) (hp : 1 < p) (hn : n < p^d) :
    score p n d = ((((Nat.digits p n).map ct).prod : ℕ) : ZMod p) ^ ((p-1)/2) := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have : n = 0 := by omega
    simp [score, this]
  | succ d ih =>
    have hq : n/p < p^d := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
      simpa [pow_succ] using hn
    have hd : score p n (d+1) = (ct (n%p) : ZMod p)^((p-1)/2) * score p (n/p) d := by
      clear hq hn ih
      induction d with
      | zero => simp [score]
      | succ d ih =>
        rw [score, ih, score, Nat.div_div_eq_div_mul, pow_succ', mul_assoc]
    rw [hd,ih _ hq]
    by_cases h : n = 0
    · subst n
      simp [ct, OMA.S_mo_491563.centralTrinomial]
    · rw [Nat.digits_eq_cons_digits_div hp h,List.map_cons,List.prod_cons,Nat.cast_mul,mul_pow]

def sign (p : ℕ) (pos neg : Bool) : ZMod p :=
  if pos then (if neg then -1 else 1) else 0

lemma sign_mul (p : ℕ) (a b c d : Bool) :
    sign p (a && c) (b ^^ d) = sign p a b * sign p c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sign]

lemma masks_sound (p x y s w d i : ℕ) (hp : 2 < p) (hk : tableOK p x y = true)
    (hi : i < w) :
    let z := masks p x y s w d
    score p (s+i) d = sign p (z.1.testBit i) (z.2.testBit i) := by
  induction d with
  | zero => simp [score,masks,sign,ones,Nat.testBit_two_pow_sub_one,hi]
  | succ d ih =>
    rw [score,ih,table_eq p x y _ hp hk (Nat.mod_lt _ (by omega)),masks]
    dsimp only
    split
    · rename_i h
      rw [Nat.div_eq_of_lt (show s+i < p^d by omega)]
      rw [Nat.zero_mod,← table_eq p x y 0 hp hk (by omega)]
      simp [ct, OMA.S_mo_491563.centralTrinomial]
    · rw [Nat.testBit_and,Nat.testBit_xor,
        digit_bit p _ _ _ _ _ (by omega) (by positivity) hi,
        digit_bit p _ _ _ _ _ (by omega) (by positivity) hi,sign_mul]
      rfl

lemma certificate (p x y s w i : ℕ) (hp : p.Prime) (hp' : 2 < p)
    (ht : tableOK p x y = true) (hn : s+i < p^12) (hi : i < w)
    (hb : let z := masks p x y s w 12; (z.1 &&& z.2).testBit i = true) :
    ∀ t : ZMod p, t^2 ≠ ((((Nat.digits p (s+i)).map ct).prod : ℕ) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx := masks_sound p x y s w 12 i hp' ht hi
  dsimp only at hx hb
  rw [Nat.testBit_and,Bool.and_eq_true] at hb
  rw [hb.1,hb.2,sign,score_eq _ _ _ (by omega) hn] at hx
  simp only [if_true] at hx
  intro t he
  rw [← he,← pow_mul] at hx
  have hodd := hp.odd_of_ne_two (by omega)
  have he' : 2*((p-1)/2) = p-1 := by rw [Nat.odd_iff] at hodd; omega
  rw [he'] at hx
  have hne : (1:ZMod p) ≠ -1 := by
    intro h
    have hz : ((2:ℕ) : ZMod p) = 0 := by rw [Nat.cast_ofNat,show (2:ZMod p) = 1+1 by ring]; exact (congrArg (· + (1:ZMod p)) h).trans (neg_add_cancel _)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp') ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  by_cases h : t = 0
  · rw [h,zero_pow (by omega)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  · exact hne ((ZMod.pow_card_sub_one_eq_one h).symm.trans hx)

end Trinomial
namespace Trinomial

def valid (t : ℕ × ℕ × ℕ) : Bool :=
  decide (Nat.Prime t.1) && decide (5 ≤ t.1) && decide (t.1 ≤ 163) &&
    tableOK t.1 t.2.1 t.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def tables_valid : tables.all valid = true := by decide +kernel

lemma sieve_witness (s w i : ℕ) (l : List (ℕ × ℕ × ℕ))
    (h : (sieve s w l).testBit i = true) :
    ∃ t ∈ l, let z := masks t.1 t.2.1 t.2.2 s w 12
             (z.1 &&& z.2).testBit i = true := by
  induction l with
  | nil => simp [sieve] at h
  | cons t l ih =>
    change ((let z := masks t.1 t.2.1 t.2.2 s w 12; z.1 &&& z.2) ||| sieve s w l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨t,List.mem_cons_self,h⟩
    · obtain ⟨u,hu,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ hu,hm⟩

lemma cover (s w i : ℕ) (hs : 163 ≤ s) (hi : i < w) (hn : s+i < 5^12)
    (h : sieve s w tables = ones w) :
    ∃ p : ℕ, p.Prime ∧ p ≤ s+i ∧
      ∀ t : ZMod p, t^2 ≠ ((((Nat.digits p (s+i)).map ct).prod : ℕ) : ZMod p) := by
  have hb : (sieve s w tables).testBit i = true := by
    rw [h,ones,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  obtain ⟨⟨p,x,y⟩,ht,hz⟩ := sieve_witness s w i tables hb
  have hv := List.all_eq_true.mp tables_valid _ ht
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hp,h5⟩,h163⟩,hk⟩ := hv
  exact ⟨p,hp,by omega,certificate p x y s w i hp (by omega) hk
    (hn.trans_le (Nat.pow_le_pow_left h5 12)) hi hz⟩

def width : ℕ := 112101
def start (j : ℕ) : ℕ := 100442349 + width*j
def blockOK (j : ℕ) : Prop := sieve (start j) width tables = ones width

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block0 : blockOK 0 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block1 : blockOK 1 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block2 : blockOK 2 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block3 : blockOK 3 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block4 : blockOK 4 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block5 : blockOK 5 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block6 : blockOK 6 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block7 : blockOK 7 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block8 : blockOK 8 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block9 : blockOK 9 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block10 : blockOK 10 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block11 : blockOK 11 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block12 : blockOK 12 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block13 : blockOK 13 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block14 : blockOK 14 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block15 : blockOK 15 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block16 : blockOK 16 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block17 : blockOK 17 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block18 : blockOK 18 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block19 : blockOK 19 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block20 : blockOK 20 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block21 : blockOK 21 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block22 : blockOK 22 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block23 : blockOK 23 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block24 : blockOK 24 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block25 : blockOK 25 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block26 : blockOK 26 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block27 : blockOK 27 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block28 : blockOK 28 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block29 : blockOK 29 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block30 : blockOK 30 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block31 : blockOK 31 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block32 : blockOK 32 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block33 : blockOK 33 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block34 : blockOK 34 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block35 : blockOK 35 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block36 : blockOK 36 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block37 : blockOK 37 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block38 : blockOK 38 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block39 : blockOK 39 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block40 : blockOK 40 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block41 : blockOK 41 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block42 : blockOK 42 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block43 : blockOK 43 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block44 : blockOK 44 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block45 : blockOK 45 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block46 : blockOK 46 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block47 : blockOK 47 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block48 : blockOK 48 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block49 : blockOK 49 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block50 : blockOK 50 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block51 : blockOK 51 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block52 : blockOK 52 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block53 : blockOK 53 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block54 : blockOK 54 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block55 : blockOK 55 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block56 : blockOK 56 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block57 : blockOK 57 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block58 : blockOK 58 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block59 : blockOK 59 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block60 : blockOK 60 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block61 : blockOK 61 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block62 : blockOK 62 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block63 : blockOK 63 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block64 : blockOK 64 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block65 : blockOK 65 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block66 : blockOK 66 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block67 : blockOK 67 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block68 : blockOK 68 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block69 : blockOK 69 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block70 : blockOK 70 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block71 : blockOK 71 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block72 : blockOK 72 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block73 : blockOK 73 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block74 : blockOK 74 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block75 : blockOK 75 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block76 : blockOK 76 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block77 : blockOK 77 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block78 : blockOK 78 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block79 : blockOK 79 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block80 : blockOK 80 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block81 : blockOK 81 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block82 : blockOK 82 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block83 : blockOK 83 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block84 : blockOK 84 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block85 : blockOK 85 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block86 : blockOK 86 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block87 : blockOK 87 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block88 : blockOK 88 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block89 : blockOK 89 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block90 : blockOK 90 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block91 : blockOK 91 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block92 : blockOK 92 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block93 : blockOK 93 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block94 : blockOK 94 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block95 : blockOK 95 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block96 : blockOK 96 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block97 : blockOK 97 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block98 : blockOK 98 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block99 : blockOK 99 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block100 : blockOK 100 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block101 : blockOK 101 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block102 : blockOK 102 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block103 : blockOK 103 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block104 : blockOK 104 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block105 : blockOK 105 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block106 : blockOK 106 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block107 : blockOK 107 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block108 : blockOK 108 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block109 : blockOK 109 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block110 : blockOK 110 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block111 : blockOK 111 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block112 : blockOK 112 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block113 : blockOK 113 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block114 : blockOK 114 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block115 : blockOK 115 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block116 : blockOK 116 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block117 : blockOK 117 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block118 : blockOK 118 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block119 : blockOK 119 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block120 : blockOK 120 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block121 : blockOK 121 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block122 : blockOK 122 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block123 : blockOK 123 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block124 : blockOK 124 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block125 : blockOK 125 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block126 : blockOK 126 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block127 : blockOK 127 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block128 : blockOK 128 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block129 : blockOK 129 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block130 : blockOK 130 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block131 : blockOK 131 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block132 : blockOK 132 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block133 : blockOK 133 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block134 : blockOK 134 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block135 : blockOK 135 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block136 : blockOK 136 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block137 : blockOK 137 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block138 : blockOK 138 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block139 : blockOK 139 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block140 : blockOK 140 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block141 : blockOK 141 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block142 : blockOK 142 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block143 : blockOK 143 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block144 : blockOK 144 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block145 : blockOK 145 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block146 : blockOK 146 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block147 : blockOK 147 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block148 : blockOK 148 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block149 : blockOK 149 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block150 : blockOK 150 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block151 : blockOK 151 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block152 : blockOK 152 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block153 : blockOK 153 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block154 : blockOK 154 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block155 : blockOK 155 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block156 : blockOK 156 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block157 : blockOK 157 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block158 : blockOK 158 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block159 : blockOK 159 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block160 : blockOK 160 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block161 : blockOK 161 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block162 : blockOK 162 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block163 : blockOK 163 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block164 : blockOK 164 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block165 : blockOK 165 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block166 : blockOK 166 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block167 : blockOK 167 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block168 : blockOK 168 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block169 : blockOK 169 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block170 : blockOK 170 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block171 : blockOK 171 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block172 : blockOK 172 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block173 : blockOK 173 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block174 : blockOK 174 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block175 : blockOK 175 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block176 : blockOK 176 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block177 : blockOK 177 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block178 : blockOK 178 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block179 : blockOK 179 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block180 : blockOK 180 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block181 : blockOK 181 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block182 : blockOK 182 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block183 : blockOK 183 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block184 : blockOK 184 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block185 : blockOK 185 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block186 : blockOK 186 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block187 : blockOK 187 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block188 : blockOK 188 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block189 : blockOK 189 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block190 : blockOK 190 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block191 : blockOK 191 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block192 : blockOK 192 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block193 : blockOK 193 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block194 : blockOK 194 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block195 : blockOK 195 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block196 : blockOK 196 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block197 : blockOK 197 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block198 : blockOK 198 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block199 : blockOK 199 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block200 : blockOK 200 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block201 : blockOK 201 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block202 : blockOK 202 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block203 : blockOK 203 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block204 : blockOK 204 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block205 : blockOK 205 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block206 : blockOK 206 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block207 : blockOK 207 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block208 : blockOK 208 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block209 : blockOK 209 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block210 : blockOK 210 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block211 : blockOK 211 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block212 : blockOK 212 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block213 : blockOK 213 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block214 : blockOK 214 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block215 : blockOK 215 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block216 : blockOK 216 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block217 : blockOK 217 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block218 : blockOK 218 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block219 : blockOK 219 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block220 : blockOK 220 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block221 : blockOK 221 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block222 : blockOK 222 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block223 : blockOK 223 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block224 : blockOK 224 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block225 : blockOK 225 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block226 : blockOK 226 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block227 : blockOK 227 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block228 : blockOK 228 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block229 : blockOK 229 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block230 : blockOK 230 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block231 : blockOK 231 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block232 : blockOK 232 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block233 : blockOK 233 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block234 : blockOK 234 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block235 : blockOK 235 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block236 : blockOK 236 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block237 : blockOK 237 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block238 : blockOK 238 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block239 : blockOK 239 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block240 : blockOK 240 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block241 : blockOK 241 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block242 : blockOK 242 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block243 : blockOK 243 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block244 : blockOK 244 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block245 : blockOK 245 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block246 : blockOK 246 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block247 : blockOK 247 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block248 : blockOK 248 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block249 : blockOK 249 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block250 : blockOK 250 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block251 : blockOK 251 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block252 : blockOK 252 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block253 : blockOK 253 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block254 : blockOK 254 := by unfold blockOK; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def block255 : blockOK 255 := by unfold blockOK; decide +kernel

lemma allBlocks (j : ℕ) (h : j < 256) : blockOK j := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119
  · exact block120
  · exact block121
  · exact block122
  · exact block123
  · exact block124
  · exact block125
  · exact block126
  · exact block127
  · exact block128
  · exact block129
  · exact block130
  · exact block131
  · exact block132
  · exact block133
  · exact block134
  · exact block135
  · exact block136
  · exact block137
  · exact block138
  · exact block139
  · exact block140
  · exact block141
  · exact block142
  · exact block143
  · exact block144
  · exact block145
  · exact block146
  · exact block147
  · exact block148
  · exact block149
  · exact block150
  · exact block151
  · exact block152
  · exact block153
  · exact block154
  · exact block155
  · exact block156
  · exact block157
  · exact block158
  · exact block159
  · exact block160
  · exact block161
  · exact block162
  · exact block163
  · exact block164
  · exact block165
  · exact block166
  · exact block167
  · exact block168
  · exact block169
  · exact block170
  · exact block171
  · exact block172
  · exact block173
  · exact block174
  · exact block175
  · exact block176
  · exact block177
  · exact block178
  · exact block179
  · exact block180
  · exact block181
  · exact block182
  · exact block183
  · exact block184
  · exact block185
  · exact block186
  · exact block187
  · exact block188
  · exact block189
  · exact block190
  · exact block191
  · exact block192
  · exact block193
  · exact block194
  · exact block195
  · exact block196
  · exact block197
  · exact block198
  · exact block199
  · exact block200
  · exact block201
  · exact block202
  · exact block203
  · exact block204
  · exact block205
  · exact block206
  · exact block207
  · exact block208
  · exact block209
  · exact block210
  · exact block211
  · exact block212
  · exact block213
  · exact block214
  · exact block215
  · exact block216
  · exact block217
  · exact block218
  · exact block219
  · exact block220
  · exact block221
  · exact block222
  · exact block223
  · exact block224
  · exact block225
  · exact block226
  · exact block227
  · exact block228
  · exact block229
  · exact block230
  · exact block231
  · exact block232
  · exact block233
  · exact block234
  · exact block235
  · exact block236
  · exact block237
  · exact block238
  · exact block239
  · exact block240
  · exact block241
  · exact block242
  · exact block243
  · exact block244
  · exact block245
  · exact block246
  · exact block247
  · exact block248
  · exact block249
  · exact block250
  · exact block251
  · exact block252
  · exact block253
  · exact block254
  · exact block255

lemma result (n : ℕ) (hn : 3^16+4*3^15 ≤ n) (hu : n < 3^17) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ t : ZMod p, t^2 ≠ ((((Nat.digits p n).map ct).prod : ℕ) : ZMod p) := by
  let j := (n - 100442349) / width
  let i := (n - 100442349) % width
  have hj : j < 256 := by dsimp [j,width]; omega
  have hi : i < width := Nat.mod_lt _ (by decide)
  have he : start j + i = n := by
    dsimp [start,j,i,width]
    omega
  have hc := cover (start j) width i (by unfold start; omega) hi
    (by rw [he]; omega) (allBlocks j hj)
  rw [he] at hc
  exact hc

end Trinomial

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  exact Trinomial.result
