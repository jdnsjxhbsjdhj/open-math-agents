import OMAReductions.R_oeis_a337497_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
François Marques, https://oeis.org/A337497. Statement by @max-otc.
Reductions oeis-a337497.R1 (Danila Sukharev) and oeis-a337497.R1.H2.R1
(the split at n = 300, upstream commit 4eb7c53f914).
Prior numerical verification is reported on OEIS and in the root notes,
notably @AbelCz's scan of the first three million k and @isaiahadams7's
discussion of separating out the units digit.

We verify the entire n ≤ 300 case, without needing the extra disjunction.
Partition the k axis. On [a,a+l), choose R with k < R(R+1). A hit in a
base b > R must be at the units digit, so (k+1)/b is a distinct divisor
in [1,R]. For each b from 2 through R count both hits of any kind and
units hits, and allow one more for the quotient 1. This is an upper bound.

Compute all counts on an interval together in base 4096. The digit
condition for place s is a periodic run of length s with period b*s.
Build this mask from a geometric sum, with an initial partial run if
needed. Take the union over digit positions, mask out one bit per count,
and add. A final test of bit 11 certifies the upper bound for each k
without any carries. For the real inequality use rational bounds on exp
derived from (1 + u/N)^N ≤ exp u, also at negative arguments.
-/
namespace DigitRanges
open Finset OMA.S_oeis_a337497
private def B : ℕ := 4096
private def half : ℕ := 2048
private def unit (n : ℕ) := 1 <<< (12*n)
private def ones (n : ℕ) := (unit n-1)/(B-1)

private def pulse (l p s : ℕ) :=
  if l ≤ p then unit (min s l)-1 else
  let r := (unit ((l/p+1)*p) - 1)/(unit p - 1)
  (r <<< (12*s)) - r

private def word (a l b s : ℕ) :=
  let p := b*s
  let r := a % p
  let z := if p-s < r then p-r else 0
  let d := if p-s < r then p+(p-s)-r else p-s-r
  (unit (min z l) - 1) ||| (pulse l p s <<< (12*(min d l)))

private def more (a l b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, s =>
    if (b-1)*s < a+l then word a l b s ||| more a l b j (b*s) else 0

private def column (a l b : ℕ) :=
  let w := word a l b 1
  (ones l &&& w) + (ones l &&& (w ||| more a l b 21 b))

private def total (a l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total a l n + column a l (n+2)

private def good (a l R c : ℕ) : Bool :=
  Nat.beq ((total a l (R-1) + (half-c)*ones l) &&& (half*ones l)) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ue (n : ℕ) : unit n = 2^(12*n) := by rw [unit,Nat.shiftLeft_eq,one_mul]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem up (n : ℕ) : 0 < unit n := by rw [ue];positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ub (n : ℕ) : unit n = B^n := by rw [ue,pow_mul];rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem onesBit (n i : ℕ) : (unit n - 1).testBit (12*i) = true ↔ i < n := by
  rw [ue,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

private def rep (p n : ℕ) := (unit (n*p)-1)/(unit p-1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rep_succ (p : ℕ) (hp : 0 < p) (n : ℕ) :
    rep p (n+1) = unit p * rep p n + 1 := by
  let f : ℕ → ℕ := fun m => ∑ i ∈ range m, (unit p)^i
  have e (m : ℕ) : rep p m = f m := by
    have hu : 1 < unit p := by rw [ub]; exact one_lt_pow₀ (by decide : 1 < B) hp.ne'
    have eq : unit (m*p) = (unit p)^m := by rw [ub,ub,←pow_mul,mul_comm]
    have t : f m * (unit p-1) + 1 = (unit p)^m := by
      unfold f
      clear eq
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,add_mul,add_right_comm,ih,pow_succ,Nat.mul_sub,mul_one]
        have := Nat.le_mul_of_pos_right ((unit p)^m) (by omega : 0 < unit p)
        omega
    rw [rep,eq,←t,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  rw [e,e]
  unfold f
  rw [sum_range_succ',Finset.mul_sum,pow_zero]
  simp only [pow_succ']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rep_bit (n p s i : ℕ) (hs : s ≤ p) (hi : i < n*p) :
    ((rep p n)*(unit s-1)).testBit (12*i) = true ↔ i%p < s := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hsub : unit s - 1 < 2^(12*p) := by
    have le : unit s ≤ unit p := by
      rw [ub,ub]
      exact Nat.pow_le_pow_right (by decide) hs
    rw [←ue]
    have := up p
    omega
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep_succ _ hp,add_mul,one_mul,mul_assoc,ue p,Nat.testBit_two_pow_mul_add _ hsub]
    by_cases h : i < p
    · rw [if_pos (by omega),onesBit,Nat.mod_eq_of_lt h]
    · rw [if_neg (by omega),show 12*i-12*p=12*(i-p) by omega,Nat.mod_eq_sub_mod (by omega : i ≥ p)]
      rw [Nat.succ_mul] at hi
      exact ih _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pulse_bit {l p s i : ℕ} (hp : 0 < p) (hs : s ≤ p) (hi : i < l) :
    (pulse l p s).testBit (12*i) = true ↔ i%p < s := by
  unfold pulse
  split
  · rw [onesBit,Nat.mod_eq_of_lt (by omega)]
    omega
  · have bound : l < (l/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    change ((rep p (l/p+1) <<< (12*s)) - rep p (l/p+1)).testBit (12*i) = true ↔ _
    rw [Nat.shiftLeft_eq,←ue]
    simpa only [Nat.mul_sub,mul_one] using rep_bit (l/p+1) p s i hs (hi.trans bound)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem offset {p s r i : ℕ} (hp : 0 < p) (hs : s ≤ p) (hr : r < p) :
    let z := if p-s < r then p-r else 0
    let d := if p-s < r then p+(p-s)-r else p-s-r
    (i < z ∨ (d ≤ i ∧ (i-d)%p < s)) ↔ p-s ≤ (r+i)%p := by
  intro z d
  have shift (j : ℕ) : (j%p < s) ↔ p-s ≤ (p-s+j)%p := by
    rw [←Nat.add_mod_mod]
    have := Nat.mod_lt j hp
    by_cases u : j%p < s
    · rw [Nat.mod_eq_of_lt (by omega : p-s+j%p < p)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p-s+j%p ≥ p),Nat.mod_eq_of_lt (by omega : p-s+j%p-p < p)]
      omega
  by_cases e : p-s < r
  · simp only [z,d,if_pos e]
    by_cases l : i < p-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i < p)]
      omega
    rw [Nat.mod_eq_sub_mod (by omega : r+i ≥ p)]
    by_cases u : i < p+(p-s)-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i-p < p)]
      omega
    · rw [show r+i-p=p-s+(i-(p+(p-s)-r)) by omega,←shift]
      omega
  · simp only [z,d,if_neg e]
    by_cases u : i < p-s-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i < p)]
      omega
    · rw [show r+i=p-s+(i-(p-s-r)) by omega,←shift]
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem word_bit {a l b s i : ℕ} (hb : 2 ≤ b) (hs : 0 < s) (hi : i < l) :
    (word a l b s).testBit (12*i) = true ↔ (a+i)/s % b = b-1 := by
  let p := b*s
  have hp : 0 < p := Nat.mul_pos (by omega) hs
  have hsp : s ≤ p := Nat.le_mul_of_pos_left _ (by omega)
  let r := a%p
  let z := if p-s < r then p-r else 0
  let d := if p-s < r then p+(p-s)-r else p-s-r
  change ((unit (min z l)-1) ||| (pulse l p s <<< (12*min d l))).testBit (12*i) = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true,onesBit,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,show 12*i-12*min d l=12*(i-min d l) by omega,pulse_bit hp hsp (by omega)]
  have off : i < z ∨ (d ≤ i ∧ (i-d)%p < s) ↔ p-s ≤ (a+i)%p := by
    rw [←Nat.mod_add_mod a p i]
    exact offset hp hsp (Nat.mod_lt _ hp)
  have equ : p-s ≤ (a+i)%p ↔ (a+i)/s % b = b-1 := by
    have step : (a+i)%p/s = (a+i)/s % b := by
      rw [show p = s*b by unfold p;ring,Nat.mod_mul_right_div_self]
    have : (b-1)*s = p-s := by unfold p;rw [Nat.sub_mul,one_mul]
    rw [←this,←Nat.le_div_iff_mul_le hs,step]
    have := Nat.mod_lt ((a+i)/s) (by omega : 0 < b)
    omega
  rw [←equ,←off]
  by_cases e : d ≤ l
  · rw [min_eq_left e]
    omega
  · omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bp : 1 < B := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pos (n : ℕ) : 0 < B^n := pow_pos (lt_trans zero_lt_one bp) _

private def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pack_succ (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = pack n f + B^n * f n := sum_range_succ ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    pack n f < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ]
    have l := ih (fun i hi => h i (by omega))
    have e := Nat.mul_le_mul_left (B^n) (show f n+1 ≤ B from h n (by omega))
    rw [Nat.mul_add,mul_one] at e
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pack_and (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B) :
    (pack n f &&& pack n g) = pack n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have f0 : ∀ i < n, f i < B := fun i hi => hf i (by omega)
    have g0 : ∀ i < n, g i < B := fun i hi => hg i (by omega)
    have pow : B^n = 2^(12*n) := (ub n).symm.trans (by rw [unit,Nat.shiftLeft_eq,one_mul])
    rw [pack_succ,pack_succ,pack_succ,←ih f0 g0]
    rw [←Nat.mod_add_div ((pack n f + B^n*f n) &&& (pack n g + B^n*g n)) (B^n)]
    have md (u v : ℕ) : (u &&& v) % B^n = (u % B^n &&& v % B^n) := by
      rw [pow,Nat.and_mod_two_pow]
    have dv (u v : ℕ) : (u &&& v) / B^n = (u / B^n &&& v / B^n) := by
      rw [pow,Nat.and_div_two_pow]
    rw [md,dv,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (pack_lt f0),Nat.mod_eq_of_lt (pack_lt g0),
        Nat.add_mul_div_left _ _ (pos n),Nat.add_mul_div_left _ _ (pos n),
        Nat.div_eq_of_lt (pack_lt f0),Nat.div_eq_of_lt (pack_lt g0),zero_add,zero_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem one_pack (l : ℕ) : ones l = pack l (fun _ => 1) := by
  have h (n : ℕ) : B^n = (B-1)*pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ,mul_one,pow_succ,Nat.mul_add,add_right_comm,←ih]
      rw [show B - 1 = 4095 by rfl,show B = 4096 by rfl]
      ring
  rw [ones,ub,h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by exact Nat.sub_pos_of_lt bp)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem scale (n a : ℕ) (f : ℕ → ℕ) :
    a * pack n f = pack n (fun i => a * f i) := by
  unfold pack
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem plus (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  simp only [pack,mul_add,sum_add_distrib]

private def bit (v i : ℕ) : ℕ := if v.testBit (12*i) then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem masked (l v : ℕ) : ones l &&& v = pack l (bit v) := by
  rw [one_pack]
  induction l with
  | zero => simp [pack]
  | succ n ih =>
    have bound : pack n (fun _ => 1) < B^n := pack_lt (fun _ _ => bp)
    have pow : B^n = 2^(12*n) := (ub n).symm.trans (ue n)
    rw [pack_succ,pack_succ,mul_one]
    have lo : (pack n (fun _ => 1) &&& v) < B^n :=
      lt_of_le_of_lt (Nat.and_le_left ..) bound
    rw [←Nat.mod_add_div ((pack n (fun _ => 1) + B^n) &&& v) (B^n)]
    have md (u v : ℕ) : (u &&& v) % B^n = (u % B^n &&& v % B^n) := by
      rw [pow,Nat.and_mod_two_pow]
    have dv (u v : ℕ) : (u &&& v) / B^n = (u / B^n &&& v / B^n) := by
      rw [pow,Nat.and_div_two_pow]
    rw [md,dv,Nat.add_mod_right,Nat.add_div_right _ (pos n),Nat.div_eq_of_lt bound,←md,
      Nat.mod_eq_of_lt lo,ih,zero_add,Nat.and_comm 1,show 1 = 2^(0:ℕ) by rfl,Nat.and_two_pow]
    by_cases hx : v / 2^(12*n) % 2 = 1 <;> simp [bit,pow,Nat.testBit_eq_decide_div_mod_eq,hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem hit {b t : ℕ} (hb : 2 ≤ b) (ht : b-1 ∈ Nat.digits b t) : b-1 ≤ t := by
  by_contra! e
  by_cases et : t = 0
  · simp [et] at ht
  rw [Nat.digits_of_lt b t et (by omega), List.mem_singleton] at ht
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem more_hit {a l b i j s : ℕ} (hb : 2 ≤ b) (hi : i < l) (hs : 0 < s)
    (rangeBound : a+i < s*b^j) (hx : b-1 ∈ Nat.digits b ((a+i)/s)) :
    (more a l b j s).testBit (12*i) = true := by
  induction j generalizing s with
  | zero =>
    rw [pow_zero,mul_one] at rangeBound
    simp [Nat.div_eq_of_lt rangeBound] at hx
  | succ j ih =>
    have ll := (Nat.le_div_iff_mul_le hs).mp (hit hb hx)
    have nd : (a+i)/s ≠ 0 := by intro e; simp [e] at hx
    rw [Nat.digits_eq_cons_digits_div hb nd,List.mem_cons] at hx
    rw [more,if_pos (by omega),Nat.testBit_or,Bool.or_eq_true]
    rcases hx with h|h
    · exact Or.inl ((word_bit hb hs hi).mpr h.symm)
    · rw [Nat.div_div_eq_div_mul,mul_comm s b] at h
      refine Or.inr (ih (by positivity) ?_ h)
      rwa [pow_succ',←mul_assoc,mul_comm s b] at rangeBound

private def score (a l b i : ℕ) :=
  bit (word a l b 1) i + bit (word a l b 1 ||| more a l b 21 b) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem score_dominates {a l b i : ℕ} (hb : 2 ≤ b) (hi : i < l) (le : a+l ≤ 2^22) :
    (if b ∣ a+i+1 then 1 else 0) + (if b-1 ∈ Nat.digits b (a+i) then 1 else 0) ≤
      score a l b i := by
  have hunit : (word a l b 1).testBit (12*i) = true ↔ (a+i)%b = b-1 := by
    simpa using word_bit (a := a) hb (show 0 < 1 by decide) hi
  apply Nat.add_le_add
  · split
    next hd =>
      have hc := Nat.mod_eq_zero_of_dvd hd
      rw [←Nat.mod_add_mod] at hc
      have he : (a+i)%b+1 ≥ b := by
        by_contra! h
        rw [Nat.mod_eq_of_lt h] at hc
        omega
      have := Nat.mod_lt (a+i) (by omega : 0 < b)
      rw [bit,if_pos (hunit.mpr (by omega))]
    · exact Nat.zero_le _
  · split
    next hd =>
      have nz : a+i ≠ 0 := by intro e;simp [e] at hd
      rw [Nat.digits_eq_cons_digits_div hb nz,List.mem_cons] at hd
      rw [bit,if_pos]
      rw [Nat.testBit_or,Bool.or_eq_true,hunit]
      rcases hd with h|h
      · exact Or.inl h.symm
      · refine Or.inr (more_hit hb hi (by omega) ?_ h)
        rw [←pow_succ']
        exact lt_of_lt_of_le (show a+i < 2^22 by omega) (Nat.pow_le_pow_left hb 22)
    · exact Nat.zero_le _

private def scores (a l R i : ℕ) := ∑ b ∈ Icc 2 R, score a l b i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem total_pack (a l n : ℕ) :
    total a l n = pack l (scores a l (n+1)) := by
  induction n with
  | zero => simp [scores,total,Finset.Icc_eq_empty_of_lt,pack]
  | succ n ih =>
    rw [total,ih,column,masked,masked,plus,plus]
    congr 1
    funext i
    unfold scores
    rw [sum_Icc_succ_top (by omega : 2 ≤ n+1+1)]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem scores_bound (a l n i : ℕ) : scores a l (n+1) i ≤ 2*n := by
  induction n with
  | zero => simp [scores,Finset.Icc_eq_empty_of_lt]
  | succ n ih =>
    unfold scores at *
    rw [sum_Icc_succ_top (by omega : 2 ≤ n+1+1)]
    unfold score bit at *
    split_ifs <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem good_bound {a l R c i : ℕ} (hr : 1 ≤ R) (hi : i < l)
    (hc : c ≤ half) (hn : 2*(R-1)+(half-c) < B)
    (h : good a l R c = true) : scores a l R i < c := by
  have hb (j : ℕ) : scores a l R j + (half-c)*1 < B := by
    have h0 := scores_bound a l (R-1) j
    rw [Nat.sub_add_cancel hr] at h0
    omega
  let f := fun j => scores a l R j + (half-c)*1
  have eq : (total a l (R-1) + (half-c)*ones l) &&& (half*ones l) = 0 :=
    Nat.eq_of_beq_eq_true h
  rw [total_pack,Nat.sub_add_cancel hr,one_pack,scale,scale,plus,
    pack_and _ _ _ (fun j _ => hb j) (fun _ _ => by decide)] at eq
  have t : B^i * (f i &&& (half*1)) ≤ 0 := by
    rw [←eq]
    exact single_le_sum (f := fun j => B^j * (f j &&& (half*1))) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)
  by_contra! e
  have hx : 2^11 ≤ f i := by
    change half ≤ _
    unfold f
    omega
  have hy : f i < 2^(11+1) := hb i
  rw [mul_one,show half=2^11 by rfl,Nat.and_two_pow,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx hy] at t
  exact (Nat.not_lt_of_ge t) (Nat.mul_pos (pos i) (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pair_bound {k R : ℕ} (h : k < R*(R+1)) :
    cnt k ≤ 1 + ∑ b ∈ Icc 2 R,
      ((if b ∣ k+1 then 1 else 0)+(if b-1 ∈ Nat.digits b k then 1 else 0)) := by
  let s := (Icc 2 (k+1)).filter fun b => b-1 ∈ Nat.digits b k
  let v := (Icc 2 R).filter fun b => b ∣ k+1
  have small : (s.filter fun b => b ≤ R).card ≤
      ((Icc 2 R).filter fun b => b-1 ∈ Nat.digits b k).card := by
    apply card_le_card
    intro b hb
    simp only [s,mem_filter,mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1.1,hb.2⟩,hb.1.2⟩
  have large (b : ℕ) (hb : b ∈ s.filter fun b => ¬ b ≤ R) :
      b*((k+1)/b) = k+1 ∧ 1 ≤ (k+1)/b ∧ (k+1)/b ≤ R := by
    simp only [s,mem_filter,mem_Icc] at hb
    obtain ⟨⟨⟨bl,bu⟩,mem⟩,he⟩ := hb
    have hbb : k < (b-1)*b :=
      h.trans_le (Nat.mul_le_mul (by omega) (by omega))
    have ht : k%b = b-1 := by
      have nk : k ≠ 0 := by intro e;simp [e] at mem
      rw [Nat.digits_eq_cons_digits_div bl nk,List.mem_cons] at mem
      rcases mem with e|e
      · exact e.symm
      · exact False.elim ((Nat.not_lt_of_ge (hit bl e))
          ((Nat.div_lt_iff_lt_mul (by omega)).mpr hbb))
    have div : b ∣ k+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [←Nat.mod_add_mod,ht,Nat.sub_add_cancel (by omega),Nat.mod_self]
    have hu : k+1 ≤ R*b := h.trans_le (Nat.mul_le_mul_left R (by omega))
    refine ⟨Nat.mul_div_cancel' div,(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),?_⟩
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    exact (Nat.div_mul_le_self _ _).trans hu
  have big : (s.filter fun b => ¬ b ≤ R).card ≤ (insert 1 v).card := by
    apply card_le_card_of_injOn (fun b => (k+1)/b)
    · intro b hb
      obtain ⟨he,hl,hu⟩ := large b hb
      change (k+1)/b ∈ insert 1 v
      rcases eq_or_ne ((k+1)/b) 1 with e|e
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,
          ⟨b,by rw [mul_comm,he]⟩⟩))
    · intro b hb d hd e
      obtain ⟨e1,hl,_⟩ := large b hb
      have e2 := (large d hd).1
      change (k+1)/b = (k+1)/d at e
      rw [←e] at e2
      exact Nat.eq_of_mul_eq_mul_right hl (e1.trans e2.symm)
  have big' := big.trans (Finset.card_insert_le 1 v)
  have split := card_filter_add_card_filter_not (s := s) (fun b => b ≤ R)
  change s.card ≤ _
  rw [sum_add_distrib,←card_filter,←card_filter]
  unfold v at big'
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem interval_bound {a l R c : ℕ} (hr : 1 ≤ R) (hc : c ≤ half)
    (hn : 2*(R-1)+(half-c) < B) (hu : a+l ≤ R*(R+1)) (hh : a+l ≤ 2^22)
    (h : good a l R c = true) (k : ℕ) (hl : a ≤ k) (hk : k < a+l) : cnt k ≤ c := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < l := by omega
  have sc := good_bound hr hi hc hn h
  apply le_trans (pair_bound (hk.trans_le hu))
  apply le_trans (b := 1 + scores a l R i) _ (by omega)
  apply Nat.add_le_add_left
  exact sum_le_sum fun _ hb => score_dominates (mem_Icc.mp hb).1 hi hh

open Real

/- A lower bound for the exponential with a rational base. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem exp_power (N : ℕ) (hn : 0 < N) (u : ℝ) (hu : 0 ≤ u / N + 1) :
    (u / N + 1) ^ N ≤ exp u := by
  have h := pow_le_pow_left₀ hu (Real.add_one_le_exp (u / N)) N
  rwa [←Real.exp_nat_mul,mul_div_cancel₀ u (by positivity : (N:ℝ) ≠ 0)] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_bound {N D a b x : ℕ} (hn : 0 < N) (hd : 0 < D) (hb : 0 < b)
    (h : a * (D*N)^N ≤ b * (x+D*N)^N) :
    (a : ℝ)/b ≤ exp ((x:ℝ)/D) := by
  refine le_trans ?_ (exp_power N hn ((x:ℝ)/D) (by positivity))
  rw [div_div,div_add_one (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (b:ℝ)]
  exact_mod_cast h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem exp_bound {N D a z : ℕ} (hn : 0 < N) (hd : 0 < D)
    (hz : z < D*N) (h : (D*N)^N < a*(D*N-z)^N) : exp ((z:ℝ)/D) < a := by
  have hp : (z:ℝ) < (D:ℝ)*N := by exact_mod_cast hz
  have he : -((z:ℝ)/D)/N + 1 = ((D:ℝ)*N-z)/(D*N) := by
    rw [neg_div,div_div]
    field_simp
    ring
  have hh := exp_power N hn (-((z:ℝ)/D)) (by rw [he]; exact div_nonneg (by linarith) (by positivity))
  rw [he,div_pow] at hh
  rw [←inv_inv (exp _),←exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a))
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  have hw := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hz.le] at hw
  exact hw

private noncomputable def target (n : ℕ) : ℝ := log n ^ (√2 * log n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem realCert {N D : ℕ} (hn : 0 < N) (hd : 0 < D) (c a x y z : ℕ)
    (hx : c*(D*N)^N ≤ 1*(x+D*N)^N) (hy : x*(D*N)^N ≤ D*(y+D*N)^N)
    (hm : 141422*x*y ≤ 100000*D*z) (hz : z < D*N) (he : (D*N)^N < a*(D*N-z)^N)
    (n : ℕ) (hn1 : 1 < n) (hc : n ≤ c) : target n < a := by
  have hpos : 0 < log n := Real.log_pos (by exact_mod_cast hn1)
  have lx : log n ≤ (x:ℝ)/D := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact le_trans (Nat.cast_le.mpr hc) (by simpa using log_bound hn hd (by decide) hx)
  have ly : log (log n) ≤ (y:ℝ)/D :=
    (Real.log_le_iff_le_exp hpos).mpr (lx.trans (log_bound hn hd hd hy))
  have rt : √2 ≤ (141422 : ℝ)/100000 := by rw [Real.sqrt_le_iff];norm_num
  rw [target,Real.rpow_def_of_pos hpos]
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (exp_bound hn hd hz he)
  have mul := mul_le_mul rt lx hpos.le (by norm_num)
  apply le_trans (mul_le_mul ly mul (by positivity) (by positivity))
  have hw : (141422:ℝ)*x*y ≤ 100000*D*z := by exact_mod_cast hm
  field_simp
  nlinarith only [hw]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tiny (n : ℕ) (h : 1 < n) (he : n ≤ 2) : target n < (1:ℕ) := by
  have e : n = 2 := by omega
  subst n
  norm_num only [target,Nat.cast_ofNat,Nat.cast_one]
  have l : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  apply Real.rpow_lt_one l.le _ (by positivity)
  exact Real.log_two_lt_d9.trans (by norm_num)

private def passed (a b : ℕ) : Prop := ∀ k : ℕ, a ≤ k → k < b → 1 < cnt k → target (cnt k) < k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cell (a l R c : ℕ) (hr : 1 ≤ R) (hc : c ≤ half)
    (hn : 2*(R-1)+(half-c) < B) (hu : a+l ≤ R*(R+1)) (hh : a+l ≤ 2^22)
    (h : good a l R c = true) (hreal : ∀ n : ℕ, 1 < n → n ≤ c → target n < a) :
    passed a (a+l) := by
  intro k hl hk hp
  exact lt_of_lt_of_le (hreal _ hp (interval_bound hr hc hn hu hh h k hl hk)) (Nat.cast_le.mpr hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem combine {a b c : ℕ} (h₁ : passed a b) (h₂ : passed b c) : passed a c := by
  intro k ha hc hp
  rcases lt_or_ge k b with h|h
  · exact h₁ k ha h hp
  · exact h₂ k h hc hp


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell0 : passed 1 2 :=
  cell 1 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    tiny

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell1 : passed 2 6 :=
  cell 2 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 4 2 138636 32669 64052
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell2 : passed 6 12 :=
  cell 6 6 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 6 6 179186 58327 147806
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell3 : passed 12 30 :=
  cell 12 18 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 9 12 219738 78729 244657
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell4 : passed 30 56 :=
  cell 30 26 7 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 12 30 248510 91034 319938
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell5 : passed 56 119 :=
  cell 56 63 11 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 15 56 270828 99635 381613
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell6 : passed 119 239 :=
  cell 119 120 15 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 20 119 299601 109732 464937
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell7 : passed 239 380 :=
  cell 239 141 19 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 26 239 325843 118129 544355
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell8 : passed 380 719 :=
  cell 380 339 27 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 30 380 340156 122428 588947
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell9 : passed 719 1190 :=
  cell 719 471 34 36 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 36 719 358392 127651 646993
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell10 : passed 1190 1722 :=
  cell 1190 532 41 43 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 43 1190 376164 132491 704824
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell11 : passed 1722 2519 :=
  cell 1722 797 50 48 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 48 1722 387166 135374 741224
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell12 : passed 2519 3906 :=
  cell 2519 1387 62 53 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 53 2519 397078 137903 774403
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell13 : passed 3906 5039 :=
  cell 3906 1133 71 61 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 61 3906 411139 141383 822059
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell14 : passed 5039 6320 :=
  cell 5039 1281 79 66 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 66 5039 419020 143282 849070
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell15 : passed 6320 10079 :=
  cell 6320 3759 100 70 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 70 6320 424905 144676 869372
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell16 : passed 10079 14280 :=
  cell 10079 4201 119 80 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 80 10079 438262 147772 915890
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell17 : passed 14280 18090 :=
  cell 14280 3810 134 89 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 89 14280 448926 150176 953438
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell18 : passed 18090 27719 :=
  cell 18090 9629 166 95 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 95 18090 455451 151619 976590
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell19 : passed 27719 35532 :=
  cell 27719 7813 188 107 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 107 27719 467350 154199 1019157
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell20 : passed 35532 55439 :=
  cell 35532 19907 235 115 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 115 35532 474562 155730 1045159
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell21 : passed 55439 63252 :=
  cell 55439 7813 251 129 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 129 55439 486054 158123 1086918
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell22 : passed 63252 87912 :=
  cell 63252 24660 296 134 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 134 63252 489858 158903 1100828
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell23 : passed 87912 110879 :=
  cell 87912 22967 333 147 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 147 87912 499120 160776 1134863
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell24 : passed 110879 129240 :=
  cell 110879 18361 359 156 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 156 110879 505064 161960 1156835
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell25 : passed 129240 166319 :=
  cell 129240 37079 408 163 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 163 129240 509455 162826 1173132
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell26 : passed 166319 208320 :=
  cell 166319 42001 456 174 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 174 166319 515987 164100 1197470
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell27 : passed 208320 250321 :=
  cell 208320 42001 500 185 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 185 208320 522119 165281 1220421
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell28 : passed 250321 292322 :=
  cell 250321 42001 541 195 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 195 250321 527385 166285 1240218
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell29 : passed 292322 334323 :=
  cell 292322 42001 578 203 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 203 292322 531407 167045 1255388
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell30 : passed 334323 376324 :=
  cell 334323 42001 613 210 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 210 334323 534799 167681 1268211
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell31 : passed 376324 418325 :=
  cell 376324 42001 647 217 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 217 376324 538079 168293 1280646
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell32 : passed 418325 460326 :=
  cell 418325 42001 678 223 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 223 418325 540807 168798 1291001
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell33 : passed 460326 502327 :=
  cell 460326 42001 709 229 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 229 460326 543463 169288 1301108
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell34 : passed 502327 544328 :=
  cell 502327 42001 738 234 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 234 502327 545623 169685 1309342
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell35 : passed 544328 586329 :=
  cell 544328 42001 766 239 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 239 544328 547738 170072 1317416
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell36 : passed 586329 628330 :=
  cell 586329 42001 793 244 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 244 586329 549810 170450 1325338
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell37 : passed 628330 670331 :=
  cell 628330 42001 819 248 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 248 628330 551436 170745 1331558
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell38 : passed 670331 712332 :=
  cell 670331 42001 844 252 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 252 670331 553037 171035 1337693
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell39 : passed 712332 754333 :=
  cell 712332 42001 869 256 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 256 712332 554612 171319 1343730
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell40 : passed 754333 796334 :=
  cell 754333 42001 892 260 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 260 754333 556163 171599 1349690
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell41 : passed 796334 838335 :=
  cell 796334 42001 916 264 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 264 796334 557690 171873 1355557
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell42 : passed 838335 880336 :=
  cell 838335 42001 938 268 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 268 838335 559195 172142 1361342
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell43 : passed 880336 922337 :=
  cell 880336 42001 960 271 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 271 880336 560308 172341 1365628
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell44 : passed 922337 964338 :=
  cell 922337 42001 982 274 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 274 922337 561409 172538 1369876
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell45 : passed 964338 1006339 :=
  cell 964338 42001 1003 277 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 277 964338 562499 172732 1374079
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell46 : passed 1006339 1048340 :=
  cell 1006339 42001 1024 281 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 281 1006339 563933 172986 1379608
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell47 : passed 1048340 1090341 :=
  cell 1048340 42001 1044 284 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 284 1048340 564995 173174 1383708
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell48 : passed 1090341 1132342 :=
  cell 1090341 42001 1064 286 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 286 1090341 565697 173299 1386427
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell49 : passed 1132342 1174343 :=
  cell 1132342 42001 1084 289 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 289 1132342 566741 173483 1390461
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell50 : passed 1174343 1216344 :=
  cell 1174343 42001 1103 292 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 292 1174343 567774 173665 1394456
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell51 : passed 1216344 1258345 :=
  cell 1216344 42001 1122 295 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 295 1216344 568797 173845 1398417
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def cell52 : passed 1258345 1300346 :=
  cell 1258345 42001 1140 297 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (realCert (N := 16384) (D := 100000) (by decide) (by decide) 297 1258345 569473 173964 1401037
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checked : passed 1 1300346 :=
  (combine (combine (combine (combine (combine cell0 (combine cell1 cell2)) (combine cell3 (combine cell4 cell5))) (combine (combine cell6 (combine cell7 cell8)) (combine (combine cell9 cell10) (combine cell11 cell12)))) (combine (combine (combine cell13 (combine cell14 cell15)) (combine cell16 (combine cell17 cell18))) (combine (combine cell19 (combine cell20 cell21)) (combine (combine cell22 cell23) (combine cell24 cell25))))) (combine (combine (combine (combine cell26 (combine cell27 cell28)) (combine cell29 (combine cell30 cell31))) (combine (combine cell32 (combine cell33 cell34)) (combine (combine cell35 cell36) (combine cell37 cell38)))) (combine (combine (combine cell39 (combine cell40 cell41)) (combine (combine cell42 cell43) (combine cell44 cell45))) (combine (combine cell46 (combine cell47 cell48)) (combine (combine cell49 cell50) (combine cell51 cell52))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tail : ∀ n : ℕ, 1 < n → n ≤ 300 → target n < (1300346:ℕ) :=
  (realCert (N := 16384) (D := 100000) (by decide) (by decide) 300 1300346 570478 174140 1404930
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))

end DigitRanges

open DigitRanges OMA.S_oeis_a337497 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a337497_R1_H2_R1.H1 := by
  intro n k h hn eq _
  rcases lt_or_ge k 1300346 with hk|hk
  · have hp : 1 ≤ k := by
      by_contra! he
      have : k = 0 := by omega
      subst k
      simp [cnt] at eq
      omega
    subst n
    exact checked _ hp hk hn
  · exact lt_of_lt_of_le (DigitRanges.tail n hn h) (Nat.cast_le.mpr hk)
