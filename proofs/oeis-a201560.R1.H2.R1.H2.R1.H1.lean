import OMAReductions.R_oeis_a201560_R1_H2_R1_H2_R1
import Mathlib
/-! A scaled reciprocal bound for normal sets of odd primes.
The prefix checks the two smallest possible members. For the remaining
416 intervals the sieve only has to retain every prime. Bits in each of
32 lanes sum modulo 2^32-1 without wraparound. Beyond 2^25 the uniform
charge alone suffices. All numerical inequalities use kernel reduction. -/
namespace GiugaRange
open Finset


def bits (d k : ℕ) := (2^(d*k)-1)/(2^d-1)

theorem step (d k : ℕ) (pos : 0<d) :
    bits d (k+1) = 1+2^d * bits d k := by
  have two : 2 ≤ 2^d := Nat.one_lt_pow pos.ne' (by decide)
  unfold bits
  rw [pow_mul,pow_mul,← Nat.geomSum_eq two,← Nat.geomSum_eq two,sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum,add_comm]


def lane (n k : ℕ) := (n &&& bits 32 k)%(2^32-1)

theorem low (n k : ℕ) :
    (n &&& bits 32 (k+1))%2^32 = if n.testBit 0 then 1 else 0 := by
  rw [Nat.and_mod_two_pow,step _ _ (by decide),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by decide : 1<(2:ℕ)^32),Nat.and_one_is_mod,
    Nat.testBit_zero]
  have h : 2 ∣ 2^32 := dvd_pow_self _ (by decide)
  rw [Nat.mod_mod_of_dvd _ h]
  split <;> simp_all

theorem upper (n k : ℕ) :
    (n &&& bits 32 (k+1))/2^32 = (n >>> 32) &&& bits 32 k := by
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
  conv_lhs =>
    rhs
    rw [Nat.shiftRight_eq_div_pow,step _ _ (by decide),Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by decide : 1<(2:ℕ)^32),zero_add]

theorem lanes (n k : ℕ) (size : k < 2^32-1) :
    ((range k).filter (fun i => n.testBit (32*i))).card = lane n k := by
  induction k generalizing n with
  | zero => simp [lane,bits]
  | succ k ih =>
    let B := ((range k).filter (fun i => (n >>> 32).testBit (32*i))).card
    let a := if n.testBit 0 then 1 else 0
    have le : B ≤ k := (card_filter_le _ _).trans (by simp)
    have small : a+B < 2^32-1 := by unfold a;split <;> omega
    have dec : ((range (k+1)).filter (fun i => n.testBit (32*i))).card = a+B := by
      unfold a B
      rw [card_filter,card_filter,sum_range_succ',add_comm]
      simp only [mul_zero,mul_add,mul_one,Nat.testBit_shiftRight,add_comm 32]
    rw [dec]
    have b : ((n >>> 32) &&& bits 32 k) % (2^32-1) = B :=
      (ih (n >>> 32) (by omega)).symm
    have h := Nat.mod_add_div (n &&& bits 32 (k+1)) (2^32)
    rw [low,upper] at h
    unfold lane
    rw [← h]
    change a+B = (a+2^32*((n >>> 32) &&& bits 32 k))%(2^32-1)
    rw [Nat.add_mod,Nat.mul_mod,b,show (2:ℕ)^32%(2^32-1)=1 by decide,one_mul,
      Nat.mod_eq_of_lt (show a<2^32-1 by omega),Nat.mod_eq_of_lt (show B<2^32-1 by omega),
      Nat.mod_eq_of_lt small]

def ones (n k : ℕ) := ∑ j ∈ range 32, lane (n >>> j) k

theorem countBlock (T : Finset ℕ) (n k start : ℕ) (size : k < 2^32-1)
    (bound : ∀ p ∈ T, start ≤ p ∧ p < start+32*k ∧ n.testBit (p-start)) :
    T.card ≤ ones n k := by
  let R (j : ℕ) := (range k).filter (fun i => (n >>> j).testBit (32*i))
  let C (j : ℕ) := (R j).image (fun i => start+j+32*i)
  have sub : T ⊆ (range 32).biUnion C := by
    intro p hp
    obtain ⟨l,u,b⟩ := bound p hp
    refine mem_biUnion.mpr ⟨(p-start)%32,mem_range.mpr (by omega),?_⟩
    refine mem_image.mpr ⟨(p-start)/32,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rw [Nat.testBit_shiftRight,Nat.mod_add_div]
    exact b
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro j hj
  exact card_image_le.trans (lanes (n >>> j) _ size).le

theorem supported {i d k : ℕ} (pos : 0<d) (ok : (bits d k).testBit i = true) :
    d ∣ i := by
  induction k generalizing i with
  | zero => simp [bits] at ok
  | succ k ih =>
    rw [step _ _ pos] at ok
    have le : 1<(2:ℕ)^d := Nat.one_lt_pow pos.ne' (by decide)
    by_cases h : i<d
    · have eq := Nat.testBit_mod_two_pow (1+2^d*bits d k) d i
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt le,decide_eq_true h,ok] at eq
      by_cases z : i=0
      · simp [z]
      · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_pow z (by decide))] at eq
        contradiction
    · have v : d ≤ i := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
      rw [add_comm d j,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt le,zero_add] at ok
      exact dvd_add (dvd_refl _) (ih ok)

def ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]

def mark (lo w d : ℕ) :=
  bits d (w/d+1) <<< ((d-lo%d)%d)

def blocked (lo w : ℕ) (l : List ℕ) :=
  l.foldr (fun d v => mark lo w d ||| v) 0

def screen (lo w : ℕ) := (2^w-1) ^^^ (blocked lo w ds)

theorem marked {lo i w d : ℕ} (pos : 0<d) (hit : (mark lo w d).testBit i = true) :
    d ∣ lo+i := by
  rw [mark,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  have b := supported pos hit.2
  have u := Nat.mod_lt lo pos
  have v : lo+(d-lo%d)%d ≡ lo%d+(d-lo%d) [MOD d] :=
    (Nat.mod_modEq lo d).symm.add (Nat.mod_modEq _ _)
  rw [Nat.add_sub_of_le u.le] at v
  have dv := Nat.modEq_zero_iff_dvd.mp (v.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have := dvd_add dv b
  rwa [add_assoc,Nat.add_sub_of_le hit.1] at this

theorem clear {p lo w : ℕ} (pr : p.Prime) (hi : 4096 ≤ lo)
    (low : lo ≤ p) (top : p < lo+w) :
    (screen lo w).testBit (p-lo) = true := by
  have avoid (l : List ℕ) (small : ∀ d ∈ l, 2≤d ∧ d≤503) :
      (blocked lo w l).testBit (p-lo) = false := by
    induction l with
    | nil => simp [blocked]
    | cons d l ih =>
      have s := small d List.mem_cons_self
      have tail := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
      change (mark lo w d ||| blocked lo w l).testBit (p-lo)=false
      rw [Nat.testBit_or,tail,Bool.or_false]
      by_contra! h
      have u := marked (by omega : 0<d) (Bool.eq_true_of_not_eq_false h)
      rw [Nat.add_sub_of_le low] at u
      have := pr.eq_one_or_self_of_dvd d u
      omega
  rw [screen,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : p-lo<w),
    avoid ds (by decide +kernel)]
  rfl

def K (i : ℕ) := 4*2^(i/32)
def edge (i : ℕ) := (32+i%32)*(32*K i)
def charge (p : ℕ) := 2^50/p + 1 - 2^25
def block (i : ℕ) := ones (screen (edge i) (32*K i)) (K i) * charge (edge i)

def smallOK (p : ℕ) := (List.range 63).all fun i => decide (p ≤ i+2) || p%(i+2) != 0
def nextP (a : ℕ) := if a=7 ∨ a=13 then a+4 else a+2

def score (a : ℕ) (b : Bool) (p : ℕ) :=
  if a ≤ p ∧ (a=17 ∨ p%a≠1) ∧ (a=17 ∨ (if b then p%(nextP a)≠1 else p≠nextP a)) ∧ smallOK p then charge p else 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem large_calc : (∑ i ∈ range 416, block i) ≤ 842000000000000 := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem small_calc : ∀ a ∈ [3,5,7,11,13,17], ∀ b : Bool,
    (∑ p ∈ range 4096, score a b p) ≤ 1236000000000000 := by decide +kernel


theorem prime_ok {p : ℕ} (h : p.Prime) : smallOK p = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  by_cases le : p ≤ i+2
  · exact Or.inl le
  right
  intro bad
  have := h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero bad)
  omega

theorem small_charge (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (odd : 2 ∉ S)
    (sep : ∀ p ∈ S, ∀ q ∈ S, ¬p ∣ q-1)
    (calcS : ∀ a ∈ [3,5,7,11,13,17], ∀ b : Bool,
      (∑ p ∈ range 4096, score a b p) ≤ 1236000000000000) :
    (∑ p ∈ S.filter (· < 4096), charge p) ≤ 1236000000000000 := by
  have choose : ∃ a ∈ [3,5,7,11,13,17], (a=17 ∨ a ∈ S) ∧ ∀ p ∈ S, a ≤ p := by
    have low (p : ℕ) (hp : p ∈ S) : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ 17 ≤ p := by
      have hh := pr p hp
      have ne : p ≠ 2 := by rintro rfl; contradiction
      by_cases good : 17 ≤ p
      · omega
      interval_cases p <;> first | omega | exact absurd hh (by decide)
    by_cases h3 : 3 ∈ S
    · exact ⟨3,by decide,Or.inr h3,fun p hp => by have := low p hp; omega⟩
    by_cases h5 : 5 ∈ S
    · refine ⟨5,by decide,Or.inr h5,?_⟩
      intro p hp
      rcases low p hp with rfl|rfl|rfl|rfl|rfl|h <;> first | omega | exact (h3 hp).elim
    by_cases h7 : 7 ∈ S
    · refine ⟨7,by decide,Or.inr h7,?_⟩
      intro p hp
      rcases low p hp with rfl|rfl|rfl|rfl|rfl|h <;> first | omega | exact (h3 hp).elim | exact (h5 hp).elim
    by_cases h11 : 11 ∈ S
    · refine ⟨11,by decide,Or.inr h11,?_⟩
      intro p hp
      rcases low p hp with rfl|rfl|rfl|rfl|rfl|h <;> first | omega | exact (h3 hp).elim | exact (h5 hp).elim | exact (h7 hp).elim
    by_cases h13 : 13 ∈ S
    · refine ⟨13,by decide,Or.inr h13,?_⟩
      intro p hp
      rcases low p hp with rfl|rfl|rfl|rfl|rfl|h <;> first | omega | exact (h3 hp).elim | exact (h5 hp).elim | exact (h7 hp).elim | exact (h11 hp).elim
    refine ⟨17,by decide,Or.inl rfl,?_⟩
    intro p hp
    rcases low p hp with rfl|rfl|rfl|rfl|rfl|h <;> first | omega | exact (h3 hp).elim | exact (h5 hp).elim | exact (h7 hp).elim | exact (h11 hp).elim | exact (h13 hp).elim
  obtain ⟨a,ha,avail,lo⟩ := choose
  let b := decide (nextP a ∈ S)
  refine le_trans ?_ (calcS a ha b)
  refine le_trans ?_ (sum_le_sum_of_subset (s := S.filter (· < 4096))
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2))
  apply sum_le_sum
  intro p h
  have hp := (mem_filter.mp h).1
  have diff (q : ℕ) (hq : q ∈ S) : p%q ≠ 1 := by
    intro bad
    have u := (pr p hp).two_le
    exact sep q hq p hp ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
      (show 1%q=p%q by rw [bad,Nat.mod_eq_of_lt (pr q hq).two_le]))
  have rule : a = 17 ∨ (if b then p%(nextP a) ≠ 1 else p ≠ nextP a) := by
    right
    by_cases present : nextP a ∈ S
    · simpa only [b,decide_eq_true present,if_true] using diff _ present
    · have ne : p ≠ nextP a := fun e => present (e ▸ hp)
      simp [b,present,ne]
  unfold score
  rw [if_pos ⟨lo p hp,avail.imp_right (diff a),rule,prime_ok (pr p hp)⟩]

theorem edge_step (i : ℕ) : edge (i+1) = edge i + 32*K i := by
  unfold edge K
  by_cases h : i%32=31
  · rw [show (i+1)%32=0 by omega,show (i+1)/32=i/32+1 by omega,h,pow_succ]
    ring
  rw [show (i+1)%32=i%32+1 by omega,show (i+1)/32=i/32 by omega]
  ring

theorem edge_floor (i : ℕ) : 4096 ≤ edge i := by
  induction i with
  | zero => decide
  | succ i ih => rw [edge_step]; omega

theorem sum_blocks (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (i : ℕ) (hi : i ≤ 416) :
    (∑ p ∈ S.filter (· < edge i), charge p) ≤
      (∑ p ∈ S.filter (· < 4096), charge p) + ∑ j ∈ range i, block j := by
  induction i with
  | zero => rw [show edge 0 = 4096 by decide,sum_range_zero,add_zero]
  | succ i ih =>
    rw [sum_range_succ,← add_assoc,← sum_filter_add_sum_filter_not
      (S.filter (· < edge (i+1))) (fun p => p < edge i) charge]
    apply Nat.add_le_add
    · have eq : (S.filter (· < edge (i+1))).filter (· < edge i) = S.filter (· < edge i) := by
        ext p
        simp only [mem_filter,edge_step]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
      rw [eq]
      exact ih (by omega)
    let T := (S.filter (· < edge (i+1))).filter fun p => ¬p < edge i
    have valid (p : ℕ) (hp : p ∈ T) : p ∈ S ∧ edge i ≤ p ∧ p < edge i + 32*K i := by
      simp only [T,mem_filter,edge_step] at hp
      exact ⟨hp.1.1,by omega,hp.1.2⟩
    have size : K i < 2^32-1 := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i/32 ≤ 12)
      unfold K
      omega
    have bound := countBlock T (screen (edge i) (32*K i)) (K i) (edge i) size
      (fun p hp => by
        obtain ⟨m,l,r⟩ := valid p hp
        exact ⟨l,r,clear (pr p m) (edge_floor i) l r⟩)
    calc
      _ ≤ ∑ _p ∈ T, charge (edge i) := by
        refine sum_le_sum fun p hp => ?_
        have h : 2^50/p ≤ 2^50/edge i := Nat.div_le_div_left (valid p hp).2.1 (by have := edge_floor i; omega)
        unfold charge
        omega
      _ ≤ block i := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ bound

theorem scale (n p : ℕ) (pos : 0 < p) :
    2^50*(n/p) ≤ n*(2^25 + if p < 2^25 then charge p else 0) := by
  let c := 2^25 + if p < 2^25 then charge p else 0
  have large : 2^50 ≤ p*c := by
    unfold c
    split
    · have h := Nat.mod_add_div (2^50) p
      have u := Nat.mod_lt (2^50) pos
      have le : 2^50/p+1 ≤ 2^25+charge p := by unfold charge; omega
      refine le_trans ?_ (Nat.mul_le_mul_left p le)
      rw [mul_add,mul_one]
      omega
    · rw [add_zero]
      exact le_trans (by decide : 2^50 ≤ 2^25*2^25)
        (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ p*c*(n/p) := Nat.mul_le_mul_right _ large
    _ = p*(n/p)*c := by ring
    _ ≤ n*c := Nat.mul_le_mul_right _ (Nat.mul_div_le n p)

theorem bound (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (odd : 2 ∉ S)
    (sep : ∀ p ∈ S, ∀ q ∈ S, ¬p ∣ q-1) (size : S.card ≤ 5100000) (n : ℕ) :
    (∑ p ∈ S, n/p) ≤ 2*n := by
  have sb := small_charge S pr odd sep small_calc
  have lb := sum_blocks S pr 416 le_rfl
  rw [show edge 416 = 2^25 by decide] at lb
  have b := large_calc
  have total : (∑ p ∈ S, (2^25 + if p < 2^25 then charge p else 0)) ≤ 2^50*2 := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^50)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, n*(2^25+if p < 2^25 then charge p else 0) :=
      sum_le_sum fun p hp => scale n p (pr p hp).pos
    _ ≤ n*(2^50*2) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ total
    _ = _ := by ring

end GiugaRange

theorem OMA.solution : OMA.R_oeis_a201560_R1_H2_R1_H2_R1.H1 := by
  exact GiugaRange.bound

