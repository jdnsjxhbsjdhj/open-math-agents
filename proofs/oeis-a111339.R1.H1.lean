import OMAReductions.R_oeis_a111339_R1

-- Step oeis-a111339.R1.H1: hypothesis H1 of reduction oeis-a111339.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ m ∈ listed, ∀ k : ℕ, 31 ≤ k → k ≤ 1000000 → cald k ≠ m

-- Reduction by @vmancier. Prime masks adapted from my A260121 proof
-- at https://lefttosolve.com/r/144448.

/-!
# Cald's sequence through one million terms

The accumulator records the current number, the number of consumed
primes and a bit for each value seen. It starts just after prime 2.
Slot z corresponds to 2z+1. We cross off multiples of odd divisors up
to 4095 while keeping the divisor itself. A least prime divisor argument
proves this sieve exact below 2^24.

For an alternating run use low and high cursors with difference 2z+1.
The current cursor stays fixed while the other moves out by two per
slot. At a prime we first emit that other cursor and swap roles. This
works when the low cursor stays positive and does not exceed the prime,
and the emitted bits are disjoint from the earlier visited set.
Each half of a block moves outwards, so the two halves cannot collide.
We combine their displacements, visited masks and counts in a binary
tree. Short stretches can instead follow all three branches directly.

The block sizes and endpoint guesses are only hints. An unsuccessful
test sets the mask to zero, which stays zero. Each saved mask is an
ordinary natural number with an equality checked by the kernel.
The final mask is nonzero and avoids the 68 listed bits. Since the
visited set only grows, this covers every positive index up to the bound.
-/

namespace CaldCheck
open OMA.S_oeis_a111339

/-! A mask with a one at every w-th bit. The mask shifted by the
least residue of z+(p+1)/2 tests divisibility of 2*(z+i)+1 by p. -/

def ones (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def spanMask (w s : Nat) : Nat := Nat.div (ones (Nat.mul w s)) (ones w)

def killAt (w b p : Nat) : Nat :=
  spanMask (Nat.mul w p) (Nat.add (Nat.div b p) 2)

def stripe (w b p z : Nat) : Nat :=
  let i := Nat.mod (Nat.add z (Nat.div (Nat.add p 1) 2)) p
  Nat.shiftRight (killAt w b p) (Nat.mul w i)

lemma ones_eq (n : ℕ) : ones n = 2^n - 1 := by
  change (1 <<< n) - 1 = _
  rw [Nat.shiftLeft_eq, one_mul]

lemma span_zero (w : ℕ) : spanMask w 0 = 0 := by
  change ones (w*0) / ones w = _
  simp [ones_eq]

lemma mul_span {w : ℕ} (_hw : 0 < w) (b : ℕ) :
    spanMask w b * (2^w-1) + 1 = 2^(w*b) := by
  change ones (w*b) / ones w * _ + 1 = _
  rw [ones_eq,ones_eq, Nat.div_mul_cancel, Nat.sub_add_cancel (show 1 ≤ 2^(w*b) from Nat.pow_pos (by decide))]
  simpa only [pow_mul,one_pow] using Nat.sub_dvd_pow_sub_pow (2^w) 1 b

lemma span_succ {w : ℕ} (hw : 0 < w) (b : ℕ) :
    spanMask w (b+1) = 2^w * spanMask w b + 1 := by
  have ht : 1 < 2^w := one_lt_pow₀ (by decide) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w - 1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [mul_span hw, Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*b)), ← mul_span hw b]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  omega

lemma span_bit {w : ℕ} (hw : 0 < w) (b i : ℕ) :
    (spanMask w b).testBit i = true ↔ i < w*b ∧ w ∣ i := by
  induction b generalizing i with
  | zero => simp [span_zero]
  | succ b ih =>
    have ht : 1 < 2^w := one_lt_pow₀ (by decide) (by omega)
    rw [span_succ hw,Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ]
    split
    · rename_i hi
      rw [show (1 : ℕ).testBit i = decide (0 = i) by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i)), decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨by omega, dvd_zero _⟩
      · intro h
        by_contra hh
        exact (not_le_of_gt hi) (Nat.le_of_dvd (by omega) h.2)
    · rename_i hi
      rw [ih, Nat.dvd_sub_iff_left (by omega : w ≤ i) (dvd_refl w)]
      omega

lemma stripe_bit {w b p i : ℕ} (hw : 0 < w) (hp : 0 < p) (hi : i < b) (z : ℕ) :
    (stripe w b p z).testBit (w*i) = true ↔ p ∣ z + (p+1)/2 + i := by
  let s := (z+(p+1)/2)%p
  have hs : s < p := Nat.mod_lt _ hp
  change (spanMask (w*p) (b/p+2) >>> (w*s)).testBit (w*i) = true ↔ _
  have hb : b < p*(b/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod b p
    have := Nat.mod_lt b hp
    omega
  have hu : s+i < p*(b/p+2) := by rw [Nat.mul_succ]; omega
  rw [Nat.testBit_shiftRight, span_bit (Nat.mul_pos hw hp), ← Nat.mul_add, Nat.mul_assoc,
      and_iff_right (Nat.mul_lt_mul_of_pos_left hu hw), Nat.mul_dvd_mul_iff_left hw]
  simp only [s, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- A composite divisor may be retained. Every prime divisor survives this filter. -/
def filterD (d : Nat) : Bool :=
  bif Nat.ble d 61 then true else Nat.beq (Nat.gcd d 507580213877224798800856812176625227226004528988036003099405939480985600000000000000) 1

def cross (b z d : Nat) : Nat :=
  let k := Nat.div d 2
  let v := stripe 1 b d z
  bif Nat.ble z k then Nat.xor v (Nat.shiftLeft 1 (Nat.sub k z)) else v

def composites (b z : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let d := Nat.add (Nat.add j j) 3
    let t := composites b z j
    bif filterD d then Nat.lor t (cross b z d) else t

def primes (b z : Nat) : Nat :=
  let m := ones b
  Nat.xor m (Nat.land m (composites b z 2047))

structure Part where
  dir : Bool
  sub : ℕ
  add : ℕ
  low : ℕ
  high : ℕ
  num : ℕ

def unitP (u v : Bool) : Part :=
  bif u then
    bif v then ⟨false, 2, 0, 0, 1, 1⟩ else ⟨true, 0, 2, 0, 0, 0⟩
  else
    bif v then ⟨true, 0, 2, 1, 0, 1⟩ else ⟨false, 2, 0, 0, 0, 0⟩

def join (a b : Part) : Part :=
  ⟨b.dir, Nat.add a.sub b.sub, Nat.add a.add b.add,
    Nat.lor (Nat.shiftLeft a.low b.sub) b.low,
    Nat.lor a.high (Nat.shiftLeft b.high a.add), Nat.add a.num b.num⟩

def normArg {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (Nat.add k 1)

def piece : Nat → Bool → Nat → Part
  | 0,u,m => unitP u (Nat.beq (Nat.mod m 2) 1)
  | d+1,u,m =>
    let k := Nat.shiftLeft 1 d
    let a := normArg (Nat.land m (ones k)) (piece d u)
    let b := bif a.dir then normArg (Nat.shiftRight m k) (piece d true) else normArg (Nat.shiftRight m k) (piece d false)
    join a b

lemma stripe_odd {d : ℕ} (hd : Odd d) (z i : ℕ) :
    d ∣ z + (d+1)/2 + i ↔ d ∣ 2*(z+i)+1 := by
  have hc := Nat.coprime_two_right.mpr hd
  have he : 2 * (z + (d+1)/2 + i) = d + (2*(z+i)+1) := by
    rcases hd with ⟨k,hk⟩
    omega
  rw [Nat.dvd_add_iff_right (n := 2*(z+i)+1) (dvd_refl d), ← he]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,hc.dvd_of_dvd_mul_left⟩

lemma shift1 (k i : ℕ) : (1 <<< k : ℕ).testBit i = true ↔ k = i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

lemma cross_bit {d b z i : ℕ} (hd : Odd d) (hi : i < b) :
    (cross b z d).testBit i = true ↔ d ∣ 2*(z+i)+1 ∧ d ≠ 2*(z+i)+1 := by
  obtain ⟨k,hk⟩ := hd
  have hs : (stripe 1 b d z).testBit i = true ↔ d ∣ 2*(z+i)+1 := by
    simpa only [one_mul] using (stripe_bit (w:=1) (by decide) (show 0<d by omega) hi z).trans
      (stripe_odd (show Odd d from ⟨k,hk⟩) z i)
  change (bif Nat.ble z (d/2) then stripe 1 b d z ^^^ (1 <<< (d/2-z))
    else stripe 1 b d z).testBit i = true ↔ _
  cases e : Nat.ble z (d/2) with
  | false =>
    have h : ¬ z ≤ d/2 := by rw [← Nat.ble_eq,e]; decide
    simpa [show d ≠ 2*(z+i)+1 by omega] using hs
  | true =>
    have h := Nat.ble_eq ▸ e
    simp only [cond_true,Nat.testBit_xor]
    by_cases he : d = 2*(z+i)+1
    · have hv := hs.mpr (he ▸ dvd_refl d)
      rw [hv,(shift1 _ _).mpr (by omega)]
      simp [he]
    · have hx : (1 <<< (d/2-z) : ℕ).testBit i = false :=
        Bool.eq_false_iff.mpr (fun h' => he (by have := (shift1 _ _).mp h'; omega))
      rw [hx]
      simpa [he] using hs

lemma filter_prime {d : ℕ} (hd : d.Prime) : filterD d = true := by
  change (bif Nat.ble d 61 then true else Nat.beq (Nat.gcd d _) 1) = true
  by_cases h : d ≤ 61
  · rw [← Nat.ble_eq] at h
    rw [h];rfl
  have he : Nat.ble d 61 = false := Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e))
  rw [he,cond_false,Nat.beq_eq]
  have eq : Nat.factorial 61 = 507580213877224798800856812176625227226004528988036003099405939480985600000000000000 := by decide +kernel
  rw [← eq]
  exact hd.coprime_factorial_of_lt (by omega)

lemma comps_bit {b z i : ℕ} (hi : i < b) (k : ℕ) :
    (composites b z k).testBit i = true ↔
      ∃ j < k, filterD (j+j+3) = true ∧ j+j+3 ∣ 2*(z+i)+1 ∧ j+j+3 ≠ 2*(z+i)+1 := by
  induction k with
  | zero => simp [composites]
  | succ k ih =>
    rw [composites, Nat.exists_lt_succ_right]
    change (bif filterD (k+k+3) then composites b z k ||| cross b z (k+k+3)
            else composites b z k).testBit i = true ↔ _
    cases h : filterD (k+k+3) with
    | false => simp [ih]
    | true =>
      have ho : Odd (k+k+3) := ⟨k+1,by omega⟩
      simp [Nat.testBit_or,cross_bit ho hi,ih]

lemma primes_bit {b z i : ℕ} (hi : i < b) (hz : 1 ≤ z)
    (hm : 2*(z+i)+1 < 16777216) :
    (primes b z).testBit i = true ↔ (2*(z+i)+1).Prime := by
  have hone : (ones b).testBit i = true := by
    rw [ones_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  change (ones b ^^^ (ones b &&& composites b z 2047)).testBit i = true ↔ _
  rw [Nat.testBit_xor,Nat.testBit_and,hone]
  suffices h : ¬(composites b z 2047).testBit i = true ↔ (2*(z+i)+1).Prime by
    simpa using h
  rw [comps_bit hi]
  constructor
  · intro clean
    by_contra hn
    let m := 2*(z+i)+1
    have hp := Nat.minFac_prime (show m ≠ 1 by unfold m;omega)
    have hd := Nat.minFac_dvd m
    have ht : m.minFac < m :=
      (Nat.not_prime_iff_minFac_lt (show 2 ≤ m by unfold m;omega)).mp hn
    have hq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hn
    have hlt : m.minFac < 4096 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      change m < 16777216 at hm
      omega
    have hne : m.minFac ≠ 2 := by
      intro he
      rw [he] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      unfold m at this
      omega
    have ho := (hp.eq_two_or_odd).resolve_left hne
    have := hp.two_le
    have he : (m.minFac/2-1) + (m.minFac/2-1) + 3 = m.minFac := by omega
    apply clean
    refine ⟨m.minFac/2-1, by omega, ?_⟩
    rw [he]
    exact ⟨filter_prime hp,hd,ne_of_lt ht⟩
  · rintro hp ⟨j,_,_,hjd,hne⟩
    exact hne ((Nat.dvd_prime hp).mp hjd |>.resolve_left (by omega))

/- The direct simulator and the block simulator share the same state. -/
structure State where
  x : ℕ
  n : ℕ
  bits : ℕ

def bad : State := ⟨0,0,0⟩

def q (z : Nat) := Nat.add (Nat.add z z) 1

def flag (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

def nextVal (p x b : Nat) : Nat :=
  bif Nat.ble (Nat.add p 1) x && !(flag b (Nat.sub x p)) then Nat.sub x p
  else bif flag b (Nat.add x p) then 0 else Nat.add x p

def store (s : State) (y : Nat) : State :=
  ⟨y,Nat.add s.n 1,Nat.lor s.bits (Nat.shiftLeft 1 y)⟩

def tick (z : Nat) (s : State) : State :=
  bif Nat.beq s.bits 0 then bad else store s (nextVal (q z) s.x s.bits)

def slow : Nat → Nat → Nat → State → State
  | 0,_,_,s => s
  | t+1,z,m,s =>
    let r := bif Nat.beq (Nat.mod m 2) 1 then tick z s else s
    slow t (Nat.add z 1) (Nat.shiftRight m 1) r

def pick (u : Bool) (l h : Nat) := bif u then l else h

def visits (a : Part) (f h : Nat) :=
  Nat.lor (Nat.shiftLeft a.low f) (Nat.shiftLeft a.high h)

def combine (s : State) (a : Part) (l h : Nat) : State :=
  let f := Nat.sub l a.sub
  let w := visits a f h
  bif Nat.ble 1 f && Nat.beq (Nat.land s.bits w) 0 then
    ⟨pick a.dir f (Nat.add h a.add), Nat.add s.n a.num, Nat.lor s.bits w⟩
  else bad

def fast (d z m : Nat) (s : State) : State :=
  let p := q z
  bif Nat.beq s.bits 0 then bad
  else bif Nat.ble s.x p then combine s (piece d true m) s.x (Nat.add s.x p)
  else bif Nat.ble (Nat.sub s.x p) p then combine s (piece d false m) (Nat.sub s.x p) s.x
  else bad

inductive Op where
  | burst (d : ℕ)
  | plain (t : ℕ)

def width : Op → Nat
  | .burst d => Nat.shiftLeft 1 d
  | .plain t => t

def size : List Op → Nat
  | [] => 0
  | c::cs => Nat.add (width c) (size cs)

def execOp (z m : Nat) (s : State) : Op → State
  | .burst d => fast d z (Nat.land m (ones (Nat.shiftLeft 1 d))) s
  | .plain t => slow t z m s

def runOps : List Op → Nat → Nat → State → State
  | [],_,_,s => s
  | c::cs,z,m,s => runOps cs (Nat.add z (width c)) (Nat.shiftRight m (width c)) (execOp z m s c)

def process (z x n y k : Nat) (cs : List Op) (v : Nat) : Nat :=
  let s := runOps cs z (primes (size cs) z) ⟨x,n,v⟩
  bif Nat.beq s.x y && Nat.beq s.n k then s.bits else 0

/- Correctness of a single step and of sequential scans. -/
lemma q_eq (z : ℕ) : q z = 2*z + 1 := by change z+z+1 = _;omega

lemma flag_iff (m i : ℕ) : flag m i = true ↔ m.testBit i = true := by
  change Nat.beq ((m >>> i) % 2) 1 = true ↔ _
  rw [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

lemma parity_eq (m : ℕ) : Nat.beq (Nat.mod m 2) 1 = m.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,Nat.testBit_zero,decide_eq_true_eq];rfl

def Exact (z : ℕ) (s : State) : Prop :=
  s.n = Nat.count Nat.Prime (q z) ∧
  ∃ f : Finset ℕ, (step^[s.n]) (1,{1},0) = (s.x,f,s.n) ∧
    ∀ i, s.bits.testBit i = true ↔ i ∈ f

def OK (z : ℕ) (s : State) : Prop := s.bits ≠ 0 → Exact z s

lemma bad_ok (z : ℕ) : OK z bad := fun h => (h rfl).elim

lemma count_next {z : ℕ} (hz : 0 < z) :
    Nat.count Nat.Prime (q (z+1)) =
      Nat.count Nat.Prime (q z) + if (q z).Prime then 1 else 0 := by
  have he : q (z+1) = q z + 1 + 1 := by simp only [q_eq]; omega
  have hn : ¬ (q z + 1).Prime := by
    intro h
    have := h.eq_two_or_odd
    rw [q_eq] at this
    omega
  rw [he, Nat.count_succ, if_neg hn, Nat.add_zero,Nat.count_succ]

lemma same {z : ℕ} {s : State} (hz : 0 < z) (hn : ¬(q z).Prime)
    (hs : Exact z s) : Exact (z+1) s := by
  exact ⟨by rw [count_next hz,if_neg hn, Nat.add_zero];exact hs.1, hs.2⟩

lemma next_eq (p x b : ℕ) :
    nextVal p x b = if x > p ∧ b.testBit (x-p) ≠ true then x-p
      else if b.testBit (x+p) = true then 0 else x+p := by
  have eg : (Nat.ble (p+1) x && !flag b (x-p)) = true ↔
      x > p ∧ b.testBit (x-p) ≠ true := by
    simp only [Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true',Nat.succ_le_iff]
    rw [Bool.eq_false_iff, ne_eq, flag_iff]
  change (bif Nat.ble (p+1) x && !flag b (x-p) then x-p
    else bif flag b (x+p) then 0 else x+p) = _
  simp only [Bool.cond_eq_ite, eg, flag_iff]

lemma moved {z : ℕ} {s : State} (hz : 0 < z) (hp : (q z).Prime)
    (hs : Exact z s) : Exact (z+1) (store s (nextVal (q z) s.x s.bits)) := by
  rcases hs with ⟨hn,f,hf,hb⟩
  let y := nextVal (q z) s.x s.bits
  have pp : p s.n = q z := by rw [p,hn,Nat.nth_count hp]
  refine ⟨?_,insert y f,?_,?_⟩
  · change s.n + 1 = _
    rw [count_next hz,if_pos hp,hn]
  · change (step^[s.n+1]) (1,{1},0) = (y, insert y f, s.n+1)
    rw [Function.iterate_succ_apply',hf]
    simp only [step,pp,y,next_eq,ne_eq,hb]
    split
    · rfl
    · split
      · rfl
      · rename_i h
        rw [if_pos (not_not.mp h)]
  · intro i
    change (s.bits ||| (1 <<< y)).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,shift1,hb,Finset.mem_insert,eq_comm (a:=y),or_comm]

lemma tick_ok {z : ℕ} {s : State} (hz : 0 < z) (hp : (q z).Prime)
    (hs : OK z s) : OK (z+1) (tick z s) := by
  unfold tick
  cases h : Nat.beq s.bits 0 with
  | true => exact bad_ok _
  | false =>
    have hv : s.bits ≠ 0 := fun e => by rw [e] at h;contradiction
    exact fun _ => moved hz hp (hs hv)

def Slice (z t m : ℕ) : Prop :=
  ∀ i, i < t → (m.testBit i = true ↔ (q (z+i)).Prime)

lemma Slice.drop {z t m : ℕ} (hs : Slice z t m) (k b : ℕ) (hk : k+b ≤ t) :
    Slice (z+k) b (m >>> k) := by
  intro i hi
  rw [Nat.testBit_shiftRight,add_assoc]
  exact hs _ (by omega)

lemma Slice.restrict {z t m : ℕ} (hs : Slice z t m) (k : ℕ) (hk : k ≤ t) :
    Slice z k (m &&& ones k) := by
  intro i hi
  rw [Nat.testBit_and,ones_eq,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true]
  exact hs _ (by omega)

lemma slow_ok {t z m : ℕ} {s : State} (hz : 0 < z) (hm : Slice z t m)
    (hs : OK z s) : OK (z+t) (slow t z m s) := by
  induction t generalizing z m s with
  | zero => exact hs
  | succ t ih =>
    rw [slow, show z+(t+1) = z+1+t by omega, parity_eq]
    apply ih (by omega) (hm.drop 1 t (by omega))
    have he := hm 0 (by omega)
    rw [Nat.add_zero] at he
    cases hc : m.testBit 0 with
    | true => exact tick_ok hz (he.mp hc) hs
    | false =>
      have hn : ¬(q z).Prime := fun hp => by rw [he.mpr hp] at hc; contradiction
      exact fun h => same hz hn (hs h)

/- A prime scan splits an expanding interval into two monotone paths.
The inactive endpoint is already inside, and the active one can be emitted.
A chunk never emits inside its initial interval, and all its emissions are
inside its final interval. Thus successive chunks cannot repeat a value. -/

def Inside (u : Bool) (l h i : ℕ) : Prop :=
  (l < i ∨ l = i ∧ u = true) ∧ (i < h ∨ i = h ∧ u = false)

def Apart (v w : ℕ) : Prop :=
  ∀ i, v.testBit i = true → w.testBit i = true → False

structure Law (z t : ℕ) (u : Bool) (a : Part) : Prop where
  length : a.sub+a.add = 2*t
  sound : ∀ (f h : ℕ), 0 < f → f+a.sub ≤ q z → h = f+a.sub+q z →
    (∀ i, Inside u (f+a.sub) h i → Inside a.dir f (h+a.add) i) ∧
    (∀ i, (visits a f h).testBit i = true →
      Inside a.dir f (h+a.add) i ∧ ¬Inside u (f+a.sub) h i) ∧
    (∀ n v, Exact z ⟨pick u (f+a.sub) h,n,v⟩ → Apart v (visits a f h) →
      Exact (z+t) ⟨pick a.dir f (h+a.add), n+a.num, v ||| visits a f h⟩)

lemma visit_join (a b : Part) (f h : ℕ) :
    visits (join a b) f h = visits a (f+b.sub) h ||| visits b f (h+a.add) := by
  change (((a.low <<< b.sub) ||| b.low) <<< f) ||| ((a.high ||| (b.high <<< a.add)) <<< h)
      = ((a.low <<< (f+b.sub)) ||| (a.high <<< h)) ||| ((b.low <<< f) ||| (b.high <<< (h+a.add)))
  rw [Nat.shiftLeft_or_distrib,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, add_comm b.sub f, add_comm a.add h]
  ac_rfl

lemma law_join {z t k : ℕ} {u : Bool} {a b : Part}
    (ha : Law z t u a) (hb : Law (z+t) k a.dir b) :
    Law z (t+k) u (join a b) := by
  have haL := ha.length
  have hbL := hb.length
  constructor
  · change a.sub+b.sub+(a.add+b.add) = 2*(t+k)
    omega
  intro f h hf hq hh
  change f+(a.sub+b.sub) ≤ q z at hq
  change h = f+(a.sub+b.sub)+q z at hh
  have hqt : q (z+t) = q z + 2*t := by rw [q_eq,q_eq];omega
  obtain ⟨aw,ai,ax⟩ := ha.sound (f+b.sub) h (by omega) (by omega) (by omega)
  obtain ⟨bw,bi,bx⟩ := hb.sound f (h+a.add) hf (by omega) (by omega)
  change (∀ i, Inside u (f+(a.sub+b.sub)) h i → Inside b.dir f (h+(a.add+b.add)) i) ∧
    (∀ i, (visits (join a b) f h).testBit i = true →
      Inside b.dir f (h+(a.add+b.add)) i ∧ ¬Inside u (f+(a.sub+b.sub)) h i) ∧
    (∀ n v, Exact z ⟨pick u (f+(a.sub+b.sub)) h,n,v⟩ → Apart v (visits (join a b) f h) →
      Exact (z+(t+k)) ⟨pick b.dir f (h+(a.add+b.add)), n+(a.num+b.num), v ||| visits (join a b) f h⟩)
  rw [visit_join,show f+(a.sub+b.sub) = f+b.sub+a.sub by omega, ← add_assoc h,
    ← add_assoc z]
  refine ⟨fun i h' => bw i (aw i h'),?_,?_⟩
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact ⟨bw i (ai i hi).1,(ai i hi).2⟩
    · exact ⟨(bi i hi).1,fun h' => (bi i hi).2 (aw i h')⟩
  · intro n v hs hv
    rw [← add_assoc n, ← Nat.or_assoc]
    apply bx
    · apply ax n v hs
      intro i hv' hi
      exact hv i hv' (by rw [Nat.testBit_or,Bool.or_eq_true]; exact Or.inl hi)
    · intro i hv' hi
      rw [Nat.testBit_or,Bool.or_eq_true] at hv'
      rcases hv' with hv' | hv'
      · exact hv i hv' (by rw [Nat.testBit_or,Bool.or_eq_true];exact Or.inr hi)
      · exact (bi i hi).2 (ai i hv').1

/- Each slot preserves the interval invariant in either direction. -/
lemma law_unit {z : ℕ} (hz : 0 < z) (u e : Bool)
    (hp : e = true ↔ (q z).Prime) : Law z 1 u (unitP u e) := by
  have qp : 0 < q z := by rw [q_eq];omega
  cases u <;> cases e
  · have hn : ¬ (q z).Prime := fun h => Bool.false_ne_true (hp.mpr h)
    constructor
    · rfl
    intro f h hf hq hh
    change f+2 ≤ q z at hq
    change h = f+2+q z at hh
    have hv : visits (unitP false false) f h = 0 := by
      change (0 <<< f : ℕ) ||| (0 <<< h) = 0
      simp
    simp only [hv,Nat.or_zero]
    refine ⟨?_,by simp,?_⟩
    · change ∀ i, Inside false (f+2) h i → Inside false f (h+0) i
      simp [Inside];intros;omega
    · intro n v hs _
      exact same hz hn hs
  · have pr := hp.mp rfl
    constructor
    · rfl
    intro f h hf hq hh
    change f+0 ≤ q z at hq
    change h = f+0+q z at hh
    have hv : visits (unitP false true) f h = 1 <<< f := by
      change (1 <<< f : ℕ) ||| (0 <<< h) = _
      simp
    rw [hv]
    refine ⟨?_,?_,?_⟩
    · change ∀ i, Inside false (f+0) h i → Inside true f (h+2) i
      simp [Inside];intros;omega
    · change ∀ i, (1 <<< f : ℕ).testBit i = true →
        Inside true f (h+2) i ∧ ¬Inside false (f+0) h i
      intro i hi
      rw [← (shift1 _ _).mp hi]
      simp [Inside];omega
    · intro n v hs hc
      change Exact z ⟨h,n,v⟩ at hs
      have hn : v.testBit f ≠ true := fun he => hc _ he ((shift1 _ _).mpr rfl)
      have hy : nextVal (q z) h v = f := by
        rw [next_eq, show h-q z = f by omega, if_pos ⟨by omega,hn⟩]
      have hy' := moved hz pr hs
      change Exact (z+1) (store ⟨h,n,v⟩ (nextVal (q z) h v)) at hy'
      rw [hy] at hy'
      exact hy'
  · have hn : ¬ (q z).Prime := fun h => Bool.false_ne_true (hp.mpr h)
    constructor
    · rfl
    intro f h hf hq hh
    have hv : visits (unitP true false) f h = 0 := by
      change (0 <<< f : ℕ) ||| (0 <<< h) = 0
      simp
    simp only [hv,Nat.or_zero]
    refine ⟨?_,by simp,?_⟩
    · change ∀ i, Inside true (f+0) h i → Inside true f (h+2) i
      simp [Inside];intros;omega
    · intro n v hs _
      exact same hz hn hs
  · have pr := hp.mp rfl
    constructor
    · rfl
    intro f h hf hq hh
    change f+2 ≤ q z at hq
    change h = f+2+q z at hh
    have hv : visits (unitP true true) f h = 1 <<< h := by
      change (0 <<< f : ℕ) ||| (1 <<< h) = _
      simp
    rw [hv]
    refine ⟨?_,?_,?_⟩
    · change ∀ i, Inside true (f+2) h i → Inside false f (h+0) i
      simp [Inside];intros;omega
    · change ∀ i, (1 <<< h : ℕ).testBit i = true →
        Inside false f (h+0) i ∧ ¬Inside true (f+2) h i
      intro i hi
      rw [← (shift1 _ _).mp hi]
      simp [Inside];omega
    · intro n v hs hc
      change Exact z ⟨f+2,n,v⟩ at hs
      have hn : v.testBit h ≠ true := fun he => hc _ he ((shift1 _ _).mpr rfl)
      have hy : nextVal (q z) (f+2) v = h := by
        rw [next_eq, if_neg (fun e => (not_lt.mpr hq) e.1), ← hh, if_neg hn]
      have hy' := moved hz pr hs
      change Exact (z+1) (store ⟨f+2,n,v⟩ (nextVal (q z) (f+2) v)) at hy'
      rw [hy] at hy'
      exact hy'

/- Correctness of the binary scan and of a sequence of instructions. -/
lemma normArg_eq {α : Type} (n : Nat) (f : Nat → α) : normArg n f = f n := by
  cases n <;> rfl

lemma piece_succ (d m : ℕ) (u : Bool) :
    piece (d+1) u m =
      let a := piece d u (m &&& ones (2^d))
      join a (piece d a.dir (m >>> (2^d))) := by
  rw [piece]
  have hk : Nat.shiftLeft 1 d = 2^d := by change 1 <<< d = _;rw [Nat.shiftLeft_eq,one_mul]
  simp only [hk,normArg_eq]
  cases h : (piece d u (m &&& ones (2^d))).dir <;> rfl

lemma piece_law {d z m : ℕ} (hz : 0 < z) (hm : Slice z (2^d) m) (u : Bool) :
    Law z (2^d) u (piece d u m) := by
  induction d generalizing z m u with
  | zero =>
    have he := hm 0 (by decide)
    rw [piece,parity_eq]
    exact law_unit hz u _ he
  | succ d ih =>
    rw [piece_succ, pow_succ, mul_two]
    rw [pow_succ,mul_two] at hm
    exact law_join (ih hz (hm.restrict _ (Nat.le_add_right _ _)) u)
      (ih (Nat.add_pos_left hz _) (hm.drop (2^d) (2^d) le_rfl) _)

lemma apart_zero {v w : ℕ} (h : v &&& w = 0) : Apart v w := by
  intro i hv hw
  have := congrArg (fun t : ℕ => t.testBit i) h
  simp [Nat.testBit_and,hv,hw] at this

lemma combine_ok {z t l h : ℕ} {a : Part} {u : Bool} {s : State}
    (ha : Law z t u a) (hl : l ≤ q z) (hh : h = l+q z)
    (hx : s.x = pick u l h) (hs : Exact z s) :
    OK (z+t) (combine s a l h) := by
  let f := l - a.sub
  let w := visits a f h
  change OK (z+t) (bif Nat.ble 1 f && Nat.beq (s.bits &&& w) 0
    then ⟨pick a.dir f (h+a.add),s.n+a.num,s.bits ||| w⟩ else bad)
  cases e : Nat.ble 1 f && Nat.beq (s.bits &&& w) 0 with
  | false => exact bad_ok _
  | true =>
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at e
    have he : f + a.sub = l := by unfold f at *; omega
    obtain ⟨_,_,ht⟩ := ha.sound f h e.1 (by omega) (by omega)
    intro _
    refine ht s.n s.bits ?_ (apart_zero e.2)
    rw [he, ← hx]
    exact hs

lemma fast_ok {d z m : ℕ} {s : State} (hz : 0 < z) (hm : Slice z (2^d) m)
    (hs : OK z s) : OK (z+2^d) (fast d z m s) := by
  simp only [fast]
  cases e : Nat.beq s.bits 0 with
  | true => exact bad_ok _
  | false =>
    have he := hs (fun h => by rw [h] at e;contradiction)
    cases h : Nat.ble s.x (q z) with
    | true =>
      exact combine_ok (piece_law hz hm true) (Nat.ble_eq.mp h) rfl rfl he
    | false =>
      have hg : ¬s.x ≤ q z := fun e => by rw [Nat.ble_eq.mpr e] at h; contradiction
      cases k : Nat.ble (Nat.sub s.x (q z)) (q z) with
      | false => exact bad_ok _
      | true =>
        exact combine_ok (l:=s.x-q z) (h:=s.x) (piece_law hz hm false)
          (Nat.ble_eq.mp k) (by omega) rfl he

lemma exec_ok {c : Op} {z m : ℕ} {s : State} (hz : 0 < z)
    (hm : Slice z (width c) m) (hs : OK z s) :
    OK (z+width c) (execOp z m s c) := by
  cases c with
  | plain t => exact slow_ok hz hm hs
  | burst d =>
    have h : width (.burst d) = 2^d := by
      change 1 <<< d = _
      rw [Nat.shiftLeft_eq,one_mul]
    rw [h] at hm ⊢
    change OK _ (fast d z (m &&& ones (width (.burst d))) s)
    rw [h]
    exact fast_ok hz (hm.restrict _ le_rfl) hs

lemma run_ok {cs : List Op} {z m : ℕ} {s : State} (hz : 0 < z)
    (hm : Slice z (size cs) m) (hs : OK z s) :
    OK (z+size cs) (runOps cs z m s) := by
  induction cs generalizing z m s with
  | nil => exact hs
  | cons c cs ih =>
    change Slice z (width c + size cs) m at hm
    have h1 : Slice z (width c) m := fun i hi => hm i (by omega)
    rw [show z+size (c::cs) = z+width c+size cs by
      change z+(width c+size cs) = _;omega, runOps]
    exact ih (by omega) (hm.drop _ _ le_rfl) (exec_ok hz h1 hs)

lemma frame {z e x n y k v w : ℕ} {cs : List Op}
    (hs : OK z ⟨x,n,v⟩) (hw : w = process z x n y k cs v)
    (he : e = z + size cs) (hz : 0 < z) (hu : e ≤ 8388608) :
    OK e ⟨y,k,w⟩ := by
  have hm : Slice z (size cs) (primes (size cs) z) := by
    intro i hi
    rw [q_eq]
    exact primes_bit hi hz (by omega)
  let s := runOps cs z (primes (size cs) z) ⟨x,n,v⟩
  have h : OK e s := he.symm ▸ run_ok hz hm hs
  change w = (bif Nat.beq s.x y && Nat.beq s.n k then s.bits else 0) at hw
  cases g : Nat.beq s.x y && Nat.beq s.n k with
  | false =>
    rw [g] at hw
    exact fun hne => (hne hw).elim
  | true =>
    rw [g] at hw
    rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at g
    rw [← g.1, ← g.2, hw]
    exact h

lemma start_ok : OK 1 ⟨3,1,10⟩ := by
  intro _
  refine ⟨?_,{3,1},?_,?_⟩
  · change 1 = Nat.count Nat.Prime 3
    decide +kernel
  · have hc : Nat.count Nat.Prime 2 = 0 := by decide +kernel
    have hp : p 0 = 2 := by rw [p,←hc,Nat.nth_count Nat.prime_two]
    change step (1,{1},0) = (3,{3,1},1)
    simp [step,hp]
  · intro i
    change (10:ℕ).testBit i = true ↔ _
    rw [show (10 : ℕ) = (1 <<< 3) ||| (1 <<< 1) by decide,
      Nat.testBit_or,Bool.or_eq_true,shift1,shift1]
    simp [eq_comm]

noncomputable def path (j : ℕ) := (step^[j]) (1,{1},0)

lemma path_succ (j : ℕ) : path (j+1) = step (path j) :=
  Function.iterate_succ_apply' _ _ _

lemma grows (s : ℕ × Finset ℕ × ℕ) :
    s.2.1 ⊆ (step s).2.1 ∧ (step s).1 ∈ (step s).2.1 := by
  simp only [step]
  split
  · exact ⟨Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  · split <;> exact ⟨Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩

lemma covered {j n : ℕ} (hle : j ≤ n) : (path j).1 ∈ (path n).2.1 := by
  induction n, hle using Nat.le_induction with
  | base =>
    cases j with
    | zero => change (1:ℕ) ∈ ({1} : Finset ℕ); simp
    | succ j => rw [path_succ];exact (grows _).2
  | succ n _ ih => rw [path_succ]; exact (grows _).1 ih

lemma exclude {s : State} {z b : ℕ} (hs : Exact z s)
    (hv : s.bits &&& b = 0) (hl : ∀ m ∈ listed, b.testBit m = true)
    (m : ℕ) (hm : m ∈ listed) (k : ℕ) (hk : k ≤ s.n + 1) : cald k ≠ m := by
  obtain ⟨_,f,hf,hb⟩ := hs
  have hmem := covered (show k-1 ≤ s.n by omega)
  unfold path at hmem
  rw [hf] at hmem
  change cald k ∈ f at hmem
  rintro rfl
  exact apart_zero hv _ ((hb _).mpr hmem) (hl _ hm)

/- Kernel checkpoints. Normalizing the right side saves the resulting
mask as a numeral, keeping the memory cost local to each computation. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask0 : {w : ℕ // w = process 1 3 1 2603 511
    [.burst 0, .plain 1, .burst 2, .plain 2, .burst 0, .plain 2, .plain 3, .plain 1, .burst 4, .burst 2, .burst 0, .plain 3, .plain 2, .burst 3, .burst 0, .plain 1, .plain 2, .plain 1, .plain 2, .burst 3, .burst 2, .burst 0, .plain 5, .plain 1, .plain 3, .burst 7, .burst 3, .burst 0, .plain 1, .plain 3, .plain 2, .plain 3, .plain 4, .burst 1, .burst 0, .plain 2, .plain 6, .burst 4, .burst 3, .burst 2, .burst 1, .burst 0, .plain 3, .plain 5, .burst 2, .burst 1, .plain 1, .plain 3, .plain 5, .plain 3, .plain 3, .plain 1, .burst 2, .burst 1, .plain 2, .plain 1, .burst 2, .burst 1, .plain 5, .plain 1, .burst 7, .burst 5, .burst 4, .burst 0, .plain 6, .plain 2, .plain 3, .plain 1, .plain 5, .plain 1, .plain 3, .plain 5, .plain 1, .plain 5, .plain 1, .plain 3, .plain 9, .plain 2, .plain 1, .plain 2, .plain 3, .plain 3, .burst 5, .burst 3, .burst 2, .burst 1, .plain 6, .plain 2, .burst 9, .burst 6, .burst 4, .burst 3, .burst 1, .burst 0, .plain 7, .plain 2, .burst 5, .burst 4, .burst 1, .burst 0, .plain 3, .plain 1, .plain 3, .plain 11, .burst 3, .burst 2, .burst 1, .burst 0, .plain 4, .plain 2, .burst 7, .burst 2, .burst 0, .plain 5, .plain 3, .burst 2, .burst 1, .burst 0, .plain 5, .plain 6, .burst 2, .burst 1, .burst 0, .plain 2, .plain 3, .burst 8, .burst 6, .burst 5] 10} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask1 : {w : ℕ // w = process 1834 2603 511 149199 6585
    [.burst 3, .burst 2, .burst 1, .burst 0, .plain 2, .plain 4, .burst 2, .burst 0, .plain 4, .plain 3, .burst 9, .burst 8, .burst 5, .burst 3, .burst 0, .plain 15, .plain 3, .plain 3, .plain 3, .plain 4, .plain 3, .burst 1, .burst 0, .plain 6, .plain 3, .burst 1, .plain 1, .plain 3, .burst 10, .burst 9, .burst 8, .burst 6, .burst 3, .burst 1, .plain 3, .plain 6, .plain 2, .plain 3, .plain 6, .plain 3, .burst 4, .burst 3, .burst 1, .burst 0, .plain 1, .plain 5, .burst 10, .burst 4, .burst 2, .burst 0, .plain 5, .plain 3, .burst 11, .burst 9, .burst 7, .burst 6, .burst 4, .burst 3, .burst 2, .burst 1, .plain 8, .plain 1, .plain 3, .plain 3, .burst 4, .burst 3, .plain 3, .plain 3, .burst 4, .burst 3, .burst 1, .burst 0, .plain 5, .plain 3, .burst 4, .burst 1, .plain 4, .plain 8, .plain 3, .plain 1, .burst 5, .burst 0, .plain 17, .plain 1, .burst 4, .burst 0, .plain 3, .plain 4, .burst 2, .burst 0, .plain 4, .plain 9, .burst 11, .burst 10, .burst 8, .burst 7, .burst 6, .burst 5, .burst 4, .burst 3, .burst 1, .plain 7, .plain 2, .burst 12, .burst 9, .burst 3, .burst 2, .burst 1, .burst 0, .plain 6, .plain 1, .burst 3, .plain 1, .plain 11, .burst 13, .burst 11, .burst 10, .burst 8, .burst 7, .burst 0, .plain 7, .plain 5, .burst 12, .burst 8, .burst 4, .burst 3, .burst 0, .plain 1] mask0.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask2 : {w : ℕ // w = process 32965 149199 6585 494749 41133
    [.plain 11, .plain 3, .plain 3, .burst 3, .burst 1, .plain 5, .plain 18, .burst 4, .burst 1, .burst 0, .plain 2, .plain 6, .plain 3, .plain 7, .plain 2, .plain 1, .burst 4, .burst 3, .burst 2, .burst 1, .plain 2, .plain 3, .burst 14, .burst 13, .burst 10, .burst 9, .burst 8, .burst 6, .burst 5, .burst 3, .burst 2, .plain 14, .plain 7, .burst 12, .burst 10, .burst 9, .burst 8, .burst 7, .burst 2, .plain 4, .plain 5, .plain 9, .plain 1, .plain 8, .plain 13, .burst 1, .plain 3, .plain 4, .burst 16, .burst 10, .burst 4, .burst 3, .burst 2, .plain 20, .plain 1, .burst 5, .burst 4, .burst 1, .burst 0, .plain 3, .plain 3, .plain 8, .plain 19, .burst 4, .burst 3, .burst 2, .burst 1, .plain 3, .plain 3, .burst 16, .burst 15, .burst 14, .burst 8, .burst 4, .burst 2, .burst 0, .plain 7, .plain 3, .plain 2, .plain 4, .burst 1, .burst 0, .plain 3, .plain 3] mask1.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask3 : {w : ℕ // w = process 247375 494749 41133 957553 75441
    [.burst 17, .burst 16, .burst 15, .burst 10, .burst 9, .burst 8, .burst 5, .burst 4, .burst 2, .burst 1, .plain 9, .plain 5, .burst 3, .burst 2, .burst 0, .plain 8, .plain 13, .plain 14, .plain 7, .burst 5, .burst 3, .burst 0, .plain 3, .plain 6, .plain 1, .plain 33, .burst 3, .burst 2, .burst 1, .burst 0, .plain 9, .plain 3] mask2.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask4 : {w : ℕ // w = process 478777 957553 75441 696093 112877
    [.burst 18] mask3.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask5 : {w : ℕ // w = process 740921 696093 112877 1888169 141209
    [.burst 17, .burst 16, .burst 12, .burst 11, .burst 8, .burst 7, .burst 2, .plain 1, .plain 3, .burst 3, .burst 1, .burst 0, .plain 3, .plain 6] mask4.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask6 : {w : ℕ // w = process 944085 1888169 141209 4038676 177124
    [.burst 18] mask5.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask7 : {w : ℕ // w = process 1206229 4038676 177124 1364219 212575
    [.burst 18] mask6.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask8 : {w : ℕ // w = process 1468373 1364219 212575 1103175 247621
    [.burst 18] mask7.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask9 : {w : ℕ // w = process 1730517 1103175 247621 4710926 266966
    [.burst 17, .burst 13, .burst 12, .burst 11, .burst 9, .burst 8, .burst 5, .burst 4, .burst 1, .burst 0, .plain 3, .plain 15, .plain 14, .plain 1, .plain 3, .plain 5, .burst 5] mask8.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask10 : {w : ℕ // w = process 1876817 4710926 266966 3753653 266969
    [.burst 2, .burst 0, .plain 2, .plain 3] mask9.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask11 : {w : ℕ // w = process 1876827 3753653 266969 7768244 301400
    [.burst 18] mask10.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask12 : {w : ℕ // w = process 2138971 7768244 301400 3227093 335585
    [.burst 18] mask11.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask13 : {w : ℕ // w = process 2401115 3227093 335585 8291394 369612
    [.burst 18] mask12.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask14 : {w : ℕ // w = process 2663259 8291394 369612 2704997 403251
    [.burst 18] mask13.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask15 : {w : ℕ // w = process 2925403 2704997 403251 8818084 436840
    [.burst 18] mask14.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask16 : {w : ℕ // w = process 3187547 8818084 436840 9080988 470244
    [.burst 18] mask15.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask17 : {w : ℕ // w = process 3449691 9080988 470244 1921885 503455
    [.burst 18] mask16.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask18 : {w : ℕ // w = process 3711835 1921885 503455 1888031 507699
    [.burst 15, .burst 9, .burst 7, .burst 6, .burst 4, .burst 2, .plain 15, .plain 20, .burst 4, .burst 3, .burst 2, .burst 1] mask17.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask19 : {w : ℕ // w = process 3745392 1888031 507699 7490803 507701
    [.plain 7, .plain 3] mask18.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask20 : {w : ℕ // w = process 3745402 7490803 507701 15244676 540722
    [.burst 18] mask19.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask21 : {w : ℕ // w = process 4007546 15244676 540722 6965939 573621
    [.burst 18] mask20.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask22 : {w : ℕ // w = process 4269690 6965939 573621 6702935 606389
    [.burst 18] mask21.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask23 : {w : ℕ // w = process 4531834 6702935 606389 6441347 639109
    [.burst 18] mask22.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask24 : {w : ℕ // w = process 4793978 6441347 639109 16292128 671576
    [.burst 18] mask23.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask25 : {w : ℕ // w = process 5056122 16292128 671576 16552546 704044
    [.burst 18] mask24.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask26 : {w : ℕ // w = process 5318266 16552546 704044 16814020 736432
    [.burst 18] mask25.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask27 : {w : ℕ // w = process 5580410 16814020 736432 5393159 768705
    [.burst 18] mask26.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask28 : {w : ℕ // w = process 5842554 5393159 768705 17339388 800860
    [.burst 18] mask27.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask29 : {w : ℕ // w = process 6104698 17339388 800860 4867927 833019
    [.burst 18] mask28.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask30 : {w : ℕ // w = process 6366842 4867927 833019 4605145 864917
    [.burst 18] mask29.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask31 : {w : ℕ // w = process 6628986 4605145 864917 18125922 896840
    [.burst 18] mask30.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask32 : {w : ℕ // w = process 6891130 18125922 896840 4080151 928677
    [.burst 18] mask31.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask33 : {w : ℕ // w = process 7153274 4080151 928677 3817727 960523
    [.burst 18] mask32.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask34 : {w : ℕ // w = process 7415418 3817727 960523 33669975 968215
    [.burst 15, .burst 14, .burst 13, .burst 12, .burst 11, .burst 7, .burst 5, .burst 4, .burst 1, .burst 0, .plain 11] mask33.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask35 : {w : ℕ // w = process 7479096 33669975 968215 18712044 968250
    [.plain 1, .burst 4, .burst 0, .plain 6, .plain 1, .burst 8] mask34.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask36 : {w : ℕ // w = process 7479377 18712044 968250 33671295 968269
    [.burst 7, .burst 4, .burst 3, .burst 2, .burst 1, .plain 5] mask35.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask37 : {w : ℕ // w = process 7479540 33671295 968269 18712264 968280
    [.plain 21, .burst 6, .burst 4, .burst 3, .burst 2, .burst 1] mask36.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask38 : {w : ℕ // w = process 7479655 18712264 968280 18712540 968322
    [.plain 27, .plain 9, .burst 8, .burst 7, .burst 2, .burst 1] mask37.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask39 : {w : ℕ // w = process 7480081 18712540 968322 3752163 968347
    [.plain 3, .plain 2, .burst 7, .burst 6, .burst 4, .burst 2] mask38.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask40 : {w : ℕ // w = process 7480298 3752163 968347 3752019 968355
    [.burst 0, .plain 21, .plain 6, .burst 5, .burst 4, .burst 3] mask39.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask41 : {w : ℕ // w = process 7480382 3752019 968355 18712772 968360
    [.burst 2, .burst 0, .plain 8, .plain 15, .burst 2, .burst 1] mask40.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask42 : {w : ℕ // w = process 7480416 18712772 968360 33673763 968367
    [.plain 6, .plain 4, .burst 5, .burst 2, .burst 1, .plain 12] mask41.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask43 : {w : ℕ // w = process 7480476 33673763 968367 0 968372
    [.plain 13, .burst 6, .burst 4, .burst 1, .burst 0, .plain 7] mask42.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask44 : {w : ℕ // w = process 7480579 0 968372 14961217 968373
    [.plain 30] mask43.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask45 : {w : ℕ // w = process 7480609 14961217 968373 30182498 999972
    [.burst 18] mask44.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
def mask46 : {w : ℕ // w = process 7742753 30182498 999972 14696805 999999
    [.burst 7, .burst 5, .burst 4] mask45.val} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv_rhs => whnf

theorem end_nonzero : mask46.val ≠ 0 := by decide +kernel

/- Check the start, end and length of every interval. -/
lemma checked0 : OK 1834 ⟨2603,511,mask0.val⟩ :=
  frame start_ok mask0.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked1 : OK 32965 ⟨149199,6585,mask1.val⟩ :=
  frame checked0 mask1.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked2 : OK 247375 ⟨494749,41133,mask2.val⟩ :=
  frame checked1 mask2.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked3 : OK 478777 ⟨957553,75441,mask3.val⟩ :=
  frame checked2 mask3.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked4 : OK 740921 ⟨696093,112877,mask4.val⟩ :=
  frame checked3 mask4.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked5 : OK 944085 ⟨1888169,141209,mask5.val⟩ :=
  frame checked4 mask5.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked6 : OK 1206229 ⟨4038676,177124,mask6.val⟩ :=
  frame checked5 mask6.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked7 : OK 1468373 ⟨1364219,212575,mask7.val⟩ :=
  frame checked6 mask7.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked8 : OK 1730517 ⟨1103175,247621,mask8.val⟩ :=
  frame checked7 mask8.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked9 : OK 1876817 ⟨4710926,266966,mask9.val⟩ :=
  frame checked8 mask9.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked10 : OK 1876827 ⟨3753653,266969,mask10.val⟩ :=
  frame checked9 mask10.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked11 : OK 2138971 ⟨7768244,301400,mask11.val⟩ :=
  frame checked10 mask11.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked12 : OK 2401115 ⟨3227093,335585,mask12.val⟩ :=
  frame checked11 mask12.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked13 : OK 2663259 ⟨8291394,369612,mask13.val⟩ :=
  frame checked12 mask13.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked14 : OK 2925403 ⟨2704997,403251,mask14.val⟩ :=
  frame checked13 mask14.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked15 : OK 3187547 ⟨8818084,436840,mask15.val⟩ :=
  frame checked14 mask15.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked16 : OK 3449691 ⟨9080988,470244,mask16.val⟩ :=
  frame checked15 mask16.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked17 : OK 3711835 ⟨1921885,503455,mask17.val⟩ :=
  frame checked16 mask17.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked18 : OK 3745392 ⟨1888031,507699,mask18.val⟩ :=
  frame checked17 mask18.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked19 : OK 3745402 ⟨7490803,507701,mask19.val⟩ :=
  frame checked18 mask19.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked20 : OK 4007546 ⟨15244676,540722,mask20.val⟩ :=
  frame checked19 mask20.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked21 : OK 4269690 ⟨6965939,573621,mask21.val⟩ :=
  frame checked20 mask21.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked22 : OK 4531834 ⟨6702935,606389,mask22.val⟩ :=
  frame checked21 mask22.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked23 : OK 4793978 ⟨6441347,639109,mask23.val⟩ :=
  frame checked22 mask23.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked24 : OK 5056122 ⟨16292128,671576,mask24.val⟩ :=
  frame checked23 mask24.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked25 : OK 5318266 ⟨16552546,704044,mask25.val⟩ :=
  frame checked24 mask25.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked26 : OK 5580410 ⟨16814020,736432,mask26.val⟩ :=
  frame checked25 mask26.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked27 : OK 5842554 ⟨5393159,768705,mask27.val⟩ :=
  frame checked26 mask27.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked28 : OK 6104698 ⟨17339388,800860,mask28.val⟩ :=
  frame checked27 mask28.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked29 : OK 6366842 ⟨4867927,833019,mask29.val⟩ :=
  frame checked28 mask29.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked30 : OK 6628986 ⟨4605145,864917,mask30.val⟩ :=
  frame checked29 mask30.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked31 : OK 6891130 ⟨18125922,896840,mask31.val⟩ :=
  frame checked30 mask31.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked32 : OK 7153274 ⟨4080151,928677,mask32.val⟩ :=
  frame checked31 mask32.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked33 : OK 7415418 ⟨3817727,960523,mask33.val⟩ :=
  frame checked32 mask33.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked34 : OK 7479096 ⟨33669975,968215,mask34.val⟩ :=
  frame checked33 mask34.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked35 : OK 7479377 ⟨18712044,968250,mask35.val⟩ :=
  frame checked34 mask35.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked36 : OK 7479540 ⟨33671295,968269,mask36.val⟩ :=
  frame checked35 mask36.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked37 : OK 7479655 ⟨18712264,968280,mask37.val⟩ :=
  frame checked36 mask37.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked38 : OK 7480081 ⟨18712540,968322,mask38.val⟩ :=
  frame checked37 mask38.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked39 : OK 7480298 ⟨3752163,968347,mask39.val⟩ :=
  frame checked38 mask39.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked40 : OK 7480382 ⟨3752019,968355,mask40.val⟩ :=
  frame checked39 mask40.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked41 : OK 7480416 ⟨18712772,968360,mask41.val⟩ :=
  frame checked40 mask41.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked42 : OK 7480476 ⟨33673763,968367,mask42.val⟩ :=
  frame checked41 mask42.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked43 : OK 7480579 ⟨0,968372,mask43.val⟩ :=
  frame checked42 mask43.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked44 : OK 7480609 ⟨14961217,968373,mask44.val⟩ :=
  frame checked43 mask44.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked45 : OK 7742753 ⟨30182498,999972,mask45.val⟩ :=
  frame checked44 mask45.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma checked46 : OK 7742929 ⟨14696805,999999,mask46.val⟩ :=
  frame checked45 mask46.property (by decide +kernel) (by decide +kernel) (by decide +kernel)

def excluded : ℕ := 1215340134361443976993790579861408

set_option maxRecDepth 4000 in
lemma list_bits : ∀ m ∈ listed, excluded.testBit m = true := by decide +kernel

lemma disjoint_result : mask46.val &&& excluded = 0 := by decide +kernel

theorem through_million (m : ℕ) (hm : m ∈ listed) (k : ℕ) (hk : k ≤ 1000000) :
    cald k ≠ m :=
  exclude (checked46 end_nonzero) disjoint_result list_bits m hm k hk

end CaldCheck

theorem OMA.solution : OMA.R_oeis_a111339_R1.H1 := by
  intro m hm k _ hk
  exact CaldCheck.through_million m hm k hk
