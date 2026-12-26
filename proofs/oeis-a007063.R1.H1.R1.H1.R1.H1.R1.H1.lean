import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a007063.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @yi908478-oss
-- Source: https://oeis.org/A007063

/-!
The admissible (n,M) are finite but one path takes 118850346 updates.
The only data provided are checkpoints every 16384 updates. Each large
numeral lists consecutive checkpoints in base 2^32, earliest first in the
least significant lane. The kernel recomputes all intervening steps.
The diagonal is allowed to be crossed earlier: transfer only needs
agreement of the triangular and absorbing recurrences until the first hit.
-/

namespace Kim

def f0 (n x : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.sub n x)) (Nat.sub (Nat.mul 2 (Nat.sub x n)) 1)

def go : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | t+1, n, x => go t (n+1) (f0 n x)

/-- One triangular update on all lanes at once. Bit 31 records which side
of the moving diagonal each value is on. -/
def tick (o m x : Nat) : Nat :=
  let k := Nat.shiftLeft o 31
  let l := Nat.sub k o
  let d := Nat.sub (Nat.add x k) (Nat.add m o)
  let p := Nat.land d k
  let f := Nat.shiftRight p 31
  let v := Nat.land (Nat.xor d (Nat.sub l (Nat.sub p f))) l
  Nat.lor (Nat.shiftLeft v 1) f

theorem scalar_tag (d : Nat) (hd : d < 2 ^ 32) :
    (d &&& 2 ^ 31) = if d < 2 ^ 31 then 0 else 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 31 = i
  · subst i
    by_cases e : d < 2 ^ 31
    · simp only [e, if_true, Nat.testBit_lt_two_pow e, Bool.false_and, Nat.zero_testBit]
    · have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt e) hd
      simp only [e, if_false, ht, Nat.testBit_two_pow, Bool.true_and]
  · split <;> simp only [Nat.testBit_two_pow,hi,decide_false,Bool.and_false,Nat.zero_testBit]

theorem scalar_compl (w : Nat) (hw : w < 2 ^ 31) :
    ((2 ^ 31 - (w + 1)) ^^^ (2 ^ 31 - 1)) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hw, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 31
  · cases w.testBit i <;> simp [hi]
  · have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)))
    simp [hi,hz]

theorem scalar_fields (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    let d := x + 2^31 - (m+1)
    let p := d &&& 2^31
    let f := p >>> 31
    let v := (d ^^^ ((2^31-1) - (p-f))) &&& (2^31-1)
    (p = 0 ∨ p = 2^31) ∧ f < 2 ∧ v < 2^31 ∧ 2*v + f = f0 m x := by
  intro d p f v
  have hd : d < 2^32 := by dsimp [d]; omega
  have pd : p = if d < 2^31 then 0 else 2^31 := scalar_tag d hd
  have defv : v = (d ^^^ ((2^31-1) - (p-f))) % 2^31 := Nat.and_two_pow_sub_one_eq_mod _ _
  have ds : d = x + 2^31 - (m+1) := rfl
  have vf : v < 2^31 := defv.symm ▸ Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,vf,?_⟩
  · rw [pd]; split <;> simp
  · unfold f
    rw [pd]
    split <;> decide
  · simp only [f0,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    by_cases lt : d < 2^31
    · have hp : p = 0 := pd.trans (if_pos lt)
      have hf : f = 0 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 - ((m-x)+1) := by omega
      have hsmall : m-x < 2^31 := by omega
      rw [hp,hf,Nat.sub_zero,eq,scalar_compl _ hsmall,
          Nat.mod_eq_of_lt hsmall] at defv
      omega
    · have hp : p = 2^31 := pd.trans (if_neg lt)
      have hf : f = 1 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 + (x-m-1) := by omega
      have hsmall : x-m-1 < 2^31 := by omega
      rw [hp,hf,Nat.sub_self,Nat.xor_zero,eq,Nat.add_mod_left,Nat.mod_eq_of_lt hsmall] at defv
      omega

theorem tick_one (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    tick 1 m x = f0 m x := by
  obtain ⟨_,hf,_,he⟩ := scalar_fields m x hm hx
  simp only [tick,Nat.shiftLeft_eq',Nat.shiftRight_eq',Nat.sub_eq,Nat.add_eq,
    Nat.land_eq,Nat.lor_eq,Nat.xor_eq,show (1 : Nat) <<< 31 = 2^31 by decide]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 1) hf,Nat.shiftLeft_eq,Nat.mul_comm]
  exact he

/-- Append a low 32-bit lane. -/
def join (a b : Nat) := a + 4294967296 * b

theorem split (x : Nat) : x = join (x % 2^32) (x / 2^32) :=
  (Nat.mod_add_div x (2^32)).symm

theorem lo {a : Nat} (b : Nat) (ha : a < 2^32) : join a b % 2^32 = a := by
  unfold join
  omega

theorem hi {a : Nat} (b : Nat) (ha : a < 2^32) : join a b / 2^32 = b := by
  unfold join
  omega

theorem join_and {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b &&& join c d) = join (a &&& c) (b &&& d) := by
  conv => lhs; rw [split (join a b &&& join c d), Nat.and_mod_two_pow, Nat.and_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_xor {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ^^^ join c d) = join (a ^^^ c) (b ^^^ d) := by
  conv => lhs; rw [split (join a b ^^^ join c d), Nat.xor_mod_two_pow, Nat.xor_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_or {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ||| join c d) = join (a ||| c) (b ||| d) := by
  conv => lhs; rw [split (join a b ||| join c d), Nat.or_mod_two_pow, Nat.or_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_shift {a b : Nat} (hb : b % 2^31 = 0) :
    (join a b >>> 31) = join (a >>> 31) (b >>> 31) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem join_sub {a b c d : Nat} (h : c ≤ a) (h' : d ≤ b) :
    join a b - join c d = join (a-c) (b-d) := by
  unfold join
  omega

theorem join_add (a b c d : Nat) :
    join a b + join c d = join (a+c) (b+d) := by
  unfold join
  omega

theorem join_shl (a b n : Nat) : (join a b <<< n) = join (a <<< n) (b <<< n) := by
  simp only [join, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

theorem tick_expand (o m x : Nat) :
    tick o m x =
    (let k := o <<< 31
     let l := k - o
     let d := x+k-(m+o)
     let p := d &&& k
     let f := p >>> 31
     let v := (d ^^^ (l-(p-f))) &&& l
     (v <<< 1) ||| f) := rfl

theorem mask_ok (o d : Nat) :
    let k := o <<< 31
    let p := d &&& k
    p - (p >>> 31) ≤ k - o ∧ p % 2^31 = 0 := by
  dsimp only
  have h := @Nat.and_le_right d (o <<< 31)
  rw [Nat.shiftRight_eq_div_pow, Nat.and_mod_two_pow]
  rw [Nat.shiftLeft_eq] at *
  have ho : o * 2^31 % 2^31 = 0 := by omega
  rw [ho, Nat.and_zero]
  omega

/-- Separation of the low lane. The upper packed difference is nonnegative,
and its selected flag bits have zero low 31 bits. Thus subtraction and
right shift preserve the lane boundary. -/
theorem tick_join (m x O M X : Nat) (hm : m < 2^29) (hx : x ≤ 2*m)
    (hM : M + O ≤ O <<< 31) :
    tick (join 1 O) (join m M) (join x X) = join (tick 1 m x) (tick O M X) := by
  simp only [tick_expand]
  let k : Nat := 1 <<< 31
  let K : Nat := O <<< 31
  let a := x + k - (m+1)
  let A := X + K - (M+O)
  let p := a &&& k
  let f := p >>> 31
  have hk : k = 2147483648 := rfl
  have ha : a < 2^32 := by unfold a; omega
  have h1 := mask_ok 1 a
  have h2 := mask_ok O A
  have hp : p ≤ k := Nat.and_le_right
  have hf : f ≤ p := by unfold f; rw [Nat.shiftRight_eq_div_pow]; omega
  have hF : ((A &&& K) >>> 31) ≤ (A &&& K) := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hq : (a ^^^ (k - 1 - (p - f))) < 2^32 := Nat.xor_lt_two_pow ha (by omega)
  have hv := @Nat.and_le_right (a ^^^ (k - 1 - (p - f))) (k-1)
  have hu : ((a ^^^ (k - 1 - (p - f))) &&& (k-1)) <<< 1 < 2^32 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [join_shl, join_sub (show 1 ≤ k by omega) (show O ≤ K by omega),
      join_add, join_add, join_sub (show m+1 ≤ x+k by omega) (show M+O ≤ X+K by omega),
      join_and _ _ ha (show k < 2^32 by omega), join_shift h2.2, join_sub hf hF,
      join_sub h1.1 h2.1, join_xor _ _ ha (show k-1-(p-f) < 2^32 by omega),
      join_and _ _ hq (show k-1 < 2^32 by omega), join_shl,
      join_or _ _ hu (show f < 2^32 by omega)]

theorem f0_bound (n x : Nat) (hx : x ≤ 2*n) : f0 n x ≤ 2*(n+1) := by
  change 2 * (n-x) + (2 * (x-n)-1) ≤ 2 * (n+1)
  omega

theorem go_add (s t m x : Nat) :
    go (s + t) m x = go t (m+s) (go s m x) := by
  induction s generalizing m x with
  | zero => simp [go]
  | succ s ih =>
    rw [Nat.succ_add, go, go, ih, show m+1+s=m+s.succ by omega]

def ones : Nat → Nat
  | 0 => 0
  | k+1 => join 1 (ones k)

def grid : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, b, m => join m (grid k b (m+b))

theorem grid_add (k b m t : Nat) :
    grid k b m + ones k * t = grid k b (m+t) := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [grid, ones, grid, show m+t+b=m+b+t by omega, ← ih]
    simp only [join, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem grid_bound (k b m : Nat) (h : m+b*k < 2^29) :
    grid k b m + ones k ≤ ones k <<< 31 := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    have := ih (m+b) (by omega)
    rw [grid, ones, join_add, join_shl]
    change join _ _ ≤ join 2147483648 _
    unfold join
    omega

def sweep : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, X => X
  | t+1, O, M, X => sweep t O (Nat.add M O) (tick O M X)

theorem sweep_join (t k b m x X : Nat) (h : m+b*(k+1)+t < 2^29) (hx : x ≤ 2*m) :
    sweep t (ones (k+1)) (grid (k+1) b m) (join x X) =
      join (go t m x) (sweep t (ones k) (grid k b (m+b)) X) := by
  induction t generalizing m x X with
  | zero => rfl
  | succ t ih =>
    have hg := grid_bound k b (m+b) (by rw [Nat.mul_succ] at h; omega)
    have hm : m < 2^29 := by omega
    rw [sweep, sweep, go]
    have plus (r u : Nat) : Nat.add (grid r b u) (ones r) = grid r b (u+1) := by
      simpa using grid_add r b u 1
    rw [plus, plus, show m+b+1=m+1+b by omega]
    have hh : tick (ones (k+1)) (grid (k+1) b m) (join x X) =
        join (f0 m x) (tick (ones k) (grid k b (m+b)) X) := by
      rw [ones, grid, tick_join _ _ _ _ _ hm hx hg, tick_one m x hm hx]
    rw [hh, ih _ _ _ (by omega) (f0_bound m x hx)]

/-- The packed initial vector includes one extra checkpoint at the top.
For each lane, compare its computed endpoint with the start of the next
lane. The last checkpoint is compared directly with y. -/
def valid : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, X, _, y => X % 2^32 == y
  | k+1, b, m, X, Y, y =>
    decide (X % 2^32 ≤ 2*m) && (Y % 2^32 == X / 2^32 % 2^32) &&
      valid k b (m+b) (X / 2^32) (Y / 2^32) y

theorem go_bound (b m x : Nat) (hx : x ≤ 2*m) : go b m x ≤ 2*(m+b) := by
  induction b generalizing m x with
  | zero => exact hx
  | succ b ih =>
    rw [go, show m+b.succ = m+1+b by omega]
    exact ih _ _ (f0_bound m x hx)

theorem chain (k b m X y : Nat) (hm : m+b*k+b < 2^29)
    (h : valid k b m X (sweep b (ones k) (grid k b m) X) y = true) :
    go (b*k) m (X % 2^32) = y := by
  induction k generalizing m X with
  | zero => simpa [go, valid] using h
  | succ k ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hx,he⟩,ht⟩ := h
    have hh : sweep b (ones (k+1)) (grid (k+1) b m) X =
      join (go b m (X % 2^32)) (sweep b (ones k) (grid k b (m+b)) (X / 2^32)) := by
      conv => lhs; arg 4; rw [split X]
      exact sweep_join b k b m _ _ hm hx
    have hu : go b m (X % 2^32) < 2^32 := by
      have := go_bound b m _ hx
      omega
    rw [hh, lo _ hu] at he
    rw [hh, hi _ hu] at ht
    rw [Nat.mul_succ] at hm
    rw [Nat.mul_succ, Nat.add_comm, go_add, he]
    exact ih _ _ (by omega) ht

theorem sweep_add (s t o m x : Nat) :
    sweep (s+t) o m x = sweep t o (m+o*s) (sweep s o m x) := by
  induction s generalizing m x with
  | zero => simp [sweep]
  | succ s ih =>
    rw [Nat.succ_add, sweep, sweep, ih, Nat.mul_succ, Nat.add_eq,
      show m+o+o*s=m+(o*s+o) by omega]

def fast : Nat → Nat → Nat → Nat → Nat
  | 0, o, m, x => tick o m x
  | i+1, o, m, x => fast i o (Nat.add m (Nat.shiftLeft o i)) (fast i o m x)

theorem fast_spec (i o m x : Nat) :
    fast i o m x = sweep (2^i) o m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [fast, Nat.pow_succ, Nat.mul_two, sweep_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

def verify (k i m x X y : Nat) : Bool :=
  let b := 2^i
  decide (m+b*k+b < 2^29) && (X % 2^32 == x) &&
    valid k b m X (fast i (ones k) (grid k b m) X) y

theorem verified (k i m x X y : Nat) (h : verify k i m x X y = true) :
    go (2^i*k) m x = y := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fast_spec] at h
  rw [← h.1.2]
  exact chain k _ _ X _ h.1.1 h.2

def short : Nat → Nat → Nat → Nat
  | 0, m, x => f0 m x
  | i+1, m, x => short i (Nat.add m (Nat.shiftLeft 1 i)) (short i m x)

theorem short_spec (i m x : Nat) : short i m x = go (2^i) m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [short, Nat.pow_succ, Nat.mul_two, go_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul]

def rest : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | i+1, t, m, x =>
    if t < 2^i then rest i t m x else rest i (t-2^i) (m+2^i) (short i m x)

theorem rest_spec (i t m x : Nat) (h : t < 2^i) : rest i t m x = go t m x := by
  induction i generalizing t m x with
  | zero =>
    rw [Nat.pow_zero] at h
    have : t = 0 := by omega
    rw [this]; rfl
  | succ i ih =>
    rw [Nat.pow_succ] at h
    rw [rest]
    split
    · exact ih _ _ _ (by omega)
    · rw [ih _ _ _ (by omega), short_spec, ← go_add, show 2^i + (t-2^i)=t by omega]

theorem finish_hit (m x t : Nat) (h : t < 2^14 ∧ rest 14 t m x = m+t) :
    ∃ s, go s m x = m+s :=
  ⟨t, (rest_spec 14 t m x h.1).symm.trans h.2⟩

theorem prepend_hit {t m x y : Nat} (h : go t m x = y)
    (h' : ∃ s, go s (m+t) y = (m+t)+s) : ∃ s, go s m x = m+s := by
  obtain ⟨s,hs⟩ := h'
  exact ⟨t+s, by rw [go_add,h,hs,Nat.add_assoc]⟩

theorem hit6 : ∃ t : Nat, go t 6 6 = 6 + t :=
  finish_hit 6 6 0 (by decide +kernel)

theorem seg11_0 : go 49152 11 4 = 72745 :=
  verified 3 14 11 4 0x11c2900001e3c000073d300000004 72745 (by decide +kernel)
theorem hit11 : ∃ t : Nat, go t 11 4 = 11 + t :=
  prepend_hit seg11_0 <|
  finish_hit 49163 72745 432 (by decide +kernel)

theorem hit12 : ∃ t : Nat, go t 12 10 = 12 + t :=
  finish_hit 12 10 4 (by decide +kernel)

theorem hit13 : ∃ t : Nat, go t 13 16 = 13 + t :=
  finish_hit 13 16 30 (by decide +kernel)

theorem hit14 : ∃ t : Nat, go t 14 22 = 14 + t :=
  finish_hit 14 22 1 (by decide +kernel)

theorem hit22 : ∃ t : Nat, go t 22 6 = 22 + t :=
  finish_hit 22 6 95 (by decide +kernel)

theorem hit23 : ∃ t : Nat, go t 23 12 = 23 + t :=
  finish_hit 23 12 28 (by decide +kernel)

theorem hit24 : ∃ t : Nat, go t 24 18 = 24 + t :=
  finish_hit 24 18 2 (by decide +kernel)

theorem hit25 : ∃ t : Nat, go t 25 24 = 25 + t :=
  finish_hit 25 24 16 (by decide +kernel)

theorem hit26 : ∃ t : Nat, go t 26 30 = 26 + t :=
  finish_hit 26 30 93 (by decide +kernel)

theorem hit27 : ∃ t : Nat, go t 27 36 = 27 + t :=
  finish_hit 27 36 30 (by decide +kernel)

theorem hit28 : ∃ t : Nat, go t 28 42 = 28 + t :=
  finish_hit 28 42 25 (by decide +kernel)

theorem hit29 : ∃ t : Nat, go t 29 48 = 29 + t :=
  finish_hit 29 48 6 (by decide +kernel)

theorem hit30 : ∃ t : Nat, go t 30 54 = 30 + t :=
  finish_hit 30 54 83 (by decide +kernel)

theorem hit43 : ∃ t : Nat, go t 43 4 = 43 + t :=
  finish_hit 43 4 115 (by decide +kernel)

theorem hit44 : ∃ t : Nat, go t 44 10 = 44 + t :=
  finish_hit 44 10 107 (by decide +kernel)

theorem hit45 : ∃ t : Nat, go t 45 16 = 45 + t :=
  finish_hit 45 16 3 (by decide +kernel)

theorem hit46 : ∃ t : Nat, go t 46 22 = 46 + t :=
  finish_hit 46 22 148 (by decide +kernel)

theorem hit47 : ∃ t : Nat, go t 47 28 = 47 + t :=
  finish_hit 47 28 49 (by decide +kernel)

theorem hit48 : ∃ t : Nat, go t 48 34 = 48 + t :=
  finish_hit 48 34 31 (by decide +kernel)

theorem hit49 : ∃ t : Nat, go t 49 40 = 49 + t :=
  finish_hit 49 40 317 (by decide +kernel)

theorem hit50 : ∃ t : Nat, go t 50 46 = 50 + t :=
  finish_hit 50 46 82 (by decide +kernel)

theorem hit51 : ∃ t : Nat, go t 51 52 = 51 + t :=
  finish_hit 51 52 421 (by decide +kernel)

theorem hit52 : ∃ t : Nat, go t 52 58 = 52 + t :=
  finish_hit 52 58 355 (by decide +kernel)

theorem hit53 : ∃ t : Nat, go t 53 64 = 53 + t :=
  finish_hit 53 64 3984 (by decide +kernel)

theorem hit54 : ∃ t : Nat, go t 54 70 = 54 + t :=
  finish_hit 54 70 10028 (by decide +kernel)

theorem hit55 : ∃ t : Nat, go t 55 76 = 55 + t :=
  finish_hit 55 76 259 (by decide +kernel)

theorem hit56 : ∃ t : Nat, go t 56 82 = 56 + t :=
  finish_hit 56 82 1650 (by decide +kernel)

theorem hit57 : ∃ t : Nat, go t 57 88 = 57 + t :=
  finish_hit 57 88 33 (by decide +kernel)

theorem hit58 : ∃ t : Nat, go t 58 94 = 58 + t :=
  finish_hit 58 94 242 (by decide +kernel)

theorem hit59 : ∃ t : Nat, go t 59 100 = 59 + t :=
  finish_hit 59 100 81 (by decide +kernel)

theorem hit60 : ∃ t : Nat, go t 60 106 = 60 + t :=
  finish_hit 60 106 22 (by decide +kernel)

theorem hit61 : ∃ t : Nat, go t 61 112 = 61 + t :=
  finish_hit 61 112 123 (by decide +kernel)

theorem hit62 : ∃ t : Nat, go t 62 118 = 62 + t :=
  finish_hit 62 118 16 (by decide +kernel)

theorem hit86 : ∃ t : Nat, go t 86 6 = 86 + t :=
  finish_hit 86 6 324 (by decide +kernel)

theorem hit87 : ∃ t : Nat, go t 87 12 = 87 + t :=
  finish_hit 87 12 49 (by decide +kernel)

theorem seg88_0 : go 81920 88 18 = 81914 :=
  verified 5 14 88 18 0x13ffa000123820000a50900007a13000001b800000012 81914 (by decide +kernel)
theorem hit88 : ∃ t : Nat, go t 88 18 = 88 + t :=
  prepend_hit seg88_0 <|
  finish_hit 82008 81914 8606 (by decide +kernel)

theorem hit89 : ∃ t : Nat, go t 89 24 = 89 + t :=
  finish_hit 89 24 25 (by decide +kernel)

theorem hit90 : ∃ t : Nat, go t 90 30 = 90 + t :=
  finish_hit 90 30 179 (by decide +kernel)

theorem hit91 : ∃ t : Nat, go t 91 36 = 91 + t :=
  finish_hit 91 36 64 (by decide +kernel)

theorem hit92 : ∃ t : Nat, go t 92 42 = 92 + t :=
  finish_hit 92 42 241 (by decide +kernel)

theorem seg93_0 : go 16384 93 48 = 13076 :=
  verified 1 14 93 48 0x331400000030 13076 (by decide +kernel)
theorem hit93 : ∃ t : Nat, go t 93 48 = 93 + t :=
  prepend_hit seg93_0 <|
  finish_hit 16477 13076 15441 (by decide +kernel)

theorem hit94 : ∃ t : Nat, go t 94 54 = 94 + t :=
  finish_hit 94 54 188 (by decide +kernel)

theorem hit95 : ∃ t : Nat, go t 95 60 = 95 + t :=
  finish_hit 95 60 413 (by decide +kernel)

theorem hit96 : ∃ t : Nat, go t 96 66 = 96 + t :=
  finish_hit 96 66 349 (by decide +kernel)

theorem hit97 : ∃ t : Nat, go t 97 72 = 97 + t :=
  finish_hit 97 72 1516 (by decide +kernel)

theorem hit98 : ∃ t : Nat, go t 98 78 = 98 + t :=
  finish_hit 98 78 535 (by decide +kernel)

theorem hit99 : ∃ t : Nat, go t 99 84 = 99 + t :=
  finish_hit 99 84 339 (by decide +kernel)

theorem hit100 : ∃ t : Nat, go t 100 90 = 100 + t :=
  finish_hit 100 90 2221 (by decide +kernel)

theorem hit101 : ∃ t : Nat, go t 101 96 = 101 + t :=
  finish_hit 101 96 255 (by decide +kernel)

theorem hit102 : ∃ t : Nat, go t 102 102 = 102 + t :=
  finish_hit 102 102 0 (by decide +kernel)

theorem hit103 : ∃ t : Nat, go t 103 108 = 103 + t :=
  finish_hit 103 108 407 (by decide +kernel)

theorem hit104 : ∃ t : Nat, go t 104 114 = 104 + t :=
  finish_hit 104 114 102 (by decide +kernel)

theorem seg105_0 : go 131072 105 120 = 184241 :=
  verified 8 14 105 120 0x2cfb10002b42c0001ff6500010311000031880001661f0000abda0000640200000078 184241 (by decide +kernel)
theorem hit105 : ∃ t : Nat, go t 105 120 = 105 + t :=
  prepend_hit seg105_0 <|
  finish_hit 131177 184241 15257 (by decide +kernel)

theorem hit106 : ∃ t : Nat, go t 106 126 = 106 + t :=
  finish_hit 106 126 1908 (by decide +kernel)

theorem hit107 : ∃ t : Nat, go t 107 132 = 107 + t :=
  finish_hit 107 132 173 (by decide +kernel)

theorem hit108 : ∃ t : Nat, go t 108 138 = 108 + t :=
  finish_hit 108 138 276 (by decide +kernel)

theorem hit109 : ∃ t : Nat, go t 109 144 = 109 + t :=
  finish_hit 109 144 549 (by decide +kernel)

theorem hit110 : ∃ t : Nat, go t 110 150 = 110 + t :=
  finish_hit 110 150 649 (by decide +kernel)

theorem hit111 : ∃ t : Nat, go t 111 156 = 111 + t :=
  finish_hit 111 156 2003 (by decide +kernel)

theorem hit112 : ∃ t : Nat, go t 112 162 = 112 + t :=
  finish_hit 112 162 276 (by decide +kernel)

theorem hit113 : ∃ t : Nat, go t 113 168 = 113 + t :=
  finish_hit 113 168 154 (by decide +kernel)

theorem seg114_0 : go 16384 114 174 = 19089 :=
  verified 1 14 114 174 0x4a91000000ae 19089 (by decide +kernel)
theorem hit114 : ∃ t : Nat, go t 114 174 = 114 + t :=
  prepend_hit seg114_0 <|
  finish_hit 16498 19089 16135 (by decide +kernel)

theorem seg115_0 : go 1572864 115 180 = 2780271 :=
  verified 96 14 115 180 0x2a6c6f000fc0ea000ec825001aea9d0010803400224005001e5385002486a60014c61100053219001528790000cbfa0008f02f000eca24000600b3000af838000c3e3f0025adc3001cca5d001665890005c858001a676d001e8fcf00048cc500043e550000886800200cb20018c82d000e8694001055e2001fec97001d678e0001b471001a9dc4000eaaec00092e040001374f00012af3001787ae001816450003bdf000143b04000cd53400025b6d000b75cc0007920b00106f950011235b00060c7600049f70000024e900049f9d001554da000a0ad50009070c00034e1e00091bd50002afd9000db435000ca6ac000cc9da00100753000c9bdd000050f20009bbad00014e65000a66b200041472000699bd00042bf20006ea74000bb7e100090dbf0009e1b4000a786d0009a4b10009f83e000676f30004c3500000573d0007600e0004d33f00029ba900023dcb000231e60001ea1c000385d50000abc600028e9c000162520001db8e0001eb430001042d0000dd230000b984000013d3000000b4 2780271 (by decide +kernel)
theorem seg115_1 : go 1572864 1572979 2780271 = 4301127 :=
  verified 96 14 1572979 2780271 0x41a147000e9806003de2d3002b167f0023fe86003d07eb005c806400499d3b00561b99003ac0fb00157288003faaa200366182000fbe500017b0a4002a9b1b0018992c000b9ad5005400e70009d61a003efa53005255a1000904df001dd7940011e07f003e559a0013f22b004b708e0023064a004198ac0020b9930006006200442c77001c37ec004a4573003d20d3001a7363004a9a0d0009c1ee0014bae900141e8a003e5378002cef62002b28260048c2ef0037907c003422930044789e00233794002817f50015820c000d0dc20045d144002160e0003ee0aa00327eb7003f8f5d00388e8e00123bdf00266b960021edd7003661050039d2bf002bc26200367f2400151e3e001c0da50012dfbf001940de00358da5000775fb001d0c48003652bf000759c800280a9b00153432002533b4002d4cd80013867300125dc8001df3140026a7150030fe790004db4c001ba80800196fb10010493a00015dd8001343820012fed5002d28ef0011f0cc0009fc39001cc1820011f0c900202b5e002a6c6f 4301127 (by decide +kernel)
theorem seg115_2 : go 1572864 3145843 4301127 = 113 :=
  verified 96 14 3145843 4301127 0x71002b91140064742b005b604d002510ee00649fed001c18bd0044633b00703f9e00050157007b87bd001184100025148b0048cf04001d0f92003463780083c0980041a920002dc3190040f620003d9ae900825785002858f70029441500157d80001129bc0013a52300711e1e0050e9100032de700046d594003ac2750023b34b006f948c007ab6290074e6640038ed72005b903f005f7e73005677d40043a44d001aa1cb0040bef8006b6647006144390030cfca001f98b10032c9a0006802d5003e760c006876800023bc4e006239de002f30290056e00d0046c477002f6f2c005911240017986c0006b2e60009410a0059bbe4000e67a80041bbdc003dc41d0007ca3e00274235003e5e4800409ee80010c852004479130009534f0019849a005c3593003635d6001af450004b81a1002596a200049ed5005b0c8e004185ed001a070100213c9a004186b50032fff6003507b00015f302002eec5000327b82001a86fd000f1e520059343900527de30049d56a0004baf3002088570041a147 113 (by decide +kernel)
theorem seg115_3 : go 1572864 4718707 113 = 1429471 :=
  verified 96 14 4718707 113 0x15cfdf005b70560062603000b40fc900bb2e740064c01d0059e03b004a578d0006609a0087fc77001d4486006904f300149764008fd3580047d4930012795e0020e604004d680100204e25001a0cdc001f39fe00aa43c30045917f0050331500a27e9b007292a700ac8d2d003ac338003b60eb0092769800663292005594970052d82a00016b110028eff7007be9c30037d3a8003b50d3004f0dad0063dbfc003dbfd600419068005e84760019755d00374afe0091d9860038809c0059b89f00460f480081ecdd007c42fb004f2c1b00547587003a07bf0096e69a008ebb2d001c7a880085ca5c005e218a005c9a4d00056c35009bcdc90044a58b006011b20055d4920059460a003eb2c5001b37420067947b007a5961008336980037785e0048312d0052683d004834fb0076e5c100791f2f0013572f007b398f006106e200832373003a7d13004a167e0075db74005cb085006c4405003e3f19007d2d000037075b006aeb9a0007ff1900914b2b004264ca00304960001862800008e74a00000071 1429471 (by decide +kernel)
theorem seg115_4 : go 1572864 6291571 1429471 = 11863198 :=
  verified 96 14 6291571 1429471 0xb5049e0004fdf500584e2e002681780022b563002b1d0300ba957a00ad65900030db690078541c002a2cc000e56d740058513e002fca4a002d10a60012b0f6009e096100acaa6f00c41ff9001344fa0004fdd300721e940037205700ad154d00cf94f80064883900b296690057e513007b522e00724c68001f95d600590f540053ef7700cbf35d0097700500a77498007dbae5004d343000d9e671001b5e930056d1c500c06964001895080041663e00488e7f008b7249009fa7ef008faac6000f3184000973e000c9dbe0001fc27e0022da30008a4cb300a464b1002f0c71005647d600cdfc12007c37e1002aa41f000f401200809553005b2861009050ed00762e5f00a7730c00ade76100a00588004a94a6006fb74900854aed003efa64004d4a210078553e003bcf9e004ca46800bb267d00bb9ad400b1df73001fea4900c4be7a0064abde009d82cb0010cb720074cbc30008e0180016edd4008fe3bb003030e5003fce9500c0ad54009d9dbc008161b30083ddbd001f914d00510be80015cfdf 11863198 (by decide +kernel)
theorem seg115_5 : go 1572864 7864435 11863198 = 2718641 :=
  verified 96 14 7864435 11863198 0x297bb10078640200db365d00d7bd210108fac7001d625f004cbdce00762bf500aa322f00921d2100494ad20032a02e009bedc0001897450085d12e00d8334f002e4aa6009d08620038057900fb250f000d268a00644c88000b461e003c99ba00908a6a00d0294000d3885900016bf5000d8ae5007ea5570039940f00d06404003c7abd0017aced009d906100f9d61900c4e93f00f6d6430025942800b0fcdc009b555800c78a7f0028b9d300fa23bf00e7733f000e1e6101023b570015be2900308ab600c075420019b6bf00f8ab8200ef78a700b753c3009437e100f0dae600c977e5009a385100c18b5b007eed7a006e68a50042f61c000a511f00cd5ad90016681f004d2c4b0004cbf200007e7e008b793500197969005d62b0007b4b7b006340d600124679009b0a83005aec16007d499e00921ae100847faa003779400015787b0028bac6006bb997004e02800011b4d8004f260800a92036000eefcc001f99160083e7fe008fc1b60067b3a000162ee100e8e15200c35e6c008db42f00b5049e 2718641 (by decide +kernel)
theorem seg115_6 : go 1572864 9437299 2718641 = 19972939 :=
  verified 96 14 9437299 2718641 0x130c34b00e4b9950046cdb9000f5e7d0125df4b00cd79cd004b407c00f0d5a100c7aa7e007a467e007b0ccb009fd80000c96163001e9db700d35b7b012d9de200e670fe012adbac00c7947301409d4d002ba1cb0009a2bb01177c6401036ea8008fc84900f68c0301072a2f012bcadc00a55c4e00c68afc013e402b012a115500b7fedd00b29e0300d214b2009fc72d010718820030e47500c84cd5004b827d0023041500d4bc8300cc689d00762cb3003275b400271f0300e9ea320037565600da9037005719c20119e3db0041c0d00106259300a8083d006fb82e00ceacd200d7ba3600ff38f20120edc700c1050f01106e5800e98bb9012b1e1900d44772001f3e840118595000eca12a00820a07001fcec100a1394d00e34a80003a3d2d0065b820008f955c00069a4700536e45003bea5400bd74e30012f7cc00c707940066712d00a7e16900b8844700d64818011600d600f4469600a87b3b00a0835700c37eb9003bf38100271cdc0096c0cc011348b40103a24800cf55f40001bc8b00297bb1 19972939 (by decide +kernel)
theorem seg115_7 : go 1572864 11010163 19972939 = 953383 :=
  verified 96 14 11010163 19972939 0xe8c2700ed389c016fafe200ff7e72006601080158d3b600e0123f00de351e00ceed020066048601201d84012ebce7010d1505002ef8bf00deab4b00b070810018cc62006bbc4100ff96780028c01201370b6300bb262d0106c84c002e3aa90066079a0129a42d0153ac890157974700a63340013c7d11004e34b1007f09cd00e9a0b6005fe187000467f000155b2b003d5f46006a2642004feabf00eefb510022a00e0059984800c9e15700e6bccf003df80800ec8e4d0134e2a6013e76fe01313ec6010717bb004a431f00d5756b001a5c0400ee9258014089ad009237b3004d3d36012c586001035fd80071d5cd005c01dd0022e686000df2ee00fa914f0149ffc0000e71d300525104011092e700bacae7004e5152011f3a76009941940137da72004c753d008e76f30097168c00c54d8d004553e2010485e101471db50142ca0500bbd7b40059dc5400f90e8f00c53232007297de008db6580018051400a9cedc0032fd1b00d9058e002edd510102a0a50013123e00e9947000f558cc0130c34b 953383 (by decide +kernel)
theorem seg115_8 : go 1572864 12583027 953383 = 5601010 :=
  verified 96 14 12583027 953383 0x5576f20156faf9010938b000d8c836002f3e0e01931a540077dd5600ebb8700120fdf7002229160134fd06016aff3a00e57a38015beed7018cd5bf007cbbd400e2f19a0072d62700cae3d801888fe400a74ded00c7c9650076c0490024faa400710a87017dcfed0067b8290195dd7900a4412f0027448e013b950301096e1d003c63c6017e590f0192ca870023dd7d00b9e0a900e33164016880e200f796480170ec7e013c0aca00c6ea4a01367d790129637700e1c5590156f9bd0091a6cf003eff57018501b60107196700ea7d50000199de0089f6e9008a360d00d18f7800d4ddd601855c1600b43571012b8a98002cf0830021480d015adbd90058b65000876b1a0047172801073230007a8da1012b7ce70187766e00cd554e00fc0fab00d5174200db7e9b012ed0db016d865400bd662200823bbb00d9913f0044d58b005098a0012957a40053bb21008af767003872e8001f9d5c006323840003215c0175c642014df09700bd4afc0027ac1901520ced004a6ba5003a74f90005c02f000e8c27 5601010 (by decide +kernel)
theorem seg115_9 : go 1572864 14155891 5601010 = 24489193 :=
  verified 96 14 14155891 5601010 0x175ace9009bc7a50109c46f0039cc9901034802015bf1e1014de6f701843ffb009bb04a00410f1100da49e401c9aa0c00a2d9cb007986df01aa605b00c1c1ba00e4e33e008c0a1c00a1a3940132d69801200b67009dcc7f01a2957200364b76013b8ce60041784801d114ab00ad5f4001ba19b5005263ed005bfd9700ef8f77000f091d004d9205007bf0220153d76c009e573d00349241000743b10196013d002d13a1011f3a4100b36c8500f3b3b90099792900dbe3cc01663dcb0101a57e00f04eb200e0fa9d0179968900e66d3f00d58b210035bc8201739c950139000200aa8f6700defe1a0147d8970118b00101807bbe018350ea00beb2c000cd0eb60131e26f016ecac5014ad849010a5c600020d9d4000408cd018b266e01301f380054f3d70070824d00ba4cea0137fcab006a2636002d6731016bc34601658a3600ce3b6d010f0b4800f1803200ed10e9003d1d9100674bb200131feb002b99dd000f299000df443001a483f10077e71500201ab5010b03cf0055cabf0167b182005576f2 24489193 (by decide +kernel)
theorem seg115_10 : go 1572864 15728755 24489193 = 3450187 :=
  verified 96 14 15728755 24489193 0x34a54b019d471300512cd3001cf2370006eba70171cd2900cbdb7601665b06005f28730038b97a000b79e001f9a96d01442d580096f661006ae22500c1f4bf0090982501f6d3e200bd0dd000b8d08900b2d81e005b7dc600367f0002001dea0126567100f4e0050007dd7501bf2b2c002775b3003217620113b0150107f4a101605c38012d0a5701a6dfef009ccaed005bdc5700442606005d0f6f016fe4f500b50942015dd4ee01e448cc01dae92401ec355001e01e7c0121896c0079d948019f5a50007c0a160050779200a62571001bfda400bd4be2011dadf501a5673a00656637017411270107119901c3c4fa00ec08ef008849d601d4babe00daec0900472ae80063d6b900ea6f59006f4d28006df79300148bd5017337f5010c9e12019ab0e20146bf96005709ee015e5a9d000aaf66006fba1b001f115d00cf363100d9f068013f194e01440ce501add4ce015fcf8d00d68c3201ae288c016b8bb2004f66c0014f712400455d990017d1ae01a1e39001356d7901c805fc0168b8760175ace9 3450187 (by decide +kernel)
theorem seg115_11 : go 1572864 17301619 3450187 = 28530052 :=
  verified 96 14 17301619 3450187 0x1b35584023e1fd400f3298701b524af00c07a8001152d660107483e019e8735019135b80005d3ea009f37f1011f88a001f3136800772b3c019606c301ce75420067665500950679003512ef01328b9400bc7c090017815600c08f440091c12400f80525021d6307022f528c0231fcb601edd626005ab2df00b55d3301391c09000fd49a0228ee8d021ec6fb00eb3e930067214c012779cd0124c90b018c6a5e0004fcd801585e7c011881a60224c98c020432f200307f7b01f45e9d00d5362c020d2fef004ff75300471ceb00b9f6a6019465f901c3d68f00ea17dc010d2c7b020e0511011a6da5020fecf80089e45c006d20c5015dcac400849bac015909c901a089d1016e5563002158d601762f73001feae001f3dda801cdf94701aa86640116f54c021b50a2001218e401c5d53501b9a00300682b060025bf48004f6f9e013d3b8100959f46009ca0dc002131e801fe1d0e0212d4be0002132d007e7d0b0011c50d000e0e3e009e4c36015122d902032ab800ef9ece007c32c00160a99f0034a54b 28530052 (by decide +kernel)
theorem seg115_12 : go 1572864 18874483 28530052 = 13359989 :=
  verified 96 14 18874483 28530052 0xcbdb75009efedd0230e0ff00dbc8b0000494690256d59c013fb02f0080cea701831175010c2b56002ef179020ea9b401cac0b2015242c1009813fa0019207d015d45eb00ddd2d800843c62019f8316018fcf9900f98ea001a23f54010dac1e006c1bef02136b0e0140272301e502520055586200bfc23601958b3a01deccc100b4d52101e04de00036475900c00d3e020ecb75001465a400f6dea901fbf25900ded69b000b242c02520b1b0036a75e00275753001b1f110072d7f60164250001226a6300fe228c00b0b75600cd6fe400127ef301f492ac02099fc20029240e008736ad004005650082a614013388f801f74b940143097f00b7bde6018cf9e40020678c010f907a0092cf63016f4d0201ceb64301da85a500be862501e1b9fe006d6ad4009153b1013f723a008ce39500dc3fc7021b37a900ac1d440103c76501b86d7b0149f6550064e546000e60f30071c1b2022e2abc01c43e0a0043a3e8020e8c7e001c8529012666ca007b200b01a69d01003854a0016f6cbd0233fe7701b35584 13359989 (by decide +kernel)
theorem seg115_13 : go 1572864 20447347 13359989 = 36904874 :=
  verified 96 14 20447347 13359989 0x2331faa022aa3bd01c27a18002e8807000cc4c600356ea40127164b01dfedf9027fa3e0013e785a00107d7000f5de5c009ece6400b4b366014d428c0104577500e085400054465f015086bf00eba0210038aae60202976d0210b29d009baabc023e9c80015921c000f5a9d9021638180262a51a0017f53d01c7b546013aa018001ecb0b0159807f017c98ef0180124b01c7066f007557740242bbde026bddd90139ef1b017cb26700fdc78101b9a84a015896f101371a510196de82004c41ac011e99a70203a7bf012e1b2b01e188b70225a527005087e700337c3c010323b700dc2edf026a625c01fe5ad9001c7a4f01cc7f3d00ebb62201469f4000e2a057004d5ba0006c42ba001ee17a020f12a600b4511d003c22f400ffbdfd00e625210024e10d021cbea500648a63000286ed00f993cb023253bc00cc3ca400878693007d8415022952d70025087a00738e18022dbbf000ae95290175c8e800442fbe0150fbc70211e0dd0017f1990156796c0154b39d00a369c70159e43400dd215400cbdb75 36904874 (by decide +kernel)
theorem seg115_14 : go 1572864 22020211 36904874 = 38045429 :=
  verified 96 14 22020211 36904874 0x24486f5026b26990202d6b602cb0d9200902f4e007dde8c0257e0e9021b690d006d5a1101d0c8ef005e48cf018e37b1011def7300bf139a000d426e029155c800bd62ec0019acb700b5fb250021dc230243c1b400ca9f9501c784c400c813a50105cbd2005b07ea018ae7c70039a1c6020c08ef01c5b848003d3392020b089902bf92f20286072c00c17aa70005716a0231d28c0116a700011c1600012fc517009d12f800dbf528022c498200975a4100688f0400efc7a802144e79027520b80299601e023a7ded02787d46028ce7e900ab1ae301af416800f6d20c00947eca016c948900feed3e0069688901d2511a01e04360028cb1f00057872c016270fa02723d9902212e1e006ca255022e4efd011da6d901e3d40700ed0f36017bf8dd00118afd008aa0d2000c9eed018df88101fce1030140a87b015487d201909bb20154f7a90028b3b501ffd704022cf4fa0066981202a467e50251f70501017f9900fdb9a3014c0a9401488d300019e046018b820600fedf3501f53b4b0061d82602331faa 38045429 (by decide +kernel)
theorem seg115_15 : go 1572864 23593075 38045429 = 39290505 :=
  verified 96 14 23593075 38045429 0x257868901337c7b013b1a7d00f8748b020f0a4d00623ba6015519ca004b4a8100a73152020f6ddd00a56f32018caa1b0236c32502dcdcba0192bbf902256d03020105ce0065066a0159f1ff005796bd006bd8bf01f93eda0033688d0165501801a9c8e7001b07d2011e7d37002a25340115aa410104f4bc00fe959101a48baf02ce09f000929bea00e7381f00f5e76a006066a101ebf6c30220df3e0158abd101ffae1e01147035012cdc1600cc62ce016996da0144fbbc007ffea302dbaeb60043a8500253c04b0143dd0500c3685a01a2c09500487ce100a5cd2b0179d66e00d786a900215ddf029fb909007ac42d0276bb8102107773003afee20207864c0258851e0142f72b0024ddd8028b986a00b82ae202010c99001a40f000d8ed910172e01c00c4ba3a01248f8900dc08e9009979b5013d5cc60285e52b00e337bb00ca956102b4345a02420a0e016fb16d01bd725601464b8901f4ab4e00752e7901e4363e01276ebb0129944f01e560a300ae6526018ee6a000ea5f4e029d5ea6024486f5 39290505 (by decide +kernel)
theorem seg115_16 : go 1572864 25165939 39290505 = 31889116 :=
  verified 96 14 25165939 39290505 0x1e696dc01bc581800d2f0e1004c468c0165894200e5173b02c2299a02ae66a301b941530230d1a901afc9c00251f0100017af4002f7b7590290b80f02cdb0ee01f4195e013520d7029b1b2501848d01021ebfd10254affc0196d07b01eebe380280667e0301eb1502501d7401dd7f6500e085e7006710f00154b18e0068553700f3ef6d006c18e002480adb0260fcb902c7ca6a001bc57300cfce9a01e96c8e01ce445b008a92500214a59c028dfefd017dabc4001667580166390700e570ac01158068017dfce500eb3a4d007bd4ee0138b9ad0054190c03053f860231257c00e3ecf900377b1e01e8ce040084b1b700be7106014b8c67018d7a20012149af02cec75101d455c20143bc86025400b5028b92bb0174e671013b067300e6d3640307a4b102b593e901c8089e00f0dd86027fccda008404ba020faa2a02e0422f01f20dd7028a5d58027c294502dbcf8002290a6801ccd42a02b020ce01a3d02800e61b1002fc851f00be21aa01871d2e01c62de0016365d50064b806015c577902578689 31889116 (by decide +kernel)
theorem seg115_17 : go 1572864 26738803 31889116 = 10951551 :=
  verified 96 14 26738803 31889116 0xa71b7f0307d72e00fef77200a6a059019ae8e200c7e0e8030c92fc018e378301e3e741024bd40601223d1000ec2f82005149b80199a32201659e610000c86e02f9363202732119029df50c015680df019bc12b0322c893007b3bbf011c6248014a5f560121810101942b9501bc457901d3601601ae479701f35137010c869f033304a000ea345001ef61ea032071b4029e5950029c3a920186fd0801676b8303096524004ac17401f04cf7004523d400b2546001ff147b010fa75501fd5e2e00b9d15b0340280202176c9c01f4b755012add00021535c101d15fe000cb4def0243629f025cc19a031855e2016683a102b3ed8f0299692e00667523008cdb5c013e225c015284da033d3c1f01fcb6aa01ebf84f00beb050031f1e490060fd3d02b26cbc02e735de0133ca2a02af53a902ab86e00309307802334c970328227c01164acf0284fd6701c0dcdd00ef89a802c33da502462ee90087b85f014851d5003073180167f7a80228e28403163beb024d1ff30041416c02bdcea00098a1ad01e696dc 10951551 (by decide +kernel)
theorem seg115_18 : go 1572864 28311667 10951551 = 11821710 :=
  verified 96 14 28311667 10951551 0xb4628e01822d54031a977100b9ef74005f91ae01d9076c00f78d8c0008c04403737017009a509402885d3702cf309e02636d34018c8df002ce2c5200dc00c9034a54be02cb0c31010bad4e020b334e0225181201b76e98025f50010006e1c10111ca1c00a904450359fe4c019b6d0801966c1800df7b33028a9a8a016f11fc00c4e6880231dfa1003d0cf2018cfbc30137e331012e63bf0249565d0325e700026d24bb0267a992003bb26e0295e28501103d7602421b080168a1f3012085cf0079e88403720f4f011f4668000722820168021f00038b8002b2475201f8cbda012e78e102d6b3d9019d52720277392b00298b9000b3203402b2d6c901c565410224799a0050a9ff0057bcd00089d96201f1f2e201a3537f0258866201812aa700b20eba028ba57402f03cc300ab3ef6002c554301157c8600633210018d1d97011956eb00bae1a6006081af026ec0e1030cfacd027fb65301371fb302f4b1b601546b74000c7072008c45230112d99902d03445030b563802dd24f801ec0e0700a71b7f 11821710 (by decide +kernel)
theorem seg115_19 : go 1572864 29884531 11821710 = 21743788 :=
  verified 96 14 29884531 11821710 0x14bc8ac0263846a01a44f2203952e73013d9a5d02c5416b035aeb720384b09c015d4b5002988ea502514bd503b62cd703821f87036e28150149270401b49aeb01f4873a03a03294036efb3100ac8ee9019b88c301efda9c0278ec6c02040ede001021720385f2e103310e000356c0e2025cce2b01d2e32a01d27aa6035026f90313ac4d02bdf3c1018c1aa2003b51c000a1b837011bde0a01aed5a302af26bf0149b2d90114c8d401d4df5800a0d8d90277e1350128618302d02c53027adf72035a4db70084d24f00ada3e80094f7c302476bf60222bf1c012b168102068933028da7dc015efebc021eef4d001a4834015d2e1d025c8dad0357a76000c6ce06020c3c5d0097956c036fa5f3014690400261aef40320ad5f016d3a70032c05fa0041f9e500de485602398a9a01d945e302823c80000521ff015bdc3302b41c8a0054fed002f89f7d023a659100e11c590259010f022be08c025a5128002f6189021b1e1f01a1e140028606560176900e0281190801fcad8400c1898b0297f34100b4628e 21743788 (by decide +kernel)
theorem seg115_20 : go 1572864 31457395 21743788 = 39185821 :=
  verified 96 14 31457395 21743788 0x255ed9d00a3ee3d0148058f033bc52602eb32dc0109cc8b0165c11e024351b600ae0e40024d963800ea9c51032aa5cd016729a80088354503a7e5ca013239ba009e00230026b6a001422f530280f57a02a776800373ae8803916f7502d6962e0167abd70135539900860e6101677cf90336303a0099c8ff00940104024bcbda039f000003a0402a03a6c01b02eb059b02683d1403c424110107b9d901f686c602f5d09f005ebfd50021f3db0102e7610201cd36000ec388033941b0011f28ca026e9a4800f544c5032251af011df54400d7e56302c83ae003a75e7400605fe903839ed00263b412034e6f0c0278db100193c00d03945ba300d999eb017e9e16019c53f2030b3f2801c5cf1f02b2ab7e01e76ff303845889003decf2030e03a902458f77013c1a3000c6169e03432abe02bcd272012ca493030239c201a98bf700fb5aba013d43c1019ea7d8027398da00277e3200bcf5ac034343490173e04c036bde1c0216e5e101ef31a5015a646e01de95d802c5a7f300c3e72602d88577014bc8ac 39185821 (by decide +kernel)
theorem seg115_21 : go 1572864 33030259 39185821 = 1953768 :=
  verified 96 14 33030259 39185821 0x1dcfe800145d3f010b31eb02cb05dd01eee32d034a790f00dff3cf03ec0eb403f18fe90226bc310031a9cc0210c86801eda0b90023c9ce018091d3000b5f8c02448f4100e53a10015dc0f700b6a8cb001598000402b7b0027ddfe403b3bdf30185661a03c5a085003e8c28030b262d0009d49d026c2b43037b06b6021c999002b1098503080b7202d25a4503a1150b00581b8f027942e40130a7570040f53501e0b456023fa0920056c3c7035249ef03bafd7f033b94df01498e3e00d7f0480360e35f01192cde03f0e0ba02b7713c03a42d0f03b3c0960361dd8f01946da8004df8d3001752f1022b6307029a61cf03071f0900a4807102be7ef703a63e930196d44d03a83da7008c8286036e7b1f012408ca0329165b03a53f6e0104d17102baec5e016682c3030ac3fb023d33dc00b27ac1023e792f037becba001848a001083e8b00a81f8b01626111033b84c7007371fa02edf230016c8835014539be038cb11401ed00b0000d924c02cf19f00059e44003568e20009e3700001e82160255ed9d 1953768 (by decide +kernel)
theorem seg115_22 : go 1572864 34603123 1953768 = 53679282 :=
  verified 96 14 34603123 1953768 0x33314b200271da700601b6c02b8c3fb028c92ab0402cda403050db102d12885027a49b6039c4ad1015edee503b98c0a044205ba004c727b029eb3ba00f2560204102e5d03ae0aab0094e810040fd1d00290ffe802d95dee02ef945b0061e96a028bc4eb035ea62204274ec00083ec180317c66e042506df000499cb03b209c001d7e13103270abe037b39b801a320e901ac4a11031052d503812b3800594bb000a02e4b0168b718034f86a402dbd2b7001773b9020544a3010724510383e48b026ee4b80005ab150422bcdc018389fe033d0da703601008007dd4aa0357af7d022b3d9f02e0787b040b0dfb02d4f50c00114dc901c7783c0097c6b2028fec1401a8fde901d9ab480259f73a015429c0040e23550116bfff02691b550257d5c3039575dc01c3917f01995db502d578f40190053103f6c914041ddad40273c7610277029502fd0bb6036ba05b02d3369a0425c9e800562afb03340f9203c01bd7014990ce024d6b810295e71e002c6966033af45d00c25eba04104bd301393c7a001dcfe8 53679282 (by decide +kernel)
theorem seg115_23 : go 1572864 36175987 53679282 = 19503653 :=
  verified 96 14 36175987 53679282 0x1299a250281e016045bc1b300368f18033ed0700379672e033898600128e3ee037db646035fee5a0146e19402861eb30418897e03ef5a9f00028c4c04118197024be02603d292550060f5270138056e034ddd5701d44b1d030dde570054707402c44870012740b90341f3e60184826f01630cee04245f14046e03b70020459702f346c303dd179c039f0f800467fb2d0393f0120359831e03952a570345f3aa00cbb80203d5414d02b7421200d9f87602d709c80304b17103960f22035e3f5d013f532b03a592f7038af8a1011fa1ed024c563801a65d92016773db037cda4a0181402d03a90e3f02cd64c202d4b91200b2371502f224eb0172e6e7009f62e701e3b5f00052f0a601f123f302944d6202f2ba0b03938f07008166d60417528f0265b3fc0347e46803ab763301efa2af02cce71e03d20ce302a30f0d0378039e024208e101459473013aaaeb0445d7ee040f3c0a01cc4fb8021f6e5f0107b45f01aaaa30026802e802d6da0901814e3703a12c100275e7ae037cb414038a69a6033314b2 19503653 (by decide +kernel)
theorem seg115_24 : go 540672 37748851 19503653 = 48225801 :=
  verified 33 14 37748851 19503653 0x2dfde090434daed0172103402759b3503531b2700c4ae25010b1bb002d7788c009e792b031ada4003cd24990293055303b30aa502df719e005a278003343512027897f00072db7104044a790459084b0275744c028daaed0084e71c0448b99b00753c510023905c017fc97803d4bfe60358b4100178a1c500df058b046ed557025f2ea801299a25 48225801 (by decide +kernel)
theorem hit115 : ∃ t : Nat, go t 115 180 = 115 + t :=
  prepend_hit seg115_0 <|
  prepend_hit seg115_1 <|
  prepend_hit seg115_2 <|
  prepend_hit seg115_3 <|
  prepend_hit seg115_4 <|
  prepend_hit seg115_5 <|
  prepend_hit seg115_6 <|
  prepend_hit seg115_7 <|
  prepend_hit seg115_8 <|
  prepend_hit seg115_9 <|
  prepend_hit seg115_10 <|
  prepend_hit seg115_11 <|
  prepend_hit seg115_12 <|
  prepend_hit seg115_13 <|
  prepend_hit seg115_14 <|
  prepend_hit seg115_15 <|
  prepend_hit seg115_16 <|
  prepend_hit seg115_17 <|
  prepend_hit seg115_18 <|
  prepend_hit seg115_19 <|
  prepend_hit seg115_20 <|
  prepend_hit seg115_21 <|
  prepend_hit seg115_22 <|
  prepend_hit seg115_23 <|
  prepend_hit seg115_24 <|
  finish_hit 38289523 48225801 3493 (by decide +kernel)

theorem hit116 : ∃ t : Nat, go t 116 186 = 116 + t :=
  finish_hit 116 186 365 (by decide +kernel)

theorem hit117 : ∃ t : Nat, go t 117 192 = 117 + t :=
  finish_hit 117 192 585 (by decide +kernel)

theorem hit118 : ∃ t : Nat, go t 118 198 = 118 + t :=
  finish_hit 118 198 441 (by decide +kernel)

theorem hit119 : ∃ t : Nat, go t 119 204 = 119 + t :=
  finish_hit 119 204 98 (by decide +kernel)

theorem hit120 : ∃ t : Nat, go t 120 210 = 120 + t :=
  finish_hit 120 210 1846 (by decide +kernel)

theorem hit121 : ∃ t : Nat, go t 121 216 = 121 + t :=
  finish_hit 121 216 13984 (by decide +kernel)

theorem hit122 : ∃ t : Nat, go t 122 222 = 122 + t :=
  finish_hit 122 222 138 (by decide +kernel)

theorem hit123 : ∃ t : Nat, go t 123 228 = 123 + t :=
  finish_hit 123 228 3004 (by decide +kernel)

theorem hit124 : ∃ t : Nat, go t 124 234 = 124 + t :=
  finish_hit 124 234 554 (by decide +kernel)

theorem hit125 : ∃ t : Nat, go t 125 240 = 125 + t :=
  finish_hit 125 240 13 (by decide +kernel)

theorem hit126 : ∃ t : Nat, go t 126 246 = 126 + t :=
  finish_hit 126 246 20 (by decide +kernel)

theorem hit171 : ∃ t : Nat, go t 171 4 = 171 + t :=
  finish_hit 171 4 9836 (by decide +kernel)

theorem hit172 : ∃ t : Nat, go t 172 10 = 172 + t :=
  finish_hit 172 10 513 (by decide +kernel)

theorem hit173 : ∃ t : Nat, go t 173 16 = 173 + t :=
  finish_hit 173 16 392 (by decide +kernel)

theorem hit174 : ∃ t : Nat, go t 174 22 = 174 + t :=
  finish_hit 174 22 575 (by decide +kernel)

theorem hit175 : ∃ t : Nat, go t 175 28 = 175 + t :=
  finish_hit 175 28 1705 (by decide +kernel)

theorem seg176_0 : go 1572864 176 34 = 617079 :=
  verified 96 14 176 34 0x96a7700266976000208d5001131400017c622001f0a0b00155be2000681560027930d001bb5180022c9e6000928b10015be4b0025154e001650c2001d7e45001e39830015bdf3001141e9001eb4b8002001e30013521a001fce6d00240002000523e80014269d0003ac4b000459cf00156cc1000469980008157f0013fb8d0014e787000842600007a3ec000627ca000598c1001ad65100152cae000e26ff001663350016004a00046a84000c618f0000b3e30013cd83000f0fbc0004244c0007cb3e001348c80007af32000aa97c000e7c1800071f3b000d940a000390200003e4670008f8830009576200074d870007e9260006cd5700005f71000fdbab0003fcb200088493000cbc8b0008b18a00062e250002e37f0009d7200004c6210004b0e20007d6df000218a10004d6bd0007880000054649000226840003bcac00013bdc000353a200036a290004588b00007bd20002dd150004a81f000318d30002c88a00024956000068f30002312d0000dbeb0001301900008a1c0000221500000022 617079 (by decide +kernel)
theorem seg176_1 : go 1572864 1573040 617079 = 2217677 :=
  verified 96 14 1573040 617079 0x21d6cd000a64770006b91d0031d6c100437dcc0012c3a0001052c400198e0a003ff86b00221c63001a2611001d3c36004bef890044253f002b20f40048cf78000c9ac90002e1df001f3a6b0046b6b300014179003a344a0032f24e00389a17003a55960047f5070012bea60015488000136cf70014582c0036e5600048cdb2000a8d40004ec227003be5d00018d3c0003853d100138528004b55bb0017979a00067bd3000df6c9004015d4001af0fe002829400036aad1000ac24c002e1bfc002cc2b8000d64f00046611400015e5e003d77a4001b674f002b56340029c5e300224d1d0000d3e600132fbe00076a4500144ce7002cdf21001e5ed6001a9f1c001543710011a251003172000023b1f00003f5fc00026c5b001d6959001ef87f0026c89200265bdd00039840000bbe2d000a4cdd002c3e840015ed7f0028b6550003a90e0025b45c00174374000731200002e8a800342e24000d031c00146c67001b7dfb0017019700131c6a0007fc45001ad66f0028f514002d994c00019a1d00096a77 2217677 (by decide +kernel)
theorem seg176_2 : go 1572864 3145904 2217677 = 1334251 :=
  verified 96 14 3145904 2217677 0x145beb0034848f00007d58003e21ee004e2ecc0070aa4000213158008aabbc0028137c0005ec7f0018ccfa003ec1d9004bcce60017b79900187ecb007e07bb0067ce710084ea32002a707f004288a900036aea0010c23b000d17fa00121cbd0054f3690039fbce00190939004392b9007ec4b40024f9ef00147c300070d1000056b018000057f60076194e0067ea7b001df13d0008fadd007819fa0008f55b00477b6f0023c0550079a672001484150038868c005dc3a10024de5c006c84f90021d1d60057e63a0064a41e005d91860063105400265a730033c759002ba4890021072d005eb02f00353d470061d8880051aaff001dbd42002c3e4200233463005403e7000aaccb001c14f9004ff9350028aa9f00198c3000266678004f0b5f0032675f0053c6f4006456d90066f32000081d0f001857aa0032b6040041a818003b57f9003844fb001f22cd0002521700645379001fae1b0012fe8300399f9b0042ae970026debe0038b1bb001c0b23002488960010730500042f77001fc5ff0021d6cd 1334251 (by decide +kernel)
theorem seg176_3 : go 1572864 4718768 1334251 = 3883047 :=
  verified 96 14 4718768 1334251 0x3b4027003dce8200a31ca00042a56e00b07c57003fb6dd00afcd0c0034b74f000f77b0004c59ff005312a00067bf06005de825005c24010028dd8d0026d067000ff9ff000cd190000711410089a6f800101223007ce5700019c5130058c84a0038c814000cf6cb001e932f009d8904007679d400355bd10024978b0009e78800a88847003f93bb0047840d0015201b007babfa002bc9fa0050307500659d6d0013e02300571ec900248d77006a12770019d9320087f70200940a1a0093a42c007535e300006d32008dd17c009c7a1500079ea9007acfd2007358160055d9a200654b22001116ab0030f7bc00744d1a007703cc008587430056977b00771933009b72140033bff50000dd08004f7a99005a7d4f004090080016358f001bfdb0002570300094b9d7000bde36007ffcf400573cba008083c5005b1a3d008b2d9d007266c0003af2cc003a3292008d2669002989d300491bef00862407003ec9280012b6bb005347fd001cdfdb008f43ff003509e0002f75a800557664008e219a00145beb 3883047 (by decide +kernel)
theorem seg176_4 : go 1572864 6291632 3883047 = 12423370 :=
  verified 96 14 6291632 3883047 0xbd90ca0053f56700db4040003978f2005de0430065fc8c00665394009cb8c200162f7b00e2af75000b882f00a2508a0082ae5500c56eae0081027f006306c6003147ca00c6146400b84378007a900c00635bd70053176200de38720016fb7b0053df870092c07a00c4517f00a3bef8007cdc19005c3ab8000bb11400c669a2007e2fcd002af583005026520035e0230030391d00d4337100d44d4c00b1c5ef00933214006813f30069a2020096ba23002effe2003684bd00d8674900aba27a00637a1100c23b8e0084f0e600cf9fa0008310ca007e1eef009bf6300066eaf70008b5d1007d4261002444a5002582a400509fee0062fdad0008019b00b2b2fb0074379b008995c90016544800ba57e400334eac000e372a00a8ea3700168ae7000b5cf5001f0a680068c89b00bf33c300b1ee99005427e4006aae340011d4f6004983fe005531b80079688d00446c68000039890098f23e00b30559000aca850095c384006d56e50072dcd9001c36cf0069f4de00bebc06003231c8009deb57003b4027 12423370 (by decide +kernel)
theorem seg176_5 : go 1572864 7864496 12423370 = 14849410 :=
  verified 96 14 7864496 12423370 0xe295820031ea800084521c00431f9600038d1b00d64711001b5ff500323c3400206072009c4f6300f3e0e8004c547b003f169b000d17d700cee37400141a3f007dca20003514bc00ad324e001efc6e00c3bd260081850100b55bf600aa3c6700f4c43600eaccae00206ad0003a5b58009880990047529d00c8ec8600b9532a0083559d0012aa7f003421570045bc3c00a21b7500e53a0c00c59be500bb9ab600f87d6800d68e85000290b100a0ea8500eedd24009db09200b3e8b40017ac400051738100199df100dea45b00d5d32800bb8393004db5ce00eca541005b44f500311fee007264a600f76bce009da73700fbc71900c15d8800cfc5f6006286c500fc255200d201cb00ad61710022c37c0029727e009eedb40008721600d684a5004eb8c900dc3fe7005766c700d70aa600bc0d9000b2edd800d80fff0000d8ee00c4a4b6005a9bf90061bc5400e6e79300317df4003778ef008b66400036e1d900e18c9b0004586e007f7f4100363e9100ec68030045fadd00b7e4fc001df26000bd90ca 14849410 (by decide +kernel)
theorem seg176_6 : go 1572864 9437360 14849410 = 17152252 :=
  verified 96 14 9437360 14849410 0x105b8fc004516f20041cfcd013dd3d70007a21e0056a42500ced42e001b5c5600b6eac5006af0b30059a37700a4939001009ade0006df63003bbb23008a5f7e00458d1e0084fb78010638d30095591f00561aac00afac8200ce96c300735858011189940043b3e300978683005f24640054ece500b5c98f0032d0b2007f211e0126077f0064f096007e419e010b060600a91b6200e8c8c1002532510116c93701071374007f3a1c00f84a9300ebdcbe00f5890e003d549e0131d00700a3a988009d0df800a44a08005662a7003630500074bb7400a718c70017999700fce481006b66ed00a45be200ea791401241f1801239e0e009f5a450022e7ea00aa834900d2474d00fdfb040044645f005644ef008da3af003dc9150077c6f6008a11b6012ae490011edffe008e737501084a7600d9c2cd00dce97b00ea1f060117802400f75ac300d4da0400524a32004b0f8a0100d152006fb19b00268f320079dd1800f2e3f000a071b7006798d400c0461e0035f3970017751400fbbedc006f19be00e29582 17152252 (by decide +kernel)
theorem seg176_7 : go 1572864 11010224 17152252 = 1349118 :=
  verified 96 14 11010224 17152252 0x1495fe00b66add00771c0a004d8c8f00b5634f004c75fb00395f5500ea12800176b29e00588bc6000317870078d9790058e1670070632e01742def00b86f7e016ec00701777f34003c681200fd9f4b004c540800a9d7ec00a738ff005f582b007b63b800371b5c00d829b6008634ff00b5777201016f1a007366d50123f07c00bef4ae00a337bc004f916500eef06f00807d52009aff1800bbf15f00e8fdd00035b31e0007d17c002533d100225b990081ca9500ac8dc900d436f401415ab20050a75a00ae327500546be500ae7885012984bd003860c900ee648900650efe0122bbd7000d6282015215ad012db6af00595523014fa6ad00ba60e0003e7c7d00a3d44400e8537e0124daf900e16dfb0070724d00fed3ad012616dd0071541b002aba370082123500a6b96a012d0e37013e957600901bb30128437800ab924b0151774001574e3401445009003e3ccd008a0eee014e1f80001de20a008d8c8900e74be3013c364a00e11f3f00cd8a8600a43974001dabdf0010be8600fddd6a0105b8fc 1349118 (by decide +kernel)
theorem seg176_8 : go 1572864 12583088 1349118 = 12849247 :=
  verified 96 14 12583088 1349118 0xc4105f00e46e29001ffffc016ff22f00e51cce00f3789900c6a3f900147cf1015513b5018554fc00b3591e002785bc017b5ea201a1cded0105cc31016d9c520190accc016e864e01a0c89e00cd3c80018a58a7000cf30c01568abc0018a1ef0020906e0132ac7d00f1005100ac681401791b090010573d0181363e0023154c0093a1f5002e5e6400c79d0700ec95e3002bdf78017e56630088ab1500d26053015e5bc3004f9b6d0070442e01540b5000212cc6016e48ee007f7071015abc920089f62e000f5b26003ca94200eee93700d41a3b00bda36d0161822500484ce20122d38f013b3aab00b2452c006da5a300601f8500dbdc6100f81f390047b62800cea6040002923500bd4fe20186126000dcd773000396fb005a07e400a747f800fcf1c000464a2f010173130114e75c00a3030300eeb61200b81e400011d0cb005bdb0400ed98c2018516ea006d7bcb017ed9f6016817a600c43919000e237c0083e1000123b351008b5f320091e43e002d27cd00f9e63400ac69cb00897ecb001495fe 12849247 (by decide +kernel)
theorem seg176_9 : go 1572864 14155952 12849247 = 19756876 :=
  verified 96 14 14155952 12849247 0x12d774c01b47a0d00c1379d00b19ef501dae01701467af70079f45f005451b8000801f7013da1a301817f2300a4d5ca014322a7012d3d9200aeba110025ccb7000fb5dd004b150d00dea694013092b901b081ef00d6e8c700d08d1a002302d3016628b000a6062f01bf528c0139346e005f483c01613e79001c6a3b003a1b6a01c2ae07000e4bc5009a517900350e2b010963a6007dc5e4008f219100bc7aec016a85bc003ab8e3001a925b0124fc2001183feb00bc8c5b00d7ddf500bdfd2e003bd33500b3300e013f21a40161959a00ef9c84011351c401bacf2f0129dc8700ae999d0008f76900ee7f8500758e1501556bfd006c33a80081ee6000604e33000b6e1f000fc43000543afd00837a6e0173853400039d97008b0d1f0024b713007ccab5017db9840132aae1013220c60148a79b0014feb701522078011b221e00683229014935d900289c26001caec5002c093b00f970c20125a5a100e591b0007e4eac0124b75d00ca89400004ad1a0023f7c80005508100fe0f7e0038337800c4105f 19756876 (by decide +kernel)
theorem seg176_10 : go 1572864 15728816 19756876 = 23964039 :=
  verified 96 14 15728816 19756876 0x16da987006a751c00d0d2cb013c127000fb62b80003cf2e01b03d660040d6c800e33a1d016a2aa700d3ff58005732e600c1b07800bd20bb01caace801508f1b00a452ec0114d93501023b890051801400fdc88b0031ff9601b330d3007e20a901df20040056dbdc01138b8a01c343ce0196ba2300d4241c0022d41a01820ca5015790ca00fba69d0152467c00cc6716017624c201689ede00a700fc019000f2016b199200de23b100b78bd3011d08a5007b48e201bf73de00dc319b0091de81005a51ea00fca5140052b92c0107916f019f3b9200e43a0601305b64014f2cc300a7c64600f150fd0119e3400112c3a7004ec07801c68a7e012ebeee00e2151a00519ae3006940d60187c0ee012e7c3a0174dffa0172afae0162874c00e66a75015b63d601d98e2c018864c000fe5cdc014c607b0062a6c7014ad40900384cd60187ccf301ac6271012cec69014035e100cd12e9010ec1b300fa2d9101671cc300a71871000f2fcb00257c65010b7c040041466d00e817dc0017341c00a204a7012d774c 23964039 (by decide +kernel)
theorem seg176_11 : go 1572864 17301680 23964039 = 35500925 :=
  verified 96 14 17301680 23964039 0x21db37d00d42e220123228701901eeb0224874c0086df5d023b0e6502193b3201cf2e910178364101423e8d01ac3226005b641d01053d93000448da010810e60036b9f40030e3c901b9ae4001e7c2020110c82a00471b770115c08701cdd2c801085ce600a6afb0009a8b0b021bd5ce01160a7200ad144b021daa3200c7925c0010f1e70011ad4900413cae018d3cfd009648fa012539dd01dbbbde015f417d00fe9d9a00652a8f01156c6501207a7f00cb95bc01168931012ab86e01d53f8800eedfc90183043b00dc4bc400187c7e01be9e560225436b00eba15900278439006d60390078f3e90158c4730105a39e016c2d5a005729cf0015b6f901aaa6c0014ec49f01407fb000bf440d00fc16c401f0add20140075000fda8eb00a6cf9e010aafa00088d31001e3cf4301e78fa801011752016385bc02098a5100846f230176063400ce1bb400fe4cb5017969110168388201be7b2300c741ae0204b41000f004cd01d968280058116200a4d3fb00be3b7c009252840085599f0123a5a0016da987 35500925 (by decide +kernel)
theorem seg176_12 : go 1572864 18874544 35500925 = 5612449 :=
  verified 96 14 18874544 35500925 0x55a3a10221e12a00704ff301b2701e022696e601f683cb01a28c8b014ff0fc025f34da022d003e01576d69003e7fc000fe5e120042c3b301254cf701b2cf0400905845019e22ce0210fa2d0025542001f79fc30115cf6a02298c5e009eb36e005871560192b48d0134b67b0176a95800328ed7025a7574024c0f2000d02db100e6ed7d0200e8c30046f381018dd606003db6520226b0ec01c6d1840051103e0224a48f011edce20241168e00e68fef000f221b0086766f022bd94601d04605004e12360017004e005d7ce3023780ac025558610250c7690074492b011ee45601e94bfc01b6fb5c0092113202024e6501db53be007c53bb02099df0013b4ca30032cac700298f21012777a901644b49004c48d2010ab2100187fdd700584e910196ea61009ddf4b01df278c0172949701a2078c00ea525f00ee991f016f94f300dd9563007bcc02002e28f90187cf2800212d4000f3563001029e9e0130076201c4251d01c46a0e0189ef8f005f44b30108de24002bbeda0074b5cb020f3d8e021db37d 5612449 (by decide +kernel)
theorem seg176_13 : go 1572864 20447408 5612449 = 25250572 :=
  verified 96 14 20447408 5612449 0x1814b0c015604a2021b47c80100d96a001581fd008759e901e1bd0c009e548102615d9b028ab051015ea758016f1362006cb395016fb4c701acadf30121fc3600fd5c1d026faaf20101e44a00552c7000b35e7601e1843701624255003905af00105e7a01674f27012e1bc5014ec3cf00d9716701ebfdf50178de240200254101d935740136da64020ee1d502360b1f01e39adb00a0aecf001160c201bfcc5d00dd4ab40223290f01d21e380038a74001f9804200326d460099133201d3c5af01f39a1c001f8892003f3f190021c220001924a6001263e8005f930800be33710214580f01764eac019d58b300129ccf014dc79500ccbe29001a1aea027a807f0223f43f004154c100721fac0098967d0166db2601ebf485014218c401fcf0d900fd3c8201e216a700267fd1006329d00245bd20023786af0167bf0f014b12a702412ece00e564630037ec9c00a96cd60002b80201c48b8601f4688b016f993500f00bfe01017f450252c0a10110f493016598010175f0720117eb25015482d10055a3a1 25250572 (by decide +kernel)
theorem seg176_14 : go 1572864 22020272 25250572 = 46832846 :=
  verified 96 14 22020272 25250572 0x2ca9cce0286588400c28b4e025dedf800bc56be0131b20900f8d6ea004af2d501c89b540031817900d0b6d500b1df2c0092dded0229f0e6002ef4f701586aa500fefbb4025a5053016eb05401b768e7026ba0c301be0ee8023c20050185deda013b17fc01eb8f8500f6239e02ae42310109a2e401876a4c00afe8f202807906010262a101bae26b00d54f4100552e6002534ffb0095b606027280ec02b956b50230826f01e595cd014cf18901233d1400709d4501bb620b01a9b8350148637e00c58bb7007e0f2b02861d2101f3d82702a6da54015597c402485efe001e108c01ce469401b2b4f800c62ead003655b702a12e340154937501c474390133eebb01734fc4013d90b200bdc4f9017058c5012a446d00af830500bf37f2014dd54f027b26ba00b8a5430150cfa00242581901c87c5f00c2a9af00c3e9c2016031c3010c97530058db57002d9b4301d8f53e0190989e025d49bb019d4a8a00fa931000fc985002713e02024307a00166546f024999c4013365a2025e6b8400acb6f101814b0c 46832846 (by decide +kernel)
theorem seg176_15 : go 1572864 23593136 46832846 = 22876802 :=
  verified 96 14 23593136 46832846 0x15d12820055d06602c0a5c50225d338012f099800e4574800f9b52402ec5f5d014bdcc40044e0fa00f61b6c0206d4e701783c0e019edb6d013cc4de028cb4e7017bebe10186fe1a008367f101b316bf004eb5bc0185391001aa109900630b7500b72c6801219ec100c14a7300eb216b013280cc01cedb0f0038bde401d9f68b012d2c0300162318008dfdfb0018e18700f3ff68027c246d020d6b3000024d1a01fd1fa201dac84d018cfc130103b6b5001bbbbf015a2f1a003b2d50002282f800a4b9e3004e8a4701eb536002caa83400b9999a02a03c5e0079b4bd01a79fb3009e8467028676e702751332003365d1024c9b080173809d007f7abd000f96700147a10100d2a19a02c0246e00acc66400601bcc016127cb02d6cf8b0019016c02108e330066fb890128031700625e2c000d2350025619bd00fc88e8012cc62d0101363100f032d502a7505b012b921b0183612e028534a102880ac600fa2bfa0269baf101e15d6a02aaa41b00a64f7b00d6eeb001ecd2ff025c27950150267e02ca9cce 22876802 (by decide +kernel)
theorem seg176_16 : go 1572864 25166000 22876802 = 18793753 :=
  verified 96 14 25166000 22876802 0x11ec519005cfde2004e79a302c9ea8600e11d72032d79d702762258024fa76702b1e3b900b29c9601379d67015cc87d029ef2ff028b68a000cb1fe000e6096f003656e0028274b803261e33002b5b8502ec28dd015af7d00254fe140297855702adec9e0268efa5017acc1f02dc0f5d02c08134006a1cc000504a7700c73a8800f426410191b4ce01f8f7e4028cef8901a23d71029cddd100a43c5601fdfb900287c4020103fef40275212a024115bb0178809f01c78f3900ac4aff011c68a100438e0502de1edd019a0b2702596d1200771d440273364b02b390db02cd1c0a0045e94b01a981ea012987fe02815beb0113204f011f4caf003a9c2a0138b15800c195ec01eb535c019d017b02e7af8e00f3b76702d27a4a00823efa017f41a400b6e66901b6d580016ee8bb00572af401a2f8d80092ebf10210d68201be085402fb356400a5da7f0200983c02619b7602e32fb801325ce402327f04024031cf022737aa0130cf6d002d4d8901bfa5b9007c2c630237bdcf0039fc1f00939353015d1282 18793753 (by decide +kernel)
theorem seg176_17 : go 1572864 26738864 18793753 = 26605143 :=
  verified 96 14 26738864 18793753 0x195f657024bf1080021cb77008aa03c01a51a7602ff2682008e83800084c54901d51a5c0221969500b53eff01ce859e01132898019ea76600da0e0b033d82c500f82f6f0102ca71021de132013dad120043eeac0149728e02f46ea20216a6f9000ad79c03355f4800f500c80074087e017ff60100084d7301c5ec1701c0db6900686d26003823940098f97b0337fbd002186ce20000214b027a44c100069b3102ff16c702585a6f009afdb4030771fd01506ca7002808e002746d970337775c010d40e40165a59700e394650082e5da030086c10293150e00f02992023fadf500cf48d101ec08c801a90ec601db762100ee085200964da001a4b84800cdfc0701e4fa0501e7978102faba630126b61d0069bd2902239f8d01e709b90177e5b8021a3f3a02ee85380121ad50025a1b5e00a6765c01ab3b02003a755801d0f2f8006c534d02331daf00249198028cde4c0313febd031f79b200c372b101aaae1701c30fd101aa73520303fb270008a6bc027e2e5b01b7ed38024ff4750157b4d9011ec519 26605143 (by decide +kernel)
theorem seg176_18 : go 1572864 28311728 26605143 = 55667000 :=
  verified 96 14 28311728 26605143 0x351693802c9c59901145447001f107a01d674ed013810580256f004037c14d3026373d2013030bd003fbe0000e32e6b00c0fd4a02ed16410218a7b80360d1a40380388801cf5cb30151d3f8009fefeb00f0577c02b291d30024cae500b6f6ae00188d740368e13e0111db07010dbc8601c3ffb8025294900376ab4e005354a30243a4660140b5b9027de1b3013a5ca4013b5a51023f0e3b031a64bd0173eeba002f069202631d1d016b99e90058f1d502114fb7028f54190243cf4601c5561d0226b352000f74b502a3b5dc0084e87a02e0aadd01edfdf600766f9702106c5c009bb3960362d332000d0cde00dba4690166d4af02a1ac8401c8f92a0145e5850205a49002097bec0117ebed0081c016010f7630005e1aef029b267200df0d48009e3cbc0193f13f0141dc4c007eab42013ff4f102821e82010deaa8026f1c9b035db7d201da6e3d00d4444201f0d1b400a7c909001c37f4012f1a8f014889790132bd72000aa799002801f10071c0a702d9055f0050716b016267f5023def140195f657 55667000 (by decide +kernel)
theorem seg176_19 : go 1572864 29884592 55667000 = 48519609 :=
  verified 96 14 29884592 55667000 0x2e459b90324f600036a0e4601e55f3e038ac16b01bc1fda01854d6c02e888c001fb4ae10181292000d4627c010d1f1f005e8686023ccc3f018d261701b133e101c671fb01709d5003633eb002f2148c035c04c002396003029f754e0027be030170c7fa0322fecc0362c7ee02bcd2350034b5f701a1fe91006e43950034c63701f5e6e9014099cf0307c7a30215c6eb018274cf0277e8fa02559d4b00be1fdc035f85680115e4c8020ecfbc01a08a5300d3daf101e0e67d00ea021e0226de8e022be05401deddf000bfe04a02ca2326009cd89401aa8d5e00f4121f034844c3026ac27401289794010068e501c36cf1037bed5c0214abba0236d7c0009d73f4018e338d01b9425e029e7efb01933af3037b947500877a970034d76b000c080a00d6fb260316b082035de7d2002b64820199b7ee012ab7b101e6617e037ae09c02a4481702bbb0bc010410c902e302a201103145024176f202b8442b0333ca0b01b4e0ad00f853b301ea1ff501cd615f02075593005994b3036e121302fba21b03516938 48519609 (by decide +kernel)
theorem seg176_20 : go 1572864 31457456 48519609 = 37599181 :=
  verified 96 14 31457456 48519609 0x23db7cd02bd140103dd6e4101fbe5fe01700e90001ce2aa01cf36e703ca6a610053216a0085b5f702acd4b9030a78bd038ec97a0114385d03324ddc007fda9e01edd29d00bfe42603db7b960056a0e9035e611c0241b9d003c5079d00c4e8c50080d044021c4be40010f98400a1c26e024e34bc00f5b5eb00ebba6700c86bd8009b536303d6e4c9028142260276cda200f5b18702790b47001451e6032dc798034b329f02030125033b39580170b22e011bd7b7037beb2f019fa89a003206cd0252bf5601d00bff00d0eb440181002e034e425e032aadb30088b6cc0173a5db01384885035c60e20072cd1201d7b9d101ef31e20123c9f901d7980803c4d7c001c0891d02028cc8025820da03a853f6031ce83601902c7803120a9f02da046e025f1ec80040418b02c7e0f1008870050312dced01329a080167467b024609b701d96857037fbb610143f96002cf3dd801213aa20345e1aa0219aa1301d3f6f8022eb1ea0292b92602fdfdea007a87e7024ddc7303a02d5800a892fc00d66d6702e459b9 37599181 (by decide +kernel)
theorem seg176_21 : go 1572864 33030320 37599181 = 38798396 :=
  verified 96 14 33030320 37599181 0x250043c00b9df31009d45070220e77b018e5213000edd5e03340185033be7770254be2a007bc92a00f0a7c500e356dd032232fd03655a4800d5d1040049faf601da19ef0058fa6800fbd0380354ff4f029846c401b3665b0374313403f8a0370101d29703ebb5670001c9ae01174b3e0283cd4401806a9a02e48f9102f804ef00933d0b0171e0ae0261aa7603340152019f2b970328f708016dbb8103a8ca1d01ac94ba027c34ec0217634f021cfcaf02ec278e02101d2a02c0c1db01a861c403a237c00178bad40074349902984a39040433e800ddc10f02405085025e9eb0026f255b0222def000a3c77d02df939903c3a02202e8b34102bb699501949bad03e14f6c02e364c800da4e400190964702aa166f0006ccb1031fa75f00110c4703dab9ec03dbe2c30329fc3600c8403500bb550003c8938300600e14029663810317fa190248ff0a0099526b03ef2aa101b9cca90030695100b2d82403f390ac03ceb48a0050f94802b9a050018af7720160d34e01180f490004380c03e67774023db7cd 38798396 (by decide +kernel)
theorem seg176_22 : go 1572864 34603184 38798396 = 68611349 :=
  verified 96 14 34603184 38798396 0x416ed1501e3c001014b71a9040dd55f02202aea03ce65d4030907ea0444c7d4009f7017019a720702948dcf007abe740026ed2502fb5f2b0352231901f8578201ac2f700133f22701259cd5038d1816031584850119b9bb02e6cde3016eda85037be665002d2b7e030e694102b871440060a2e400cd792702a12eb303a2030b01114c0d0379683e009381940379751a035bf6ba0255ac6600340f3e01933b2c03620f4c03bcc5bb02d8d92902356dbd0222c0f40420054d01668a6b024ec7a001ab50ea02355b84000e0a3b01c3067801d3b20703a0f60e0198a3310397471d02066f16010f7438012c5a0c0159bfc903e6672e0075efe40378fcde03a48e490392ca100358b68b015d12a900465812010eb53d00efdc03042a5c8702112c2a0184c90e00e64ceb0249bcb702a72c7a0287d0d4008bd5c3011f49ca006655c602dad8c80279378e00f913cb03ea58ac00015f400417658c00d88f0002154b3401c92e4c01fbaf38035ebbc9030e2742036799720150b5ec022bbdc901bd00670250043c 68611349 (by decide +kernel)
theorem seg176_23 : go 1572864 36176048 68611349 = 31712538 :=
  verified 96 14 36176048 68611349 0x1e3e51a004d362a02cd1d3e047af89602813d930433779801ec30d500c41c3402a466c203b9891c01ba57a302161bce0220e1b8004d9b8c01bef05d02fc13660296021604027de7025d22ed036635e003f0e54d0311e404031ca2e9030e1fb302a0e51103f7c74f029c0e7f02ce540001616c9e00527fa202e4e49f00fb8c370381669501ba2e3401f9faf5032b17640360802001ef084501cdb35e04237824012acff703e37f0703babfe802a80dc3016fb53403b93cc502cb615c00f1a96800b00420029d175404216f7e04496c7101ebe91a0229dcc40326df820417083802c01b16031d3c7f02aaaadf0331a5c80386587400f00f0b00e2192102acb7e30174237d015beef10060600002d58da00053c4640432e90100c09278043c6ef8000f83f4024ac8310042803d0201042f03cc550b03ecb929012e18a1003564dd0168de760262eca101498bc1007b588d03bea12a0123dd5e0325b83c0256f47f029d54b800dc065303af035d03e0b59a007b927302a4e04502dcb99301c52b800416ed15 31712538 (by decide +kernel)
theorem seg176_24 : go 1572864 37748912 31712538 = 35842311 :=
  verified 96 14 37748912 31712538 0x222e90703f0ca7903ad4f1603f33c5703de952702cc538a0204b6c700d1883c008344de04a1f6ed0430d080022e3cc60297a91402437eee00be8b6803d5f6c502139d9404356c3702fe914400bbcefe00d23e5a01f3ba93014b549000b3b16a0392bb6201887b99002ed77703d9d05c033c513d01bde3ef029ca30b00a887f20174cdc6003bbf10014019ed0117e05d03921b80018c30f70253b23202125473017bc83403cc1c5301753afd00ae5a39017e84a6042b91ca00471ff500df9da6018cb06f03dd1a6a0232462e02cc1b5e02b78a0f008a0c230315aec202f8b6660466846800a69928039c47b201529d7903e78b71031d72d1001c21a500722a750164dc5b024ac43202cb45320438895c026b326503be8b2900a28a810074a2c0047398fe0073274802e4fe6801057ab7026240ae00188aaa032c3d6c040d9a440417c9fa00b4ed4000ea854503ef9bc1026a6dbb0085c5a30434d1c203e37c7703f3de110091c121003896f603ce567701ecf9a1009231c102329cf5045a341a01e3e51a 35842311 (by decide +kernel)
theorem seg176_25 : go 1572864 39321776 35842311 = 29619308 :=
  verified 96 14 39321776 35842311 0x1c3f46c03e35b080280ae0e044f174a019d3b4600408995031118f104caa84800d3e3d9017c9fc9037a984c03a839e9018baf800117bd79038a3f4101461fc003b51301039f84b8011d02010445cacf000890d2005052080249aeb1023b26b403f7075601c2730002550ad900654375007543e80035357604676e5f0193adc6011f1c9101543d3003aff4a9045aaab7013cbc960337bbe2009750e201720b04022b2ff1010cf15d003a8d3a00c172ad034be8560211bb450047f34e048d6fe20265b4f6032ba04704c2917e0001a0aa024d2fa103b8d28404bad55c035c21b904c1cf710120ce6a032ad74b04462aa0014da0b0020ce12b03f1d6020169568303800d50024ec83101c4909702f1f15b0192b4f203d2b84f00332eec048e020b049fff6f03202e9e009b97f00406751d04294ea703d32f6404ae0c7b02b4b93e009fe7fd03a8e5b90479707d015aa1cd037780bd040cce1702e5b1eb008b33970265c5fa00dae35d02502387046d892a00d059f402f3f4c500798ce2030124570222e907 29619308 (by decide +kernel)
theorem seg176_26 : go 1572864 40894640 29619308 = 30356223 :=
  verified 96 14 40894640 29619308 0x1cf32ff02e34f100391ed2300e7142503f2a4ce0231ea050205649e0131294b0303358300e13a5303f5d1560451a0ce0384c28c02b1e38302bd647101dc54bf004aca9e03783a20006aa08900a1a7d903bcb9ee01c916d501a5356602c4dadf01d65a61030afbb6028a62f00234efbc03344ce2028cdc58003f9bf500be9e490475988804839e2c0241793604a4cca40436849900329ea002dd493f01ee85ec014c0fd100737b5203e7704903d169e80389e18b0443329c039b4c8102de009600af922c038c53fd037979b600f61e630392629203065fef030a007401eb3324024ca93d006cf730010efac302b3696e0282b86f00c1a6d6025810440415cbf90443c2eb0177de4304345649004f570501a4c5cf0155735c01efb45003ea4d9404873fb600abf2290267529b0098b01201a48f2a0089da9100f4008c010c697203e7f30601b4b0050041bc0100d6a77c0004607503b520d90175bd5702375b18030a49fe02bddfa300874b5800232fb902d020040146d552023a2e7e01fd4f9301c3f46c 30356223 (by decide +kernel)
theorem seg176_27 : go 1572864 42467504 30356223 = 67186048 :=
  verified 96 14 42467504 30356223 0x4012d80032dfbef038c691800d51f1202942b77031cd20e04709b9901ca46710071ec0101a2b88e036c1f5e04983a51022072ec00c082900120e8f7028d59d8013605ed0212b6c00032a331046d45990454a33f024152d604811c750077b1a103d0c3a500005cff0359fb8604c6648a027aa21a02dc1cb901553fc502818c1c00b8c38e0362e78602d5d1e202e25f67048d3d2c03a01bda041ed90703d7cd4b017234d804fefef0003f37a502928c1d02f888870245ee8b006b5a6204ea7472007c705503f8236e021cac1d04032f7d051367430379afa0046efdd1023b964c02fb6904048e04e503312c59015b9eee02ed337a0501dc3804ee486a0204c8a9033072ab00e851d901fd61f0046b4ffc01df4fd20042b64503e66d44010b606603e348520511cabe00083ecf0481e96802ba945304c26d9c01c07df20301689c04d708ce014770070316f12b004830a203708a160015325f032984d8048663ca037e60f500f44ed702b113880481c61703215dd1018eaee102ca61a20078f85b01cf32ff 67186048 (by decide +kernel)
theorem seg176_28 : go 1572864 44040368 67186048 = 35552311 :=
  verified 96 14 44040368 67186048 0x21e7c3703317601029f34c7054459f901595e7d0126aec8052f1d260408a442051faf1b05605d5c049a7a57006d6dc6014f8baf00a8472b01ec158d006f8aeb049fcf1e0505da310543d11d006d118c00f6c736051f7ede04f9f10003b052db009c202002e67d5a0294ae8b02dc670803ce12ff0553517800359a72024cbbb100b7fb36012d1c3a00c016b90036e3e702c8d408046ecfc503c9173300b4848100814f3c04282d12055a888e039da68100a267b304931a9e00b7935e03ee77520370e32b03117285048de202006e7987003e214603c9c6ba043987df0122c9fc03d0c40700fda34304c46e7e00524abf02f2d5c002f2ab3b0211283603b056910011eee903ef4ed1054b704a0090144803f6b7b6027e0329019c871e044b470b04c2129d00387e9f01c6d2930506e1f001279a7104ed4db20101f1e2020cc56b0081d7b7008a1c6e0346d22e008be07900cc4a8b008df8fe005cb0150220389a038027ea02b7ce3602deb9dd00cfed8701adc2d401bbeb00052fdc710196941f04012d80 35552311 (by decide +kernel)
theorem seg176_29 : go 1572864 45613232 35552311 = 88833264 :=
  verified 96 14 45613232 35552311 0x54b7cf002dfac680088f32b012c3bdd048b27b9002b7877030833b500c15bd004d253a903d099630373e0920209f0d905849a2804ae045c0463b05d034c608b057e42f3028406ef0342f69c039bf478025096b30231a8db01fbfa300336d88801c2ad5d03088a9e039c6d3502833a54053ccdba0123648901b82c9901292e2d0290197a0443f21504bbadc5038b83c504b6e3d70486ab4a04a4702d02e8b0e401adac7a0371a8aa010547c900baafb704021dce005781110502f84302ad299002d0059500d3edf204446732010df72104b5422702e5a70301aaabce01fe860400ee60b70540bf4d0313b54c023605b50557ef7b008d062b048bc778049f7dff02aaa085045613cf046c83720069c037033f829801da166c04faef5203741b4203f2c8790475b7b4000c071f04544c4e04c6b92f02fe1119000ab5e702ce35a40070b23a00354fd800a1902802d3d2b003eb432c0270bf1001ab152601c2db180381efc70428a1ab03969ab9051afe1f01cbf2dd018c56fc04c691ed009e7b9a021e7c37 88833264 (by decide +kernel)
theorem seg176_30 : go 1572864 47186096 88833264 = 84540371 :=
  verified 96 14 47186096 88833264 0x509fbd3018a252a03ccaa4100239a9e02b003b202f9da260580dcfc051868ab05798b3701933d5b033309ca051424b403c76fd000719c04050d5a1004806c5e007583e1041bdc7400de6a4900eab46505356d060264b891028951a00025f05e008ea8a6035b50820256951802fe5c4f00ffff66046b64a0004de326000609970304ee73006a165e024ff383040ada7a0411d9b8036587cf01592a75011a0b40008149b400288b5c04c79a5203291e6403c67b09052f52d202b564cb00fc41a203c1a82d014b11c901ee0083036e1251040a68f803b1caaf058a4fbe0293e02c01a8a6dd0470bae103a9286a05100aba0521f4b1004c94e400a57c1a05109b9403b56872005ac57d0506ef8101bf742704169e7b015a1d1600bf1cf202c9fcd80235f2cc058f661301cf6b77024720e9007409e9033008350040ebe200891c6801f17c5b00f738180444bc6802f657570480705904dd16b704cf5c0b01408ef601830c6004a11f710576ca5a03cd650b01f668dd02502b03054968e104a3bf7b054b7cf0 84540371 (by decide +kernel)
theorem seg176_31 : go 1572864 48758960 84540371 = 28084620 :=
  verified 96 14 48758960 84540371 0x1ac898c05e27886014b1cca0238001200729e7101d5826a05d77787055be4a3027748a7005e42fa053551d90542c6ef02ffbb0d00ff7f3f03ae90be0200def300df57e6046bc33a048b07d10435e3d8026f28570515668d04ee323b020852c402c06f34059cde2003cea7bf013ee4ce0015b5bd04c4ebf8018a952604bbce88001b880b008c8cc1039411b904d5bd4d0109930a00a000fe03ae6a7100825b0804e53bf204d384ec05b8b5fd02d55ca101ee0c9c01669e4304510b7a02e7361002aa551404de40240442621f0115c6df00d0fdcf00c6e2f90079b23d05baea8f01e980cd058cb68005aff39600331523025bf7ed033ffa38000066cf05aa75c70340e5ea03d77bf801064ac904b80d6c05b4797c04308c3701302f83048b2c3b022c960e00657ec303c21e530363ce7700c2239e0246509c03203fff01f7eded031ce9d401ae8323057d3ede04f42129009742960252c64b0435217a05427e3502ad0cde05a63d990523247d0580819101c504ac02c123d90544f2a305c6792a0509fbd3 28084620 (by decide +kernel)
theorem seg176_32 : go 1572864 50331824 28084620 = 103627348 :=
  verified 96 14 50331824 28084620 0x62d3a540055bcf30596403904f1038c005a942b03c1ee5100ab7d9300ecfcbc02b670eb039fccb2016e872d02ca4a68044b503a05e90dfe0002552c058e8b11033f498e01f788dd0298370300aebaf703e917880413417c037cdfaa01e3d5e1037f901102a3463e0577ef160203622b0043f52c04ca72bf04473da704fb8bfd02b634d504b989a9016774f0012dd0260322e6c500778e1a03f215b7051cc744007418d50353c4be009dd3ad00b1ac7a042fd7550584099c03ff361b02ea3a310050033201a2f54403f3848f0227bb290573c8320513519902400f4a009760d400eed43801b5319f05bfcb7f01dfce1a050bd26202081142035e45210487f5180026404d057c4b3a0345de2a04ad45f905ceb12a00d5f83b01b3430c039fb6b3044b500a04b4680a036c7f1005f67ce5052afa6900f606c4036b90520372fda7017209f3009eee7104faab120023343404403789039fc8ea05f6911103da75fb008f51be001153b30423a53402220b50031970a903b238b8033035000436001b01ac898c 103627348 (by decide +kernel)
theorem seg176_33 : go 1572864 51904688 103627348 = 36425052 :=
  verified 96 14 51904688 103627348 0x22bcd5c023ac18f0600945f0572fb3605beaf4d03b4c421010c014e03206608026aba19045443ec0397ddb902b694db039a5e5604a5f73305788bdf059335220062220003c0c8ad0094aa9c01c4ddf2004c1e020382887b04f610430301ad740046279204839b2e00a94f36042f12c40341689004e217ed03eae63505494b07015c12bf0191efee012d925b03de669d01a39f1301f2e208026daa430481cce301e6bdf403281dcd001d1a7c058ac85e016d440c05969b6903ec3f94036458d604423bf5013ef44a01528410022558e2013abf39005f73a000ed352900fe9cda057f7f6903e003de032dc334045b2dc1051e002102fb262600ed45ce05206636036edfee0295d47703fe80dc0026b996010c3e670503606a05747571005aec550399695702b89179054132cb01a0e33f041e5621010f5d160214654101ecbda70185400a0563db9203c83838048d65600607fc4504ef18790163c9b20457030e011bb7d805f306210451577b05e0d54b03cfd4e00599341503f502430220c88a062d3a54 36425052 (by decide +kernel)
theorem seg176_34 : go 1572864 53477552 36425052 = 9172595 :=
  verified 96 14 53477552 36425052 0x8bf673039abc43002bad6e014e5e840226a6da0380f9d6009b535d0190b84602d3745102f73f7d00ed237804987055067e75ac044968980067b98b0575aed30143ebc4013d76670607716404c22cf90568297e0634264c021f5fd60400991d02d52bc803ea4a5504bd53da067be9b202c01fcd05dded3501764f3e04539f4403dffbee03b81c79060e692f066b5c4a0560abbb02a2044b036713aa04dce08a06141b5d04c839270373638f004c916804f4db51042ddb2f05a4259104cd00f304d42b1b0453eab5061b41ff050590ae00543eca03be777804abf7b100569cb104efb79a0463758b02dea312060424fe04e5d5e9016b6f4c0388483606028a9b03689dee04b7ae3a0449343301eec66b05091947019c8269003ee9fc003446cd0465032d0568b85d05c280860233b30300d7bd49035e311005404e3201e90931014eb9a101fb24df0663919c049bfc790006633c024897df064f43b7052c36ae06021ce502e7f717063540e302b8a8a3010608c500d228670311c007024c5afb022bcd5c 9172595 (by decide +kernel)
theorem seg176_35 : go 1572864 55050416 9172595 = 83297260 :=
  verified 96 14 55050416 9172595 0x4f703ec025cd4df05e6e779045476bf03673de104ec6fc206abaaed02e561af044d7a0a0165d81d01478156069504e9006e51ab0438b3e903bda4c103cf589600cc0dd904391f6f0483548c0642dd6f0321fde9046f61690582dcb802e1554a052195f901567e9605f2e1480248da8c03e79804065cd59404c3deff02bef49700a680b806a0ba86016c7e3c06a73e4f0366833703c5b5c6031465e80194421a01326b19026f58ed046f450e01bd9a6903130b6203a94d00009d1e64013a965b05014efa02190e9304f596de0470851905935b980226b78804f2bd20006ae8d900274b94015a5e240372452f017583e200fed49d04764dc70541c4b1062f42340459f8380346ff7303a41d5203b2a971039ab97a012de5f002f179260289cbde0299dffb048c3713014de49b0250574e0595a8ac0428f1a1009e282905ee756900edce6f02b7be5504fecbeb044eb3ba03ddd3410319b77f014fa63f02d328520434abc703a6b3b20671912e04c8f4870372d93a0607681f04336ca30184d7cf008bf673 83297260 (by decide +kernel)
theorem seg176_36 : go 1572864 56623280 83297260 = 39147380 :=
  verified 96 14 56623280 83297260 0x2555774040fbad4038a9b5503d990db00b1cc5901878a11000506b3067c8cfa03b1dfe102c4487d063c291000a4a5a40567ac2600565dad026f2d5801ff8671001bdc300589655b05f4043004bc8fa50388c33406da2fe001aad60d03eadd23038ab81d03a885d304c331e204c25565055f5e05041152b403737456046b382a0211ba54001fcaaa004b829904ab5c80041af15604ed32c8034e0dff05797438043faa84028715e905c457a4013239b105af94dd06632ec80024e89102e4a13a018018110354c735047e138c03915a02040ec34101eb8d24012aac830177ddfc00c785770506dced002a373f05fc79dc01a92f5a05c9440a03fb7764031771d9017618e201ae3efe02a6c34d0174d3c604be47c4013967d0062d66d20318a87700628038057cd0b4043c1afa03c18df604e2819b00b6d15b04f26fe20359a90904d71e72020e78fb04c4b853043b3d7c026ba05b068559280419efb600157dc406921703051129a50555f8dd000d2c010245438902fbfbea048efbcc033a810204f703ec 39147380 (by decide +kernel)
theorem seg176_37 : go 1572864 58196144 39147380 = 73278816 :=
  verified 96 14 58196144 39147380 0x45e256000862065048c80c4048b6df5041062ba0223e55504d007e600b4032b02a13f6600fc7823050c5ed502fea74f018d668901927b72002266c9059bdd4a0170a6060399ef90058673e204dae0d706b42af30482db960447d33c02bd6b5f05af496e06dfdb7b01208a160305ce6d046cf21a01b94b280535483b00f5fe6b01d132dd05488ec300350a5a03d7b1d703d8d07402ea2b9206bca2fd0083a71205d15f59023484d10697f29d026b0fc7052bab0f05193e9703046ca5048585e200d3d7e706b7be7703a5541a06c5b09906c8dbdd05aff18c043fcdf00297eca40455962f023ad40c03c8785000703b0b05e8c16804d1bb7306d99349006320d201b9330403487ed805938aa406bc14f30568e39000107c2106d61f6a02cd72f50542e7d4040ac420050b45160078dc2f060ce72b0159481e06f180a70511385903be713700b4a878066e11530394c5440546f10805ba88af0121d012010966a105ae6d81041998c803ea8c3d023432d30649504903175902000292be0341e3cd02555774 73278816 (by decide +kernel)
theorem seg176_38 : go 1572864 59769008 73278816 = 80903006 :=
  verified 96 14 59769008 73278816 0x4d27b5e06d729b802f19c72007fa74c03e77bc004cce24e03d5e89c02a27bbd06c44e4902dfec6100d00c52002f6c3000ddc8b701c6480a0617a25a016444d006c66979055c0869052007c705b81b14026d696901cfc92e02e717290212619a0740282d064769c306a408a302b93471073c86ab02c1449a008e123705fd18fa065ed451031e202c02620d47024e6d9904fb9a5f0004c3e906e7ea0804fb2d8006b8810c0409aa3101a5c67902b5f9c60712df15007bd067053f3b0602ffbf9c057d48110439e4e704a04f33003e6e4b021864fa0187122702e397150377390a0114843d062d2c1e05fb5f850406045601c41ecc018547bc00b0508d011ce7cb0708b44b065395a9069504580359cd9000a623040231d6d00174640e0687acb406fcff9c0240b88a0313c31a04e5c0ea038933b9045e67b303ae110406cdd26a0535e6690561bbe705f9d75601e701bc04fd080204c02210022513b7025b1dd401e28590046a0c8c06eb4f1b03c5f0e2043540950454e26801c3355a06b57330045e2560 80903006 (by decide +kernel)
theorem seg176_39 : go 1572864 61341872 80903006 = 23465611 :=
  verified 96 14 61341872 80903006 0x1660e8b0292f9fd00faf80b00fa3e0b058005f102db1c020642feb704af4aa803d9c422039a2eef0423a72b04c8e69503815029025393d405326ec803e29443045fd84e0600040e009bbaf3051cf2e80613a32f0264932601c5948605ce6fac0188af4d0653f2bd036357d906cef48000d2e1ab0122042e03ddf42a02383ea905aa7bfc04b3fd2b005fb06f05d880c004ca1492035eae3f02686e3106fc8cdf05d03f09069ea13b069243820404b3fb0431902400d7634000c36583053ef0ba01d2ef5504476da606c7b16600add8360066b1a5013433e604a6e00d035d941202dd63e0067f814f025a359f06413378005c73750231fbd902545f16069b0eaf0627a7a00204a03d05c38dd40152814202fb1a3e03ec99b1026803b202382875008eed560595a70706a9173801a75d7805b9abb303d46e2206189973042394f004c16726028281db0570de2a05e07d14014c5ad1037ffe0d01695ea906c26b680720596606e2872305187f780322c4df0257d10506083fb7047a934f019bcc0104d27b5e 23465611 (by decide +kernel)
theorem seg176_40 : go 1572864 62914736 23465611 = 36349395 :=
  verified 96 14 62914736 23465611 0x22aa5d303d78f180206ecad04c582f8009fa2c5073a33290232f90d038a35bd01e64c3102148d2b050f93a606099c4e023ed7a203a3e06a0477c47601b8c0770619b10d00b28f1200399935010966170373f819003beecb0633f37f01ca156e033ce32c024687500138546402c3cde4001d273a019948b3069dee0e042139830160dbf202ffba9506dc137a04f1691f023720010212612903c7b4ca0757e65601ef97f5040285a205eebfcf06a545120168c9550105b26b0491b208042d71f304b6ce17010d16fb029da15b023911f6005c98110455191e04ce7f3503d23e7d05778a6e010dedd60141fb2303abf14900073adb06f52bbb04d4617500be0c96075e9146037b64e700515ed80264f1fa04517dc702409bf8002599d500446b9e0549d7860240e3c305671cfe01a03d82020b9c5a03814fda051630d605d481570363ed91026f0dc806723e3c024cc328010d0b1e07505a7004a416c900b8ee600643e8fd038a911e0664b0f502ac2fec03efcb1b044f994d020f8fb50618769e01660e8b 36349395 (by decide +kernel)
theorem seg176_41 : go 1572864 64487600 36349395 = 51225225 :=
  verified 96 14 64487600 36349395 0x30da289053961e7011de7e906946440041c7b6a00649d31007add080431640e0282dd3a011120d20170af9d039acc6d0637e8950651be50072b85da00cfa823029d52df01e82cb1069a87db01c34c3305ef5f14049c1c2b037744c0007d960f059f6feb055abadf00c612bf052b358904defc3905446c0903431feb05b060da00b290c10065eac0035a0e44054ba89101c83cff074a6718023dff9b04757db1000df5be00f15ecd02df5e1a0260687204b668cb0574730304a032ea00929d6005b896a30026e14d05e77e2f018f543107a72e5f0754a58c0135eef9057611c00169700406f5ac6f07c06f0605a5efb807b5c436023102ee0395030800b4b41500c4212b00445e9f044a19fe042a00a60285516405d90aed04a2e3db044ca026079b4d210534251a058305fb035a9c00047cd673037ad8070335bfb006f8c319046e3d5203ab89ca004ebf690555454401f3f9d2048e59f101aa41b905556d8a0012403800f978e1062cb52f00da8390045af44905040b0705e8f77d039be794022aa5d3 51225225 (by decide +kernel)
theorem seg176_42 : go 1572864 66060464 51225225 = 111647575 :=
  verified 96 14 66060464 51225225 0x6a79b5702b13f04080236c906836ac7050d750e00b697b00117b8520683db05038b0dac048beeed015889b201a0084804c67f7a0370733c021daf36078365a303415617079c6c1c00e2f4c504b167250203d74804b5c02b075aac8a04beef4c07ba20ac017eefcb01650e0c04e4205b02291d3d0525f058029b84e4032d17c10043e4810396dd32079c5e7902ec9ad006e89c8e078b9b65052d10f106f2529f0628734e014d135b06f93f2f0332505301e83b22075cbee6060bdbeb01e355d305c8500d0045ce5502d4c711004860440527c0d9035fef15072442fc03dc9ded030dbf5107c08b18008c7cae05b15d63028ea039069edfce02eafda6066f936a04fa2c7e016d8cb4008209d504fd2c70066fe9e303471eca01344c350069f7c80527df4704db72f201e6e9dc07ad5f14063269bd03e874760180a5bf02413b1a0265e0c900b9ec5e015fc16305b76f2c070a21890427e8f304d913db03f79dc104030f61067b2789040538350428d2a803999c8d00e708e000fefb9d04fd82e2030da289 111647575 (by decide +kernel)
theorem seg176_43 : go 1572864 67633328 111647575 = 105444236 :=
  verified 96 14 67633328 111647575 0x648f38c02dd8c3500256fdc07db8cd2026aa46e004be8e20627efb3019939da06c81205054784830342303600535bf6015e677007b54ee405232842066ce4910288bb4a07cb7c750741b67e034941ef053277c600145c5a03bb9685045494440391d48103fd82cd055b6b4e0715c7cd0483dcc103f7d5b6037a3f4704f4cf93001c5a3b0010497a051970360825967a0491d57705c0c3fd0698405a037dc47902f737ec07dba52204ee63b70166da09046f135d06ae5dfc03bb78d0019341f6053cbabf05b3dca5008595d70382480e0687928b072de9f600d7cc53061d4e2b08144a18021cbbe3032331f400318a160076664403fa226904d425760721445005f451f20398f35c05122e4605b6eb6604634eae01c221be0745165206854cc103161b6f074121bd0577e97a030292da067b120001ba0ae8026a9210056734510803a2f60702132b04cab457041be7b3069de7890257c2f107caf3860248d51f0309336a024739cb0362bd3e0248a11804edbdb00239bd7a032d719906eb198706a79b57 105444236 (by decide +kernel)
theorem seg176_44 : go 1572864 69206192 105444236 = 21685080 :=
  verified 96 14 69206192 105444236 0x14ae358023a12c303a378f7023f5158001df1d90456b2cc02eceea101893d4304793f1703ce067b0451e78f05dbe295084cf8300480d95a07be36d40859fe1106dec12e07ab37540013cb260757d6b3002350eb04ae4c69001bca26019ca4120175bea5040cbed20743c54c059367a107d6d1fb0041c52002a100f2038cc07f0086a30f0534582f0400fb800664782106273e2103f5bc780440b3ad07c08c3707b9b76b078d53a1051cb504076fcd0b022f356901a9e9e9000b9d1d052f050d03fec5d202d1753f00d97ea7075e43f904240d770307a9c5073ca4df0828152007a1ae900596066101f3a8bd026355db003c5ac30325444605d5e3e00794d7f90286ce1d00799a5e004c375e0012a2b206afbecb071c46f006485fc3022f2cca008f25f7053c30c5036aaa9b0829317806c430b7048c0ff005c41085057bd85b04d8a706073f243801d4ea16083d8ddb040512fb07d9838106e65a5c01e97d5e037d43490222437107f2d7eb02b60866008540c4037b227b00c2597c0295a8820648f38c 21685080 (by decide +kernel)
theorem seg176_45 : go 1572864 70779056 21685080 = 97420640 :=
  verified 96 14 70779056 21685080 0x5ce85600393cb000605ebb1022ec3ea04991a6f0212f5920184402e03a2f759024844c706b2b4a10562cd7101a254040109bd89077896b4019fae6106b0cf500690f52007b1edfa055c831200e9e67d06782ddc01c91312008795c60731e19b062d2d9007411fcd04bf514e088ed37204943428008ae61f07f11f7604ebed2c00181f94052668840211213606fff1510190aa680509b90c084194ab0623116c068d731b04395cde02a90fd300f8f3ac0612b2250770633305af399603281c4d06ee415701c987f9025d6aba069a384a029400100533fbb505a8a46d0673d23f0385e2560350f545054ff9af02d2bc7002cfa87101feb4ca072f702a08000fb00789e41f00c3712c03cc902b033b8cdc017672e9015129c0021d0caa06873f4e03ff7c8f071e0b150304250001cf690d0119707c05e6bfe200438748082758360358f6db034c50f3069d31290425c35803924ba107e9acf50183fa2d075c085803d7dd5003635b9607636df5059850cb040aea8005a7395c07f1ca14026b2ee6014ae358 97420640 (by decide +kernel)
theorem seg176_46 : go 1572864 72351920 97420640 = 132208793 :=
  verified 96 14 72351920 97420640 0x7e15899034a6e9506a615b903f8aa1c0554cdb7087cddef0098476202826c0e0424857005433de406d330c800306810006fb8f603f041c9078af977040028660865ed0c02fb0f7701b41ed207e92ff90481e400038a6ccb03d29803029bf07e04ecee600304728c0866451205fab04106a752f3030f41d30765116d04197fcb015332dd0198d9c303c16e4c019d180b014b541e06c8ec8507ea112108a241d804b0515003d91f1701b8b68302f378d704c82b300877a70608af12d600c11a5900de73b6079c91df05dc3bc10151def400db474102fd552601a7a358082ca73906af671b083485d2019f91290563f7ec063ce97e028c70a705ddb8c604604151031047c30873e68304a1d4af00b05ad10790d7970302220f0453e0400442e0070525dcdc01fa921a00aa09df024e966e00962f37081f2beb073dc70800ee665607242f1c075b6e3303c715440186cc670779e07a0368685b04e54739063945c0032c574a07c2507c07a93eab05600b8606d68ac80181be1d05e00bf405e48fef05ce8560 132208793 (by decide +kernel)
theorem seg176_47 : go 1572864 73924784 132208793 = 29183325 :=
  verified 96 14 73924784 132208793 0x1bd4d5d04a2954504bc1d1f061f6a910589a65b07e981b7023b305a02483a3804301b30043042f70506d3bf079161ec07373bbf01a33f5d03af4e560817b31c004ed7a900ceffc6018088e404adda440650a8cf0170158202a1c78601aea16906f21a3d08afc8850851e4af06f8348e04d702d1038a2e0b01e2dbc4089786e60512989a021a217e08e4482e082ae053060bae22042ad9f00199bb0c00c5d9cc080395e301acbfc30217549705cd1e17085043690806efaf0705478c00e9a71d03403eb4064e2b16079110900854307105cfb6d005727c57069e3dd00756ed2b053e1bb1005bf6d0058fb682014080dd0574c13301ccb65e00d279e6088d350f0542aa4a02c21fe906775c2800e0d1fc05f610b90369c53b07cc3f630762dbf40577ae390351bebc02fcfb780077f2530716e1b900c009560542993400909188076458ef054c48100474c44f0774911504a8378c041d670c04ef22b7018c190c0795b46702b49e7b06b50c6906d635330589b36a06c5fc3306adc0fa074bcb0d07e15899 29183325 (by decide +kernel)
theorem seg176_48 : go 1572864 75497648 29183325 = 12614411 :=
  verified 96 14 75497648 29183325 0xc07b0b0290cd150052aeaf0324420f04681dbd026c577302e62f0406cbd889048cbfee0498b438084d26e207a8af4d084bb2fd041c5e05051e9d430570b479073603f206665e8f050ec9d20467ffcc02ac8bfb07f8c69504d3982c08af9fc900ea2493055f776f06a31ca5009ed32a0270536603f80942049710150714208603367e0c0132785606d6e34200fe789d02bdafad081625c30107b3470874fb2e0085d056076952b303c2428c082137dc05c8824505b1422801fa19bc056b134802049449088264e60569d2180148677c063028d908fd0ab701d0c454057f59b7042adf5c08a1a97b00d5720c08bb291a060acf950250dba4090866480292bf0a02be9c3d051835290819dfde018ae1ff01bef94b01d4081b07c3a82b031d6059030e2ef802d98d17019d5c4307db654505bd393307f7133a0446ef2700095f710014fb3807cf6b6e04ba59a40151440f00890ae105731bde07a3ad190271cfa8044aa4920096956307fb249b03c7806f034f46c205bf2fc003ebdcd3014073a901bd4d5d 12614411 (by decide +kernel)
theorem seg176_49 : go 1572864 77070512 12614411 = 118993588 :=
  verified 96 14 77070512 12614411 0x717b2b4027b134f0725fdb101b05eff02b20ab30163b758071409ce0564839a0184cccf088b405c0956ba910090b6bd027f20b6011375ee014bda190724f6e500b83cda00d8a53c086f36fc081881f705c67aba08a37f9905c7f2da04e1f778036141b1061499eb0805133a07a8ee9708694ec506caaf33039ce4f1088e963f080305dc02e834fa06bfdb160653dcca013ebf27060728b501e759c20015fd090920c4f3026203fc0819921f06e5f36306642bf2065e5572071284f20321401e08a421e60318e0ea04dd245b024b24c204fe959f0263bd630741c3a8066b3e0002ea098b07553a6b0695b86b04544a0900f607d900866f4c04e8d38206ad942206cf5575005d8478074195eb04f243f4047e33830849933705cb513303256ea104d23d7204353e8807ac787602bb9f4a08e35c6401f503fc04e7083801358ffb0359dc70074ab81306c5f8b003b60d9004dd4fb805f0a16a03c993d6070ce211086e97e4060499490707aab1073d5f2c03d6f6de03dfba0c050acbfd091df27400c07b0b 118993588 (by decide +kernel)
theorem seg176_50 : go 1572864 78643376 118993588 = 47752373 :=
  verified 96 14 78643376 118993588 0x2d8a4b50608c56f0144f44402b202ca03a56ec308615e150598e8990547028006adc4d103b98365034d5a8e06a329ac004a4272002ee69e016f4d4a07d791d1026a702e0416464001658d1f0162abe501457c8001b20bc902416e52025ae94503a8ad8d0145bef7075c9d13003dd0d803a7eb3202a7d1bd0048313701d9129702d295870727b3e2038fe66b030ec43004ed9654018e092103dd761d0514bcef078a3c5604355677044691650445d961028d8a5406feae82002efdf306c4a5b409370bde03663229085a290b0810fc9508ef374503ad694a00577567001d715303f3f520018f6c2d03307445083dca3a0231337a01685ee9000645280252562006828a350904ad2906083d79068bc6a800fb14d4024669150816440904d2e7eb094623dd0115e5f3075e4667059ab0a3090ca634093f4a7706b1adac0367249001f6a9d400ab096f032f1603079c26d801beff210730838c040e86ae082a334d031bfa4603bca32e04e784d3007668760927318b017926ed04c77a9a072b51540717b2b4 47752373 (by decide +kernel)
theorem seg176_51 : go 1572864 80216240 47752373 = 62141837 :=
  verified 96 14 80216240 47752373 0x3b4358d09120a8d04393ff70514c79a04ffdf1906a49d1a012d791c02db2e6601801d0101a5f07b07bb555d077335d906e09827044bab5d086f4539042c796b02b8ad410120b94600224e7907ce2c3c06cbff7203272be608add57a07c7aef20061796d042bfe1c03a7b65502841d6906c39b2603ddf6dd091ad9e00603a49104168cc7067e2feb0936205b07890a3701c68a2e098452f7018f71b80964734103b8c64e0642c5cc029a983d00b092ed01a9263106ee471e0813e8590193294205251b3e0250d85703ecc6ce07a5c4a50628900a045d222e02f946750698a4020320e25b078942f10298729b097f5c54019bb883098f112b02d77be20059677e0375a96b02c5c65d093cadb603ba269305200fca06cd0bc20326f0d0052e037905bc65220947575a036420f300d5d00e018e37cf085e25e2019a596e04aaab4604faf9dd03fe7c070968cba40884dd7203f5c30c047d9481023a43df080331fa073be4a0026fcc3104fa158c054e9a56038c9ba2066ec72104efd8dd00c8193802d8a4b5 62141837 (by decide +kernel)
theorem seg176_52 : go 1572864 81789104 62141837 = 64924770 :=
  verified 96 14 81789104 62141837 0x3deac6203571e3f081bb2d1068b0d0e039281e709be6803050a932f0682e8340917686406ca4ba301d72d9207edd16a02521f9e057fdb5909930a0c056087f204319cc700c147d700bf388104e97e6c07f645ec0026d806026c1d83055cb3b401ed89ae0806d32509d7f3440775db27081c80ef02e0d59807142720083dc09606d18a4609a78b9304a57f41004100ce03fefeb5058fdc1c081b8ff1082bb6cb084145c50775fe7306f4201a03eb748000631a9f06752ac906614da30419be6603b78b60034ff3d0007ddcd8067a85c4019084a90044a52909b917a607b52f6b03ef80a6031bcb1104ee21670245694706f27fbe0109e85302795192044adcce017aa7aa000bd75c038a642903cd14cd08e87a790787088e077a5b4808efea09069978b20365630107ff547b038d829d0777056f01190fed094c46c105a153ac06c868b100efb2870325296303a70e7a04450e16051c51bf088c8660064a23db04b4ecf101b3fc3d020763d50741b09308a369b0037a0b0c02ce591501321e7a03b4358d 64924770 (by decide +kernel)
theorem seg176_53 : go 1572864 83361968 64924770 = 25775551 :=
  verified 96 14 83361968 64924770 0x1894dbf0777aea004d7a78706c2d72f02a2fcc006f4a9140011de7504a4e476085cad8802ae09570280d62c027984c101c916bf007d0f4a093b7959069f1256089397560677a25004f9c8d208c1e6a306de18ed050386250199a9b605fd01c30927e9ba0527012b09db1a6e0809096304731fbd08c170eb03ae72f7063854bb012448cf0134d1d4043a5cdf06281fc6097b7544062b80ea01124248057805bb022334e603815fbd06cb152804cb31a20836614502a052360811d61203cb245e00c16e4407eb472b053bf76e06ea179c08f0fbc902a78d3604fc983509d4bdd303f2bafe035a3d8c0195f9d708824b77079b934609dfcb650306ac81088aea89054a5a5c02dac5b803afb84b001b746108f0cbdf0857d679094a097c08e2f4e602703e5609d7b56908f2dbd504f2166c075ae2db00d6f11c097b0bd1028101b907f13a4a05f9ddb600fd4b7509f08fd2055f4c7e06821b0f03422ba400e7072305209f35093b239d0071423d01098625039c953c0101aec7056fdb8e00de38b603deac62 25775551 (by decide +kernel)
theorem seg176_54 : go 1572864 84934832 25775551 = 43075474 :=
  verified 96 14 84934832 25775551 0x2914792010afe71010d92c7043374f007630cb604f5c17f09267bec054ef54a0586c66009283db1008af6580629134102dde6de02051d9d0257ee7709a0624e0963e2ec02e738270a1eda5d03e57db3066b8a5207a5668d07c4c64200db29ca0a37e6ea03c31c04055de25f0133bd9305cd59a709fcc020005f56870138180f07db92070886336605af083a085427a500cd651307b856c2085ef755010ec359087ca896081df91f097965e909c63c0605671d02009a822106a6e939059333b10822207f02cb718b005cb4f608cedce8004ff930083b401a071cca07087ae7ff00c53a7004a581bb0392554e07998fc304f9e99409b12b5607de0aea07382b3003326e0405f2fc79015328cb081dfe58070dbad404517f9d0279559101747e8c0788acaa08ea82fe00c9f482005d435f07f9a1c9017e9cf905e71a6e05d00572006039ad042bcf5f0563839c017351c202e8bf44030167cb064a29db00ba24780499107901b69123066299b305da445600f8adb303b6e9dd05354e96045b875b01894dbf 43075474 (by decide +kernel)
theorem seg176_55 : go 1572864 86507696 43075474 = 106562948 :=
  verified 96 14 86507696 43075474 0x65a05840096c28d04f32c7c095580d10105648403300d420601f4be02c132c702c75afb080531bc04dca82705768c5308520ab20219304c02c746ae0088decb02c658e40a373c82041ed682017b138703b6a84803c352cb03f8c2ec05f052060636105b095ffc6e016eff77071648ee088ef40908b996d50909807103f62df203382dd806a18d8403a636a508ef934505a6f045065fd68d015db84c04f3804d03baeb2c0038e6120489c8f501b88cf2092bce1002014141009ab65800a2582601dcbd8c004fcfab02883a3505fe269006d6658b091c503505cf2644022c55a4071a4ff20a1147ab0a17646109575ad4080a7cca05ccc97f022c480e01754f0a054c8980050bce4406a389b6040f733b00329578082d22ce035bc030063f100b0302bcec02dd94fd0343ad53041eb45c006604ad07637a5f039c7ce90703030808919901008b4c9a09e3d64e044dfd8405149b8b0714ac7805b5021e08f7f65907c59b7f020a33dc06335145000b0f78078d4d050380804d092595f806e4790702914792 106562948 (by decide +kernel)
theorem seg176_56 : go 1572864 88080560 106562948 = 72533213 :=
  verified 96 14 88080560 106562948 0x452c4dd08888c54027101e106fc22bf058d80dc0a0bc82a005b6e9d006ee4ab088d272306e5a23306efac9f00eeddfd013b77eb00445c4e086f70380136bd7d08ffdfc40263d0b50287a7dc027465930121921404b0d1da0226d54a06198b360a7fa3790a69cab703648ebf040a126c0413a8dd029edc6c06e8048909865a6407b2661901413d0009c6a1610a1801a600b0597e035e5e360052e47709f6cf3a060fbc3a01d4796809d64bbf0039dea50067b66e09fa735406cc291203c672ff063749040011395a0224c2620a751eea0044f3210a89b102012da966014c1fc0086634f4062d68b301dd4bff09a9f2cf026dad3f0648e6c409cde03804b103ed0711141e026d19b804e15fc8065d722b0695d2a7036f9d0e05c18bc404f46222067c8c6b06520bd7020b0c5f00a62cce0010e39301ca5a0d06ca38d007238d6400992f63083193ff01a746c508d7e8d70262226a03b943f0046cbd5d07bca305043e5ec0037afaf00a0658d904aaa6d306fe503f0178269108e809f502fa740f065a0584 72533213 (by decide +kernel)
theorem seg176_57 : go 1572864 89653424 72533213 = 2106698 :=
  verified 96 14 89653424 72533213 0x20254a09fe54c50804ae020501d2a5025965810609b578074f31d301afc3c403b8dc5908c690e8067577ac028fcfe102f5b5a4086c42670a21c4550332a5b9031da9b90a975b8e08a0efe303455b840403cf9408bbf1ca052fb013092f4fc50515eee90571da5f0ad0c2000a16143705d5d89f0347296c08dd0d0206dfb2bd01c1c2c206adfa8a0a3d9eae06413c8403e35e92066ad95801a98076003127bf03a68afe0aa428540700470a053d778f00156f1c09a0a34c095593c10193317100987fe102bd2e66070818560a2cc6bf02149b75068da34e06ff682e037a8dbb08f5612a0918ec1f02ea40720a3af880011995cc04adeaa507b261d201019ce00a9989a1023ecf320549e8f4005ca34f033ac4b30012e3de033f2b59088ba84f00802914012402e3007aafe4013d8b50056aeb90070b873b05e0e6960023254e0471e9990a7b645b0a51bf08039994780767f9e4006947b30917e42901ccf7fa003033c302493fe80263d7a003a0db820343040508469d0e0a06fcdd005e197f0452c4dd 2106698 (by decide +kernel)
theorem seg176_58 : go 1572864 91226288 2106698 = 77885563 :=
  verified 96 14 91226288 2106698 0x4a4707b096f6ab0020138b300a2626507fbda81080b7580026c40450284167202eb438508bed66b071e99ce06ee26a107b370a3029823f9088486f60042224405ea9e4b0672c69401de90ca09106aaf04290ed0007b039a0604efd80a5b9b2d021949080981447707b6004a012b1d020870798503e672120a70b7790012d4a6080a11e30207123709e172150446caee00c3ccdf01a8b01a09b5ecfe08b5623c031e5d300701c236064cf15105195b5d044004c00362301905cc7c3c048382d90591facf09b504ec046d4fdb09004e5b02ce3f180763e96903a63bd709a887c904e9af35030cc6fc06e8cf3302f94e41000e391b07fda74f0741c93b00a829a00667c43f049382f10a6a95310099ea8407dd8aac04cad44e07fb5a8c041ee5e101bab8af06204c6205a3f71f06ebc79e0473f5470648163301660c7909ded70809c2d1550312384002f8258106013a17082b7072085f2134074b33ce0689acbc08eb664306c41c3f01d5bd740070463d007aced80214c0f50556c0e70344e0b50020254a 77885563 (by decide +kernel)
theorem seg176_59 : go 1572864 92799152 77885563 = 8972501 :=
  verified 96 14 92799152 77885563 0x88e8d50536517c048d3fce03dc688c06bd3010050dcdbd0695d2ec0334faac08bb3a5506da796002a71e0f04e62e35074f2fc3051781340928beb605dd1a200721aa3f016c4e9c07e00560065ef3770ac814dd085286e002883753016ce8e109eec5810642021f06c9e33800f8dd4309bf677004308a2203642a2204e71628026df35e0463d983043cbdf9028148b201d3156a0241a09602226aa7044c2c020263e7cf01dad17b09b7f0be029f23040281ebfd08614e840617310606ac1dfb022d03a501d11fc00519250208ebfbf600cbf0be098cea83069fca340794af6a073b982b0024ede4090b92710a9af45708b1493f0903e0c70528b3200862d76b059f1c730acf81d10987c35201f1f2c704a7dc4b08464c2801a9a72201de6b5800b3d8fe0540e89f043b5f1e05090bb3000a5f0f03aba72302767e70050912f70591e9300a71698b06c9e6080623df3307f5972106ac79d909be9e810a3e0246016b535f0107d14500632ca700955e4c05b2107d047a23400886b76e07fecdb104a4707b 8972501 (by decide +kernel)
theorem seg176_60 : go 1572864 94372016 8972501 = 148231778 :=
  verified 96 14 94372016 8972501 0x8d5d66207df5261004764310a7d19c90774f4f9052788a404dba9b7014bbe32006205b20708296802043a2f07e51a3b073f5daa01fb365a028f34eb076c220e0079e7390abde28807432d930666e66206ee5a720960b5e809f1674e060c34f307d6f4d70a880c6701eda2b602de6291096fec500b4d28d203befb3707b3994e01ddb9c407a906a6075d5f2c097c614b0827417d00415cda028ef4b8017878a200dafc950053bedb073baeab0460e5f10104b01c0697d24002c172ac0089d21804e98d710274e3590009cf4d05479ea00501fb86033f83eb0275c0f5060216e606d490fa04bb70ae05bd0c1709b038cb0aa9f8dc04940127090d9768081494d0003cdbe506d5593b02ecd6e8074853d4027bd55f08a91b7c003df141014178b408af5b61072661b5095a8faf04ed9c8500c75dba001c9b2b06cf43c807c54010062495e806ace0e80553e86903bc1eaf05f3abe5095d31dc08825b1d095f5c71029190a60013e637082f507c0b0e03690126f9ef00dc6b6308fc78120a6a91700088e8d5 148231778 (by decide +kernel)
theorem seg176_61 : go 1572864 95944880 148231778 = 109905797 :=
  verified 96 14 95944880 148231778 0x68d0785097083b309303d2208b4b3960b391f460b94c327021d1f58066841810ace88b0025b2cd800382fa908264e1c0a908abc069ce1b10ab2272a068e344800a390bb09bfc6c4060f67e70544d270062eddbb075a44bf0b60be4201f25e5906f8f6e8035e4195021c5d7501368bcd0758dcab0a60209f03f438260811021309d6ffd805f7e5cb02de42780238f7ee0b30199407ccd1b9069f61940158781d0b43350f0362200203b9149206b17e7f088cad380303131802217e3f06a698b900c96f84041b7019069d3a6900457fea0452e42d04abd48507da8af100d3247905defc9b0035450101a2ab7a09a0a2e00427a55f06b89a6b09661dae0773906c017efe2b0435549002f4be490998258101f4df0108151c3f001c88cd0907349906d665b20705e24e046fc0040a7eaccd07d40a5108173bb80461e5c407e4a6b9002123dd0b6f4b2c0739bff00abd9ad4040e0b3008ca3539035b90f70656abd7041e40ff04b911c8008f5f1209b3afff094732fa0697b6e306b8ee010b3f3d9108d5d662 109905797 (by decide +kernel)
theorem seg176_62 : go 1572864 97517744 109905797 = 72510978 :=
  verified 96 14 97517744 109905797 0x4526e02046e1f5a0ab4d30d0b395b270b8c68bb09ea694c0263ab2f0031633302b4bdbd008d3dca00acea6908c0784500faf9880842fe9900f5d63404f492b007af20210b712cbf075ab81506cbab69066fd1ae04112e0202481d8502f840ab0aa3178306d733f808476c4007168fd40b71540307416e880555670b028896e20996349201d7d96a0028e09907374fea05c45c4507265eb406f19229069e7a3e08a9b4a20a52acc102aae4c104b3040d04eb0fb0014acbb3046cc8e1024bf674055ee8c1022d713f0946fb6b0b9425a1052575ac017ce65507fc6aa603a190c10786bd5c0a167e1204f19d730522eb6a0746fd430458a4ee02f3c72300d785a90303706d0a20819003a6cb2e02eb69900b7c823f0403cf560260f03f09ff70ab02a0e7a9062834970a1494fc0517e1cc0a95c0e60196bfd606317c7b00cf67b308d9843800a0a07a05627242066aa916077be18108eb3f520998c7510764b7ad07d6c1530562afae09a157f7083d0b3c0b8662500acb1ab00b7947ce06f7d3e5068d0785 72510978 (by decide +kernel)
theorem seg176_63 : go 1572864 99090608 72510978 = 67981242 :=
  verified 96 14 99090608 72510978 0x40d4fba073941b900ddf42f07db268b040aab370486c4fc02a2b5dc003b48f000e6a20b05c5ea5b096b57010a04a87d09502f030252375703231f4303e7a26d0222306500b0c7c700beb1da0949b452047e83ee0652d99707a4094f0841d7af052373f30729bda303052332077deafb08b73f35029c049301be782b05889b2409590e430a880e56030a673609f2fd8d077c4fb801de3d7007f75c640a2e5ed40347c629038926a402f38afd031efb480168fa2906358668096cb57d0be59ef80b9101b4082e06bd0a71a9aa067871f405cda6f807f2bb6005b579a4052a0cdc0519fa280a6c6b4709b0c9e201df1a6106fc060d037c92e20546637008c96b4400762503049e254906db3f7c011dc8c905cc4f370729f68705d376d902091a720b96dc1b08b3e9d707842b3b087dc4490a57cf990b0f35a904c970ec06e3a291015c4a1f02597e7902b7a528046e8bd201a5c8b40750bf33046281090b3f50100308e17f08d30883092efc2306c7bb040a9258d30b9098fb0378a4200892879a04526e02 67981242 (by decide +kernel)
theorem seg176_64 : go 1572864 100663472 67981242 = 57665309 :=
  verified 96 14 100663472 67981242 0x36fe71d0276bea8077639a7023aee210835a3c5059622f30ab07a27053bc4b802c0c86e0128721607dd736f0540859007d998090767ecd806223fc405d6b4390514f87f05a2486d0a748b62086ffd50008703f3037169730281c1450821440003731a0d00e82fd805a1e81a081ce19b05d03591097087f00606d0bb0a2716c20573cfc501f952860b693e2a02c4226207eb7d4305a5ced7088cefc1090e37ee0a6ce74b039e4f2605108e3e0912509e019f23530af8856b0090c6850993410603e118c102979e8f08ed9b4f040ee5070935a02a01da644905905568044c4b9c060b8ecb00e13f2a0bf0262800305a6707dccdc6065303dd062cabf20ab6657c0292b179084dcd750828da8a00addde30bb6abb7004b02a204288fd6005fec540235b37309bf4679022a378108b7db7600c39ea10ad96e19068935050016d9a10863fda40438f207025c253601e761b20b6200df018fc0ef002b6adc0751487c049eb0410b8df11d0b367c130082be0e0a7fd1a7048842d603ff5967035a6eb6040d4fba 57665309 (by decide +kernel)
theorem seg176_65 : go 1572864 102236336 57665309 = 145064734 :=
  verified 96 14 102236336 57665309 0x8a5831e05c5c01f0032d60c07415a1401ecd6940437324304e7a98b0112f02a035a52c8040a43420a5141d7015c5f4606038f33020858d3027b8e200c2fc32c08b482040326574c0bcadb470c3972570678e8b302736cdc0121eeb30689e2950860aebd02b54f4a09d40bc103956b2b04e8935109a62c51030d61f204cd3f860336877f04639ab30a5c270709d40d2706837fd30a723ee105f0ced30adc98fa06d4d0fc01df021001fb9e9c053f87150b1524d600e7a2590ad4897b02738ca2059e888100849b990921a3670115991103081f810bda4719005b72a1036f3c37043a2e92053917a70374a939088cc8f10960be4d024f9d6a097442ea0929a2de0961a17c08980b9907dd52410696deb6043e693d09544d9804dd792e032bf79208ccf1750169000309a9745b05aae401008d0f0505d17121002448a2057feee006def94909dcec6d08ea8a73001620ac02964e9708de2bf50ac94f2a04c0f07d014d9d98083810bc0a66d9aa0821281702768c760880276208fae45d0b602931036fe71d 145064734 (by decide +kernel)
theorem seg176_66 : go 1572864 103809200 145064734 = 21297980 :=
  verified 96 14 103809200 145064734 0x144fb3c0411766a0ab4111e0b75a72805c355ef01dc716e013f71110178241a06fcfd1f0b8f4e50038b98db021203ac0449ddf507ee090601baa3a9076c27fa0955987f05a002a40168c5540b02db2b0207347202c30dbd088657aa0b5c4b3e0475b72a096945190449ae5d07b6ee5800199d6c0904f52b0bd304d008aaecb0056d678601ace8c10905ac680bc385b40b2d1f5501293bd1074a286109d8591b07555309056219d705db5be607a812cc067869ed02c5182a0280b80f01653d4805252ea007cab4820a1094fe087a6e4901a1f105063298fd0a86316b021d8ea20888e4300018b8000c1e6c29076968d00a3e1ec90507da34017ac5970aefb4b1005cb08503ea2dcf00a83edd0436234708255d1e08140a70024b3e140b630af0087846300442fb7400061243053a2d5805bb068b08db2eb703123fa50911ab8309906f1506eb9e9d09ec1fc903c6f0f60b7f5453034fb2800982628a04a88ac20a1b53b309f307050bcbb5400757c96f02de94220610f04408aa2f5d0832229708a5831e 21297980 (by decide +kernel)
theorem seg176_67 : go 1572864 105382064 21297980 = 143111114 :=
  verified 96 14 105382064 21297980 0x887b3ca0c7945b603cba56e0658948502b611f908a58e2300da7a5a04622641091a9d2400c2fabf00bd43430cb76e03061c80bc010f36c10ac9ae2205eeeb6e08c5c4cb07a51f3103ff2e3b01957e9b06d184ae00c7bc6c0286d184047f10720c82ec0d02d2e34f009efde70a6b892a03571ace035487f601490af6064e65070754505b03c02db5046669290679f0cd08482c4009a1ceda033135fa003210a708e14813004a4f160b1da9e807165a2603b2d05301a4298b075bb66400b7fe4801417d2c023434dc00ea1672080f11cd0928caa70819fc0c07c5d6740a1e39d5086debcd0696b64b037cf2520944121707bb499e026a6a3007414161003ba3fc0552755b01376d3803bac9d8071d06940760152f00893b10041306fd01180c6901888eae0005423407864af8065cb21e063e98760b7cba8703909ca707e47e8e0112b3ae0c45a23a08fd58f401aa3a380744fedd085754d8048aa325076b79a002046b06053deb7106bfba3b0c075c5007814b6d0b01528100dd702401da5b810144fb3c 143111114 (by decide +kernel)
theorem seg176_68 : go 1572864 106954928 143111114 = 85556072 :=
  verified 96 14 106954928 143111114 0x5197b680ada01eb0ae7b0640bfcb64f076b55fa01d2d1d60afaf114031edf5002c59d65027614fc06338b0c09cc2ee708c7f752011dd209029461aa0302dfd104ffe77c085ba4fc03e671f4057780da0c2498ef0956880500cdcdc40b7b52d10494164c088b269809332ae1045293ad0bd012eb0130a2ee014b3f4709cf158e0c681a7e05d2af29095a9be809647e3e0683cc45008edd040730001000ab7b3d024e878f09e8778a048685620670e9a70ad56801011a8c5f0b90f5d60651b35505665bbe05360f4b01f5862d058f1dca0522417d02dde11c03f37a53045f14e50c8113aa010bc82008c7080202a4f5b40af49622008c111b07d47c080a4ee5880073c3ce044cb91c04f1e2ea07206bc503208c060079a26f0b4bd4c20002e80b04bc38f309655560081595ed05608e340a7384360b44c3ee01ecc80300ef274d0699f8e700fd7c270a1f7ce606e9549c0b2ea999053b31290a055bba09210d1d05098e770783cf7004e0124805ab73800b53b9bb041f442d07409b8e0941ed420887b3ca 85556072 (by decide +kernel)
theorem seg176_69 : go 1572864 108527792 85556072 = 115428354 :=
  verified 96 14 108527792 85556072 0x6e14c0204a6908207ef066404ee8c570951edc00abb948b05a12dbe00755ed804580082000ab5fc09db3c0909911de002e74484040cd529043b8db90219b0500c8727820833ff0302693f960719459109750912046f2a6e0970f2750855715f007215b4083e58c800bbb25803cc3cbc084378c00aaabc7c027282220800375802dfed5a0245f7ca0a0beac2028c9f2403929f1f03a67a3a0c8c5c320b6ca93900e153df0a986af202e578de047a75bf0b3e9fad01aad7e2069665820aa523a400819f76093ca026000d683909a3545805fd570b0860eae70c228748071469bf0a92b8100409e50e0bb1c99f0bef44b308f018e5075995600bdc917b047042d707cd9e32016296a106004ce607a53f450c5b9be909ed5aa90c4f5c110bb488c806df6c5b0cc3827809c4ed2d0a4265bf095ebc04071c957e040a278a0840d51204b31d2f07af6246072d4ccc01ae0fa206ba6f220902a8e30c488942055072d706fbd2e105b3a79a00508e5c091899e502fd82a80197657e0cb82635002ddc7005197b68 115428354 (by decide +kernel)
theorem seg176_70 : go 1572864 110100656 115428354 = 92917513 :=
  verified 96 14 110100656 115428354 0x589cf0909b5e6bf09add2520a3a4ca702bb14e000e3f503070ee94c09707eb90a29187900a06b2502ff06ba022a982c0667c2f1087056950833e9880b9aedd10a2caa5d08f7a7130707872c0355ff8809e0716303613bc60cd652a00bb7e02305cd1b7d097f49d2068b835402f37ee10534791d0123647809105f140ae7b43900a15fcc074429c40d0ed1d4073fa5a004825c100560914d0c31057f0a24160c063885bb0a15a9330be87e6b03992365047841b30751123005668fd80ad864cd023ab0ed03f3fe00049c5b68075a1b3a059498f40c1a3eeb0541a374036d60370316078e062d3e8400328a370765c1680bd2e08506b1500700f949d90ab2bdaf055144fa07845039084bac360a07791900440a8109b3b97f067f32ac0168ed0501248ee7038a2d190315025a0aaa168304897cac0cb21e9e05e101910cc08efd0561ccd107a1ac47083bf0670157825f0442bf190b272881081975d401c13448042ed35308c2ee07097cc74d0222aa9b0899adda04bba9aa05e6a18d01b3a95b06e14c02 92917513 (by decide +kernel)
theorem seg176_71 : go 1572864 111673520 92917513 = 104980816 :=
  verified 96 14 111673520 92917513 0x641e150017bf38f0567fd6e06ed480f081d51d207399fc206318d20053d99230cc078380415f7b801cfec800a8b6fda02df0d74033fe05403d8e0c203f25c0d02b0cb3e0c7eed2901fadfa808b642db082704210d0e983709b00a1b067c6a360b3d3913056dbf5004588b1f00462c830415aaba0cde9bbb0c26934802312a200447203100d973660776abd901cc61e902a2174209b5a22c023fc20804cdfbf100aa825f057853e904e4b8390592a60b0bbf003307c931790a09db9b06f65155099d56d20a8bfe8808d160b2060a5b6200a2290306a4dd900ab0c4260c058a3806455c3a0266f1d60b823c43037f2d85068c7fdd045ae70a060e246700570a8b05c578020835fbe0083f0475068327670ac0de050042db7709b9badd08dc79530795aa6007d05bab0208a87f08c90b7205729e7005658e890c1d211b0a44b0680af7170906239ec5070dfffb00c6af310428512508ec6fc30c92f0ac0b36eefb05a0bb0204b7c0b309aaa5d002fc57560281b62701217d6605aef02f0cac92860589cf09 104980816 (by decide +kernel)
theorem seg176_72 : go 1572864 113246384 104980816 = 216234337 :=
  verified 96 14 113246384 104980816 0xce3796100f946260d8fb0af01b250a601d9d32507f3f1bc0cb467e70377393903e6f78107e0470e0814335502120baf072b04ae069194ed073149080ad8de5008d43d980728e6750773d6cb00eddb7b0b88c9f30635b70e0cc01f5203bfd2c30b0a7e890d3678b304fcfcb3002649e907b2e7380626690f0c7649990850ca66079e706f0d574ffd0d3829df09f3b8c201aa3a9d0be7fed00b0eec72069b17760c7b2b020ceca8ba0d73f1c9093e6e8205d54a7209d1a494087fca8302383a950c601f5a0a2c808101c9ba96094a3fbe08c5ff9300efaba905851c44003a7dbb0b1aba5e09882021024d3a120aa4273f03697f88005ee6aa02fa045d034aa76d039e0d9704733608044ed3ce0097f373074a7a280875bfe500efef380d669c3402cc2c46063e00c60d78cfb2010ba09003b4fb9403420cf706939acd0a7c3f260036b0260c3a1f2901de779c0467fedf00e8edf40c02e558079d9f2c08de0d2b0559973f065fabc707b14fa80c60660404ca8af401a2e91303b77e3a0a8ea4690641e150 216234337 (by decide +kernel)
theorem seg176_73 : go 1572864 114819248 216234337 = 172299573 :=
  verified 96 14 114819248 216234337 0xa4515350a7957fd0c433b74008ae8ae0473db8f0792f903039e132d0d7afd2708375655069c09f2079ff3a005ff41970d908c44038df26c080bf1d209485f9507776201084edd1801701d510b337b91083765f90ad091f10162d31400b94a0902e5217f04b1306306fc1f7e02de1f6703713d1a002d23af0c3e2c73058844100c206eb600e8a2fd008b28060cafda0306a115440b22050a0b75f1d20a4000110161fece0aeb105005110a7e018abbd903e5708601c2524609c95a090b50b5ae063c16750b81f47b0a2ed92c04abc497090b13c6041e09740a37366404b819580320c6d20485713600dfc408058e428d011c1b25048670d901dea73f0805124f0b67d63c02ae524108b9298e0893f6d10a4fc9640d99eb82001beecd0640821008c292f20839528707196f420773e4e2066c05ee045a465601a6d10904f76862061d107b00037ec8087c49c908ee009b05d74b680d6b523b04c0f5a801a3b8120720105606de55a20d0dfe4508c0ed62078c92b1087956a20d1f763502c4ecf40ce37961 172299573 (by decide +kernel)
theorem seg176_74 : go 1572864 116392112 172299573 = 171689925 :=
  verified 96 14 116392112 172299573 0xa3bc7c50a3859a809f2b89404a95a2202a93f73006d3228069a995502c68f9404cf985d0c96ba8a02ecd9b50280b4d70345790003810f760c3bed1d07f60efc0b24654c0d8c656f01206d540ab110b90ac0f7f9037ae9fe025ba347042ef29302d59925069123a40053df4605709a310dc3c9ce066cc3090661609a05c3ffa10b1ee6b00285211203f67a06001e2c9c09d4b75702b070ef05c90351024dc51b0a5de7d3057656c10bce542308c6853602d73ac400395f490caf047a0b3b5b8a09846f5a026922e40baf9e820c3ac7b00c77540c009ba7640deb431f0476af7707ab302402e13a2f0d03d5100dbdfac10deb07b20a0574e2070618680b2439a70094b2b6037250600a07d00d005c06a80d5e9d72032a9b9e078a5e020d391053088f2eeb02f245c704e1a1cd07efec3b04fb2cf50a5b76cf0cec0e53036b4c04021439b90071b44a008561bf0806cfdf070b47390b6c8c340926d13f05d252940c42e32d0bd3a54e046f5a360b4e7d1f03a3b9240959e95909b3e846088292ee0a451535 171689925 (by decide +kernel)
theorem seg176_75 : go 884736 117964976 171689925 = 59613658 :=
  verified 54 14 117964976 171689925 0x38da1da0c25570706ef479304b8cf220179a23b0c69b1d109dd85a00430dbc9044f78ec08a7093303284d8e0306f78301b0e2ed005b2db209ef493901773cd80699d4d7081951f903a7ab050d41d49400ffb7bf02f5d6990000de8b07b35c0001ec7286025ac00905e9ff8e079c67db09bae50407928e3f01e8b6060d9823b300c840bd03df71050c041a8d0b02f58b0483f3fe0e15498f0be17c6f0ae94648052f9b4400f0baec085463ac01947d7c0de9f4b808e608dc047d01cb0a262c7f0082d21d031769270bcd82630558fa260ac015b40575a32a0a3bc7c5 59613658 (by decide +kernel)
set_option maxRecDepth 4096 in
theorem hit176 : ∃ t : Nat, go t 176 34 = 176 + t :=
  prepend_hit seg176_0 <|
  prepend_hit seg176_1 <|
  prepend_hit seg176_2 <|
  prepend_hit seg176_3 <|
  prepend_hit seg176_4 <|
  prepend_hit seg176_5 <|
  prepend_hit seg176_6 <|
  prepend_hit seg176_7 <|
  prepend_hit seg176_8 <|
  prepend_hit seg176_9 <|
  prepend_hit seg176_10 <|
  prepend_hit seg176_11 <|
  prepend_hit seg176_12 <|
  prepend_hit seg176_13 <|
  prepend_hit seg176_14 <|
  prepend_hit seg176_15 <|
  prepend_hit seg176_16 <|
  prepend_hit seg176_17 <|
  prepend_hit seg176_18 <|
  prepend_hit seg176_19 <|
  prepend_hit seg176_20 <|
  prepend_hit seg176_21 <|
  prepend_hit seg176_22 <|
  prepend_hit seg176_23 <|
  prepend_hit seg176_24 <|
  prepend_hit seg176_25 <|
  prepend_hit seg176_26 <|
  prepend_hit seg176_27 <|
  prepend_hit seg176_28 <|
  prepend_hit seg176_29 <|
  prepend_hit seg176_30 <|
  prepend_hit seg176_31 <|
  prepend_hit seg176_32 <|
  prepend_hit seg176_33 <|
  prepend_hit seg176_34 <|
  prepend_hit seg176_35 <|
  prepend_hit seg176_36 <|
  prepend_hit seg176_37 <|
  prepend_hit seg176_38 <|
  prepend_hit seg176_39 <|
  prepend_hit seg176_40 <|
  prepend_hit seg176_41 <|
  prepend_hit seg176_42 <|
  prepend_hit seg176_43 <|
  prepend_hit seg176_44 <|
  prepend_hit seg176_45 <|
  prepend_hit seg176_46 <|
  prepend_hit seg176_47 <|
  prepend_hit seg176_48 <|
  prepend_hit seg176_49 <|
  prepend_hit seg176_50 <|
  prepend_hit seg176_51 <|
  prepend_hit seg176_52 <|
  prepend_hit seg176_53 <|
  prepend_hit seg176_54 <|
  prepend_hit seg176_55 <|
  prepend_hit seg176_56 <|
  prepend_hit seg176_57 <|
  prepend_hit seg176_58 <|
  prepend_hit seg176_59 <|
  prepend_hit seg176_60 <|
  prepend_hit seg176_61 <|
  prepend_hit seg176_62 <|
  prepend_hit seg176_63 <|
  prepend_hit seg176_64 <|
  prepend_hit seg176_65 <|
  prepend_hit seg176_66 <|
  prepend_hit seg176_67 <|
  prepend_hit seg176_68 <|
  prepend_hit seg176_69 <|
  prepend_hit seg176_70 <|
  prepend_hit seg176_71 <|
  prepend_hit seg176_72 <|
  prepend_hit seg176_73 <|
  prepend_hit seg176_74 <|
  prepend_hit seg176_75 <|
  finish_hit 118849712 59613658 810 (by decide +kernel)

theorem hit177 : ∃ t : Nat, go t 177 40 = 177 + t :=
  finish_hit 177 40 153 (by decide +kernel)

theorem hit178 : ∃ t : Nat, go t 178 46 = 178 + t :=
  finish_hit 178 46 4556 (by decide +kernel)

theorem seg179_0 : go 49152 179 52 = 56910 :=
  verified 3 14 179 52 0xde4e0000d062000002e500000034 56910 (by decide +kernel)
theorem hit179 : ∃ t : Nat, go t 179 52 = 179 + t :=
  prepend_hit seg179_0 <|
  finish_hit 49331 56910 1774 (by decide +kernel)

theorem hit180 : ∃ t : Nat, go t 180 58 = 180 + t :=
  finish_hit 180 58 6 (by decide +kernel)

theorem hit181 : ∃ t : Nat, go t 181 64 = 181 + t :=
  finish_hit 181 64 111 (by decide +kernel)

theorem hit182 : ∃ t : Nat, go t 182 70 = 182 + t :=
  finish_hit 182 70 278 (by decide +kernel)

theorem hit183 : ∃ t : Nat, go t 183 76 = 183 + t :=
  finish_hit 183 76 704 (by decide +kernel)

theorem hit184 : ∃ t : Nat, go t 184 82 = 184 + t :=
  finish_hit 184 82 196 (by decide +kernel)

theorem seg185_0 : go 114688 185 88 = 86424 :=
  verified 7 14 185 88 0x1519800022f8f000204470000bd8d0000c0dd0000db2b00002f5700000058 86424 (by decide +kernel)
theorem hit185 : ∃ t : Nat, go t 185 88 = 185 + t :=
  prepend_hit seg185_0 <|
  finish_hit 114873 86424 3310 (by decide +kernel)

theorem hit186 : ∃ t : Nat, go t 186 94 = 186 + t :=
  finish_hit 186 94 6360 (by decide +kernel)

theorem hit187 : ∃ t : Nat, go t 187 100 = 187 + t :=
  finish_hit 187 100 46 (by decide +kernel)

theorem seg188_0 : go 16384 188 106 = 18661 :=
  verified 1 14 188 106 0x48e50000006a 18661 (by decide +kernel)
theorem hit188 : ∃ t : Nat, go t 188 106 = 188 + t :=
  prepend_hit seg188_0 <|
  finish_hit 16572 18661 2735 (by decide +kernel)

theorem hit189 : ∃ t : Nat, go t 189 112 = 189 + t :=
  finish_hit 189 112 709 (by decide +kernel)

theorem seg190_0 : go 16384 190 118 = 11197 :=
  verified 1 14 190 118 0x2bbd00000076 11197 (by decide +kernel)
theorem hit190 : ∃ t : Nat, go t 190 118 = 190 + t :=
  prepend_hit seg190_0 <|
  finish_hit 16574 11197 15559 (by decide +kernel)

theorem hit191 : ∃ t : Nat, go t 191 124 = 191 + t :=
  finish_hit 191 124 5580 (by decide +kernel)

theorem hit192 : ∃ t : Nat, go t 192 130 = 192 + t :=
  finish_hit 192 130 4649 (by decide +kernel)

theorem hit193 : ∃ t : Nat, go t 193 136 = 193 + t :=
  finish_hit 193 136 32 (by decide +kernel)

theorem seg194_0 : go 32768 194 142 = 31101 :=
  verified 2 14 194 142 0x797d0000180b0000008e 31101 (by decide +kernel)
theorem hit194 : ∃ t : Nat, go t 194 142 = 194 + t :=
  prepend_hit seg194_0 <|
  finish_hit 32962 31101 4154 (by decide +kernel)

theorem hit195 : ∃ t : Nat, go t 195 148 = 195 + t :=
  finish_hit 195 148 231 (by decide +kernel)

theorem hit196 : ∃ t : Nat, go t 196 154 = 196 + t :=
  finish_hit 196 154 274 (by decide +kernel)

theorem hit197 : ∃ t : Nat, go t 197 160 = 197 + t :=
  finish_hit 197 160 24 (by decide +kernel)

theorem hit198 : ∃ t : Nat, go t 198 166 = 198 + t :=
  finish_hit 198 166 2606 (by decide +kernel)

theorem seg199_0 : go 360448 199 172 = 646264 :=
  verified 22 14 199 172 0x9dc78000844310003476900075d3100041d050007d1a8000159620005837a000536c800036cf500028c820002e511000258220004592f00037243000041a9000258540000181500009291000015d10000373700002947000000ac 646264 (by decide +kernel)
theorem hit199 : ∃ t : Nat, go t 199 172 = 199 + t :=
  prepend_hit seg199_0 <|
  finish_hit 360647 646264 6419 (by decide +kernel)

theorem hit200 : ∃ t : Nat, go t 200 178 = 200 + t :=
  finish_hit 200 178 45 (by decide +kernel)

theorem hit201 : ∃ t : Nat, go t 201 184 = 201 + t :=
  finish_hit 201 184 348 (by decide +kernel)

theorem hit202 : ∃ t : Nat, go t 202 190 = 202 + t :=
  finish_hit 202 190 197 (by decide +kernel)

theorem hit203 : ∃ t : Nat, go t 203 196 = 203 + t :=
  finish_hit 203 196 7872 (by decide +kernel)

theorem hit204 : ∃ t : Nat, go t 204 202 = 204 + t :=
  finish_hit 204 202 46 (by decide +kernel)

theorem hit205 : ∃ t : Nat, go t 205 208 = 205 + t :=
  finish_hit 205 208 1021 (by decide +kernel)

theorem hit206 : ∃ t : Nat, go t 206 214 = 206 + t :=
  finish_hit 206 214 158 (by decide +kernel)

theorem hit207 : ∃ t : Nat, go t 207 220 = 207 + t :=
  finish_hit 207 220 145 (by decide +kernel)

theorem hit208 : ∃ t : Nat, go t 208 226 = 208 + t :=
  finish_hit 208 226 3772 (by decide +kernel)

theorem hit209 : ∃ t : Nat, go t 209 232 = 209 + t :=
  finish_hit 209 232 2988 (by decide +kernel)

theorem hit210 : ∃ t : Nat, go t 210 238 = 210 + t :=
  finish_hit 210 238 71 (by decide +kernel)

theorem hit211 : ∃ t : Nat, go t 211 244 = 211 + t :=
  finish_hit 211 244 16 (by decide +kernel)

theorem hit212 : ∃ t : Nat, go t 212 250 = 212 + t :=
  finish_hit 212 250 1983 (by decide +kernel)

theorem seg213_0 : go 98304 213 256 = 16078 :=
  verified 6 14 213 256 0x3ece00012dce0000cc51000068820000cf7a0000419700000100 16078 (by decide +kernel)
theorem hit213 : ∃ t : Nat, go t 213 256 = 213 + t :=
  prepend_hit seg213_0 <|
  finish_hit 98517 16078 9327 (by decide +kernel)

theorem hit214 : ∃ t : Nat, go t 214 262 = 214 + t :=
  finish_hit 214 262 2585 (by decide +kernel)

theorem hit215 : ∃ t : Nat, go t 215 268 = 215 + t :=
  finish_hit 215 268 11224 (by decide +kernel)

theorem hit216 : ∃ t : Nat, go t 216 274 = 216 + t :=
  finish_hit 216 274 147 (by decide +kernel)

theorem hit217 : ∃ t : Nat, go t 217 280 = 217 + t :=
  finish_hit 217 280 80 (by decide +kernel)

theorem hit218 : ∃ t : Nat, go t 218 286 = 218 + t :=
  finish_hit 218 286 14671 (by decide +kernel)

theorem hit219 : ∃ t : Nat, go t 219 292 = 219 + t :=
  finish_hit 219 292 1786 (by decide +kernel)

theorem hit220 : ∃ t : Nat, go t 220 298 = 220 + t :=
  finish_hit 220 298 50 (by decide +kernel)

theorem hit221 : ∃ t : Nat, go t 221 304 = 221 + t :=
  finish_hit 221 304 8 (by decide +kernel)

theorem hit222 : ∃ t : Nat, go t 222 310 = 222 + t :=
  finish_hit 222 310 2187 (by decide +kernel)

theorem hit223 : ∃ t : Nat, go t 223 316 = 223 + t :=
  finish_hit 223 316 179 (by decide +kernel)

theorem seg224_0 : go 1572864 224 322 = 2245131 :=
  verified 96 14 224 322 0x22420b001219df00145bb800263c5d00027e3b00001633001de0de000f451900204e98001eba2e000c6555001f9cd80000ea5300090631000eab46001343d40026ad61001b81510005dd9000179aa00020cbe2001d91e700231d30000357d50013bc2200085ff4000e188e0013c7c70008b4350006a5cd000fdfaf0000f6c9000ea81a0006eb2800076b92001453d90019f9420009b545001bdce00003a5f2000958570008d0520004741b001848680003e7fe0012879b000a881a0012880300079cf0000423a00002329a000b2783001422dd00016b9600115ca1000ad2190002b6dc00013af900068baf000d0078000b18a4001018c50004883c0002bc6c000c63d5000a542600073d6800049cbe0003fbdb00062a8d0006057e000434a3000271900001e29c0000d40d0000d2f700045bee0005b3b50005de39000511aa0001c97a0002aef1000159d000008ce70001b8280003d07d000384860000739f0002623e0003171a000271fd00024c0500012d04000074140000e3fa000025e400000142 2245131 (by decide +kernel)
theorem seg224_1 : go 1572864 1573088 2245131 = 2628430 :=
  verified 96 14 1573088 2245131 0x281b4e001b5af00052af25003ca976004cbfcc002934810041a72c004b6d930045073300156acf0009d820002a5fe900452b4c003b5af10049bb810053826c0000d6f6002482f00055c672004ede7c001031b4001ef6940002cd36003fddae000396cb001aab900002bdee0020ddbe0010b107003507470009c8b600221bbc00018d4f0040d132001c01ca0041b56400067e4b0037ec71002c4ece001dbcaf0037fa1c0003f17c0009d52800273d66003264f6003d2c42003a4f780026a12b0037f822002eb82f000ae47a0001c0620036435200269911003f5d75003a552f001599b50025072d001f738e001300d3002eb97e003b42b700005c5600286844003a900b0003be090039a059002fb84400224f770013da3b000abdf100095b1e00333681002919ac001a5a690008860b001707f00027474c00369277001adf6900035cb7001760ed002ca8e6001a1adb002a3d26003272e0000596390003d24a0017882d001ab25800139974000db4650013d6d800080eb8000a7779001247650022420b 2628430 (by decide +kernel)
theorem seg224_2 : go 1572864 3145952 2628430 = 5183373 :=
  verified 96 14 3145952 2628430 0x4f178d00043b0700195aab0021c97d004525e500120bbf00191bd00088f70d000b3190001705300089f2c400113b6400843227004f2e740007e411004253c400792b9e0034bac0004b07a3006516a6001baea80049207c0015c25b004e47ab006a001e0068c2b1004b936c0033a635000ae1c10024410c005a4b93006d6a03000b24430068be730052d5130057e778006627e900048b14007b126c004e98a80029412e001f5a7500591c150061aac80068f3d700173d40001109a6003c677c002dcad2006c14e90066cccc0073ec6700249b430058de4e0030a47400439306003ee3430061352e00714156006a01590040c032004547ea006b843f003e47f30005ef9000452678005541f20014fcee00324599002d9c0800508be900308caa00532ee70033630e0046835f0048c53900224d6f00430156004a8dcb00642f3300243cad00012a260022a16f000f49f6000f6410002ebeb900099e9300112a8c005f15cc004cbefe0009f3de004ea0300046536b005633c40009cba00045122000281b4e 5183373 (by decide +kernel)
theorem seg224_3 : go 393216 4718816 5183373 = 5949125 :=
  verified 24 14 4718816 5183373 0x5ac6c5001f9e7400076bf0009256540010a3ca0017e627000a0364004e212f0043bcbb002d40b60092e8c4005f07c40017269100107eae006130170000343a0069bfa6007782310023937000869045007c6cf600321e45008bc167008ab592004f178d 5949125 (by decide +kernel)
theorem hit224 : ∃ t : Nat, go t 224 322 = 224 + t :=
  prepend_hit seg224_0 <|
  prepend_hit seg224_1 <|
  prepend_hit seg224_2 <|
  prepend_hit seg224_3 <|
  finish_hit 5112032 5949125 6858 (by decide +kernel)

theorem hit225 : ∃ t : Nat, go t 225 328 = 225 + t :=
  finish_hit 225 328 233 (by decide +kernel)

theorem seg226_0 : go 606208 226 334 = 1096846 :=
  verified 37 14 226 334 0x10bc8e000052e7000cc4890005822d000f25da0001272c00011d7a000648620007199a000284610007a79c000120d6000bf61d00084c180004e6840003b5e70003c36f000269e50001b2a0000227e800064a34000139690002ccd10003229e0004d9dd00013fc3000403af00026e060003bc8c0003cd7c00021a0d0000082b0000a4820000027100008dde0000c03700004e970000014e 1096846 (by decide +kernel)
theorem hit226 : ∃ t : Nat, go t 226 334 = 226 + t :=
  prepend_hit seg226_0 <|
  finish_hit 606434 1096846 12380 (by decide +kernel)

theorem hit227 : ∃ t : Nat, go t 227 340 = 227 + t :=
  finish_hit 227 340 3378 (by decide +kernel)

theorem hit228 : ∃ t : Nat, go t 228 346 = 228 + t :=
  finish_hit 228 346 13636 (by decide +kernel)

theorem hit229 : ∃ t : Nat, go t 229 352 = 229 + t :=
  finish_hit 229 352 1894 (by decide +kernel)

theorem hit230 : ∃ t : Nat, go t 230 358 = 230 + t :=
  finish_hit 230 358 179 (by decide +kernel)

theorem hit231 : ∃ t : Nat, go t 231 364 = 231 + t :=
  finish_hit 231 364 7854 (by decide +kernel)

theorem hit232 : ∃ t : Nat, go t 232 370 = 232 + t :=
  finish_hit 232 370 88 (by decide +kernel)

theorem hit233 : ∃ t : Nat, go t 233 376 = 233 + t :=
  finish_hit 233 376 12185 (by decide +kernel)

theorem hit234 : ∃ t : Nat, go t 234 382 = 234 + t :=
  finish_hit 234 382 212 (by decide +kernel)

theorem hit235 : ∃ t : Nat, go t 235 388 = 235 + t :=
  finish_hit 235 388 1450 (by decide +kernel)

theorem hit236 : ∃ t : Nat, go t 236 394 = 236 + t :=
  finish_hit 236 394 32 (by decide +kernel)

theorem hit237 : ∃ t : Nat, go t 237 400 = 237 + t :=
  finish_hit 237 400 17 (by decide +kernel)

theorem hit238 : ∃ t : Nat, go t 238 406 = 238 + t :=
  finish_hit 238 406 196 (by decide +kernel)

theorem hit239 : ∃ t : Nat, go t 239 412 = 239 + t :=
  finish_hit 239 412 2785 (by decide +kernel)

theorem hit240 : ∃ t : Nat, go t 240 418 = 240 + t :=
  finish_hit 240 418 1247 (by decide +kernel)

theorem hit241 : ∃ t : Nat, go t 241 424 = 241 + t :=
  finish_hit 241 424 616 (by decide +kernel)

theorem hit242 : ∃ t : Nat, go t 242 430 = 242 + t :=
  finish_hit 242 430 156 (by decide +kernel)

theorem hit243 : ∃ t : Nat, go t 243 436 = 243 + t :=
  finish_hit 243 436 333 (by decide +kernel)

theorem hit244 : ∃ t : Nat, go t 244 442 = 244 + t :=
  finish_hit 244 442 333 (by decide +kernel)

theorem hit245 : ∃ t : Nat, go t 245 448 = 245 + t :=
  finish_hit 245 448 8465 (by decide +kernel)

theorem seg246_0 : go 16384 246 454 = 16370 :=
  verified 1 14 246 454 0x3ff2000001c6 16370 (by decide +kernel)
theorem hit246 : ∃ t : Nat, go t 246 454 = 246 + t :=
  prepend_hit seg246_0 <|
  finish_hit 16630 16370 4589 (by decide +kernel)

theorem seg247_0 : go 32768 247 460 = 3841 :=
  verified 2 14 247 460 0xf0100004180000001cc 3841 (by decide +kernel)
theorem hit247 : ∃ t : Nat, go t 247 460 = 247 + t :=
  prepend_hit seg247_0 <|
  finish_hit 33015 3841 522 (by decide +kernel)

theorem hit248 : ∃ t : Nat, go t 248 466 = 248 + t :=
  finish_hit 248 466 370 (by decide +kernel)

theorem hit249 : ∃ t : Nat, go t 249 472 = 249 + t :=
  finish_hit 249 472 210 (by decide +kernel)

theorem hit250 : ∃ t : Nat, go t 250 478 = 250 + t :=
  finish_hit 250 478 94 (by decide +kernel)

theorem hit251 : ∃ t : Nat, go t 251 484 = 251 + t :=
  finish_hit 251 484 131 (by decide +kernel)

theorem hit252 : ∃ t : Nat, go t 252 490 = 252 + t :=
  finish_hit 252 490 1319 (by decide +kernel)

theorem hit253 : ∃ t : Nat, go t 253 496 = 253 + t :=
  finish_hit 253 496 498 (by decide +kernel)

theorem hit254 : ∃ t : Nat, go t 254 502 = 254 + t :=
  finish_hit 254 502 1669 (by decide +kernel)

/-- The unfolded recurrence need only agree with the original one before a hit. -/
theorem transfer (n : Nat) (f : Nat → Nat) (h0 : 0 < f 0)
    (hf : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = n + t then 0
      else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1)
    (h : ∃ t, go t n (f 0) = n + t) : ∃ t, f t = n + t := by
  apply Classical.byContradiction
  intro hn
  have nh (i : Nat) : f i ≠ n + i := fun hi => hn ⟨i, hi⟩
  have eq (t i : Nat) (hpos : 0 < f i) : go t (n + i) (f i) = f (i + t) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      have hs : f (i + 1) = f0 (n+i) (f i) := by
        rw [hf, if_neg (fun hx => hx.elim (Nat.ne_of_gt hpos) (nh i))]
        change _ = 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        split <;> omega
      have hpos' : 0 < f (i + 1) := by
        rw [hs]
        change 0 < 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        have := nh i
        omega
      rw [go, ← hs, show n + i + 1 = n + (i + 1) by omega, ih (i + 1) hpos']
      rw [show i + 1 + t = i + (t + 1) by omega]
  obtain ⟨t, ht⟩ := h
  have he := eq t 0 h0
  rw [Nat.zero_add] at he
  exact nh t (he.symm.trans ht)

def Cover (M lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ t, go t n (6*n+2-4*M) = n+t

theorem extend {M lo hi : Nat}
    (h : ∃ t, go t lo (6*lo+2-4*M) = lo+t)
    (tail : Cover M (lo+1) hi) : Cover M lo hi := by
  intro n l r
  rcases Nat.eq_or_lt_of_le l with rfl | lt
  · exact h
  · exact tail n lt r

theorem single {M n : Nat} (h : ∃ t, go t n (6*n+2-4*M) = n+t) :
    Cover M n n := by
  intro m l r
  obtain rfl := Nat.le_antisymm l r
  exact h

theorem cover8 : Cover 8 6 6 :=
  single hit6

theorem cover16 : Cover 16 11 14 :=
  extend hit11 <| extend hit12 <| extend hit13 <| single hit14

theorem cover32 : Cover 32 22 30 :=
  extend hit22 <| extend hit23 <| extend hit24 <| extend hit25 <|
  extend hit26 <| extend hit27 <| extend hit28 <| extend hit29 <|
  single hit30

theorem cover64 : Cover 64 43 62 :=
  extend hit43 <| extend hit44 <| extend hit45 <| extend hit46 <|
  extend hit47 <| extend hit48 <| extend hit49 <| extend hit50 <|
  extend hit51 <| extend hit52 <| extend hit53 <| extend hit54 <|
  extend hit55 <| extend hit56 <| extend hit57 <| extend hit58 <|
  extend hit59 <| extend hit60 <| extend hit61 <| single hit62

theorem cover128 : Cover 128 86 126 :=
  extend hit86 <| extend hit87 <| extend hit88 <| extend hit89 <|
  extend hit90 <| extend hit91 <| extend hit92 <| extend hit93 <|
  extend hit94 <| extend hit95 <| extend hit96 <| extend hit97 <|
  extend hit98 <| extend hit99 <| extend hit100 <| extend hit101 <|
  extend hit102 <| extend hit103 <| extend hit104 <| extend hit105 <|
  extend hit106 <| extend hit107 <| extend hit108 <| extend hit109 <|
  extend hit110 <| extend hit111 <| extend hit112 <| extend hit113 <|
  extend hit114 <| extend hit115 <| extend hit116 <| extend hit117 <|
  extend hit118 <| extend hit119 <| extend hit120 <| extend hit121 <|
  extend hit122 <| extend hit123 <| extend hit124 <| extend hit125 <|
  single hit126

theorem cover256 : Cover 256 171 254 :=
  extend hit171 <| extend hit172 <| extend hit173 <| extend hit174 <|
  extend hit175 <| extend hit176 <| extend hit177 <| extend hit178 <|
  extend hit179 <| extend hit180 <| extend hit181 <| extend hit182 <|
  extend hit183 <| extend hit184 <| extend hit185 <| extend hit186 <|
  extend hit187 <| extend hit188 <| extend hit189 <| extend hit190 <|
  extend hit191 <| extend hit192 <| extend hit193 <| extend hit194 <|
  extend hit195 <| extend hit196 <| extend hit197 <| extend hit198 <|
  extend hit199 <| extend hit200 <| extend hit201 <| extend hit202 <|
  extend hit203 <| extend hit204 <| extend hit205 <| extend hit206 <|
  extend hit207 <| extend hit208 <| extend hit209 <| extend hit210 <|
  extend hit211 <| extend hit212 <| extend hit213 <| extend hit214 <|
  extend hit215 <| extend hit216 <| extend hit217 <| extend hit218 <|
  extend hit219 <| extend hit220 <| extend hit221 <| extend hit222 <|
  extend hit223 <| extend hit224 <| extend hit225 <| extend hit226 <|
  extend hit227 <| extend hit228 <| extend hit229 <| extend hit230 <|
  extend hit231 <| extend hit232 <| extend hit233 <| extend hit234 <|
  extend hit235 <| extend hit236 <| extend hit237 <| extend hit238 <|
  extend hit239 <| extend hit240 <| extend hit241 <| extend hit242 <|
  extend hit243 <| extend hit244 <| extend hit245 <| extend hit246 <|
  extend hit247 <| extend hit248 <| extend hit249 <| extend hit250 <|
  extend hit251 <| extend hit252 <| extend hit253 <| single hit254

end Kim

open Kim in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro n M hn ⟨k, hk⟩ hM hx f h0 hf
  apply transfer n f (by omega) hf
  rw [h0]
  have small : k ≤ 6 := by
    apply Classical.byContradiction
    intro h
    have hp : (2 : Nat)^9 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    change 512 ≤ 2^(k+2) at hp
    omega
  have casesM : M = 8 ∨ M = 16 ∨ M = 32 ∨ M = 64 ∨ M = 128 ∨ M = 256 := by
    have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change M = 4 at hk; omega
    · exact .inl hk
    · exact .inr (.inl hk)
    · exact .inr (.inr (.inl hk))
    · exact .inr (.inr (.inr (.inl hk)))
    · exact .inr (.inr (.inr (.inr (.inl hk))))
    · exact .inr (.inr (.inr (.inr (.inr hk))))
  rcases casesM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover8 n (by omega) (by omega)
  · exact cover16 n (by omega) (by omega)
  · exact cover32 n (by omega) (by omega)
  · exact cover64 n (by omega) (by omega)
  · exact cover128 n (by omega) (by omega)
  · exact cover256 n (by omega) (by omega)
