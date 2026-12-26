import OMAReductions.R_oeis_a356431_R1_H2_R1

-- Step oeis-a356431.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a356431.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 1000000 → a n ≠ n

/-!
# Fixed points of A356431 through index 1000000

Scott R. Shannon, https://oeis.org/A356431. We use the list and
greedy-step lemmas in the reduction https://lefttosolve.com/r/121855.
The preceding split and the permutation proof are due to @vidvudsc.
The permutation assertion is independent of this calculation.

For a last term x, a prospective successor must share a prime with x
and a possibly different prime with the divisor count of x. The
radical is computed with one product of small primes. Repeated gcds
then give the sets of prime factors having exponent at least k. A drop
at k contributes a factor k+1 to the tag. Multiple occurrences of that
exponent give the same prime divisors, so one copy suffices.

We split the search into even numbers, odd multiples of three and
integers coprime to six. The first two progressions have moving masks.
In the third part we take each possible pair of common primes p and q
and scan odd multiples of their least common multiple. The saved bounds
are lower bounds for unvisited multiples, so even a scan cut short by a
better candidate can safely advance them. The map y ↦ y/3 is injective
on integers coprime to six, allowing a single bit per quotient.

Every successful step proves the greedy minimum and checks that it
differs from the index. Exhaustion, a failed comparison or a failed
round trip through the packed state gives an absorbing failure value.
Each checkpoint contains a natural number and an equality to the result
of the next block. Kernel reduction checks all of these equalities.
The terminal value proves that the entire run succeeded.
-/

namespace GreedyCheck

def Q : ℕ := 0x8c6eadc8d906bf570e937c5706f5a816e3572bb93df23e6bb1d2b62af09a642cb4c8e0855ab84aa7e88d9f3334699db61fec1375ff88afee20170f79bbf537c58430df848965e3f03cdbac5a7e430a74fad994a910b1debf048f86047cd9a862781b299bc6144cf478c1c0cffebab95e11ade6c1ff3d24c999ffac2d38d6e9cd208428a16871c5eef72aea05fdf859c4183b8bff51318ac1cccbbc82b174cf5140c8ae201826ae9b6a9eb545c131791a74ba55b5ddf590f50b6906a9bc8368ff8e9f4c185a8d257152051ccf50ad89fae0472d2106
def tiny : ℕ := 0x8220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
def limit : ℕ := 1500000

def radical (x : Nat) : Nat :=
  let d := Nat.gcd x Q
  Nat.mul d (Nat.div x (Nat.gcd x (Nat.pow d 21)))

def layers : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | fuel+1,k,r,b =>
    let g := Nat.gcd r b
    bif Nat.beq g 1 then k
    else
      let t := layers fuel (Nat.add k 1) g (Nat.div b g)
      bif Nat.beq r g then t else Nat.mul k t

def tag (x r : Nat) := layers 21 2 r (Nat.div x r)

def bit (m i : Nat) := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

def primeCheck (n : Nat) :=
  bif Nat.ble n 1225 then bit tiny n
  else Nat.ble n limit && Nat.beq (Nat.gcd n Q) 1

def parts : Nat → Nat → Nat → List Nat
  | 0,_,_ => [0]
  | fuel+1,n,p =>
    bif Nat.ble n 1 then []
    else bif primeCheck n then [n]
    else bif Nat.beq (Nat.mod n p) 0 then p :: parts fuel (Nat.div n p) p
    else parts fuel n (Nat.add p 2)

def skip23 (a : Nat) := Nat.div a (Nat.gcd a 21936950640377856)

def lower (b d : Nat) : Nat :=
  bif Nat.ble d 4095 then Nat.mod (Nat.shiftRight b (Nat.mul d 21)) 2097152 else 0

def save (b d v : Nat) : Nat :=
  bif Nat.ble d 4095 then
    Nat.xor b (Nat.shiftLeft (Nat.xor (lower b d) v) (Nat.mul d 21))
  else b

def exotic (y : Nat) : Bool := Nat.beq (Nat.gcd y 6) 1

def seek : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | f+1,d,c,m,t =>
    bif Nat.ble t c then t
    else bif exotic c && !(bit m (Nat.div c 3)) then c
    else seek f d (Nat.add c (Nat.add d d)) m t

structure Bound where
  v : ℕ
  cache : ℕ

def hint (c d p q : Nat) : Nat :=
  bif Nat.ble d 4095 then lower c d else Nat.max (lower c p) (lower c q)

def restrictD (b : Bound) (m d p q : Nat) : Bound :=
  bif Nat.beq d 0 then ⟨0,0⟩ else
  let s := hint b.cache d p q
  bif Nat.ble b.v s then b else
  let j := Nat.add (Nat.div (Nat.sub s 1) d) 1
  let j1 := bif Nat.beq (Nat.mod j 2) 0 then Nat.add j 1 else j
  let y := seek 64 d (Nat.mul d j1) m b.v
  ⟨y,save b.cache d y⟩

def byFactor (m q : Nat) : List Nat → Bound → Bound
  | [],b => b
  | p::ps,b =>
    let d := bif Nat.beq p q then p else Nat.mul p q
    byFactor m q ps (restrictD b m d p q)

def filterAll (m : Nat) (ps : List Nat) : List Nat → Bound → Bound
  | [],b => b
  | q::qs,b => filterAll m ps qs (byFactor m q ps b)

def rare (b : Bound) (m r t : Nat) : Bound :=
  let u := skip23 t
  bif Nat.beq u 1 then b else
    filterAll m (parts 620 (skip23 r) 5) (parts 620 u 5) b

structure Wheel where
  base : ℕ
  used : ℕ

def trim : Nat → Nat → Nat → Nat → Wheel
  | 0,_,b,m => ⟨b,m⟩
  | f+1,d,b,m =>
    bif Nat.beq (Nat.mod m 2) 1 then trim f d (Nat.add b d) (Nat.shiftRight m 1)
    else ⟨b,m⟩

def mark (d : Nat) (w : Wheel) (y : Nat) :=
  trim 64 d w.base (Nat.lor w.used (Nat.shiftLeft 1 (Nat.div (Nat.sub y w.base) d)))

def stream : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_,_ => 0
  | f+1,x,t,d,b,m,u =>
    bif Nat.ble u b then u else
    bif Nat.beq (Nat.mod m 2) 0 && Nat.ble 2 (Nat.gcd x b) && Nat.ble 2 (Nat.gcd t b) then b
    else stream f x t d (Nat.add b d) (Nat.shiftRight m 1) u

structure Box where
  x : ℕ
  ev : Wheel
  tr : Wheel
  outside : ℕ
  cache : ℕ

def init : Box := ⟨2,⟨4,0⟩,⟨3,0⟩,1,0⟩
def broken : Box := ⟨0,⟨0,0⟩,⟨0,0⟩,0,0⟩

def tick (i : Nat) (b : Box) : Box :=
  let x := b.x
  let r := radical x
  let t := tag x r
  let u := Nat.add b.ev.base 120
  bif Nat.ble x 1 || Nat.ble limit u || Nat.beq t 0 then broken else
  let a := rare ⟨u,b.cache⟩ b.outside r t
  let h := stream 74 x t 2 b.ev.base b.ev.used a.v
  let y := bif Nat.beq (Nat.mod 2097152 t) 0 then h else
    stream 74 x t 6 b.tr.base b.tr.used h
  bif Nat.beq y 0 || Nat.beq y u || Nat.beq y i then broken else
  bif Nat.beq (Nat.mod y 2) 0 then ⟨y,mark 2 b.ev y,b.tr,b.outside,a.cache⟩ else
  bif Nat.beq (Nat.mod y 3) 0 then ⟨y,b.ev,mark 6 b.tr y,b.outside,a.cache⟩ else
    ⟨y,b.ev,b.tr,Nat.lor b.outside (Nat.shiftLeft 1 (Nat.div y 3)),a.cache⟩

def steps : Nat → Nat → Box → Box
  | 0,i,b => tick i b
  | d+1,i,b =>
    let a := steps d i b
    bif Nat.beq a.x 0 then broken else steps d (Nat.add i (Nat.shiftLeft 1 d)) a

def pack (s : Box) : Nat :=
  Nat.lor s.x (Nat.lor (Nat.shiftLeft s.ev.base 21)
    (Nat.lor (Nat.shiftLeft s.tr.base 42) (Nat.lor (Nat.shiftLeft s.ev.used 63)
      (Nat.lor (Nat.shiftLeft s.tr.used 191) (Nat.lor (Nat.shiftLeft s.cache 319)
        (Nat.shiftLeft s.outside 86335))))))

end GreedyCheck

namespace GreedyCheck

def unpack (w : Nat) : Box :=
  ⟨Nat.mod w 2097152,
   ⟨Nat.mod (Nat.shiftRight w 21) 2097152, Nat.mod (Nat.shiftRight w 63) (Nat.shiftLeft 1 128)⟩,
   ⟨Nat.mod (Nat.shiftRight w 42) 2097152, Nat.mod (Nat.shiftRight w 191) (Nat.shiftLeft 1 128)⟩,
   Nat.shiftRight w 86335, Nat.mod (Nat.shiftRight w 319) (Nat.shiftLeft 1 86016)⟩

def matchesBox (a b : Box) : Bool :=
  Nat.beq a.x b.x && Nat.beq a.ev.base b.ev.base && Nat.beq a.ev.used b.ev.used &&
  Nat.beq a.tr.base b.tr.base && Nat.beq a.tr.used b.tr.used &&
  Nat.beq a.outside b.outside && Nat.beq a.cache b.cache

def compute (d i w : Nat) :=
  let b := steps d i (unpack w)
  let r := pack b
  bif matchesBox b (unpack r) then r else 0

end GreedyCheck

namespace GreedyCheck

def shortCheck (n : ℕ) : Bool :=
  Nat.ble 2 n && Nat.beq (Nat.gcd n ((n-1).factorial)) 1

lemma shortCheck_eq (n : ℕ) : shortCheck n = true ↔ n.Prime := by
  rw [shortCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
  constructor
  · rintro ⟨hn,h⟩
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega)] at h
    by_contra hp
    have := (Nat.not_prime_iff_minFac_lt hn).mp hp
    omega
  · exact fun hp => ⟨hp.two_le,(hp.coprime_factorial_of_lt (by have := hp.two_le;omega)).gcd_eq_one⟩

def guardT : ℕ → Bool
  | 0 => !(bit tiny 0)
  | i+1 => (bit tiny (i+1) == shortCheck (i+1)) && guardT i

def prodT : ℕ → ℕ
  | 0 => 1
  | i+1 => bif bit tiny (i+1) then prodT i * (i+1) else prodT i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma guard_valid : guardT 1225 = true := by decide +kernel

set_option maxRecDepth 8000 in
lemma table_value : Q = prodT 1225 := by decide +kernel

lemma table_bit_aux {i k : ℕ} (h : guardT k = true) (hi : i ≤ k) :
    bit tiny i = true ↔ i.Prime := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    rw [this]
    decide +kernel
  | succ k ih =>
    rw [guardT,Bool.and_eq_true,beq_iff_eq] at h
    by_cases e : i = k+1
    · rw [e,h.1,shortCheck_eq]
    · exact ih h.2 (by omega)

lemma table_bit {i : ℕ} (hi : i ≤ 1225) : bit tiny i = true ↔ i.Prime :=
  table_bit_aux guard_valid hi

lemma table_layers {k : ℕ} (hk : k ≤ 1225) : 0 < prodT k ∧
    ∀ p : ℕ, p.Prime → (prodT k).factorization p = if p ≤ k then 1 else 0 := by
  induction k with
  | zero =>
    refine ⟨by decide,fun p hp => ?_⟩
    have := hp.two_le
    simp [prodT,show ¬p ≤ 0 by omega]
  | succ k ih =>
    obtain ⟨hpos,hv⟩ := ih (by omega)
    rw [prodT]
    cases h : bit tiny (k+1) with
    | false =>
      have hn : ¬(k+1).Prime := fun e => by rw [(table_bit hk).mpr e] at h; contradiction
      refine ⟨hpos, fun p hp => ?_⟩
      have ne : p ≠ k+1 := by rintro rfl;contradiction
      simp only [cond_false,hv p hp,show p ≤ k+1 ↔ p ≤ k by omega]
    | true =>
      have hpr := (table_bit hk).mp h
      refine ⟨Nat.mul_pos hpos (by omega), fun p hp => ?_⟩
      rw [cond_true, Nat.factorization_mul hpos.ne' (by omega), Finsupp.add_apply,hv p hp]
      by_cases he : k+1 = p
      · subst p
        rw [hpr.factorization_self]
        simp
      · have hn : ¬p ∣ k+1 := fun e => he (((Nat.dvd_prime hpr).mp e).resolve_left hp.ne_one).symm
        simp only [Nat.factorization_eq_zero_of_not_dvd hn, add_zero,show p ≤ k+1 ↔ p ≤ k by omega]

lemma Q_pos : 0 < Q := by decide
lemma Q_factors {p : ℕ} (hp : p.Prime) :
    Q.factorization p = if p ≤ 1225 then 1 else 0 := by
  rw [table_value]
  exact (table_layers le_rfl).2 p hp

lemma primeCheck_sound {n : ℕ} (he : primeCheck n = true) : n.Prime := by
  unfold primeCheck at he
  cases e : Nat.ble n 1225 with
  | true =>
    rw [e,cond_true] at he
    exact (table_bit (Nat.ble_eq.mp e)).mp he
  | false =>
    rw [e,cond_false,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
    have hn : ¬n ≤ 1225 := fun h => by rw [Nat.ble_eq.mpr h] at e;contradiction
    by_contra h
    have hq := Nat.minFac_sq_le_self (show 0 < n by omega) h
    have hm : n.minFac ≤ 1225 := by
      change n ≤ 1500000 ∧ _ at he
      by_contra! hm
      exact (show ¬ 1226 ^ 2 ≤ 1500000 by decide) ((Nat.pow_le_pow_left hm 2).trans (hq.trans he.1))
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd : n.minFac ∣ Q := by
      rw [hp.dvd_iff_one_le_factorization Q_pos.ne', Q_factors hp, if_pos hm]
    have := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [he.2] at this
    exact hp.ne_one (Nat.eq_one_of_dvd_one this)

end GreedyCheck

namespace GreedyCheck

/- If there is a prime factor larger than 1225, it occurs just once.
The gcd with Q collects every smaller factor exactly once, and the
gcd with its 21st power collects those factors with multiplicities. -/

lemma small_exponent {x p : ℕ} (hx : x ≤ limit) (hp : p.Prime) :
    x.factorization p ≤ 21 := by
  apply Nat.factorization_le_of_le_pow
  exact hx.trans ((show limit ≤ 2 ^ 21 by decide).trans (Nat.pow_le_pow_left hp.two_le 21))

lemma large_exponent {x p : ℕ} (hx : x ≤ limit) (hp : 1225 < p) :
    x.factorization p ≤ 1 := by
  by_contra! h
  have px : p.Prime := by
    by_contra hn
    have : x.factorization p = 0 := (Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hn)
    omega
  have nx : x ≠ 0 := by rintro rfl;simp at h
  have hd := (px.pow_dvd_iff_le_factorization (k:=2) nx).mpr h
  exact (show ¬ 1226 ^ 2 ≤ limit by decide)
    ((Nat.pow_le_pow_left hp 2).trans ((Nat.le_of_dvd (by omega) hd).trans hx))

lemma radical_factors {x : ℕ} (hx : 1 < x) (hl : x ≤ limit) :
    0 < radical x ∧ ∀ p : ℕ, p.Prime →
      (radical x).factorization p = if 1 ≤ x.factorization p then 1 else 0 := by
  let d := Nat.gcd x Q
  let b := Nat.gcd x (d^21)
  have xp : 0 < x := by omega
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ xp
  have hb : b ∣ x := Nat.gcd_dvd_left _ _
  have bp : 0 < b := Nat.gcd_pos_of_pos_left _ xp
  have cp := Nat.div_pos (Nat.le_of_dvd xp hb) bp
  change 0 < d*(x/b) ∧ ∀ p : ℕ, p.Prime →
    (d*(x/b)).factorization p = if 1 ≤ x.factorization p then 1 else 0
  refine ⟨Nat.mul_pos dp cp, fun p hp => ?_⟩
  have h1 : d.factorization p = min (x.factorization p) (if p ≤ 1225 then 1 else 0) := by
    unfold d
    rw [Nat.factorization_gcd xp.ne' Q_pos.ne',Finsupp.inf_apply, Q_factors hp]
  have h2 : b.factorization p = min (x.factorization p) (21 * d.factorization p) := by
    unfold b
    rw [Nat.factorization_gcd xp.ne' (pow_ne_zero _ dp.ne'),Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rw [Nat.factorization_mul dp.ne' cp.ne', Finsupp.add_apply,Nat.factorization_div hb,
    show (x.factorization - b.factorization) p = x.factorization p - b.factorization p by rfl,h2,h1]
  by_cases he : p ≤ 1225
  · rw [if_pos he]
    have := small_exponent hl hp
    split <;> omega
  · rw [if_neg he]
    have := large_exponent hl (lt_of_not_ge he)
    split <;> omega

lemma prime_radical {x p : ℕ} (hx : 1 < x) (hl : x ≤ limit) (hp : p.Prime) :
    p ∣ radical x ↔ p ∣ x := by
  obtain ⟨hr,he⟩ := radical_factors hx hl
  rw [hp.dvd_iff_one_le_factorization hr.ne',hp.dvd_iff_one_le_factorization (by omega : x ≠ 0),
    he p hp]
  split <;> omega

lemma rad_dvd {x : ℕ} (hx : 1 < x) (hl : x ≤ limit) : radical x ∣ x := by
  obtain ⟨hr,he⟩ := radical_factors hx hl
  apply (Nat.factorization_le_iff_dvd hr.ne' (by omega : x ≠ 0)).mp
  intro p
  by_cases hp : p.Prime
  · rw [he p hp]
    split <;> omega
  · rw [(Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)]
    omega

lemma same_powers {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ p : ℕ, p.Prime → a.factorization p = b.factorization p) :
    a = b := by
  apply Nat.eq_of_factorization_eq ha.ne' hb.ne'
  intro p
  by_cases hp : p.Prime
  · exact he p hp
  · exact ((Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)).trans
      ((Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)).symm

end GreedyCheck

namespace GreedyCheck

structure Level (x a r b : ℕ) : Prop where
  pos : 0 < a
  more : 1 < r
  rest : 0 < b
  top : ∀ p : ℕ, p.Prime → r.factorization p = if a ≤ x.factorization p then 1 else 0
  bot : ∀ p : ℕ, p.Prime → b.factorization p = x.factorization p - a

lemma first_level {x : ℕ} (hx : 1 < x) (hu : x ≤ limit) :
    Level x 1 (radical x) (x / radical x) := by
  obtain ⟨hr,he⟩ := radical_factors hx hu
  have hd := rad_dvd hx hu
  have xp : 0 < x := by omega
  refine ⟨by decide, ?_, Nat.div_pos (Nat.le_of_dvd xp hd) hr,he,?_⟩
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    exact hp.one_lt.trans_le (Nat.le_of_dvd hr ((prime_radical hx hu hp).mpr hp'))
  · intro p hp
    rw [Nat.factorization_div hd]
    change x.factorization p - (radical x).factorization p = _
    rw [he p hp]
    split <;> omega

lemma next_power {x a r b : ℕ} (l : Level x a r b) {p : ℕ} (hp : p.Prime) :
    (r.gcd b).factorization p = if a+1 ≤ x.factorization p then 1 else 0 := by
  have rp := l.more
  rw [Nat.factorization_gcd (by omega) l.rest.ne',Finsupp.inf_apply,l.top p hp,l.bot p hp]
  change min (if a ≤ x.factorization p then 1 else 0) (x.factorization p-a) = _
  split_ifs <;> omega

lemma next_level {x a r b : ℕ} (l : Level x a r b) (hg : r.gcd b ≠ 1) :
    Level x (a+1) (r.gcd b) (b/(r.gcd b)) := by
  have hp : 0 < r.gcd b := Nat.gcd_pos_of_pos_right _ l.rest
  have hd := Nat.gcd_dvd_right r b
  refine ⟨by omega,by omega,Nat.div_pos (Nat.le_of_dvd l.rest hd) hp,
    fun p h => next_power l h,?_⟩
  intro p h
  rw [Nat.factorization_div hd]
  change b.factorization p - (r.gcd b).factorization p = _
  rw [l.bot p h,next_power l h]
  split <;> omega

lemma drop_iff {x a r b : ℕ} (l : Level x a r b) :
    r ≠ r.gcd b ↔ ∃ p : ℕ, p.Prime ∧ x.factorization p = a := by
  constructor
  · intro he
    by_contra! h
    have := l.more
    apply he
    apply same_powers (by omega) (Nat.gcd_pos_of_pos_right _ l.rest)
    intro p hp
    have := h p hp
    rw [l.top p hp, next_power l hp]
    split_ifs <;> omega
  · rintro ⟨p,hp,h⟩ he
    have e := congrArg (fun d : ℕ => d.factorization p) he
    change r.factorization p = (r.gcd b).factorization p at e
    simp [l.top p hp, next_power l hp,h] at e

def FoundAt (x a q : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ a ≤ x.factorization p ∧ q ∣ x.factorization p + 1

lemma found_step (x a q : ℕ) : FoundAt x a q ↔
    ((∃ p : ℕ, p.Prime ∧ x.factorization p = a) ∧ q ∣ a+1) ∨ FoundAt x (a+1) q := by
  constructor
  · rintro ⟨p,hp,h,e⟩
    by_cases hh : x.factorization p = a
    · exact Or.inl ⟨⟨p,hp,hh⟩,hh ▸ e⟩
    · exact Or.inr ⟨p,hp,by omega,e⟩
  · rintro (⟨⟨p,hp,h⟩,e⟩|⟨p,hp,h,e⟩)
    · exact ⟨p,hp,h.ge,by rwa [h]⟩
    · exact ⟨p,hp,by omega,e⟩

lemma layers_spec {x a r b q f : ℕ} (l : Level x a r b) (hq : q.Prime)
    (hn : layers f (a+1) r b ≠ 0) :
    q ∣ layers f (a+1) r b ↔ FoundAt x a q := by
  induction f generalizing a r b with
  | zero => exact (hn rfl).elim
  | succ f ih =>
    rw [layers] at hn ⊢
    rw [found_step, ← drop_iff l]
    by_cases h : r.gcd b = 1
    · have he : r ≠ r.gcd b := by have := l.more;omega
      have no : ¬FoundAt x (a+1) q := by
        rintro ⟨p,hp,hp',_⟩
        have hw := next_power l hp
        rw [if_pos hp',h] at hw
        simp at hw
      rw [Nat.beq_eq.mpr h,cond_true, or_iff_left no,and_iff_right he]
    · have e : Nat.beq (r.gcd b) 1 = false := Bool.eq_false_iff.mpr (fun k => h (Nat.beq_eq.mp k))
      rw [e,cond_false] at hn ⊢
      have lf := next_level l h
      by_cases eq : r = r.gcd b
      · rw [Nat.beq_eq.mpr eq,cond_true] at hn ⊢
        rw [or_iff_right (show ¬(r ≠ r.gcd b ∧ q ∣ a+1) from fun t => t.1 eq)]
        exact ih lf hn
      · have en : Nat.beq r (r.gcd b) = false :=
          Bool.eq_false_iff.mpr (fun k => eq (Nat.beq_eq.mp k))
        rw [en,cond_false] at hn ⊢
        change q ∣ (a+1) * layers f (a+1+1) (r.gcd b) (b/(r.gcd b)) ↔ _
        rw [hq.dvd_mul,and_iff_right eq]
        exact or_congr Iff.rfl (ih lf (right_ne_zero_of_mul hn))

lemma tag_spec {x q : ℕ} (hx : 1 < x) (hu : x ≤ limit) (hq : q.Prime)
    (ht : tag x (radical x) ≠ 0) :
    q ∣ tag x (radical x) ↔ q ∣ x.divisors.card := by
  have xp : x ≠ 0 := by omega
  rw [Nat.card_divisors xp, (Nat.prime_iff.mp hq).dvd_finsetProd_iff]
  have h := layers_spec (f:=21) (first_level hx hu) hq ht
  refine h.trans ?_
  constructor
  · rintro ⟨p,hp,h1,h2⟩
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_iff_one_le_factorization xp).mpr h1,xp⟩,h2⟩
  · rintro ⟨p,hp,hd⟩
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨p,h1,(h1.dvd_iff_one_le_factorization xp).mp h2,hd⟩

end GreedyCheck

namespace GreedyCheck

def Both (x t y : ℕ) : Prop := 1 < x.gcd y ∧ 1 < t.gcd y

def Good (U : ℕ → Prop) (x t y : ℕ) : Prop := 0 < y ∧ ¬U y ∧ Both x t y

lemma common {x y : ℕ} (hy : 0 < y) :
    1 < x.gcd y ↔ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
    exact ⟨p,hp,dvd_trans hd (Nat.gcd_dvd_left _ _),dvd_trans hd (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨p,hp,h1,h2⟩
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hy) (Nat.dvd_gcd h1 h2))

lemma both_iff {x y : ℕ} (hx : 1 < x) (hu : x ≤ limit) (hy : 0 < y)
    (ht : tag x (radical x) ≠ 0) :
    Both x (tag x (radical x)) y ↔ 1 < y.gcd x ∧ 1 < y.gcd x.divisors.card := by
  rw [Both,Nat.gcd_comm y x,Nat.gcd_comm y x.divisors.card,common hy,common hy,common hy]
  apply and_congr_right
  intro _
  exact exists_congr fun p => and_congr_right fun hp =>
    and_congr (tag_spec hx hu hp ht) Iff.rfl

def Covers (n k : ℕ) (ps : List ℕ) : Prop :=
  (∀ p ∈ ps, p = 0 ∨ 1 < p ∧ p ∣ n) ∧
    ∀ p : ℕ, p.Prime → k ≤ p → p ∣ n → p ∈ ps ∨ 0 ∈ ps

lemma parts_cover {n k : ℕ} (hn : 0 < n) (hk : 5 ≤ k) (ko : k % 2 = 1) (f : ℕ) :
    Covers n k (parts f n k) := by
  induction f generalizing n k with
  | zero => simp [Covers,parts]
  | succ f ih =>
    rw [parts]
    cases a : Nat.ble n 1 with
    | true =>
      have e := Nat.ble_eq.mp a
      have he : n = 1 := by omega
      refine ⟨by simp,?_⟩
      exact fun p hp _ h => (hp.ne_one (Nat.eq_one_of_dvd_one (he ▸ h))).elim
    | false =>
      rw [cond_false]
      cases b : primeCheck n with
      | true =>
        have hp := primeCheck_sound b
        refine ⟨?_,?_⟩
        · simpa using (show n = 0 ∨ 1 < n ∧ n ∣ n from Or.inr ⟨hp.one_lt,dvd_refl _⟩)
        · intro p h _ hd
          have := ((Nat.dvd_prime hp).mp hd).resolve_left h.ne_one
          simp [this]
      | false =>
        rw [cond_false]
        cases c : Nat.beq (Nat.mod n k) 0 with
        | true =>
          rw [cond_true]
          have hd : k ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp c)
          have aux := ih (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)) hk ko
          refine ⟨?_,?_⟩
          · intro p h
            rcases List.mem_cons.mp h with h | h
            · subst p;exact Or.inr ⟨by omega,hd⟩
            · rcases aux.1 p h with e|⟨e,hp⟩
              · exact Or.inl e
              · exact Or.inr ⟨e,dvd_trans hp (Nat.div_dvd_of_dvd hd)⟩
          · intro p hp hkp hpd
            by_cases e : p=k
            · exact Or.inl (List.mem_cons.mpr (Or.inl e))
            have nd : ¬p ∣ k := fun h => e (le_antisymm (Nat.le_of_dvd (by omega) h) hkp)
            have pd : p ∣ n/k := (hp.dvd_mul.mp (by rwa [Nat.mul_div_cancel' hd] :
                p ∣ k*(n/k))).resolve_left nd
            exact (aux.2 p hp hkp pd).imp (List.mem_cons_of_mem k) (List.mem_cons_of_mem k)
        | false =>
          rw [cond_false]
          have aux := ih hn (show 5 ≤ k+2 by omega) (by omega)
          refine ⟨aux.1,?_⟩
          intro p hp hk' hd
          have ne : p ≠ k := fun h => by
            subst p
            have he : Nat.beq (Nat.mod n k) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
            exact Bool.false_ne_true (c.symm.trans he)
          have ho := hp.eq_two_or_odd
          exact aux.2 p hp (by omega) hd

lemma skip_dvd (a : ℕ) : skip23 a ∣ a :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma skip_pos {a : ℕ} (ha : 0 < a) : 0 < skip23 a :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ha)

lemma skip_keeps {p a : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ a) : p ∣ skip23 a := by
  let g := Nat.gcd a (6^21)
  have h : ¬p ∣ g := by
    intro h
    have h6 : p ∣ 6 := hp.dvd_of_dvd_pow (dvd_trans h (Nat.gcd_dvd_right _ _))
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from h6) with h|h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  have he : a/g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  change p ∣ a/g
  exact (hp.dvd_mul.mp (show p ∣ a/g*g by rwa [he])).resolve_right h

lemma large_prime {p y : ℕ} (hy : exotic y = true) (hp : p.Prime) (hd : p ∣ y) : 5 ≤ p := by
  have hg := Nat.beq_eq.mp hy
  have hnd : ¬p ∣ 6 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd hd h))
  have he2 : p ≠ 2 := by rintro rfl;exact hnd (by decide)
  have he3 : p ≠ 3 := by rintro rfl;exact hnd (by decide)
  have := hp.two_le
  have := hp.eq_two_or_odd
  omega

end GreedyCheck

namespace GreedyCheck

lemma bit_iff (m i : ℕ) : bit m i = true ↔ m.testBit i = true := by
  change Nat.beq ((m >>> i) % 2) 1 = true ↔ _
  rw [Nat.beq_eq,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

lemma ble_no {a b : ℕ} (he : Nat.ble a b = false) : ¬a ≤ b :=
  fun h => Bool.false_ne_true (he.symm.trans (Nat.ble_eq.mpr h))

lemma beq_no {a b : ℕ} (he : Nat.beq a b = false) : a ≠ b :=
  fun h => Bool.false_ne_true (he.symm.trans (Nat.beq_eq.mpr h))

lemma lower_bit {b d : ℕ} (hd : d ≤ 4095) (i : ℕ) :
    (lower b d).testBit i = (decide (i < 21) && b.testBit (d*21+i)) := by
  rw [lower, Nat.ble_eq.mpr hd,cond_true]
  change ((b >>> (d*21)) % 2^21).testBit i = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma lower_small (b d : ℕ) : lower b d < 2^21 := by
  unfold lower
  cases Nat.ble d 4095 with
  | false => exact Nat.two_pow_pos _
  | true => exact Nat.mod_lt _ (by decide : 0 < 2097152)

lemma bit_off {v i : ℕ} (hv : v < 2^21) (hi : 21 ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))

lemma lower_save {b d v j : ℕ} (hv : v < 2^21) :
    lower (save b d v) j = if j = d ∧ d ≤ 4095 then v else lower b j := by
  by_cases hd : d ≤ 4095
  · rw [save, Nat.ble_eq.mpr hd,cond_true]
    change lower (b ^^^ ((lower b d ^^^ v) <<< (d*21))) j = _
    by_cases hj : j ≤ 4095
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases eq : j = d
      · subst j
        rw [if_pos ⟨rfl,hd⟩,lower_bit hd]
        by_cases hi : i < 21
        · have le : d*21 + i ≥ d*21 := by omega
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft,decide_eq_true le,
            show d*21+i-d*21 = i by omega,Nat.testBit_xor,lower_bit hd,decide_eq_true hi]
          cases b.testBit (d*21+i) <;> cases v.testBit i <;> rfl
        · rw [decide_eq_false hi,bit_off hv (by omega), Bool.false_and]
      · rw [if_neg (fun h => eq h.1),lower_bit hj,lower_bit hj]
        by_cases hi : i < 21
        · rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
          by_cases h : j * 21 + i ≥ d*21
          · have h' : 21 ≤ j*21+i-d*21 := by omega
            rw [Nat.testBit_xor,bit_off (lower_small _ _) h',bit_off hv h']
            simp
          · rw [decide_eq_false h];simp
        · rw [decide_eq_false hi];simp
    · have h : Nat.ble j 4095 = false := Bool.eq_false_iff.mpr (fun he => hj (Nat.ble_eq.mp he))
      rw [if_neg (by omega)]
      simp only [lower,h,cond_false]
  · have h : Nat.ble d 4095 = false := Bool.eq_false_iff.mpr (fun he => hd (Nat.ble_eq.mp he))
    rw [save,h,cond_false,if_neg (by omega)]

def Ready (U : ℕ → Prop) (c : ℕ) : Prop :=
  ∀ (d y : ℕ), 0 < y → exotic y = true → d ∣ y → ¬U y → lower c d ≤ y

lemma Ready.mono {U V : ℕ → Prop} {c : ℕ} (h : Ready U c) (h' : ∀ i, U i → V i) :
    Ready V c :=
  fun d y yp ye yd hy => h d y yp ye yd (fun e => hy (h' _ e))

lemma Ready.update {U : ℕ → Prop} {c d v : ℕ} (h : Ready U c) (hv : v < 2^21)
    (hb : ∀ y, 0 < y → exotic y = true → d ∣ y → ¬U y → v ≤ y) :
    Ready U (save c d v) := by
  intro j y yp ye yd hy
  rw [lower_save hv]
  split
  · rename_i he
    exact hb y yp ye (he.1 ▸ yd) hy
  · exact h j y yp ye yd hy

lemma hint_good {U : ℕ → Prop} {c d p q : ℕ} (hc : Ready U c)
    (hp : p ∣ d) (hq : q ∣ d) (y : ℕ) (hy : 0 < y) (he : exotic y = true)
    (hd : d ∣ y) (hn : ¬U y) : hint c d p q ≤ y := by
  unfold hint
  cases Nat.ble d 4095 with
  | true => exact hc _ _ hy he hd hn
  | false =>
    exact max_le (hc _ _ hy he (dvd_trans hp hd) hn) (hc _ _ hy he (dvd_trans hq hd) hn)

end GreedyCheck

namespace GreedyCheck

/- A scan starts with the current upper bound u and can return the failure
value 0. Any strict, positive improvement is a genuine witness. A scan
covers P when every legal candidate in P is at least the result. -/
structure Best (U : ℕ → Prop) (x t : ℕ) (P : ℕ → Prop) (u v : ℕ) : Prop where
  le : v ≤ u
  hit : 0 < v → v < u → Good U x t v
  low : ∀ y, Good U x t y → P y → v ≤ y

lemma Best.weaken {U P R : ℕ → Prop} {x t u v : ℕ} (a : Best U x t P u v)
    (h : ∀ y, Good U x t y → R y → P y) : Best U x t R u v :=
  ⟨a.le,a.hit,fun y hy hr => a.low y hy (h y hy hr)⟩

lemma Best.chain {U P R : ℕ → Prop} {x t u v w : ℕ}
    (a : Best U x t P u v) (b : Best U x t R v w) :
    Best U x t (fun y => P y ∨ R y) u w := by
  refine ⟨b.le.trans a.le,?_,?_⟩
  · intro hw hw'
    rcases b.le.eq_or_lt with he|he
    · subst w; exact a.hit hw hw'
    · exact b.hit hw he
  · rintro y hy (h|h)
    · exact b.le.trans (a.low y hy h)
    · exact b.low y hy h

lemma best_fail {U P : ℕ → Prop} {x t u : ℕ} : Best U x t P u 0 :=
  ⟨Nat.zero_le _,fun h => (Nat.lt_irrefl _ h).elim,fun _ _ _ => Nat.zero_le _⟩

def Outside (U : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ y, exotic y = true → (bit m (y/3) = true ↔ U y)

lemma exotic_odd {d j : ℕ} (he : exotic (d*j) = true) : j % 2 = 1 := by
  have hg : Nat.gcd (d*j) 6 = 1 := Nat.beq_eq.mp he
  by_contra hn
  have hd : 2 ∣ j := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.dvd_gcd (dvd_mul_of_dvd_right hd d) (show 2 ∣ 6 by decide)
  rw [hg] at this
  exact (by decide : ¬2 ∣ 1) this

lemma seek_ok {U : ℕ → Prop} {x t d m : ℕ} (ho : Outside U m) (hd : 0 < d)
    (ha : ∀ y, 0 < y → d ∣ y → Both x t y) (f u j : ℕ) (hj : j % 2 = 1) :
    Best U x t (fun y => exotic y = true ∧ d ∣ y ∧ d*j ≤ y)
      u (seek f d (d*j) m u) := by
  induction f generalizing j with
  | zero => exact best_fail
  | succ f ih =>
    rw [seek]
    cases hc : Nat.ble u (d*j) with
    | true =>
      exact ⟨le_rfl,fun _ h => (lt_irrefl _ h).elim,fun y _ h => (Nat.ble_eq.mp hc).trans h.2.2⟩
    | false =>
      rw [cond_false]
      cases e : exotic (d*j) && !bit m (Nat.div (d*j) 3) with
      | true =>
        rw [cond_true]
        refine ⟨le_of_lt (lt_of_not_ge (ble_no hc)),?_,fun _ _ h => h.2.2⟩
        intro h _
        rw [Bool.and_eq_true,Bool.not_eq_true'] at e
        refine ⟨h,?_,ha _ h (dvd_mul_right _ _)⟩
        intro he
        exact Bool.false_ne_true (e.2.symm.trans ((ho _ e.1).mpr he))
      | false =>
        rw [cond_false]
        have eq : Nat.add (d*j) (Nat.add d d) = d*(j+2) := by
          change d*j+(d+d) = _
          rw [Nat.mul_add,mul_two]
        rw [eq]
        apply (ih (j+2) (by omega)).weaken
        rintro y hy ⟨hey,⟨k,rfl⟩,hle⟩
        have hk := exotic_odd hey
        have hkj := Nat.le_of_mul_le_mul_left hle hd
        have ne : k ≠ j := by
          intro he
          subst k
          have hn : bit m (Nat.div (d*j) 3) = false :=
            Bool.eq_false_iff.mpr (fun hb => hy.2.1 ((ho _ hey).mp hb))
          rw [hey,hn] at e
          contradiction
        exact ⟨hey, dvd_mul_right _ _, Nat.mul_le_mul_left _ (by omega)⟩

def firstOdd (s d : ℕ) :=
  let j := (s-1)/d+1
  bif Nat.beq (Nat.mod j 2) 0 then Nat.add j 1 else j

lemma first_odd (s d : ℕ) : firstOdd s d % 2 = 1 := by
  let j := (s-1)/d+1
  change (bif Nat.beq (j%2) 0 then j+1 else j) % 2 = 1
  cases e : Nat.beq (j%2) 0 with
  | true => have := Nat.beq_eq.mp e;rw [cond_true];omega
  | false => have := beq_no e; rw [cond_false];omega

lemma first_le {d s y : ℕ} (hd : 0 < d) (hy : 0 < y) (he : exotic y = true)
    (hdv : d ∣ y) (hle : s ≤ y) : d * firstOdd s d ≤ y := by
  obtain ⟨k,rfl⟩ := hdv
  have hk := exotic_odd he
  have hl : (s-1)/d < k := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm];omega)
  apply Nat.mul_le_mul_left
  let j := (s-1)/d+1
  have hj : j ≤ k := hl
  change (bif Nat.beq (j%2) 0 then j+1 else j) ≤ k
  cases e : Nat.beq (j%2) 0 with
  | true => have := Nat.beq_eq.mp e;rw [cond_true];omega
  | false => exact hj

def Via (d y : ℕ) := exotic y = true ∧ (d=0 ∨ d ∣ y)

lemma ready_empty (U : ℕ → Prop) : Ready U 0 := by
  intro d y _ _ _ _
  unfold lower
  cases Nat.ble d 4095 with
  | false => exact Nat.zero_le _
  | true =>
    change ((0:ℕ) >>> (d*21)) % 2097152 ≤ y
    simp

lemma restrict_ok {U : ℕ → Prop} {x t m d p q : ℕ} {b : Bound}
    (ho : Outside U m) (hc : Ready U b.cache) (hu : b.v < 2^21)
    (hp : p ∣ d) (hq : q ∣ d)
    (ha : d ≠ 0 → ∀ y, 0 < y → d ∣ y → Both x t y) :
    Ready U (restrictD b m d p q).cache ∧
    Best U x t (Via d) b.v (restrictD b m d p q).v := by
  simp only [restrictD]
  cases h : Nat.beq d 0 with
  | true => exact ⟨ready_empty U,best_fail⟩
  | false =>
    have hd := beq_no h
    have hp' : 0 < d := Nat.pos_of_ne_zero hd
    let s := hint b.cache d p q
    have h0 : ∀ y, Good U x t y → Via d y →
        exotic y = true ∧ d ∣ y ∧ s ≤ y := by
      rintro y ⟨h1,h2,_⟩ ⟨e,h3⟩
      have h4 := h3.resolve_left hd
      exact ⟨e,h4,hint_good hc hp hq y h1 e h4 h2⟩
    cases hb : Nat.ble b.v (hint b.cache d p q) with
    | true =>
      exact ⟨hc,le_rfl,fun _ e => (lt_irrefl _ e).elim,
        fun y h1 h2 => (Nat.ble_eq.mp hb).trans (h0 y h1 h2).2.2⟩
    | false =>
      have hn := seek_ok ho hp' (ha hd) 64 b.v _ (first_odd s d)
      have ht : Best U x t (Via d) b.v (seek 64 d (d*firstOdd s d) m b.v) := by
        apply hn.weaken
        intro y hy hv
        obtain ⟨he,hdy,hle⟩ := h0 y hy hv
        exact ⟨he,hdy,first_le hp' hy.1 he hdy hle⟩
      exact ⟨hc.update (lt_of_le_of_lt ht.le hu) (fun y hy he hdy hny =>
        ht.low y ⟨hy,hny,ha hd y hy hdy⟩ ⟨he,Or.inr hdy⟩),ht⟩

end GreedyCheck

namespace GreedyCheck

def joint (p q : Nat) := bif Nat.beq p q then p else Nat.mul p q

lemma joint_dvd (p q : ℕ) : p ∣ joint p q ∧ q ∣ joint p q := by
  unfold joint
  cases e : Nat.beq p q with
  | true => rw [Nat.beq_eq.mp e];exact ⟨dvd_refl _,dvd_refl _⟩
  | false => exact ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩

lemma joint_least {p q y : ℕ} (hp : p.Prime) (hq : q.Prime) (a : p ∣ y) (b : q ∣ y) :
    joint p q ∣ y := by
  unfold joint
  cases e : Nat.beq p q with
  | true => exact a
  | false => exact ((Nat.coprime_primes hp hq).mpr (beq_no e)).mul_dvd_of_dvd_of_dvd a b

def Factor (n p : ℕ) := p = 0 ∨ 1 < p ∧ p ∣ n

lemma joint_both {p q x t : ℕ} (hp : Factor x p) (hq : Factor t q)
    (h : joint p q ≠ 0) (y : ℕ) (hy : 0 < y) (hd : joint p q ∣ y) :
    Both x t y := by
  obtain ⟨ha,hb⟩ := joint_dvd p q
  obtain ⟨hp',hpx⟩ := hp.resolve_left (fun e => h (Nat.zero_dvd.mp (e ▸ ha : 0 ∣ joint p q)))
  obtain ⟨hq',hqt⟩ := hq.resolve_left (fun e => h (Nat.zero_dvd.mp (e ▸ hb : 0 ∣ joint p q)))
  exact ⟨hp'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hy)
    (Nat.dvd_gcd hpx (dvd_trans ha hd))),
    hq'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hy)
    (Nat.dvd_gcd hqt (dvd_trans hb hd)))⟩

lemma byFactor_ok {U : ℕ → Prop} {x t m q : ℕ} {b : Bound} (ho : Outside U m)
    (hc : Ready U b.cache) (hu : b.v < 2^21) (hq : Factor t q)
    {ps : List ℕ} (hp : ∀ p ∈ ps, Factor x p) :
    Ready U (byFactor m q ps b).cache ∧
    Best U x t (fun y => ∃ p ∈ ps, Via (joint p q) y) b.v (byFactor m q ps b).v := by
  induction ps generalizing b with
  | nil => exact ⟨hc,le_rfl,fun _ h => (lt_irrefl _ h).elim,by simp⟩
  | cons p ps ih =>
    obtain ⟨h1,h2⟩ := joint_dvd p q
    obtain ⟨hr,hb⟩ := restrict_ok ho hc hu h1 h2 (joint_both (hp p (by simp)) hq)
    obtain ⟨hr',hb'⟩ := ih hr (lt_of_le_of_lt hb.le hu) (fun k e => hp k (by simp [e]))
    refine ⟨hr', (hb.chain hb').weaken ?_⟩
    rintro y _ ⟨k,hk,he⟩
    rcases List.mem_cons.mp hk with rfl | h
    · exact Or.inl he
    · exact Or.inr ⟨k,h,he⟩

lemma filterAll_ok {U : ℕ → Prop} {x t m : ℕ} {b : Bound} (ho : Outside U m)
    (hc : Ready U b.cache) (hu : b.v < 2^21) {ps qs : List ℕ}
    (hp : ∀ p ∈ ps, Factor x p) (hq : ∀ q ∈ qs, Factor t q) :
    Ready U (filterAll m ps qs b).cache ∧
    Best U x t (fun y => ∃ q ∈ qs, ∃ p ∈ ps, Via (joint p q) y)
      b.v (filterAll m ps qs b).v := by
  induction qs generalizing b with
  | nil => exact ⟨hc,le_rfl,fun _ h => (lt_irrefl _ h).elim,by simp⟩
  | cons q qs ih =>
    obtain ⟨hr,hb⟩ := byFactor_ok ho hc hu (hq q (by simp)) hp
    obtain ⟨hr',hb'⟩ := ih hr (lt_of_le_of_lt hb.le hu) (fun k e => hq k (by simp [e]))
    refine ⟨hr', (hb.chain hb').weaken ?_⟩
    rintro y _ ⟨k,hk,he⟩
    rcases List.mem_cons.mp hk with rfl | h
    · exact Or.inl he
    · exact Or.inr ⟨k,h,he⟩

lemma zero_left (q : ℕ) : joint 0 q = 0 := Nat.zero_dvd.mp (joint_dvd 0 q).1
lemma zero_right (p : ℕ) : joint p 0 = 0 := Nat.zero_dvd.mp (joint_dvd p 0).2

lemma rare_ok {U : ℕ → Prop} {x t m : ℕ} {b : Bound} (ho : Outside U m)
    (hc : Ready U b.cache) (hu : b.v < 2^21) (hx : 1 < x) (hl : x ≤ limit) (ht : 0 < t) :
    Ready U (rare b m (radical x) t).cache ∧
    Best U x t (fun y => exotic y = true) b.v (rare b m (radical x) t).v := by
  have qpart : ∀ y, Good U x t y → exotic y = true →
      ∃ q, Nat.Prime q ∧ 5 ≤ q ∧ q ∣ skip23 t ∧ q ∣ y := by
    intro y hy he
    obtain ⟨q,hq,h1,h2⟩ := (common hy.1).mp hy.2.2.2
    have h5 := large_prime he hq h2
    exact ⟨q,hq,h5,skip_keeps hq h5 h1,h2⟩
  simp only [rare]
  cases e : Nat.beq (skip23 t) 1 with
  | true =>
    refine ⟨hc,le_rfl,fun _ h => (lt_irrefl _ h).elim,?_⟩
    intro y hy he
    obtain ⟨q,hq,_,hd,_⟩ := qpart y hy he
    rw [Nat.beq_eq.mp e] at hd
    exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | false =>
    have ps := parts_cover (skip_pos (radical_factors hx hl).1) (k:=5) (by decide) (by decide) 620
    have qs := parts_cover (skip_pos ht) (k:=5) (by decide) (by decide) 620
    have dd := dvd_trans (skip_dvd (radical x)) (rad_dvd hx hl)
    obtain ⟨hr,hb⟩ := filterAll_ok (x:=x) (t:=t) ho hc hu
      (fun p h => (ps.1 p h).imp_right fun w => ⟨w.1,dvd_trans w.2 dd⟩)
      (fun q h => (qs.1 q h).imp_right fun w => ⟨w.1,dvd_trans w.2 (skip_dvd t)⟩)
    refine ⟨hr,hb.weaken ?_⟩
    intro y hy he
    obtain ⟨q,hq,hq5,hqd,hqy⟩ := qpart y hy he
    obtain ⟨p,hp,hpx,hpy⟩ := (common hy.1).mp hy.2.2.1
    have hp5 := large_prime he hp hpy
    have hp' := skip_keeps hp hp5 ((prime_radical hx hl hp).mpr hpx)
    rcases qs.2 q hq hq5 hqd with ha|ha <;> rcases ps.2 p hp hp5 hp' with hb|hb
    · exact ⟨q,ha,p,hb,he,Or.inr (joint_least hp hq hpy hqy)⟩
    · exact ⟨q,ha,0,hb,he,Or.inl (zero_left q)⟩
    · exact ⟨0,ha,p,hb,he,Or.inl (zero_right p)⟩
    · exact ⟨0,ha,0,hb,he,Or.inl (zero_right 0)⟩

end GreedyCheck

namespace GreedyCheck

/- Each dense progression has a moving base. All earlier entries are
used and the mask describes the entire remaining ray, including its
unoccupied tail. -/
def OnRay (d b y : ℕ) : Prop := ∃ j, y = b+d*j

def Mask (U : ℕ → Prop) (d b m : ℕ) : Prop :=
  ∀ j, m.testBit j = true ↔ U (b+d*j)

structure WheelOK (U : ℕ → Prop) (d s : ℕ) (w : Wheel) : Prop where
  pos : 0 < w.base
  onRay : OnRay d s w.base
  full : Mask U d w.base w.used
  tail : ∀ y, OnRay d s y → ¬U y → OnRay d w.base y

lemma Mask.front {U : ℕ → Prop} {d b m : ℕ} (hm : Mask U d b m) :
    m % 2 = 1 ↔ U b := by
  simpa only [Nat.testBit_zero,decide_eq_true_eq,Nat.mul_zero,Nat.add_zero] using hm 0

lemma Mask.shift {U : ℕ → Prop} {d b m : ℕ} (hm : Mask U d b m) :
    Mask U d (b+d) (m >>> 1) := by
  intro j
  rw [Nat.testBit_shiftRight,hm,Nat.mul_add,Nat.mul_one,Nat.add_assoc]

lemma ray_step {d b y : ℕ} (hy : OnRay d b y) (hne : y ≠ b) : OnRay d (b+d) y := by
  obtain ⟨j,rfl⟩ := hy
  cases j with
  | zero => simp at hne
  | succ j => exact ⟨j,by rw [Nat.mul_succ];omega⟩

lemma stream_ok {U : ℕ → Prop} {d b m : ℕ} (hm : Mask U d b m) (x t f u : ℕ) :
    Best U x t (OnRay d b) u (stream f x t d b m u) := by
  induction f generalizing b m with
  | zero => exact best_fail
  | succ f ih =>
    rw [stream]
    cases h : Nat.ble u b with
    | true =>
      refine ⟨le_rfl,fun _ he => (lt_irrefl _ he).elim,?_⟩
      rintro _ _ ⟨j,rfl⟩
      exact (Nat.ble_eq.mp h).trans (Nat.le_add_right _ _)
    | false =>
      rw [cond_false]
      have cond : (Nat.beq (Nat.mod m 2) 0 && Nat.ble 2 (Nat.gcd x b) &&
          Nat.ble 2 (Nat.gcd t b)) = true ↔ ¬ U b ∧ Both x t b := by
        rw [Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.ble_eq,
          and_assoc,← hm.front]
        change m % 2 = 0 ∧ Both x t b ↔ _
        exact and_congr (by omega) Iff.rfl
      cases e : Nat.beq (Nat.mod m 2) 0 && Nat.ble 2 (Nat.gcd x b) && Nat.ble 2 (Nat.gcd t b) with
      | true =>
        rw [cond_true]
        refine ⟨le_of_lt (lt_of_not_ge (ble_no h)),fun hb _ => ⟨hb,cond.mp e⟩,?_⟩
        rintro _ _ ⟨j,rfl⟩
        exact Nat.le_add_right _ _
      | false =>
        rw [cond_false]
        apply (ih hm.shift).weaken
        intro y hy hr
        apply ray_step hr
        rintro rfl
        exact Bool.false_ne_true (e.symm.trans (cond.mpr hy.2))

lemma WheelOK.scan {U : ℕ → Prop} {d s : ℕ} {w : Wheel} (h : WheelOK U d s w)
    (x t f u : ℕ) :
    Best U x t (OnRay d s) u (stream f x t d w.base w.used u) :=
  (stream_ok h.full x t f u).weaken fun y hy hr => h.tail y hr hy.2.1

lemma trim_ok {U : ℕ → Prop} {d s b m : ℕ} (h : WheelOK U d s ⟨b,m⟩) (f : ℕ) :
    WheelOK U d s (trim f d b m) := by
  induction f generalizing b m with
  | zero => exact h
  | succ f ih =>
    rw [trim]
    cases e : Nat.beq (Nat.mod m 2) 1 with
    | false => exact h
    | true =>
      rw [cond_true]
      apply ih
      refine ⟨Nat.add_pos_left h.pos d,?_,h.full.shift,?_⟩
      · obtain ⟨j,hj⟩ := h.onRay
        change b = s + d*j at hj
        exact ⟨j+1,by change b+d = _;rw [hj,Nat.mul_succ,Nat.add_assoc]⟩
      · intro y hy hn
        have hb : U b := h.full.front.mp (Nat.beq_eq.mp e)
        exact ray_step (h.tail y hy hn) (fun e => hn (e.symm ▸ hb))

def Insert (U : ℕ → Prop) (y i : ℕ) := i = y ∨ U i

lemma bit_insert (m j i : ℕ) :
    (m ||| (1 <<< j)).testBit i = true ↔ j = i ∨ m.testBit i = true := by
  rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,or_comm]

lemma WheelOK.marked {U : ℕ → Prop} {d s y : ℕ} {w : Wheel} (h : WheelOK U d s w)
    (hd : 0 < d) (hy : OnRay d s y) (hn : ¬U y) :
    WheelOK (Insert U y) d s (mark d w y) := by
  obtain ⟨j,hj⟩ := h.tail y hy hn
  unfold mark
  apply trim_ok
  refine ⟨h.pos,h.onRay,?_,fun z hz hz' => h.tail z hz (fun a => hz' (Or.inr a))⟩
  intro i
  change (w.used ||| (1 <<< ((y-w.base)/d))).testBit i = true ↔ Insert U y (w.base+d*i)
  rw [bit_insert,h.full,Insert,hj,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro rfl; rfl
  · intro he
    exact (Nat.mul_left_cancel hd (Nat.add_left_cancel he)).symm

lemma WheelOK.unchanged {U : ℕ → Prop} {d s y : ℕ} {w : Wheel} (h : WheelOK U d s w)
    (hy : ¬OnRay d s y) : WheelOK (Insert U y) d s w := by
  refine ⟨h.pos,h.onRay,?_,fun z hz hz' => h.tail z hz (fun a => hz' (Or.inr a))⟩
  intro i
  rw [h.full,Insert]
  refine ⟨Or.inr,?_⟩
  rintro (e|he)
  · obtain ⟨j,hj⟩ := h.onRay
    exact (hy ⟨j+i,by rw [← e,hj,Nat.mul_add,Nat.add_assoc]⟩).elim
  · exact he

end GreedyCheck

namespace GreedyCheck

lemma exotic_iff (y : ℕ) : exotic y = true ↔ y % 6 = 1 ∨ y % 6 = 5 := by
  rw [exotic,Nat.beq_eq,Nat.gcd_comm,Nat.gcd_rec]
  have h : y % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize y % 6 = r at *
  interval_cases r <;> decide

lemma ev_ray {y : ℕ} (hy : 0 < y) : OnRay 2 2 y ↔ y % 2 = 0 := by
  constructor
  · rintro ⟨j,rfl⟩;omega
  · intro h
    exact ⟨y/2-1,by omega⟩

lemma tr_ray {y : ℕ} : OnRay 6 3 y ↔ y % 6 = 3 := by
  constructor
  · rintro ⟨j,rfl⟩;omega
  · intro h
    exact ⟨y/6,by omega⟩

lemma Outside.same {U : ℕ → Prop} {m y : ℕ} (h : Outside U m) (hy : exotic y ≠ true) :
    Outside (Insert U y) m := by
  intro i hi
  rw [h i hi,Insert]
  exact ⟨Or.inr,fun e => e.resolve_left (fun r => hy (r ▸ hi))⟩

lemma Outside.marked {U : ℕ → Prop} {m y : ℕ} (h : Outside U m) (hy : exotic y = true) :
    Outside (Insert U y) (m ||| (1 <<< (y/3))) := by
  intro i hi
  rw [bit_iff,bit_insert,← bit_iff,h i hi,Insert]
  have a := (exotic_iff _).mp hy
  have b := (exotic_iff _).mp hi
  exact or_congr (by omega) Iff.rfl

structure Tracks (U : ℕ → Prop) (b : Box) : Prop where
  gt : 1 < b.x
  small : b.x ≤ limit
  ev : WheelOK U 2 2 b.ev
  tr : WheelOK U 6 3 b.tr
  out : Outside U b.outside
  ready : Ready U b.cache

def update (b : Box) (c y : Nat) : Box :=
  bif Nat.beq (Nat.mod y 2) 0 then ⟨y,mark 2 b.ev y,b.tr,b.outside,c⟩ else
  bif Nat.beq (Nat.mod y 3) 0 then ⟨y,b.ev,mark 6 b.tr y,b.outside,c⟩ else
    ⟨y,b.ev,b.tr,Nat.lor b.outside (Nat.shiftLeft 1 (Nat.div y 3)),c⟩

lemma update_x (b : Box) (c y : ℕ) : (update b c y).x = y := by
  unfold update
  cases Nat.beq (Nat.mod y 2) 0 <;> cases Nat.beq (Nat.mod y 3) 0 <;> rfl

lemma Tracks.update {U : ℕ → Prop} {b : Box} {y c : ℕ} (h : Tracks U b) (hc : Ready U c)
    (hg : 1 < y) (hl : y ≤ limit) (hn : ¬ U y) : Tracks (Insert U y) (GreedyCheck.update b c y) := by
  have h2 := ev_ray (y:=y) (by omega)
  have h3 := tr_ray (y:=y)
  have h6 := exotic_iff y
  have hr : Ready (Insert U y) c := hc.mono fun _ => Or.inr
  unfold GreedyCheck.update
  cases e : Nat.beq (Nat.mod y 2) 0 with
  | true =>
    have he : y % 2 = 0 := Nat.beq_eq.mp e
    exact ⟨hg,hl,h.ev.marked (by decide) (h2.mpr he) hn,
      h.tr.unchanged (fun h => by have := h3.mp h;omega),
      h.out.same (fun h => by have := h6.mp h;omega),hr⟩
  | false =>
    rw [cond_false]
    have he : y % 2 ≠ 0 := beq_no e
    have hev := h.ev.unchanged (fun h => he (h2.mp h))
    cases e' : Nat.beq (Nat.mod y 3) 0 with
    | true =>
      have ht : y % 3 = 0 := Nat.beq_eq.mp e'
      exact ⟨hg,hl,hev,h.tr.marked (by decide) (h3.mpr (by omega)) hn,
        h.out.same (fun h => by have := h6.mp h;omega),hr⟩
    | false =>
      have ht : y % 3 ≠ 0 := beq_no e'
      exact ⟨hg,hl,hev,h.tr.unchanged (fun h => by have := h3.mp h;omega),
        h.out.marked (h6.mpr (by omega)),hr⟩

lemma even_only {x t y : ℕ} (hy : 0 < y) (g : Both x t y) (hd : t ∣ 2097152) :
    OnRay 2 2 y := by
  obtain ⟨p,hp,hpt,hpy⟩ := (common hy).mp g.2
  have hpow : p ∣ 2^21 := dvd_trans hpt hd
  have e := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow)).resolve_left hp.ne_one
  exact (ev_ray hy).mpr (Nat.mod_eq_zero_of_dvd (e ▸ hpy))

def rareBound (b : Box) (u t : Nat) : Bound :=
  rare ⟨u,b.cache⟩ b.outside (radical b.x) t

def chosen (b : Box) (u t : Nat) :=
  let h := stream 74 b.x t 2 b.ev.base b.ev.used (rareBound b u t).v
  bif Nat.beq (Nat.mod 2097152 t) 0 then h else
    stream 74 b.x t 6 b.tr.base b.tr.used h

lemma Tracks.choose {U : ℕ → Prop} {b : Box} {u t : ℕ} (h : Tracks U b)
    (hu : u < 2^21) (ht : 0 < t) :
    Ready U (rareBound b u t).cache ∧ Best U b.x t (fun _ => True) u (chosen b u t) := by
  obtain ⟨hc,hr⟩ := rare_ok (b:=⟨u,b.cache⟩) h.out h.ready hu h.gt h.small ht
  have he := hr.chain (h.ev.scan b.x t 74 _)
  refine ⟨hc,?_⟩
  simp only [chosen]
  cases e : Nat.beq (Nat.mod 2097152 t) 0 with
  | true =>
    apply he.weaken
    intro y hy _
    exact Or.inr (even_only hy.1 hy.2.2 (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp e)))
  | false =>
    apply (he.chain (h.tr.scan b.x t 74 _)).weaken
    intro y hy _
    rw [exotic_iff,ev_ray hy.1,tr_ray]
    omega

end GreedyCheck

namespace GreedyCheck

open OMA.S_oeis_a356431 OMA.R_oeis_a356431_R1_H2_R1

def Used (j y : ℕ) := y ∈ terms j

lemma identify {j y u : ℕ} {b : Box} (h : Tracks (Used j) b) (he : b.x = a (j+2))
    (ht : tag b.x (radical b.x) ≠ 0)
    (hb : Best (Used j) b.x (tag b.x (radical b.x)) (fun _ => True) u y)
    (hp : 0 < y) (hlt : y < u) : a (j+3) = y := by
  obtain ⟨_,hu,hboth⟩ := hb.hit hp hlt
  have hy := (both_iff h.gt h.small hp ht).mp hboth
  obtain ⟨ha,ha',ha''⟩ := step_ok j (greater j)
  apply le_antisymm
  · rw [next_value]
    unfold OMA.S_oeis_a356431.next
    apply Nat.sInf_le
    rw [he,at_head] at hy
    exact ⟨hp,hu,hy⟩
  · apply hb.low _ _ trivial
    refine ⟨ha,ha',(both_iff h.gt h.small ha ht).mpr ?_⟩
    rw [he]
    exact ha''

lemma used_succ (j : ℕ) : Used (j+1) = Insert (Used j) (a (j+3)) := by
  funext y
  apply propext
  rw [Used,terms,List.mem_cons,Insert,next_value]
  rfl

/- i is the next index to compute. A zero first field is absorbing,
so a single nonzero terminal check will certify all intermediate tests. -/
def OK (i : ℕ) (b : Box) : Prop :=
  b.x ≠ 0 → ∃ j, i = j+3 ∧ b.x = a (j+2) ∧ Tracks (Used j) b ∧
    ∀ k, 3 ≤ k → k < i → a k ≠ k

lemma ok_broken (i : ℕ) : OK i broken := fun he => (he rfl).elim

lemma tick_ok {b : Box} {i : ℕ} (ho : OK i b) : OK (i+1) (tick i b) := by
  let t := tag b.x (radical b.x)
  let u := Nat.add b.ev.base 120
  let y := chosen b u t
  change OK (i+1)
    (bif Nat.ble b.x 1 || Nat.ble limit u || Nat.beq t 0 then broken else
     bif Nat.beq y 0 || Nat.beq y u || Nat.beq y i then broken else
     update b (rareBound b u t).cache y)
  cases e : Nat.ble b.x 1 || Nat.ble limit u || Nat.beq t 0 with
  | true => exact ok_broken _
  | false =>
    rw [cond_false]
    rw [Bool.or_eq_false_iff,Bool.or_eq_false_iff] at e
    have hx := ble_no e.1.1
    have hu : u < limit := lt_of_not_ge (ble_no e.1.2)
    have ht : t ≠ 0 := beq_no e.2
    cases z : Nat.beq y 0 || Nat.beq y u || Nat.beq y i with
    | true => exact ok_broken _
    | false =>
      rw [cond_false]
      rw [Bool.or_eq_false_iff,Bool.or_eq_false_iff] at z
      obtain ⟨j,hi,he,h,prev⟩ := ho (by omega)
      have hp : 0 < y := Nat.pos_of_ne_zero (beq_no z.1.1)
      have hbound : u < 2^21 := hu.trans (by decide)
      obtain ⟨hc,hb⟩ := h.choose hbound (Nat.pos_of_ne_zero ht)
      have hlt : y < u := lt_of_le_of_ne hb.le (beq_no z.1.2)
      have heq : a (j+3) = y := identify h he ht hb hp hlt
      have hgood := hb.hit hp hlt
      have hg : 1 < y := hgood.2.2.1.trans_le (Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _))
      intro _
      refine ⟨j+1,by omega,?_,?_,?_⟩
      · rw [update_x,show j+1+2 = j+3 by omega,heq]
      · rw [used_succ,heq]
        exact h.update hc hg (le_of_lt (hlt.trans hu)) hgood.2.1
      · intro k hk hk'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with ha|ha
        · exact prev k hk ha
        · rw [ha,hi,heq]
          exact hi ▸ (beq_no z.2 : y ≠ i)

lemma steps_ok {b : Box} {i : ℕ} (ho : OK i b) (d : ℕ) :
    OK (i + 2^d) (steps d i b) := by
  induction d generalizing i b with
  | zero => exact tick_ok ho
  | succ d ih =>
    rw [steps]
    cases e : Nat.beq (steps d i b).x 0 with
    | true => exact ok_broken _
    | false =>
      rw [cond_false, pow_succ,mul_two,← add_assoc]
      change OK _ (steps d (i + (1 <<< d)) _)
      rw [Nat.shiftLeft_eq,one_mul]
      exact ih (ih ho)

end GreedyCheck

namespace GreedyCheck

open OMA.S_oeis_a356431 OMA.R_oeis_a356431_R1_H2_R1

lemma init_tracks : Tracks (Used 0) init := by
  have h : ∀ i, Used 0 i ↔ i = 2 ∨ i = 1 := by
    intro i
    simp [Used,terms]
  refine ⟨by decide,by decide,?_,?_,?_,ready_empty _⟩
  · change WheelOK (Used 0) 2 2 ⟨4,0⟩
    refine ⟨by decide,⟨1,rfl⟩,?_,?_⟩
    · intro j
      change Nat.testBit 0 j = true ↔ Used 0 (4+2*j)
      rw [Nat.zero_testBit,h]
      simp only [Bool.false_eq_true,false_iff]
      rintro (e|e) <;> omega
    · intro y hr hn
      have hy : y ≠ 2 := fun e => hn ((h _).mpr (Or.inl e))
      exact ray_step hr hy
  · change WheelOK (Used 0) 6 3 ⟨3,0⟩
    refine ⟨by decide,⟨0,rfl⟩,?_,fun _ hr _ => hr⟩
    intro j
    change Nat.testBit 0 j = true ↔ Used 0 (3+6*j)
    rw [Nat.zero_testBit,h]
    simp only [Bool.false_eq_true,false_iff]
    rintro (e|e) <;> omega
  · intro i hi
    have he := (exotic_iff i).mp hi
    change bit 1 (i/3) = true ↔ Used 0 i
    rw [bit_iff,h,show (1 : ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq]
    change 0 = i/3 ↔ i = 2 ∨ i = 1
    omega

def Passed (i w : ℕ) := OK i (unpack w)

lemma matches_eq {a b : Box} (h : matchesBox a b = true) : a = b := by
  rcases a with ⟨x,⟨f,g⟩,⟨u,v⟩,m,c⟩
  rcases b with ⟨x',⟨f',g'⟩,⟨u',v'⟩,m',c'⟩
  simp only [matchesBox,Bool.and_eq_true,Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

lemma beginning : Passed 3 (pack init) := by
  have h : matchesBox init (unpack (pack init)) = true := by decide +kernel
  rw [Passed,← matches_eq h]
  intro _
  exact ⟨0,rfl,at_two.symm,init_tracks,fun k hk hlt => (not_lt.mpr hk hlt).elim⟩

lemma certify {i j w r d : ℕ} (hi : Passed i w)
    (hr : r = compute d i w) (hj : i + 2^d = j) : Passed j r := by
  subst j r
  let b := steps d i (unpack w)
  change OK (i + 2^d) (unpack (bif matchesBox b (unpack (pack b)) then pack b else 0))
  cases e : matchesBox b (unpack (pack b)) with
  | true =>
    rw [cond_true,← matches_eq e]
    exact steps_ok hi d
  | false =>
    intro hn
    exact (hn rfl).elim

end GreedyCheck

namespace GreedyCheck

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val4098 : {w : ℕ // w = compute 12 3 (pack init)} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val8194 : {w : ℕ // w = compute 12 4099 val4098.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val12290 : {w : ℕ // w = compute 12 8195 val8194.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val16386 : {w : ℕ // w = compute 12 12291 val12290.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val20482 : {w : ℕ // w = compute 12 16387 val16386.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val24578 : {w : ℕ // w = compute 12 20483 val20482.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val28674 : {w : ℕ // w = compute 12 24579 val24578.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val32770 : {w : ℕ // w = compute 12 28675 val28674.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val36866 : {w : ℕ // w = compute 12 32771 val32770.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val40962 : {w : ℕ // w = compute 12 36867 val36866.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val45058 : {w : ℕ // w = compute 12 40963 val40962.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val49154 : {w : ℕ // w = compute 12 45059 val45058.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val53250 : {w : ℕ // w = compute 12 49155 val49154.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val57346 : {w : ℕ // w = compute 12 53251 val53250.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val61442 : {w : ℕ // w = compute 12 57347 val57346.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val65538 : {w : ℕ // w = compute 12 61443 val61442.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val69634 : {w : ℕ // w = compute 12 65539 val65538.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val73730 : {w : ℕ // w = compute 12 69635 val69634.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val77826 : {w : ℕ // w = compute 12 73731 val73730.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val81922 : {w : ℕ // w = compute 12 77827 val77826.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val86018 : {w : ℕ // w = compute 12 81923 val81922.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val90114 : {w : ℕ // w = compute 12 86019 val86018.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val94210 : {w : ℕ // w = compute 12 90115 val90114.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val98306 : {w : ℕ // w = compute 12 94211 val94210.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val102402 : {w : ℕ // w = compute 12 98307 val98306.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val106498 : {w : ℕ // w = compute 12 102403 val102402.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val110594 : {w : ℕ // w = compute 12 106499 val106498.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val114690 : {w : ℕ // w = compute 12 110595 val110594.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val118786 : {w : ℕ // w = compute 12 114691 val114690.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val122882 : {w : ℕ // w = compute 12 118787 val118786.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val126978 : {w : ℕ // w = compute 12 122883 val122882.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val131074 : {w : ℕ // w = compute 12 126979 val126978.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val135170 : {w : ℕ // w = compute 12 131075 val131074.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val139266 : {w : ℕ // w = compute 12 135171 val135170.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val143362 : {w : ℕ // w = compute 12 139267 val139266.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val147458 : {w : ℕ // w = compute 12 143363 val143362.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val151554 : {w : ℕ // w = compute 12 147459 val147458.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val155650 : {w : ℕ // w = compute 12 151555 val151554.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val159746 : {w : ℕ // w = compute 12 155651 val155650.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val163842 : {w : ℕ // w = compute 12 159747 val159746.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val167938 : {w : ℕ // w = compute 12 163843 val163842.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val172034 : {w : ℕ // w = compute 12 167939 val167938.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val176130 : {w : ℕ // w = compute 12 172035 val172034.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val180226 : {w : ℕ // w = compute 12 176131 val176130.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val184322 : {w : ℕ // w = compute 12 180227 val180226.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val188418 : {w : ℕ // w = compute 12 184323 val184322.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val192514 : {w : ℕ // w = compute 12 188419 val188418.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val196610 : {w : ℕ // w = compute 12 192515 val192514.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val200706 : {w : ℕ // w = compute 12 196611 val196610.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val204802 : {w : ℕ // w = compute 12 200707 val200706.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val208898 : {w : ℕ // w = compute 12 204803 val204802.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val212994 : {w : ℕ // w = compute 12 208899 val208898.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val217090 : {w : ℕ // w = compute 12 212995 val212994.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val221186 : {w : ℕ // w = compute 12 217091 val217090.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val225282 : {w : ℕ // w = compute 12 221187 val221186.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val229378 : {w : ℕ // w = compute 12 225283 val225282.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val233474 : {w : ℕ // w = compute 12 229379 val229378.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val237570 : {w : ℕ // w = compute 12 233475 val233474.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val241666 : {w : ℕ // w = compute 12 237571 val237570.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val245762 : {w : ℕ // w = compute 12 241667 val241666.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val249858 : {w : ℕ // w = compute 12 245763 val245762.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val253954 : {w : ℕ // w = compute 12 249859 val249858.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val258050 : {w : ℕ // w = compute 12 253955 val253954.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val262146 : {w : ℕ // w = compute 12 258051 val258050.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val266242 : {w : ℕ // w = compute 12 262147 val262146.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val270338 : {w : ℕ // w = compute 12 266243 val266242.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val274434 : {w : ℕ // w = compute 12 270339 val270338.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val278530 : {w : ℕ // w = compute 12 274435 val274434.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val282626 : {w : ℕ // w = compute 12 278531 val278530.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val286722 : {w : ℕ // w = compute 12 282627 val282626.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val290818 : {w : ℕ // w = compute 12 286723 val286722.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val294914 : {w : ℕ // w = compute 12 290819 val290818.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val299010 : {w : ℕ // w = compute 12 294915 val294914.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val303106 : {w : ℕ // w = compute 12 299011 val299010.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val307202 : {w : ℕ // w = compute 12 303107 val303106.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val311298 : {w : ℕ // w = compute 12 307203 val307202.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val315394 : {w : ℕ // w = compute 12 311299 val311298.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val319490 : {w : ℕ // w = compute 12 315395 val315394.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val323586 : {w : ℕ // w = compute 12 319491 val319490.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val327682 : {w : ℕ // w = compute 12 323587 val323586.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val331778 : {w : ℕ // w = compute 12 327683 val327682.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val335874 : {w : ℕ // w = compute 12 331779 val331778.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val339970 : {w : ℕ // w = compute 12 335875 val335874.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val344066 : {w : ℕ // w = compute 12 339971 val339970.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val348162 : {w : ℕ // w = compute 12 344067 val344066.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val352258 : {w : ℕ // w = compute 12 348163 val348162.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val356354 : {w : ℕ // w = compute 12 352259 val352258.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val360450 : {w : ℕ // w = compute 12 356355 val356354.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val364546 : {w : ℕ // w = compute 12 360451 val360450.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val368642 : {w : ℕ // w = compute 12 364547 val364546.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val372738 : {w : ℕ // w = compute 12 368643 val368642.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val376834 : {w : ℕ // w = compute 12 372739 val372738.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val380930 : {w : ℕ // w = compute 12 376835 val376834.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val385026 : {w : ℕ // w = compute 12 380931 val380930.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val389122 : {w : ℕ // w = compute 12 385027 val385026.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val393218 : {w : ℕ // w = compute 12 389123 val389122.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val397314 : {w : ℕ // w = compute 12 393219 val393218.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val401410 : {w : ℕ // w = compute 12 397315 val397314.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val405506 : {w : ℕ // w = compute 12 401411 val401410.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val409602 : {w : ℕ // w = compute 12 405507 val405506.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val413698 : {w : ℕ // w = compute 12 409603 val409602.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val417794 : {w : ℕ // w = compute 12 413699 val413698.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val421890 : {w : ℕ // w = compute 12 417795 val417794.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val425986 : {w : ℕ // w = compute 12 421891 val421890.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val430082 : {w : ℕ // w = compute 12 425987 val425986.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val434178 : {w : ℕ // w = compute 12 430083 val430082.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val438274 : {w : ℕ // w = compute 12 434179 val434178.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val442370 : {w : ℕ // w = compute 12 438275 val438274.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val446466 : {w : ℕ // w = compute 12 442371 val442370.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val450562 : {w : ℕ // w = compute 12 446467 val446466.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val454658 : {w : ℕ // w = compute 12 450563 val450562.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val458754 : {w : ℕ // w = compute 12 454659 val454658.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val462850 : {w : ℕ // w = compute 12 458755 val458754.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val466946 : {w : ℕ // w = compute 12 462851 val462850.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val471042 : {w : ℕ // w = compute 12 466947 val466946.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val475138 : {w : ℕ // w = compute 12 471043 val471042.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val479234 : {w : ℕ // w = compute 12 475139 val475138.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val483330 : {w : ℕ // w = compute 12 479235 val479234.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val487426 : {w : ℕ // w = compute 12 483331 val483330.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val491522 : {w : ℕ // w = compute 12 487427 val487426.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val495618 : {w : ℕ // w = compute 12 491523 val491522.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val499714 : {w : ℕ // w = compute 12 495619 val495618.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val503810 : {w : ℕ // w = compute 12 499715 val499714.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val507906 : {w : ℕ // w = compute 12 503811 val503810.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val512002 : {w : ℕ // w = compute 12 507907 val507906.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val516098 : {w : ℕ // w = compute 12 512003 val512002.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val520194 : {w : ℕ // w = compute 12 516099 val516098.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val524290 : {w : ℕ // w = compute 12 520195 val520194.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val528386 : {w : ℕ // w = compute 12 524291 val524290.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val532482 : {w : ℕ // w = compute 12 528387 val528386.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val536578 : {w : ℕ // w = compute 12 532483 val532482.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val540674 : {w : ℕ // w = compute 12 536579 val536578.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val544770 : {w : ℕ // w = compute 12 540675 val540674.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val548866 : {w : ℕ // w = compute 12 544771 val544770.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val552962 : {w : ℕ // w = compute 12 548867 val548866.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val557058 : {w : ℕ // w = compute 12 552963 val552962.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val561154 : {w : ℕ // w = compute 12 557059 val557058.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val565250 : {w : ℕ // w = compute 12 561155 val561154.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val569346 : {w : ℕ // w = compute 12 565251 val565250.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val573442 : {w : ℕ // w = compute 12 569347 val569346.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val577538 : {w : ℕ // w = compute 12 573443 val573442.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val581634 : {w : ℕ // w = compute 12 577539 val577538.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val585730 : {w : ℕ // w = compute 12 581635 val581634.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val589826 : {w : ℕ // w = compute 12 585731 val585730.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val593922 : {w : ℕ // w = compute 12 589827 val589826.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val598018 : {w : ℕ // w = compute 12 593923 val593922.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val602114 : {w : ℕ // w = compute 12 598019 val598018.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val606210 : {w : ℕ // w = compute 12 602115 val602114.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val610306 : {w : ℕ // w = compute 12 606211 val606210.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val614402 : {w : ℕ // w = compute 12 610307 val610306.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val618498 : {w : ℕ // w = compute 12 614403 val614402.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val622594 : {w : ℕ // w = compute 12 618499 val618498.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val626690 : {w : ℕ // w = compute 12 622595 val622594.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val630786 : {w : ℕ // w = compute 12 626691 val626690.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val634882 : {w : ℕ // w = compute 12 630787 val630786.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val638978 : {w : ℕ // w = compute 12 634883 val634882.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val643074 : {w : ℕ // w = compute 12 638979 val638978.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val647170 : {w : ℕ // w = compute 12 643075 val643074.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val651266 : {w : ℕ // w = compute 12 647171 val647170.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val655362 : {w : ℕ // w = compute 12 651267 val651266.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val659458 : {w : ℕ // w = compute 12 655363 val655362.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val663554 : {w : ℕ // w = compute 12 659459 val659458.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val667650 : {w : ℕ // w = compute 12 663555 val663554.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val671746 : {w : ℕ // w = compute 12 667651 val667650.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val675842 : {w : ℕ // w = compute 12 671747 val671746.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val679938 : {w : ℕ // w = compute 12 675843 val675842.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val684034 : {w : ℕ // w = compute 12 679939 val679938.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val688130 : {w : ℕ // w = compute 12 684035 val684034.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val692226 : {w : ℕ // w = compute 12 688131 val688130.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val696322 : {w : ℕ // w = compute 12 692227 val692226.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val700418 : {w : ℕ // w = compute 12 696323 val696322.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val704514 : {w : ℕ // w = compute 12 700419 val700418.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val708610 : {w : ℕ // w = compute 12 704515 val704514.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val712706 : {w : ℕ // w = compute 12 708611 val708610.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val716802 : {w : ℕ // w = compute 12 712707 val712706.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val720898 : {w : ℕ // w = compute 12 716803 val716802.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val724994 : {w : ℕ // w = compute 12 720899 val720898.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val729090 : {w : ℕ // w = compute 12 724995 val724994.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val733186 : {w : ℕ // w = compute 12 729091 val729090.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val737282 : {w : ℕ // w = compute 12 733187 val733186.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val741378 : {w : ℕ // w = compute 12 737283 val737282.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val745474 : {w : ℕ // w = compute 12 741379 val741378.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val749570 : {w : ℕ // w = compute 12 745475 val745474.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val753666 : {w : ℕ // w = compute 12 749571 val749570.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val757762 : {w : ℕ // w = compute 12 753667 val753666.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val761858 : {w : ℕ // w = compute 12 757763 val757762.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val765954 : {w : ℕ // w = compute 12 761859 val761858.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val770050 : {w : ℕ // w = compute 12 765955 val765954.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val774146 : {w : ℕ // w = compute 12 770051 val770050.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val778242 : {w : ℕ // w = compute 12 774147 val774146.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val782338 : {w : ℕ // w = compute 12 778243 val778242.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val786434 : {w : ℕ // w = compute 12 782339 val782338.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val790530 : {w : ℕ // w = compute 12 786435 val786434.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val794626 : {w : ℕ // w = compute 12 790531 val790530.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val798722 : {w : ℕ // w = compute 12 794627 val794626.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val802818 : {w : ℕ // w = compute 12 798723 val798722.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val806914 : {w : ℕ // w = compute 12 802819 val802818.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val811010 : {w : ℕ // w = compute 12 806915 val806914.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val815106 : {w : ℕ // w = compute 12 811011 val811010.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val819202 : {w : ℕ // w = compute 12 815107 val815106.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val823298 : {w : ℕ // w = compute 12 819203 val819202.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val827394 : {w : ℕ // w = compute 12 823299 val823298.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val831490 : {w : ℕ // w = compute 12 827395 val827394.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val835586 : {w : ℕ // w = compute 12 831491 val831490.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val839682 : {w : ℕ // w = compute 12 835587 val835586.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val843778 : {w : ℕ // w = compute 12 839683 val839682.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val847874 : {w : ℕ // w = compute 12 843779 val843778.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val851970 : {w : ℕ // w = compute 12 847875 val847874.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val856066 : {w : ℕ // w = compute 12 851971 val851970.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val860162 : {w : ℕ // w = compute 12 856067 val856066.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val864258 : {w : ℕ // w = compute 12 860163 val860162.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val868354 : {w : ℕ // w = compute 12 864259 val864258.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val872450 : {w : ℕ // w = compute 12 868355 val868354.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val876546 : {w : ℕ // w = compute 12 872451 val872450.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val880642 : {w : ℕ // w = compute 12 876547 val876546.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val884738 : {w : ℕ // w = compute 12 880643 val880642.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val888834 : {w : ℕ // w = compute 12 884739 val884738.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val892930 : {w : ℕ // w = compute 12 888835 val888834.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val897026 : {w : ℕ // w = compute 12 892931 val892930.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val901122 : {w : ℕ // w = compute 12 897027 val897026.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val905218 : {w : ℕ // w = compute 12 901123 val901122.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val909314 : {w : ℕ // w = compute 12 905219 val905218.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val913410 : {w : ℕ // w = compute 12 909315 val909314.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val917506 : {w : ℕ // w = compute 12 913411 val913410.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val921602 : {w : ℕ // w = compute 12 917507 val917506.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val925698 : {w : ℕ // w = compute 12 921603 val921602.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val929794 : {w : ℕ // w = compute 12 925699 val925698.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val933890 : {w : ℕ // w = compute 12 929795 val929794.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val937986 : {w : ℕ // w = compute 12 933891 val933890.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val942082 : {w : ℕ // w = compute 12 937987 val937986.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val946178 : {w : ℕ // w = compute 12 942083 val942082.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val950274 : {w : ℕ // w = compute 12 946179 val946178.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val954370 : {w : ℕ // w = compute 12 950275 val950274.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val958466 : {w : ℕ // w = compute 12 954371 val954370.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val962562 : {w : ℕ // w = compute 12 958467 val958466.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val966658 : {w : ℕ // w = compute 12 962563 val962562.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val970754 : {w : ℕ // w = compute 12 966659 val966658.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val974850 : {w : ℕ // w = compute 12 970755 val970754.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val978946 : {w : ℕ // w = compute 12 974851 val974850.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val983042 : {w : ℕ // w = compute 12 978947 val978946.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val987138 : {w : ℕ // w = compute 12 983043 val983042.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val991234 : {w : ℕ // w = compute 12 987139 val987138.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val995330 : {w : ℕ // w = compute 12 991235 val991234.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999426 : {w : ℕ // w = compute 12 995331 val995330.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999938 : {w : ℕ // w = compute 9 999427 val999426.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999970 : {w : ℕ // w = compute 5 999939 val999938.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999986 : {w : ℕ // w = compute 4 999971 val999970.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999994 : {w : ℕ // w = compute 3 999987 val999986.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val999998 : {w : ℕ // w = compute 2 999995 val999994.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 18000 in
set_option maxHeartbeats 28000000 in
def val1000000 : {w : ℕ // w = compute 1 999999 val999998.val} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

lemma final_value : (unpack val1000000.val).x = 1405418 := by decide +kernel

end GreedyCheck

namespace GreedyCheck

open OMA.S_oeis_a356431
lemma step4098 : Passed 4099 val4098.val :=
  certify beginning val4098.property (by decide +kernel)

lemma step8194 : Passed 8195 val8194.val :=
  certify step4098 val8194.property (by decide +kernel)

lemma step12290 : Passed 12291 val12290.val :=
  certify step8194 val12290.property (by decide +kernel)

lemma step16386 : Passed 16387 val16386.val :=
  certify step12290 val16386.property (by decide +kernel)

lemma step20482 : Passed 20483 val20482.val :=
  certify step16386 val20482.property (by decide +kernel)

lemma step24578 : Passed 24579 val24578.val :=
  certify step20482 val24578.property (by decide +kernel)

lemma step28674 : Passed 28675 val28674.val :=
  certify step24578 val28674.property (by decide +kernel)

lemma step32770 : Passed 32771 val32770.val :=
  certify step28674 val32770.property (by decide +kernel)

lemma step36866 : Passed 36867 val36866.val :=
  certify step32770 val36866.property (by decide +kernel)

lemma step40962 : Passed 40963 val40962.val :=
  certify step36866 val40962.property (by decide +kernel)

lemma step45058 : Passed 45059 val45058.val :=
  certify step40962 val45058.property (by decide +kernel)

lemma step49154 : Passed 49155 val49154.val :=
  certify step45058 val49154.property (by decide +kernel)

lemma step53250 : Passed 53251 val53250.val :=
  certify step49154 val53250.property (by decide +kernel)

lemma step57346 : Passed 57347 val57346.val :=
  certify step53250 val57346.property (by decide +kernel)

lemma step61442 : Passed 61443 val61442.val :=
  certify step57346 val61442.property (by decide +kernel)

lemma step65538 : Passed 65539 val65538.val :=
  certify step61442 val65538.property (by decide +kernel)

lemma step69634 : Passed 69635 val69634.val :=
  certify step65538 val69634.property (by decide +kernel)

lemma step73730 : Passed 73731 val73730.val :=
  certify step69634 val73730.property (by decide +kernel)

lemma step77826 : Passed 77827 val77826.val :=
  certify step73730 val77826.property (by decide +kernel)

lemma step81922 : Passed 81923 val81922.val :=
  certify step77826 val81922.property (by decide +kernel)

lemma step86018 : Passed 86019 val86018.val :=
  certify step81922 val86018.property (by decide +kernel)

lemma step90114 : Passed 90115 val90114.val :=
  certify step86018 val90114.property (by decide +kernel)

lemma step94210 : Passed 94211 val94210.val :=
  certify step90114 val94210.property (by decide +kernel)

lemma step98306 : Passed 98307 val98306.val :=
  certify step94210 val98306.property (by decide +kernel)

lemma step102402 : Passed 102403 val102402.val :=
  certify step98306 val102402.property (by decide +kernel)

lemma step106498 : Passed 106499 val106498.val :=
  certify step102402 val106498.property (by decide +kernel)

lemma step110594 : Passed 110595 val110594.val :=
  certify step106498 val110594.property (by decide +kernel)

lemma step114690 : Passed 114691 val114690.val :=
  certify step110594 val114690.property (by decide +kernel)

lemma step118786 : Passed 118787 val118786.val :=
  certify step114690 val118786.property (by decide +kernel)

lemma step122882 : Passed 122883 val122882.val :=
  certify step118786 val122882.property (by decide +kernel)

lemma step126978 : Passed 126979 val126978.val :=
  certify step122882 val126978.property (by decide +kernel)

lemma step131074 : Passed 131075 val131074.val :=
  certify step126978 val131074.property (by decide +kernel)

lemma step135170 : Passed 135171 val135170.val :=
  certify step131074 val135170.property (by decide +kernel)

lemma step139266 : Passed 139267 val139266.val :=
  certify step135170 val139266.property (by decide +kernel)

lemma step143362 : Passed 143363 val143362.val :=
  certify step139266 val143362.property (by decide +kernel)

lemma step147458 : Passed 147459 val147458.val :=
  certify step143362 val147458.property (by decide +kernel)

lemma step151554 : Passed 151555 val151554.val :=
  certify step147458 val151554.property (by decide +kernel)

lemma step155650 : Passed 155651 val155650.val :=
  certify step151554 val155650.property (by decide +kernel)

lemma step159746 : Passed 159747 val159746.val :=
  certify step155650 val159746.property (by decide +kernel)

lemma step163842 : Passed 163843 val163842.val :=
  certify step159746 val163842.property (by decide +kernel)

lemma step167938 : Passed 167939 val167938.val :=
  certify step163842 val167938.property (by decide +kernel)

lemma step172034 : Passed 172035 val172034.val :=
  certify step167938 val172034.property (by decide +kernel)

lemma step176130 : Passed 176131 val176130.val :=
  certify step172034 val176130.property (by decide +kernel)

lemma step180226 : Passed 180227 val180226.val :=
  certify step176130 val180226.property (by decide +kernel)

lemma step184322 : Passed 184323 val184322.val :=
  certify step180226 val184322.property (by decide +kernel)

lemma step188418 : Passed 188419 val188418.val :=
  certify step184322 val188418.property (by decide +kernel)

lemma step192514 : Passed 192515 val192514.val :=
  certify step188418 val192514.property (by decide +kernel)

lemma step196610 : Passed 196611 val196610.val :=
  certify step192514 val196610.property (by decide +kernel)

lemma step200706 : Passed 200707 val200706.val :=
  certify step196610 val200706.property (by decide +kernel)

lemma step204802 : Passed 204803 val204802.val :=
  certify step200706 val204802.property (by decide +kernel)

lemma step208898 : Passed 208899 val208898.val :=
  certify step204802 val208898.property (by decide +kernel)

lemma step212994 : Passed 212995 val212994.val :=
  certify step208898 val212994.property (by decide +kernel)

lemma step217090 : Passed 217091 val217090.val :=
  certify step212994 val217090.property (by decide +kernel)

lemma step221186 : Passed 221187 val221186.val :=
  certify step217090 val221186.property (by decide +kernel)

lemma step225282 : Passed 225283 val225282.val :=
  certify step221186 val225282.property (by decide +kernel)

lemma step229378 : Passed 229379 val229378.val :=
  certify step225282 val229378.property (by decide +kernel)

lemma step233474 : Passed 233475 val233474.val :=
  certify step229378 val233474.property (by decide +kernel)

lemma step237570 : Passed 237571 val237570.val :=
  certify step233474 val237570.property (by decide +kernel)

lemma step241666 : Passed 241667 val241666.val :=
  certify step237570 val241666.property (by decide +kernel)

lemma step245762 : Passed 245763 val245762.val :=
  certify step241666 val245762.property (by decide +kernel)

lemma step249858 : Passed 249859 val249858.val :=
  certify step245762 val249858.property (by decide +kernel)

lemma step253954 : Passed 253955 val253954.val :=
  certify step249858 val253954.property (by decide +kernel)

lemma step258050 : Passed 258051 val258050.val :=
  certify step253954 val258050.property (by decide +kernel)

lemma step262146 : Passed 262147 val262146.val :=
  certify step258050 val262146.property (by decide +kernel)

lemma step266242 : Passed 266243 val266242.val :=
  certify step262146 val266242.property (by decide +kernel)

lemma step270338 : Passed 270339 val270338.val :=
  certify step266242 val270338.property (by decide +kernel)

lemma step274434 : Passed 274435 val274434.val :=
  certify step270338 val274434.property (by decide +kernel)

lemma step278530 : Passed 278531 val278530.val :=
  certify step274434 val278530.property (by decide +kernel)

lemma step282626 : Passed 282627 val282626.val :=
  certify step278530 val282626.property (by decide +kernel)

lemma step286722 : Passed 286723 val286722.val :=
  certify step282626 val286722.property (by decide +kernel)

lemma step290818 : Passed 290819 val290818.val :=
  certify step286722 val290818.property (by decide +kernel)

lemma step294914 : Passed 294915 val294914.val :=
  certify step290818 val294914.property (by decide +kernel)

lemma step299010 : Passed 299011 val299010.val :=
  certify step294914 val299010.property (by decide +kernel)

lemma step303106 : Passed 303107 val303106.val :=
  certify step299010 val303106.property (by decide +kernel)

lemma step307202 : Passed 307203 val307202.val :=
  certify step303106 val307202.property (by decide +kernel)

lemma step311298 : Passed 311299 val311298.val :=
  certify step307202 val311298.property (by decide +kernel)

lemma step315394 : Passed 315395 val315394.val :=
  certify step311298 val315394.property (by decide +kernel)

lemma step319490 : Passed 319491 val319490.val :=
  certify step315394 val319490.property (by decide +kernel)

lemma step323586 : Passed 323587 val323586.val :=
  certify step319490 val323586.property (by decide +kernel)

lemma step327682 : Passed 327683 val327682.val :=
  certify step323586 val327682.property (by decide +kernel)

lemma step331778 : Passed 331779 val331778.val :=
  certify step327682 val331778.property (by decide +kernel)

lemma step335874 : Passed 335875 val335874.val :=
  certify step331778 val335874.property (by decide +kernel)

lemma step339970 : Passed 339971 val339970.val :=
  certify step335874 val339970.property (by decide +kernel)

lemma step344066 : Passed 344067 val344066.val :=
  certify step339970 val344066.property (by decide +kernel)

lemma step348162 : Passed 348163 val348162.val :=
  certify step344066 val348162.property (by decide +kernel)

lemma step352258 : Passed 352259 val352258.val :=
  certify step348162 val352258.property (by decide +kernel)

lemma step356354 : Passed 356355 val356354.val :=
  certify step352258 val356354.property (by decide +kernel)

lemma step360450 : Passed 360451 val360450.val :=
  certify step356354 val360450.property (by decide +kernel)

lemma step364546 : Passed 364547 val364546.val :=
  certify step360450 val364546.property (by decide +kernel)

lemma step368642 : Passed 368643 val368642.val :=
  certify step364546 val368642.property (by decide +kernel)

lemma step372738 : Passed 372739 val372738.val :=
  certify step368642 val372738.property (by decide +kernel)

lemma step376834 : Passed 376835 val376834.val :=
  certify step372738 val376834.property (by decide +kernel)

lemma step380930 : Passed 380931 val380930.val :=
  certify step376834 val380930.property (by decide +kernel)

lemma step385026 : Passed 385027 val385026.val :=
  certify step380930 val385026.property (by decide +kernel)

lemma step389122 : Passed 389123 val389122.val :=
  certify step385026 val389122.property (by decide +kernel)

lemma step393218 : Passed 393219 val393218.val :=
  certify step389122 val393218.property (by decide +kernel)

lemma step397314 : Passed 397315 val397314.val :=
  certify step393218 val397314.property (by decide +kernel)

lemma step401410 : Passed 401411 val401410.val :=
  certify step397314 val401410.property (by decide +kernel)

lemma step405506 : Passed 405507 val405506.val :=
  certify step401410 val405506.property (by decide +kernel)

lemma step409602 : Passed 409603 val409602.val :=
  certify step405506 val409602.property (by decide +kernel)

lemma step413698 : Passed 413699 val413698.val :=
  certify step409602 val413698.property (by decide +kernel)

lemma step417794 : Passed 417795 val417794.val :=
  certify step413698 val417794.property (by decide +kernel)

lemma step421890 : Passed 421891 val421890.val :=
  certify step417794 val421890.property (by decide +kernel)

lemma step425986 : Passed 425987 val425986.val :=
  certify step421890 val425986.property (by decide +kernel)

lemma step430082 : Passed 430083 val430082.val :=
  certify step425986 val430082.property (by decide +kernel)

lemma step434178 : Passed 434179 val434178.val :=
  certify step430082 val434178.property (by decide +kernel)

lemma step438274 : Passed 438275 val438274.val :=
  certify step434178 val438274.property (by decide +kernel)

lemma step442370 : Passed 442371 val442370.val :=
  certify step438274 val442370.property (by decide +kernel)

lemma step446466 : Passed 446467 val446466.val :=
  certify step442370 val446466.property (by decide +kernel)

lemma step450562 : Passed 450563 val450562.val :=
  certify step446466 val450562.property (by decide +kernel)

lemma step454658 : Passed 454659 val454658.val :=
  certify step450562 val454658.property (by decide +kernel)

lemma step458754 : Passed 458755 val458754.val :=
  certify step454658 val458754.property (by decide +kernel)

lemma step462850 : Passed 462851 val462850.val :=
  certify step458754 val462850.property (by decide +kernel)

lemma step466946 : Passed 466947 val466946.val :=
  certify step462850 val466946.property (by decide +kernel)

lemma step471042 : Passed 471043 val471042.val :=
  certify step466946 val471042.property (by decide +kernel)

lemma step475138 : Passed 475139 val475138.val :=
  certify step471042 val475138.property (by decide +kernel)

lemma step479234 : Passed 479235 val479234.val :=
  certify step475138 val479234.property (by decide +kernel)

lemma step483330 : Passed 483331 val483330.val :=
  certify step479234 val483330.property (by decide +kernel)

lemma step487426 : Passed 487427 val487426.val :=
  certify step483330 val487426.property (by decide +kernel)

lemma step491522 : Passed 491523 val491522.val :=
  certify step487426 val491522.property (by decide +kernel)

lemma step495618 : Passed 495619 val495618.val :=
  certify step491522 val495618.property (by decide +kernel)

lemma step499714 : Passed 499715 val499714.val :=
  certify step495618 val499714.property (by decide +kernel)

lemma step503810 : Passed 503811 val503810.val :=
  certify step499714 val503810.property (by decide +kernel)

lemma step507906 : Passed 507907 val507906.val :=
  certify step503810 val507906.property (by decide +kernel)

lemma step512002 : Passed 512003 val512002.val :=
  certify step507906 val512002.property (by decide +kernel)

lemma step516098 : Passed 516099 val516098.val :=
  certify step512002 val516098.property (by decide +kernel)

lemma step520194 : Passed 520195 val520194.val :=
  certify step516098 val520194.property (by decide +kernel)

lemma step524290 : Passed 524291 val524290.val :=
  certify step520194 val524290.property (by decide +kernel)

lemma step528386 : Passed 528387 val528386.val :=
  certify step524290 val528386.property (by decide +kernel)

lemma step532482 : Passed 532483 val532482.val :=
  certify step528386 val532482.property (by decide +kernel)

lemma step536578 : Passed 536579 val536578.val :=
  certify step532482 val536578.property (by decide +kernel)

lemma step540674 : Passed 540675 val540674.val :=
  certify step536578 val540674.property (by decide +kernel)

lemma step544770 : Passed 544771 val544770.val :=
  certify step540674 val544770.property (by decide +kernel)

lemma step548866 : Passed 548867 val548866.val :=
  certify step544770 val548866.property (by decide +kernel)

lemma step552962 : Passed 552963 val552962.val :=
  certify step548866 val552962.property (by decide +kernel)

lemma step557058 : Passed 557059 val557058.val :=
  certify step552962 val557058.property (by decide +kernel)

lemma step561154 : Passed 561155 val561154.val :=
  certify step557058 val561154.property (by decide +kernel)

lemma step565250 : Passed 565251 val565250.val :=
  certify step561154 val565250.property (by decide +kernel)

lemma step569346 : Passed 569347 val569346.val :=
  certify step565250 val569346.property (by decide +kernel)

lemma step573442 : Passed 573443 val573442.val :=
  certify step569346 val573442.property (by decide +kernel)

lemma step577538 : Passed 577539 val577538.val :=
  certify step573442 val577538.property (by decide +kernel)

lemma step581634 : Passed 581635 val581634.val :=
  certify step577538 val581634.property (by decide +kernel)

lemma step585730 : Passed 585731 val585730.val :=
  certify step581634 val585730.property (by decide +kernel)

lemma step589826 : Passed 589827 val589826.val :=
  certify step585730 val589826.property (by decide +kernel)

lemma step593922 : Passed 593923 val593922.val :=
  certify step589826 val593922.property (by decide +kernel)

lemma step598018 : Passed 598019 val598018.val :=
  certify step593922 val598018.property (by decide +kernel)

lemma step602114 : Passed 602115 val602114.val :=
  certify step598018 val602114.property (by decide +kernel)

lemma step606210 : Passed 606211 val606210.val :=
  certify step602114 val606210.property (by decide +kernel)

lemma step610306 : Passed 610307 val610306.val :=
  certify step606210 val610306.property (by decide +kernel)

lemma step614402 : Passed 614403 val614402.val :=
  certify step610306 val614402.property (by decide +kernel)

lemma step618498 : Passed 618499 val618498.val :=
  certify step614402 val618498.property (by decide +kernel)

lemma step622594 : Passed 622595 val622594.val :=
  certify step618498 val622594.property (by decide +kernel)

lemma step626690 : Passed 626691 val626690.val :=
  certify step622594 val626690.property (by decide +kernel)

lemma step630786 : Passed 630787 val630786.val :=
  certify step626690 val630786.property (by decide +kernel)

lemma step634882 : Passed 634883 val634882.val :=
  certify step630786 val634882.property (by decide +kernel)

lemma step638978 : Passed 638979 val638978.val :=
  certify step634882 val638978.property (by decide +kernel)

lemma step643074 : Passed 643075 val643074.val :=
  certify step638978 val643074.property (by decide +kernel)

lemma step647170 : Passed 647171 val647170.val :=
  certify step643074 val647170.property (by decide +kernel)

lemma step651266 : Passed 651267 val651266.val :=
  certify step647170 val651266.property (by decide +kernel)

lemma step655362 : Passed 655363 val655362.val :=
  certify step651266 val655362.property (by decide +kernel)

lemma step659458 : Passed 659459 val659458.val :=
  certify step655362 val659458.property (by decide +kernel)

lemma step663554 : Passed 663555 val663554.val :=
  certify step659458 val663554.property (by decide +kernel)

lemma step667650 : Passed 667651 val667650.val :=
  certify step663554 val667650.property (by decide +kernel)

lemma step671746 : Passed 671747 val671746.val :=
  certify step667650 val671746.property (by decide +kernel)

lemma step675842 : Passed 675843 val675842.val :=
  certify step671746 val675842.property (by decide +kernel)

lemma step679938 : Passed 679939 val679938.val :=
  certify step675842 val679938.property (by decide +kernel)

lemma step684034 : Passed 684035 val684034.val :=
  certify step679938 val684034.property (by decide +kernel)

lemma step688130 : Passed 688131 val688130.val :=
  certify step684034 val688130.property (by decide +kernel)

lemma step692226 : Passed 692227 val692226.val :=
  certify step688130 val692226.property (by decide +kernel)

lemma step696322 : Passed 696323 val696322.val :=
  certify step692226 val696322.property (by decide +kernel)

lemma step700418 : Passed 700419 val700418.val :=
  certify step696322 val700418.property (by decide +kernel)

lemma step704514 : Passed 704515 val704514.val :=
  certify step700418 val704514.property (by decide +kernel)

lemma step708610 : Passed 708611 val708610.val :=
  certify step704514 val708610.property (by decide +kernel)

lemma step712706 : Passed 712707 val712706.val :=
  certify step708610 val712706.property (by decide +kernel)

lemma step716802 : Passed 716803 val716802.val :=
  certify step712706 val716802.property (by decide +kernel)

lemma step720898 : Passed 720899 val720898.val :=
  certify step716802 val720898.property (by decide +kernel)

lemma step724994 : Passed 724995 val724994.val :=
  certify step720898 val724994.property (by decide +kernel)

lemma step729090 : Passed 729091 val729090.val :=
  certify step724994 val729090.property (by decide +kernel)

lemma step733186 : Passed 733187 val733186.val :=
  certify step729090 val733186.property (by decide +kernel)

lemma step737282 : Passed 737283 val737282.val :=
  certify step733186 val737282.property (by decide +kernel)

lemma step741378 : Passed 741379 val741378.val :=
  certify step737282 val741378.property (by decide +kernel)

lemma step745474 : Passed 745475 val745474.val :=
  certify step741378 val745474.property (by decide +kernel)

lemma step749570 : Passed 749571 val749570.val :=
  certify step745474 val749570.property (by decide +kernel)

lemma step753666 : Passed 753667 val753666.val :=
  certify step749570 val753666.property (by decide +kernel)

lemma step757762 : Passed 757763 val757762.val :=
  certify step753666 val757762.property (by decide +kernel)

lemma step761858 : Passed 761859 val761858.val :=
  certify step757762 val761858.property (by decide +kernel)

lemma step765954 : Passed 765955 val765954.val :=
  certify step761858 val765954.property (by decide +kernel)

lemma step770050 : Passed 770051 val770050.val :=
  certify step765954 val770050.property (by decide +kernel)

lemma step774146 : Passed 774147 val774146.val :=
  certify step770050 val774146.property (by decide +kernel)

lemma step778242 : Passed 778243 val778242.val :=
  certify step774146 val778242.property (by decide +kernel)

lemma step782338 : Passed 782339 val782338.val :=
  certify step778242 val782338.property (by decide +kernel)

lemma step786434 : Passed 786435 val786434.val :=
  certify step782338 val786434.property (by decide +kernel)

lemma step790530 : Passed 790531 val790530.val :=
  certify step786434 val790530.property (by decide +kernel)

lemma step794626 : Passed 794627 val794626.val :=
  certify step790530 val794626.property (by decide +kernel)

lemma step798722 : Passed 798723 val798722.val :=
  certify step794626 val798722.property (by decide +kernel)

lemma step802818 : Passed 802819 val802818.val :=
  certify step798722 val802818.property (by decide +kernel)

lemma step806914 : Passed 806915 val806914.val :=
  certify step802818 val806914.property (by decide +kernel)

lemma step811010 : Passed 811011 val811010.val :=
  certify step806914 val811010.property (by decide +kernel)

lemma step815106 : Passed 815107 val815106.val :=
  certify step811010 val815106.property (by decide +kernel)

lemma step819202 : Passed 819203 val819202.val :=
  certify step815106 val819202.property (by decide +kernel)

lemma step823298 : Passed 823299 val823298.val :=
  certify step819202 val823298.property (by decide +kernel)

lemma step827394 : Passed 827395 val827394.val :=
  certify step823298 val827394.property (by decide +kernel)

lemma step831490 : Passed 831491 val831490.val :=
  certify step827394 val831490.property (by decide +kernel)

lemma step835586 : Passed 835587 val835586.val :=
  certify step831490 val835586.property (by decide +kernel)

lemma step839682 : Passed 839683 val839682.val :=
  certify step835586 val839682.property (by decide +kernel)

lemma step843778 : Passed 843779 val843778.val :=
  certify step839682 val843778.property (by decide +kernel)

lemma step847874 : Passed 847875 val847874.val :=
  certify step843778 val847874.property (by decide +kernel)

lemma step851970 : Passed 851971 val851970.val :=
  certify step847874 val851970.property (by decide +kernel)

lemma step856066 : Passed 856067 val856066.val :=
  certify step851970 val856066.property (by decide +kernel)

lemma step860162 : Passed 860163 val860162.val :=
  certify step856066 val860162.property (by decide +kernel)

lemma step864258 : Passed 864259 val864258.val :=
  certify step860162 val864258.property (by decide +kernel)

lemma step868354 : Passed 868355 val868354.val :=
  certify step864258 val868354.property (by decide +kernel)

lemma step872450 : Passed 872451 val872450.val :=
  certify step868354 val872450.property (by decide +kernel)

lemma step876546 : Passed 876547 val876546.val :=
  certify step872450 val876546.property (by decide +kernel)

lemma step880642 : Passed 880643 val880642.val :=
  certify step876546 val880642.property (by decide +kernel)

lemma step884738 : Passed 884739 val884738.val :=
  certify step880642 val884738.property (by decide +kernel)

lemma step888834 : Passed 888835 val888834.val :=
  certify step884738 val888834.property (by decide +kernel)

lemma step892930 : Passed 892931 val892930.val :=
  certify step888834 val892930.property (by decide +kernel)

lemma step897026 : Passed 897027 val897026.val :=
  certify step892930 val897026.property (by decide +kernel)

lemma step901122 : Passed 901123 val901122.val :=
  certify step897026 val901122.property (by decide +kernel)

lemma step905218 : Passed 905219 val905218.val :=
  certify step901122 val905218.property (by decide +kernel)

lemma step909314 : Passed 909315 val909314.val :=
  certify step905218 val909314.property (by decide +kernel)

lemma step913410 : Passed 913411 val913410.val :=
  certify step909314 val913410.property (by decide +kernel)

lemma step917506 : Passed 917507 val917506.val :=
  certify step913410 val917506.property (by decide +kernel)

lemma step921602 : Passed 921603 val921602.val :=
  certify step917506 val921602.property (by decide +kernel)

lemma step925698 : Passed 925699 val925698.val :=
  certify step921602 val925698.property (by decide +kernel)

lemma step929794 : Passed 929795 val929794.val :=
  certify step925698 val929794.property (by decide +kernel)

lemma step933890 : Passed 933891 val933890.val :=
  certify step929794 val933890.property (by decide +kernel)

lemma step937986 : Passed 937987 val937986.val :=
  certify step933890 val937986.property (by decide +kernel)

lemma step942082 : Passed 942083 val942082.val :=
  certify step937986 val942082.property (by decide +kernel)

lemma step946178 : Passed 946179 val946178.val :=
  certify step942082 val946178.property (by decide +kernel)

lemma step950274 : Passed 950275 val950274.val :=
  certify step946178 val950274.property (by decide +kernel)

lemma step954370 : Passed 954371 val954370.val :=
  certify step950274 val954370.property (by decide +kernel)

lemma step958466 : Passed 958467 val958466.val :=
  certify step954370 val958466.property (by decide +kernel)

lemma step962562 : Passed 962563 val962562.val :=
  certify step958466 val962562.property (by decide +kernel)

lemma step966658 : Passed 966659 val966658.val :=
  certify step962562 val966658.property (by decide +kernel)

lemma step970754 : Passed 970755 val970754.val :=
  certify step966658 val970754.property (by decide +kernel)

lemma step974850 : Passed 974851 val974850.val :=
  certify step970754 val974850.property (by decide +kernel)

lemma step978946 : Passed 978947 val978946.val :=
  certify step974850 val978946.property (by decide +kernel)

lemma step983042 : Passed 983043 val983042.val :=
  certify step978946 val983042.property (by decide +kernel)

lemma step987138 : Passed 987139 val987138.val :=
  certify step983042 val987138.property (by decide +kernel)

lemma step991234 : Passed 991235 val991234.val :=
  certify step987138 val991234.property (by decide +kernel)

lemma step995330 : Passed 995331 val995330.val :=
  certify step991234 val995330.property (by decide +kernel)

lemma step999426 : Passed 999427 val999426.val :=
  certify step995330 val999426.property (by decide +kernel)

lemma step999938 : Passed 999939 val999938.val :=
  certify step999426 val999938.property (by decide +kernel)

lemma step999970 : Passed 999971 val999970.val :=
  certify step999938 val999970.property (by decide +kernel)

lemma step999986 : Passed 999987 val999986.val :=
  certify step999970 val999986.property (by decide +kernel)

lemma step999994 : Passed 999995 val999994.val :=
  certify step999986 val999994.property (by decide +kernel)

lemma step999998 : Passed 999999 val999998.val :=
  certify step999994 val999998.property (by decide +kernel)

lemma step1000000 : Passed 1000001 val1000000.val :=
  certify step999998 val1000000.property (by decide +kernel)

theorem answer :
    a 1000000 = 1405418 ∧ ∀ n, 3 ≤ n → n ≤ 1000000 → a n ≠ n := by
  obtain ⟨j,hj,he,_,hs⟩ := step1000000 (by rw [final_value]; decide)
  constructor
  · rw [show 1000000 = j+2 by omega,← he,final_value]
  · intro n hn hn'
    exact hs n hn (Nat.lt_succ_of_le hn')

end GreedyCheck

theorem OMA.solution : OMA.R_oeis_a356431_R1_H2_R1.H1 := by
  exact GreedyCheck.answer.2
