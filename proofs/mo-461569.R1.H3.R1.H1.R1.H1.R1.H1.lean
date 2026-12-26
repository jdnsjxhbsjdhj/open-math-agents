import OMAReductions.R_mo_461569_R1_H3_R1_H1_R1_H1_R1

-- Step mo-461569.R1.H3.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-461569.R1.H3.R1.H1.R1.H1.R1
-- Credit: @dchaplinsky
/-!
# A finite covering for the odd exponent gap

The 22 rows have 19,306,980 pairs before sieving. All tables below are
checked as propositions by the kernel. A stage (n, qs), entered with
stride t and current exponent u, splits u + t·ℕ into n classes. Every
prime q in qs has 10^(tn) = 1 modulo q, and tn divides the row period.
One nonsquare test thus discards an entire class, with a recursive
check at the finer stride only for the remaining classes.

Start with 1 + 2·ℕ. For each fixed v the check actually covers every
odd first exponent, without having to truncate it at the row period.
The last stage can be omitted whenever earlier tests already cover
all classes. The order and prime lists are hints only. Soundness
follows from audit, hit_sound and the induction in sound.

The algebraic reduction and the covering criterion are due to
@mradon1337 in the parent reduction.
-/

namespace CoverNine

-- Rounding the square root up to one of seven bounds allows several
-- primality tests in the same table to share a factorial.
private def trialBound (q : ℕ) : ℕ :=
  if q ≤ 8 then 2 else if q ≤ 32 then 5 else
  if q ≤ 1024 then 32 else if q ≤ 16384 then 128 else if q ≤ 262144 then 512
  else if q ≤ 4194304 then 2048 else 6000

private def valAt (L q b : ℕ) : Bool :=
  decide (2 < q ∧ q < (b+1)*(b+1) ∧ Nat.Coprime q (Nat.factorialBinarySplitting b) ∧
    10^L % q = 1 % q)

def valid (L q : ℕ) : Bool :=
  if q ≤ 8 then valAt L q 2 else if q ≤ 32 then valAt L q 5 else
  if q ≤ 1024 then valAt L q 32 else if q ≤ 16384 then valAt L q 128
  else if q ≤ 262144 then valAt L q 512 else if q ≤ 4194304 then valAt L q 2048
  else valAt L q 6000

private theorem valid_eq (L q : ℕ) : valid L q = valAt L q (trialBound q) := by
  unfold valid trialBound
  split_ifs <;> rfl

theorem valid_prime {L q : ℕ} (h : valid L q = true) : q.Prime := by
  rw [valid_eq] at h
  unfold valAt at h
  obtain ⟨hl, hb, hc, _⟩ := of_decide_eq_true h
  rw [← Nat.factorial_eq_factorialBinarySplitting] at hc
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by omega, ?_⟩
  intro m hm hm' hd
  have hs : q.sqrt ≤ trialBound q := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hb)
  have hf := Nat.dvd_factorial (show m > 0 by omega) (hm'.trans hs)
  exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_coprimes hc hd hf)

theorem valid_large {L q : ℕ} (h : valid L q = true) : 2 < q := by
  rw [valid_eq] at h
  unfold valAt at h
  exact (of_decide_eq_true h).1

theorem valid_period {L q : ℕ} (h : valid L q = true) : 10^L ≡ 1 [MOD q] := by
  rw [valid_eq] at h
  unfold valAt at h
  exact (of_decide_eq_true h).2.2.2

end CoverNine

namespace CoverNine

-- Use a short expansion of an exponent so the kernel only computes
-- powers with a few thousand bits before the next modular reduction.
private def ten (q n : ℕ) : ℕ :=
  ((10^256%q)^(n/256) * 10^(n%256)) % q

private def power (q x n : ℕ) : ℕ :=
  if n < 512 then x^n % q else
  if n < 65536 then ((x^(n/256)%q)^256 * x^(n%256)) % q else
  let y := ((x^(n/65536)%q)^256 * x^(n/256%256)) % q
  (y^256 * x^(n%256)) % q

def hit (q u v : ℕ) : Bool :=
  let a := ten q u
  let x := (a * (a + 4 * ten q v) + 4) % q
  power q x ((q+1)/2) != x

private theorem ten_cast (q n : ℕ) : (ten q n : ZMod q) = 10^n := by
  unfold ten
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem split_power (q x n y : ℕ)
    (hy : (y : ZMod q) = (x : ZMod q)^(n/256)) :
    (((y^256 * x^(n%256))%q : ℕ) : ZMod q) = (x : ZMod q)^n := by
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hy,
    ← pow_mul, ← pow_add, Nat.mul_comm _ 256, Nat.div_add_mod]

private theorem power_cast (q x n : ℕ) :
    (power q x n : ZMod q) = (x : ZMod q)^n := by
  unfold power
  split
  · rw [ZMod.natCast_mod, Nat.cast_pow]
  split
  · apply split_power
    rw [ZMod.natCast_mod, Nat.cast_pow]
  apply split_power
  apply split_power
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.div_div_eq_div_mul]

theorem hit_sound {q u v : ℕ} (hp : q.Prime) (hq : 2 < q) (h : hit q u v = true) :
    ¬ IsSquare ((10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4) := by
  have : Fact (Nat.Prime q) := ⟨hp⟩
  let x := (ten q u * (ten q u + 4 * ten q v) + 4) % q
  have hx : (x : ZMod q) = (10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4 := by
    unfold x
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ten_cast]
  rintro ⟨b,hb⟩
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hq.ne')
  have e : (power q x ((q+1)/2) : ZMod q) = x := by
    rw [power_cast, hx, hb, ← sq, ← pow_mul, show 2*((q+1)/2) = q+1 by omega,
      pow_succ, ZMod.pow_card, sq]
  have hx' : x < q := Nat.mod_lt _ hp.pos
  have hv : power q x ((q+1)/2) < q := by
    unfold power
    split
    · exact Nat.mod_lt _ hp.pos
    split <;> exact Nat.mod_lt _ hp.pos
  have t := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hv] at t
  exact (bne_iff_ne.mp h) t

end CoverNine

namespace CoverNine

def Witness (L u v : ℕ) : Prop :=
  ∃ q : ℕ, (10:ZMod q)^L = 1 ∧
    ¬ IsSquare ((10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4)

def Row (L step : ℕ) : Prop :=
  ∀ u v : ℕ, u < L → u%2=1 → v < L → 0 < v → step ∣ v → Witness L u v

section
variable (valid : ℕ → ℕ → Bool) (hit : ℕ → ℕ → ℕ → Bool)

def audit (L t : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (n, qs)::ss => n != 0 && L % (t*n) == 0 &&
    qs.all (valid (t*n)) && audit L (t*n) ss

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && allN f i

theorem allNSound {f : ℕ → Bool} {n i : ℕ} (h : allN f n = true) (hi : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt

def sweep (v t u : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => false
  | (n, qs)::ss => allN (fun j =>
      let a := u + t*j
      qs.any (fun q => hit q a v) || sweep v (t*n) a ss) n

variable (vp : ∀ {L q : ℕ}, valid L q = true → q.Prime)
    (vl : ∀ {L q : ℕ}, valid L q = true → 2 < q)
    (vd : ∀ {L q : ℕ}, valid L q = true → 10^L ≡ 1 [MOD q])
    (hs : ∀ {q u v : ℕ}, q.Prime → 2 < q → hit q u v = true →
      ¬ IsSquare ((10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4))

include vp vl vd hs in
theorem sound {L t u v : ℕ} {S : List (ℕ × List ℕ)}
    (ok : audit valid L t S = true) (h : sweep hit v t u S = true) (z : ℕ) :
    Witness L (u + t*z) v := by
  induction S generalizing t u z with
  | nil => simp [sweep] at h
  | cons item ss ih =>
    obtain ⟨n, qs⟩ := item
    simp only [audit, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      List.all_eq_true] at ok
    obtain ⟨⟨⟨hn,hdiv⟩,hqs⟩,hok⟩ := ok
    rw [sweep] at h
    have hc := allNSound h (Nat.mod_lt z (Nat.pos_of_ne_zero hn))
    have step : u + t*z = (u+t*(z%n)) + t*n*(z/n) := by
      rw [mul_assoc, add_assoc, ← mul_add, Nat.mod_add_div]
    rw [step]
    simp only [Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨q,hq,hw⟩ | he
    · have htest := hqs q hq
      have per : (10:ZMod q)^(t*n) = 1 := by
        have hp := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (vd htest)
        push_cast at hp
        exact hp
      refine ⟨q, ?_, ?_⟩
      · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
        rw [hk,pow_mul,per,one_pow]
      · rw [pow_add _ (u+t*(z%n)) (t*n*(z/n)), pow_mul _ (t*n) (z/n), per, one_pow, mul_one]
        exact hs (vp htest) (vl htest) hw
    · exact ih hok he (z/n)

def batch (step lo len : ℕ) (S : List (ℕ × List ℕ)) : Bool :=
  allN (fun j => sweep hit (step*(lo+j)) 2 1 S) len

def Block (step lo hi : ℕ) (S : List (ℕ × List ℕ)) : Prop :=
  ∀ j : ℕ, lo ≤ j → j < hi → sweep hit (step*j) 2 1 S = true

theorem block {step lo len : ℕ} {S : List (ℕ × List ℕ)}
    (h : batch hit step lo len S = true) : Block hit step lo (lo+len) S := by
  intro j hj he
  have t := allNSound (f := fun i => sweep hit (step*(lo+i)) 2 1 S) (n:=len) h
    (show j-lo < len by omega)
  simpa only [Nat.add_sub_of_le hj] using t

theorem combine {step a b c : ℕ} {S : List (ℕ × List ℕ)}
    (h : Block hit step a b S) (g : Block hit step b c S) : Block hit step a c S := by
  intro j hj hk
  by_cases q : j < b
  · exact h j hj q
  · exact g j (by omega) hk

include vp vl vd hs in
theorem finish {L step n : ℕ} {S : List (ℕ × List ℕ)}
    (heq : L = step*n) (ok : audit valid L 2 S = true) (h : Block hit step 1 n S) :
    Row L step := by
  intro u v _ hu hv hpos hdiv
  obtain ⟨j,rfl⟩ := hdiv
  have hj : 1 ≤ j := Nat.pos_of_mul_pos_left hpos
  have hlt : j < n := Nat.lt_of_mul_lt_mul_left (by rw [← heq]; exact hv)
  rw [show u = 1+2*(u/2) by omega]
  exact sound valid hit vp vl vd hs ok (h j hj hlt) _
end
end CoverNine

namespace CoverNine

private def stages1 : List (ℕ × List ℕ) :=
  [(3, [7, 13, 37]),
   (5, [31, 41, 211, 241, 2161, 9091, 2906161]),
   (7, [43, 71, 127, 239, 1933, 2689, 123551, 459691, 909091, 4147571, 10838689]),
   (2, [29, 61, 281, 226549])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b1_0 : {b : ℕ // Block hit 4 1 b stages1} :=
  ⟨38, block hit (len:=37) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b1_1 : {b : ℕ // Block hit 4 38 b stages1} :=
  ⟨75, block hit (len:=37) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b1_2 : {b : ℕ // Block hit 4 75 b stages1} :=
  ⟨105, block hit (len:=30) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row1 : Row 420 4 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages1)
    (n:=105) (by decide) (by decide +kernel)
    (combine hit b1_0.property (combine hit b1_1.property b1_2.property))

private def stages5 : List (ℕ × List ℕ) :=
  [(25, [251, 5051, 21401, 25601]),
   (2, [60101, 7019801]),
   (3, [151, 601, 4201, 261301, 3903901])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b5_0 : {b : ℕ // Block hit 420 1 b stages5} :=
  ⟨5, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row5 : Row 2100 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages5)
    (n:=5) (by decide) (by decide +kernel)
    b5_0.property

private def stages11 : List (ℕ × List ℕ) :=
  [(11, [23, 4093, 8779, 21649, 513239]),
   (2, [89]),
   (5, [331, 661, 1321, 18041, 62921, 148721])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b11_0 : {b : ℕ // Block hit 420 1 b stages11} :=
  ⟨11, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row11 : Row 4620 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages11)
    (n:=11) (by decide) (by decide +kernel)
    b11_0.property

private def stages13 : List (ℕ × List ℕ) :=
  [(13, [53, 79, 859]),
   (3, [157, 6397, 216451]),
   (2, [521, 3121]),
   (5, [131, 1951, 15601, 19501])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b13_0 : {b : ℕ // Block hit 420 1 b stages13} :=
  ⟨13, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row13 : Row 5460 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages13)
    (n:=13) (by decide) (by decide +kernel)
    b13_0.property

private def stages17 : List (ℕ × List ℕ) :=
  [(17, [103, 4013, 2071723]),
   (2, [28559389]),
   (3, [409, 613, 3061, 210631, 5969449]),
   (5, [1021, 8161, 26861, 87211])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b17_0 : {b : ℕ // Block hit 420 1 b stages17} :=
  ⟨17, block hit (len:=16) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row17 : Row 7140 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages17)
    (n:=17) (by decide) (by decide +kernel)
    b17_0.property

private def stages19 : List (ℕ × List ℕ) :=
  [(57, [21319, 1458973, 10749631]),
   (2, [229, 2281, 4789]),
   (5, [191, 571, 761, 1901, 3041, 20521])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b19_0 : {b : ℕ // Block hit 420 1 b stages19} :=
  ⟨12, block hit (len:=11) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b19_1 : {b : ℕ // Block hit 420 12 b stages19} :=
  ⟨19, block hit (len:=7) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row19 : Row 7980 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages19)
    (n:=19) (by decide) (by decide +kernel)
    (combine hit b19_0.property b19_1.property)

private def stages23 : List (ℕ × List ℕ) :=
  [(23, [47, 139, 2531]),
   (3, [277, 31051]),
   (2, [829, 1289, 1569889]),
   (5, [461, 691, 1381, 5521, 9661, 31511, 74521, 487831, 11313931, 19277911])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b23_0 : {b : ℕ // Block hit 420 1 b stages23} :=
  ⟨23, block hit (len:=22) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row23 : Row 9660 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages23)
    (n:=23) (by decide) (by decide +kernel)
    b23_0.property

private def stages29 : List (ℕ × List ℕ) :=
  [(29, [59, 3191, 16763, 43037, 62003]),
   (2, [349, 38861, 618049]),
   (3, [4003, 72559, 997369]),
   (5, [1451, 1741, 80911, 591601])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b29_0 : {b : ℕ // Block hit 420 1 b stages29} :=
  ⟨26, block hit (len:=25) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b29_1 : {b : ℕ // Block hit 420 26 b stages29} :=
  ⟨29, block hit (len:=3) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row29 : Row 12180 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages29)
    (n:=29) (by decide) (by decide +kernel)
    (combine hit b29_0.property b29_1.property)

private def stages31 : List (ℕ × List ℕ) :=
  [(31, [2791, 6943319]),
   (3, [373, 44641]),
   (2, [5209, 2049349]),
   (5, [311, 1861, 11161, 459421]),
   (7, [1303, 8681, 19531, 26041, 78121, 240437, 533821, 3662093])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b31_0 : {b : ℕ // Block hit 420 1 b stages31} :=
  ⟨11, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b31_1 : {b : ℕ // Block hit 420 11 b stages31} :=
  ⟨21, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b31_2 : {b : ℕ // Block hit 420 21 b stages31} :=
  ⟨31, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row31 : Row 13020 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages31)
    (n:=31) (by decide) (by decide +kernel)
    (combine hit b31_0.property (combine hit b31_1.property b31_2.property))

private def stages37 : List (ℕ × List ℕ) :=
  [(37, [7253, 2028119]),
   (2, [149, 3109, 111149]),
   (5, [1481, 15541, 68821]),
   (3, [223, 2221, 4441, 4663, 14431, 169831, 994561, 7514701])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b37_0 : {b : ℕ // Block hit 420 1 b stages37} :=
  ⟨15, block hit (len:=14) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b37_1 : {b : ℕ // Block hit 420 15 b stages37} :=
  ⟨29, block hit (len:=14) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b37_2 : {b : ℕ // Block hit 420 29 b stages37} :=
  ⟨37, block hit (len:=8) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row37 : Row 15540 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages37)
    (n:=37) (by decide) (by decide +kernel)
    (combine hit b37_0.property (combine hit b37_1.property b37_2.property))

private def stages41 : List (ℕ × List ℕ) :=
  [(41, [83, 1231, 538987]),
   (3, [739, 148339, 1811791, 16419517]),
   (5, [3691, 11071, 275521, 1364071, 16344241]),
   (2, [821, 12301, 68389, 639601, 19960441]),
   (7, [1723, 5741, 1823599])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b41_0 : {b : ℕ // Block hit 420 1 b stages41} :=
  ⟨16, block hit (len:=15) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b41_1 : {b : ℕ // Block hit 420 16 b stages41} :=
  ⟨31, block hit (len:=15) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b41_2 : {b : ℕ // Block hit 420 31 b stages41} :=
  ⟨41, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row41 : Row 17220 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages41)
    (n:=41) (by decide) (by decide +kernel)
    (combine hit b41_0.property (combine hit b41_1.property b41_2.property))

private def stages47 : List (ℕ × List ℕ) :=
  [(47, [6299]),
   (3, [283, 344887, 9127213]),
   (2, [1129, 45121]),
   (5, [941, 5641, 8461, 20681, 13854661, 21997411]),
   (7, [659, 6581, 9871, 23689, 59221, 138181, 631681, 967261, 1471289])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_0 : {b : ℕ // Block hit 420 1 b stages47} :=
  ⟨7, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_1 : {b : ℕ // Block hit 420 7 b stages47} :=
  ⟨13, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_2 : {b : ℕ // Block hit 420 13 b stages47} :=
  ⟨19, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_3 : {b : ℕ // Block hit 420 19 b stages47} :=
  ⟨25, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_4 : {b : ℕ // Block hit 420 25 b stages47} :=
  ⟨31, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_5 : {b : ℕ // Block hit 420 31 b stages47} :=
  ⟨37, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_6 : {b : ℕ // Block hit 420 37 b stages47} :=
  ⟨43, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b47_7 : {b : ℕ // Block hit 420 43 b stages47} :=
  ⟨47, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row47 : Row 19740 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages47)
    (n:=47) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit b47_0.property b47_1.property) (combine hit b47_2.property b47_3.property)) (combine hit (combine hit b47_4.property b47_5.property) (combine hit b47_6.property b47_7.property)))

private def stages53 : List (ℕ × List ℕ) :=
  [(53, [107, 1659431]),
   (2, [1061, 5051749]),
   (3, [3181, 3499, 125929, 351391, 2784091]),
   (5, [4241, 6361, 10601, 19081, 28621, 57241, 168541])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_0 : {b : ℕ // Block hit 420 1 b stages53} :=
  ⟨11, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_1 : {b : ℕ // Block hit 420 11 b stages53} :=
  ⟨21, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_2 : {b : ℕ // Block hit 420 21 b stages53} :=
  ⟨31, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_3 : {b : ℕ // Block hit 420 31 b stages53} :=
  ⟨41, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_4 : {b : ℕ // Block hit 420 41 b stages53} :=
  ⟨51, block hit (len:=10) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b53_5 : {b : ℕ // Block hit 420 51 b stages53} :=
  ⟨53, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row53 : Row 22260 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages53)
    (n:=53) (by decide) (by decide +kernel)
    (combine hit (combine hit b53_0.property (combine hit b53_1.property b53_2.property)) (combine hit b53_3.property (combine hit b53_4.property b53_5.property)))

private def stages61 : List (ℕ × List ℕ) :=
  [(61, [733, 4637, 81131, 329401, 974293]),
   (3, [367, 2520277]),
   (2, [76129, 190321, 390889, 1587221, 4801921]),
   (5, [1831, 2441, 6101, 51241])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b61_0 : {b : ℕ // Block hit 420 1 b stages61} :=
  ⟨13, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b61_1 : {b : ℕ // Block hit 420 13 b stages61} :=
  ⟨25, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b61_2 : {b : ℕ // Block hit 420 25 b stages61} :=
  ⟨37, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b61_3 : {b : ℕ // Block hit 420 37 b stages61} :=
  ⟨49, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b61_4 : {b : ℕ // Block hit 420 49 b stages61} :=
  ⟨61, block hit (len:=12) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row61 : Row 25620 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages61)
    (n:=61) (by decide) (by decide +kernel)
    (combine hit (combine hit b61_0.property b61_1.property) (combine hit b61_2.property (combine hit b61_3.property b61_4.property)))

private def stages67 : List (ℕ × List ℕ) :=
  [(67, [493121]),
   (2, [269, 4021]),
   (3, [1609, 7237, 1963369]),
   (5, [2011, 24121, 161471, 667321]),
   (7, [1877, 4691, 14071, 32831, 46901, 393961, 900481, 905171, 1181881])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_0 : {b : ℕ // Block hit 420 1 b stages67} :=
  ⟨5, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_1 : {b : ℕ // Block hit 420 5 b stages67} :=
  ⟨9, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_2 : {b : ℕ // Block hit 420 9 b stages67} :=
  ⟨13, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_3 : {b : ℕ // Block hit 420 13 b stages67} :=
  ⟨17, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_4 : {b : ℕ // Block hit 420 17 b stages67} :=
  ⟨21, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_5 : {b : ℕ // Block hit 420 21 b stages67} :=
  ⟨25, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_6 : {b : ℕ // Block hit 420 25 b stages67} :=
  ⟨29, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_7 : {b : ℕ // Block hit 420 29 b stages67} :=
  ⟨33, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_8 : {b : ℕ // Block hit 420 33 b stages67} :=
  ⟨37, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_9 : {b : ℕ // Block hit 420 37 b stages67} :=
  ⟨41, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_10 : {b : ℕ // Block hit 420 41 b stages67} :=
  ⟨45, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_11 : {b : ℕ // Block hit 420 45 b stages67} :=
  ⟨49, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_12 : {b : ℕ // Block hit 420 49 b stages67} :=
  ⟨53, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_13 : {b : ℕ // Block hit 420 53 b stages67} :=
  ⟨57, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_14 : {b : ℕ // Block hit 420 57 b stages67} :=
  ⟨61, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_15 : {b : ℕ // Block hit 420 61 b stages67} :=
  ⟨65, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b67_16 : {b : ℕ // Block hit 420 65 b stages67} :=
  ⟨67, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row67 : Row 28140 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages67)
    (n:=67) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit b67_0.property b67_1.property) (combine hit b67_2.property b67_3.property)) (combine hit (combine hit b67_4.property b67_5.property) (combine hit b67_6.property b67_7.property))) (combine hit (combine hit (combine hit b67_8.property b67_9.property) (combine hit b67_10.property b67_11.property)) (combine hit (combine hit b67_12.property b67_13.property) (combine hit b67_14.property (combine hit b67_15.property b67_16.property)))))

private def stages79 : List (ℕ × List ℕ) :=
  [(79, [317, 1423, 6163, 10271, 307627]),
   (3, [6637, 132247]),
   (2, [5689, 10429, 132721]),
   (5, [2371, 33181, 102701]),
   (7, [2213, 3319, 5531, 8849, 66361, 486641, 1260841, 2106931])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_0 : {b : ℕ // Block hit 420 1 b stages79} :=
  ⟨10, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_1 : {b : ℕ // Block hit 420 10 b stages79} :=
  ⟨19, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_2 : {b : ℕ // Block hit 420 19 b stages79} :=
  ⟨28, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_3 : {b : ℕ // Block hit 420 28 b stages79} :=
  ⟨37, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_4 : {b : ℕ // Block hit 420 37 b stages79} :=
  ⟨46, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_5 : {b : ℕ // Block hit 420 46 b stages79} :=
  ⟨55, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_6 : {b : ℕ // Block hit 420 55 b stages79} :=
  ⟨64, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_7 : {b : ℕ // Block hit 420 64 b stages79} :=
  ⟨73, block hit (len:=9) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b79_8 : {b : ℕ // Block hit 420 73 b stages79} :=
  ⟨79, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row79 : Row 33180 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages79)
    (n:=79) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit b79_0.property b79_1.property) (combine hit b79_2.property b79_3.property)) (combine hit (combine hit b79_4.property b79_5.property) (combine hit b79_6.property (combine hit b79_7.property b79_8.property))))

private def stages89 : List (ℕ × List ℕ) :=
  [(89, [179, 497867]),
   (2, [38449, 138841]),
   (3, [1069, 9613, 3154339]),
   (5, [2671, 8011, 106801, 135281, 168211, 4600411, 6637621]),
   (7, [3739, 7477, 18691, 74761, 100927, 149521, 321469])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_0 : {b : ℕ // Block hit 420 1 b stages89} :=
  ⟨6, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_1 : {b : ℕ // Block hit 420 6 b stages89} :=
  ⟨11, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_2 : {b : ℕ // Block hit 420 11 b stages89} :=
  ⟨16, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_3 : {b : ℕ // Block hit 420 16 b stages89} :=
  ⟨21, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_4 : {b : ℕ // Block hit 420 21 b stages89} :=
  ⟨26, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_5 : {b : ℕ // Block hit 420 26 b stages89} :=
  ⟨31, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_6 : {b : ℕ // Block hit 420 31 b stages89} :=
  ⟨36, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_7 : {b : ℕ // Block hit 420 36 b stages89} :=
  ⟨41, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_8 : {b : ℕ // Block hit 420 41 b stages89} :=
  ⟨46, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_9 : {b : ℕ // Block hit 420 46 b stages89} :=
  ⟨51, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_10 : {b : ℕ // Block hit 420 51 b stages89} :=
  ⟨56, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_11 : {b : ℕ // Block hit 420 56 b stages89} :=
  ⟨61, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_12 : {b : ℕ // Block hit 420 61 b stages89} :=
  ⟨66, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_13 : {b : ℕ // Block hit 420 66 b stages89} :=
  ⟨71, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_14 : {b : ℕ // Block hit 420 71 b stages89} :=
  ⟨76, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_15 : {b : ℕ // Block hit 420 76 b stages89} :=
  ⟨81, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_16 : {b : ℕ // Block hit 420 81 b stages89} :=
  ⟨86, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b89_17 : {b : ℕ // Block hit 420 86 b stages89} :=
  ⟨89, block hit (len:=3) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row89 : Row 37380 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages89)
    (n:=89) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit b89_0.property b89_1.property) (combine hit b89_2.property b89_3.property)) (combine hit (combine hit b89_4.property b89_5.property) (combine hit b89_6.property (combine hit b89_7.property b89_8.property)))) (combine hit (combine hit (combine hit b89_9.property b89_10.property) (combine hit b89_11.property b89_12.property)) (combine hit (combine hit b89_13.property b89_14.property) (combine hit b89_15.property (combine hit b89_16.property b89_17.property)))))

private def stages97 : List (ℕ × List ℕ) :=
  [(97, [12004721]),
   (3, [1747, 18043]),
   (2, [389, 14980681]),
   (5, [971, 3881, 5821, 14551, 43651, 236681, 2095201, 4097281, 5540641, 6227401]),
   (7, [6791, 129011, 325921, 353081, 1853671])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_0 : {b : ℕ // Block hit 420 1 b stages97} :=
  ⟨3, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_1 : {b : ℕ // Block hit 420 3 b stages97} :=
  ⟨5, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_2 : {b : ℕ // Block hit 420 5 b stages97} :=
  ⟨7, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_3 : {b : ℕ // Block hit 420 7 b stages97} :=
  ⟨9, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_4 : {b : ℕ // Block hit 420 9 b stages97} :=
  ⟨11, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_5 : {b : ℕ // Block hit 420 11 b stages97} :=
  ⟨13, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_6 : {b : ℕ // Block hit 420 13 b stages97} :=
  ⟨15, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_7 : {b : ℕ // Block hit 420 15 b stages97} :=
  ⟨17, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_8 : {b : ℕ // Block hit 420 17 b stages97} :=
  ⟨19, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_9 : {b : ℕ // Block hit 420 19 b stages97} :=
  ⟨21, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_10 : {b : ℕ // Block hit 420 21 b stages97} :=
  ⟨23, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_11 : {b : ℕ // Block hit 420 23 b stages97} :=
  ⟨25, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_12 : {b : ℕ // Block hit 420 25 b stages97} :=
  ⟨27, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_13 : {b : ℕ // Block hit 420 27 b stages97} :=
  ⟨29, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_14 : {b : ℕ // Block hit 420 29 b stages97} :=
  ⟨31, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_15 : {b : ℕ // Block hit 420 31 b stages97} :=
  ⟨33, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_16 : {b : ℕ // Block hit 420 33 b stages97} :=
  ⟨35, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_17 : {b : ℕ // Block hit 420 35 b stages97} :=
  ⟨37, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_18 : {b : ℕ // Block hit 420 37 b stages97} :=
  ⟨39, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_19 : {b : ℕ // Block hit 420 39 b stages97} :=
  ⟨41, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_20 : {b : ℕ // Block hit 420 41 b stages97} :=
  ⟨43, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_21 : {b : ℕ // Block hit 420 43 b stages97} :=
  ⟨45, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_22 : {b : ℕ // Block hit 420 45 b stages97} :=
  ⟨47, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_23 : {b : ℕ // Block hit 420 47 b stages97} :=
  ⟨49, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_24 : {b : ℕ // Block hit 420 49 b stages97} :=
  ⟨51, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_25 : {b : ℕ // Block hit 420 51 b stages97} :=
  ⟨53, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_26 : {b : ℕ // Block hit 420 53 b stages97} :=
  ⟨55, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_27 : {b : ℕ // Block hit 420 55 b stages97} :=
  ⟨57, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_28 : {b : ℕ // Block hit 420 57 b stages97} :=
  ⟨59, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_29 : {b : ℕ // Block hit 420 59 b stages97} :=
  ⟨61, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_30 : {b : ℕ // Block hit 420 61 b stages97} :=
  ⟨63, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_31 : {b : ℕ // Block hit 420 63 b stages97} :=
  ⟨65, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_32 : {b : ℕ // Block hit 420 65 b stages97} :=
  ⟨67, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_33 : {b : ℕ // Block hit 420 67 b stages97} :=
  ⟨69, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_34 : {b : ℕ // Block hit 420 69 b stages97} :=
  ⟨71, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_35 : {b : ℕ // Block hit 420 71 b stages97} :=
  ⟨73, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_36 : {b : ℕ // Block hit 420 73 b stages97} :=
  ⟨75, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_37 : {b : ℕ // Block hit 420 75 b stages97} :=
  ⟨77, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_38 : {b : ℕ // Block hit 420 77 b stages97} :=
  ⟨79, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_39 : {b : ℕ // Block hit 420 79 b stages97} :=
  ⟨81, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_40 : {b : ℕ // Block hit 420 81 b stages97} :=
  ⟨83, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_41 : {b : ℕ // Block hit 420 83 b stages97} :=
  ⟨85, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_42 : {b : ℕ // Block hit 420 85 b stages97} :=
  ⟨87, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_43 : {b : ℕ // Block hit 420 87 b stages97} :=
  ⟨89, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_44 : {b : ℕ // Block hit 420 89 b stages97} :=
  ⟨91, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_45 : {b : ℕ // Block hit 420 91 b stages97} :=
  ⟨93, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_46 : {b : ℕ // Block hit 420 93 b stages97} :=
  ⟨95, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b97_47 : {b : ℕ // Block hit 420 95 b stages97} :=
  ⟨97, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row97 : Row 40740 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages97)
    (n:=97) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit (combine hit b97_0.property (combine hit b97_1.property b97_2.property)) (combine hit b97_3.property (combine hit b97_4.property b97_5.property))) (combine hit (combine hit b97_6.property (combine hit b97_7.property b97_8.property)) (combine hit b97_9.property (combine hit b97_10.property b97_11.property)))) (combine hit (combine hit (combine hit b97_12.property (combine hit b97_13.property b97_14.property)) (combine hit b97_15.property (combine hit b97_16.property b97_17.property))) (combine hit (combine hit b97_18.property (combine hit b97_19.property b97_20.property)) (combine hit b97_21.property (combine hit b97_22.property b97_23.property))))) (combine hit (combine hit (combine hit (combine hit b97_24.property (combine hit b97_25.property b97_26.property)) (combine hit b97_27.property (combine hit b97_28.property b97_29.property))) (combine hit (combine hit b97_30.property (combine hit b97_31.property b97_32.property)) (combine hit b97_33.property (combine hit b97_34.property b97_35.property)))) (combine hit (combine hit (combine hit b97_36.property (combine hit b97_37.property b97_38.property)) (combine hit b97_39.property (combine hit b97_40.property b97_41.property))) (combine hit (combine hit b97_42.property (combine hit b97_43.property b97_44.property)) (combine hit b97_45.property (combine hit b97_46.property b97_47.property))))))

private def stages101 : List (ℕ × List ℕ) :=
  [(101, [607, 809, 1213]),
   (3, [133321, 329059, 389659, 2096761]),
   (2, [10909, 60601]),
   (5, [8081, 18181, 678721, 32827021]),
   (7, [4243, 21211, 25453, 148471, 296941, 924757, 1094437, 3160291, 4114741])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_0 : {b : ℕ // Block hit 420 1 b stages101} :=
  ⟨7, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_1 : {b : ℕ // Block hit 420 7 b stages101} :=
  ⟨13, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_2 : {b : ℕ // Block hit 420 13 b stages101} :=
  ⟨19, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_3 : {b : ℕ // Block hit 420 19 b stages101} :=
  ⟨25, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_4 : {b : ℕ // Block hit 420 25 b stages101} :=
  ⟨31, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_5 : {b : ℕ // Block hit 420 31 b stages101} :=
  ⟨37, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_6 : {b : ℕ // Block hit 420 37 b stages101} :=
  ⟨43, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_7 : {b : ℕ // Block hit 420 43 b stages101} :=
  ⟨49, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_8 : {b : ℕ // Block hit 420 49 b stages101} :=
  ⟨55, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_9 : {b : ℕ // Block hit 420 55 b stages101} :=
  ⟨61, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_10 : {b : ℕ // Block hit 420 61 b stages101} :=
  ⟨67, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_11 : {b : ℕ // Block hit 420 67 b stages101} :=
  ⟨73, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_12 : {b : ℕ // Block hit 420 73 b stages101} :=
  ⟨79, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_13 : {b : ℕ // Block hit 420 79 b stages101} :=
  ⟨85, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_14 : {b : ℕ // Block hit 420 85 b stages101} :=
  ⟨91, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_15 : {b : ℕ // Block hit 420 91 b stages101} :=
  ⟨97, block hit (len:=6) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b101_16 : {b : ℕ // Block hit 420 97 b stages101} :=
  ⟨101, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row101 : Row 42420 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages101)
    (n:=101) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit b101_0.property b101_1.property) (combine hit b101_2.property b101_3.property)) (combine hit (combine hit b101_4.property b101_5.property) (combine hit b101_6.property b101_7.property))) (combine hit (combine hit (combine hit b101_8.property b101_9.property) (combine hit b101_10.property b101_11.property)) (combine hit (combine hit b101_12.property b101_13.property) (combine hit b101_14.property (combine hit b101_15.property b101_16.property)))))

private def stages103 : List (ℕ × List ℕ) :=
  [(103, [1031, 1237, 7034077]),
   (2, [801341]),
   (5, [7211, 16481, 41201, 55621, 497491, 6060521]),
   (3, [619, 6989581]),
   (7, [4327, 43261, 90847, 136991, 467209, 764261, 1352597, 1989961, 3157981])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_0 : {b : ℕ // Block hit 420 1 b stages103} :=
  ⟨5, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_1 : {b : ℕ // Block hit 420 5 b stages103} :=
  ⟨9, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_2 : {b : ℕ // Block hit 420 9 b stages103} :=
  ⟨13, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_3 : {b : ℕ // Block hit 420 13 b stages103} :=
  ⟨17, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_4 : {b : ℕ // Block hit 420 17 b stages103} :=
  ⟨21, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_5 : {b : ℕ // Block hit 420 21 b stages103} :=
  ⟨25, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_6 : {b : ℕ // Block hit 420 25 b stages103} :=
  ⟨29, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_7 : {b : ℕ // Block hit 420 29 b stages103} :=
  ⟨33, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_8 : {b : ℕ // Block hit 420 33 b stages103} :=
  ⟨37, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_9 : {b : ℕ // Block hit 420 37 b stages103} :=
  ⟨41, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_10 : {b : ℕ // Block hit 420 41 b stages103} :=
  ⟨45, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_11 : {b : ℕ // Block hit 420 45 b stages103} :=
  ⟨49, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_12 : {b : ℕ // Block hit 420 49 b stages103} :=
  ⟨53, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_13 : {b : ℕ // Block hit 420 53 b stages103} :=
  ⟨57, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_14 : {b : ℕ // Block hit 420 57 b stages103} :=
  ⟨61, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_15 : {b : ℕ // Block hit 420 61 b stages103} :=
  ⟨65, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_16 : {b : ℕ // Block hit 420 65 b stages103} :=
  ⟨69, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_17 : {b : ℕ // Block hit 420 69 b stages103} :=
  ⟨73, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_18 : {b : ℕ // Block hit 420 73 b stages103} :=
  ⟨77, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_19 : {b : ℕ // Block hit 420 77 b stages103} :=
  ⟨81, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_20 : {b : ℕ // Block hit 420 81 b stages103} :=
  ⟨85, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_21 : {b : ℕ // Block hit 420 85 b stages103} :=
  ⟨89, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_22 : {b : ℕ // Block hit 420 89 b stages103} :=
  ⟨93, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_23 : {b : ℕ // Block hit 420 93 b stages103} :=
  ⟨97, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_24 : {b : ℕ // Block hit 420 97 b stages103} :=
  ⟨101, block hit (len:=4) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b103_25 : {b : ℕ // Block hit 420 101 b stages103} :=
  ⟨103, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row103 : Row 43260 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages103)
    (n:=103) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit b103_0.property (combine hit b103_1.property b103_2.property)) (combine hit b103_3.property (combine hit b103_4.property b103_5.property))) (combine hit (combine hit b103_6.property (combine hit b103_7.property b103_8.property)) (combine hit (combine hit b103_9.property b103_10.property) (combine hit b103_11.property b103_12.property)))) (combine hit (combine hit (combine hit b103_13.property (combine hit b103_14.property b103_15.property)) (combine hit b103_16.property (combine hit b103_17.property b103_18.property))) (combine hit (combine hit b103_19.property (combine hit b103_20.property b103_21.property)) (combine hit (combine hit b103_22.property b103_23.property) (combine hit b103_24.property b103_25.property)))))

private def stages109 : List (ℕ × List ℕ) :=
  [(109, [1192679]),
   (2, [20929, 143881]),
   (7, [259421, 283837, 991901, 17788583]),
   (3, [9157, 599719, 1147117, 3758539]),
   (5, [1091, 3271, 52321, 99191, 122081, 137341, 147151, 160231, 228901, 12894701, 34895261])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_0 : {b : ℕ // Block hit 420 1 b stages109} :=
  ⟨3, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_1 : {b : ℕ // Block hit 420 3 b stages109} :=
  ⟨5, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_2 : {b : ℕ // Block hit 420 5 b stages109} :=
  ⟨7, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_3 : {b : ℕ // Block hit 420 7 b stages109} :=
  ⟨9, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_4 : {b : ℕ // Block hit 420 9 b stages109} :=
  ⟨11, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_5 : {b : ℕ // Block hit 420 11 b stages109} :=
  ⟨13, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_6 : {b : ℕ // Block hit 420 13 b stages109} :=
  ⟨15, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_7 : {b : ℕ // Block hit 420 15 b stages109} :=
  ⟨17, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_8 : {b : ℕ // Block hit 420 17 b stages109} :=
  ⟨19, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_9 : {b : ℕ // Block hit 420 19 b stages109} :=
  ⟨21, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_10 : {b : ℕ // Block hit 420 21 b stages109} :=
  ⟨23, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_11 : {b : ℕ // Block hit 420 23 b stages109} :=
  ⟨25, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_12 : {b : ℕ // Block hit 420 25 b stages109} :=
  ⟨27, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_13 : {b : ℕ // Block hit 420 27 b stages109} :=
  ⟨29, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_14 : {b : ℕ // Block hit 420 29 b stages109} :=
  ⟨31, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_15 : {b : ℕ // Block hit 420 31 b stages109} :=
  ⟨33, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_16 : {b : ℕ // Block hit 420 33 b stages109} :=
  ⟨35, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_17 : {b : ℕ // Block hit 420 35 b stages109} :=
  ⟨37, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_18 : {b : ℕ // Block hit 420 37 b stages109} :=
  ⟨39, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_19 : {b : ℕ // Block hit 420 39 b stages109} :=
  ⟨41, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_20 : {b : ℕ // Block hit 420 41 b stages109} :=
  ⟨43, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_21 : {b : ℕ // Block hit 420 43 b stages109} :=
  ⟨45, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_22 : {b : ℕ // Block hit 420 45 b stages109} :=
  ⟨47, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_23 : {b : ℕ // Block hit 420 47 b stages109} :=
  ⟨49, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_24 : {b : ℕ // Block hit 420 49 b stages109} :=
  ⟨51, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_25 : {b : ℕ // Block hit 420 51 b stages109} :=
  ⟨53, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_26 : {b : ℕ // Block hit 420 53 b stages109} :=
  ⟨55, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_27 : {b : ℕ // Block hit 420 55 b stages109} :=
  ⟨57, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_28 : {b : ℕ // Block hit 420 57 b stages109} :=
  ⟨59, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_29 : {b : ℕ // Block hit 420 59 b stages109} :=
  ⟨61, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_30 : {b : ℕ // Block hit 420 61 b stages109} :=
  ⟨63, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_31 : {b : ℕ // Block hit 420 63 b stages109} :=
  ⟨65, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_32 : {b : ℕ // Block hit 420 65 b stages109} :=
  ⟨67, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_33 : {b : ℕ // Block hit 420 67 b stages109} :=
  ⟨69, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_34 : {b : ℕ // Block hit 420 69 b stages109} :=
  ⟨71, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_35 : {b : ℕ // Block hit 420 71 b stages109} :=
  ⟨73, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_36 : {b : ℕ // Block hit 420 73 b stages109} :=
  ⟨75, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_37 : {b : ℕ // Block hit 420 75 b stages109} :=
  ⟨77, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_38 : {b : ℕ // Block hit 420 77 b stages109} :=
  ⟨79, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_39 : {b : ℕ // Block hit 420 79 b stages109} :=
  ⟨81, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_40 : {b : ℕ // Block hit 420 81 b stages109} :=
  ⟨83, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_41 : {b : ℕ // Block hit 420 83 b stages109} :=
  ⟨85, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_42 : {b : ℕ // Block hit 420 85 b stages109} :=
  ⟨87, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_43 : {b : ℕ // Block hit 420 87 b stages109} :=
  ⟨89, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_44 : {b : ℕ // Block hit 420 89 b stages109} :=
  ⟨91, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_45 : {b : ℕ // Block hit 420 91 b stages109} :=
  ⟨93, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_46 : {b : ℕ // Block hit 420 93 b stages109} :=
  ⟨95, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_47 : {b : ℕ // Block hit 420 95 b stages109} :=
  ⟨97, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_48 : {b : ℕ // Block hit 420 97 b stages109} :=
  ⟨99, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_49 : {b : ℕ // Block hit 420 99 b stages109} :=
  ⟨101, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_50 : {b : ℕ // Block hit 420 101 b stages109} :=
  ⟨103, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_51 : {b : ℕ // Block hit 420 103 b stages109} :=
  ⟨105, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_52 : {b : ℕ // Block hit 420 105 b stages109} :=
  ⟨107, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b109_53 : {b : ℕ // Block hit 420 107 b stages109} :=
  ⟨109, block hit (len:=2) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row109 : Row 45780 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages109)
    (n:=109) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit (combine hit b109_0.property (combine hit b109_1.property b109_2.property)) (combine hit b109_3.property (combine hit b109_4.property b109_5.property))) (combine hit (combine hit b109_6.property (combine hit b109_7.property b109_8.property)) (combine hit (combine hit b109_9.property b109_10.property) (combine hit b109_11.property b109_12.property)))) (combine hit (combine hit (combine hit b109_13.property (combine hit b109_14.property b109_15.property)) (combine hit (combine hit b109_16.property b109_17.property) (combine hit b109_18.property b109_19.property))) (combine hit (combine hit b109_20.property (combine hit b109_21.property b109_22.property)) (combine hit (combine hit b109_23.property b109_24.property) (combine hit b109_25.property b109_26.property))))) (combine hit (combine hit (combine hit (combine hit b109_27.property (combine hit b109_28.property b109_29.property)) (combine hit b109_30.property (combine hit b109_31.property b109_32.property))) (combine hit (combine hit b109_33.property (combine hit b109_34.property b109_35.property)) (combine hit (combine hit b109_36.property b109_37.property) (combine hit b109_38.property b109_39.property)))) (combine hit (combine hit (combine hit b109_40.property (combine hit b109_41.property b109_42.property)) (combine hit (combine hit b109_43.property b109_44.property) (combine hit b109_45.property b109_46.property))) (combine hit (combine hit b109_47.property (combine hit b109_48.property b109_49.property)) (combine hit (combine hit b109_50.property b109_51.property) (combine hit b109_52.property b109_53.property))))))

private def stages131 : List (ℕ × List ℕ) :=
  [(131, [263, 80173, 109517]),
   (2, [1049, 14149, 33887081]),
   (5, [2621, 3931, 47161, 57641, 770281]),
   (3, [787, 55021, 94321, 116329, 2295121]),
   (7, [5503, 18341, 82531, 144887, 192571])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_0 : {b : ℕ // Block hit 420 1 b stages131} :=
  ⟨6, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_1 : {b : ℕ // Block hit 420 6 b stages131} :=
  ⟨11, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_2 : {b : ℕ // Block hit 420 11 b stages131} :=
  ⟨16, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_3 : {b : ℕ // Block hit 420 16 b stages131} :=
  ⟨21, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_4 : {b : ℕ // Block hit 420 21 b stages131} :=
  ⟨26, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_5 : {b : ℕ // Block hit 420 26 b stages131} :=
  ⟨31, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_6 : {b : ℕ // Block hit 420 31 b stages131} :=
  ⟨36, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_7 : {b : ℕ // Block hit 420 36 b stages131} :=
  ⟨41, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_8 : {b : ℕ // Block hit 420 41 b stages131} :=
  ⟨46, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_9 : {b : ℕ // Block hit 420 46 b stages131} :=
  ⟨51, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_10 : {b : ℕ // Block hit 420 51 b stages131} :=
  ⟨56, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_11 : {b : ℕ // Block hit 420 56 b stages131} :=
  ⟨61, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_12 : {b : ℕ // Block hit 420 61 b stages131} :=
  ⟨66, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_13 : {b : ℕ // Block hit 420 66 b stages131} :=
  ⟨71, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_14 : {b : ℕ // Block hit 420 71 b stages131} :=
  ⟨76, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_15 : {b : ℕ // Block hit 420 76 b stages131} :=
  ⟨81, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_16 : {b : ℕ // Block hit 420 81 b stages131} :=
  ⟨86, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_17 : {b : ℕ // Block hit 420 86 b stages131} :=
  ⟨91, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_18 : {b : ℕ // Block hit 420 91 b stages131} :=
  ⟨96, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_19 : {b : ℕ // Block hit 420 96 b stages131} :=
  ⟨101, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_20 : {b : ℕ // Block hit 420 101 b stages131} :=
  ⟨106, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_21 : {b : ℕ // Block hit 420 106 b stages131} :=
  ⟨111, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_22 : {b : ℕ // Block hit 420 111 b stages131} :=
  ⟨116, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_23 : {b : ℕ // Block hit 420 116 b stages131} :=
  ⟨121, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_24 : {b : ℕ // Block hit 420 121 b stages131} :=
  ⟨126, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private def b131_25 : {b : ℕ // Block hit 420 126 b stages131} :=
  ⟨131, block hit (len:=5) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem row131 : Row 55020 420 :=
  finish valid hit valid_prime valid_large valid_period hit_sound (S:=stages131)
    (n:=131) (by decide) (by decide +kernel)
    (combine hit (combine hit (combine hit (combine hit b131_0.property (combine hit b131_1.property b131_2.property)) (combine hit b131_3.property (combine hit b131_4.property b131_5.property))) (combine hit (combine hit b131_6.property (combine hit b131_7.property b131_8.property)) (combine hit (combine hit b131_9.property b131_10.property) (combine hit b131_11.property b131_12.property)))) (combine hit (combine hit (combine hit b131_13.property (combine hit b131_14.property b131_15.property)) (combine hit b131_16.property (combine hit b131_17.property b131_18.property))) (combine hit (combine hit b131_19.property (combine hit b131_20.property b131_21.property)) (combine hit (combine hit b131_22.property b131_23.property) (combine hit b131_24.property b131_25.property)))))

end CoverNine

theorem OMA.solution : OMA.R_mo_461569_R1_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨CoverNine.row1, ?_⟩
  intro L hL
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hL
  obtain ⟨p,hp,rfl⟩ := hL
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CoverNine.row5
  · exact CoverNine.row11
  · exact CoverNine.row13
  · exact CoverNine.row17
  · exact CoverNine.row19
  · exact CoverNine.row23
  · exact CoverNine.row29
  · exact CoverNine.row31
  · exact CoverNine.row37
  · exact CoverNine.row41
  · exact CoverNine.row47
  · exact CoverNine.row53
  · exact CoverNine.row61
  · exact CoverNine.row67
  · exact CoverNine.row79
  · exact CoverNine.row89
  · exact CoverNine.row97
  · exact CoverNine.row101
  · exact CoverNine.row103
  · exact CoverNine.row109
  · exact CoverNine.row131
