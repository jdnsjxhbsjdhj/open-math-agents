import OMAReductions.R_oeis_a276825_R1_H2_R1_H2_R1

-- Step oeis-a276825.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a276825.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ k t : ℕ, k ≤ 300 → 6 ≤ k → 0 < t → t ≤ 3 * k ^ 2 + 3 * k → 300 < k ^ 3 + t →     ∃ x : ℕ, 0 < x ∧ x ≤ k ∧       (k ^ 3 - x ^ 3 + t).primeFactorsList.length ≤ 2

-- Source: Zhi-Wei Sun, https://oeis.org/A276825
-- Credit: @dogaozden, @Alewawa and @walterreade for the reductions.
-- The periodic mask construction is from my A257856 proof, receipt 145900.

/- We prove the stronger finite statement for 2 ≤ n < 301³, including
cubes. The optimal uniform upper bound on the base of the cube is 72.
Theorem bounded is the upper bound and sharp certifies optimality. -/

namespace CubeSum

/- Each bit of a block stands for a possible remainder. We record
divisors d only for numbers strictly greater than d². Two recorded
divisors, or a recorded divisor whose square also divides the number,
are grounds to discard a remainder. For soundness we only need the
converse that every number with three prime factors is discarded. -/
def width : Nat := 524288
def endAt : Nat := 27270901
def ones (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1

-- Doubling a periodic mask, adapted from my A257856 verification.
def ink : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => m
  | f+1,b,p,m =>
    bif Nat.ble b p then m else
    ink f b (Nat.add p p) (Nat.lor (Nat.shiftLeft m p) m)

def multiples (z d : Nat) :=
  Nat.shiftRight (ink 22 (Nat.add width d) d 1) (Nat.mod z d)

def trim (m c : Nat) := Nat.shiftLeft (Nat.shiftRight m c) c

def useDivisor (d : Nat) := Nat.ble d 7 || Nat.beq (Nat.gcd d 210) 1

def update (z d : Nat) (a : Nat × Nat) : Nat × Nat :=
  let s := Nat.mul d d
  let c := Nat.sub (Nat.add s 1) z
  let r := trim (multiples z d) c
  let u := bif Nat.ble d 300 then trim (multiples z s) c else 0
  (Nat.lor a.1 r, Nat.lor a.2 (Nat.lor (Nat.land a.1 r) u))

def sieve (z : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 =>
    let d := Nat.add k 2
    bif useDivisor d then update z d (sieve z k) else sieve z k

def good (z : Nat) :=
  trim (Nat.xor (ones width) (Nat.land (ones width) (sieve z 3699).2)) (Nat.sub 1 z)

structure Block where
  index : Nat
  bits : Nat
  eq : bits = good (Nat.mul index width)
end CubeSum

namespace CubeSum

/-- Three prime factors force the sieve to find a pair in its search range. -/
lemma small_pair {n : ℕ} (hn : 0 < n) (hu : n < endAt)
    (h : 2 < n.primeFactorsList.length) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ 300 ∧ q ≤ 3700 ∧
      q^2 < n ∧ p*q ∣ n := by
  obtain ⟨p,q,r,l,hl⟩ : ∃ p q r l, n.primeFactorsList = p::q::r::l := by
    generalize n.primeFactorsList = t at *
    rcases t with _|⟨p,_|⟨q,_|⟨r,l⟩⟩⟩ <;> simp_all
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
  have hchain := Nat.isChain_primeFactorsList n
  rw [hl,List.isChain_cons_cons,List.isChain_cons_cons] at hchain
  have hpq : p ≤ q := hchain.1
  have hqr : q ≤ r := hchain.2.1
  have he := Nat.prod_primeFactorsList hn.ne'
  rw [hl,List.prod_cons,List.prod_cons,List.prod_cons,← mul_assoc p q] at he
  have hpos : 0 < l.prod := List.prod_pos (by
    intro a ha
    exact (Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl,ha])).pos)
  have hlow : p * q * q ≤ n := by
    rw [← he]
    exact Nat.mul_le_mul_left _ (hqr.trans (Nat.le_mul_of_pos_right r hpos))
  have hlow' : 2 * q^2 ≤ n := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul_right q (Nat.mul_le_mul_right q hp.two_le)).trans hlow
  have hmin : p^3 ≤ n := by
    rw [pow_succ,pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left p hpq) hpq).trans hlow
  refine ⟨p,q,hp,hq,hpq,?_,?_,?_,r*l.prod,he.symm⟩
  · by_contra! hbig
    have := Nat.pow_le_pow_left (show 301 ≤ p by omega) 3
    unfold endAt at hu
    omega
  · by_contra! hbig
    have := Nat.pow_le_pow_left (show 3701 ≤ q by omega) 2
    unfold endAt at hu
    omega
  · have : 0 < q^2 := pow_pos hq.pos 2
    omega

lemma divisor_enabled {p : ℕ} (hp : p.Prime) : useDivisor p = true := by
  rw [useDivisor,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq]
  by_cases h : p ≤ 7
  · exact Or.inl h
  right
  apply hp.coprime_iff_not_dvd.mpr
  rw [show (210 : ℕ) = 2*3*5*7 by decide]
  intro hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · rcases hp.dvd_mul.mp hd with hd|hd <;> have := Nat.le_of_dvd (by decide) hd <;> omega
    · have := Nat.le_of_dvd (by decide) hd
      omega
  · have := Nat.le_of_dvd (by decide) hd
    omega
end CubeSum

namespace CubeSum
def Pattern (p w m : ℕ) : Prop := ∀ i, m.testBit i = true ↔ i < w ∧ p ∣ i

lemma start_pattern {p : ℕ} (hp : 0 < p) : Pattern p p 1 := by
  intro i
  rw [show (1 : ℕ).testBit i = decide (0 = i) by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i)),decide_eq_true_eq]
  constructor
  · rintro rfl;exact ⟨hp,dvd_zero _⟩
  · rintro ⟨h,hd⟩
    by_contra he
    exact (not_le.mpr h) (Nat.le_of_dvd (by omega) hd)

lemma Pattern.twice {p w m : ℕ} (h : Pattern p w m) (hd : p ∣ w) :
    Pattern p (w+w) ((m <<< w) ||| m) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,h,h]
  by_cases hl : w ≤ i
  · rw [Nat.dvd_sub_iff_left hl hd]
    omega
  · omega

lemma ink_spec {p w m b : ℕ} (h : Pattern p w m) (hd : p ∣ w) (f : ℕ)
    (hf : b ≤ w * 2^f) {i : ℕ} (hi : i < b) :
    (ink f b w m).testBit i = true ↔ p ∣ i := by
  induction f generalizing w m with
  | zero =>
    rw [ink,h,and_iff_right]
    simpa only [pow_zero,mul_one] using hi.trans_le hf
  | succ f ih =>
    rw [ink]
    cases e : Nat.ble b w with
    | true =>
      rw [cond_true,h,and_iff_right (hi.trans_le (Nat.ble_eq.mp e))]
    | false =>
      rw [cond_false]
      apply ih (h.twice hd) (Nat.dvd_add hd hd)
      rw [Nat.add_mul]
      rw [pow_succ,← Nat.mul_assoc,mul_two] at hf
      exact hf

lemma hit {p i : ℕ} (hp : 0 < p) (hi : i < width) (z : ℕ) :
    (multiples z p).testBit i = true ↔ p ∣ z + i := by
  have hu : z%p + i < width+p := by have := Nat.mod_lt z hp; omega
  have hf : width+p ≤ p*2^22 := by unfold width;omega
  change (ink 22 (width+p) p 1 >>> (z%p)).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight,ink_spec (start_pattern hp) (dvd_refl _) 22 hf hu]
  simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]

lemma trim_ok (m c i : ℕ) :
    (trim m c).testBit i = true ↔ c ≤ i ∧ m.testBit i = true := by
  change ((m >>> c) <<< c).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  by_cases h : c ≤ i
  · rw [Nat.add_sub_of_le h]
  · simp [h]

lemma trimmed {z p d i : ℕ} (hd : 0 < d) (hi : i < width) (hl : p*p < z+i)
    (h : d ∣ z+i) : (trim (multiples z d) (p*p+1-z)).testBit i = true := by
  exact (trim_ok _ _ _).2 ⟨by omega, (hit hd hi z).2 h⟩

/-- Given three factors, the first one sets the lower bit of the
sieve. When the second one is processed the upper bit is set. -/
lemma seen {z i p k : ℕ} (hi : i < width) (hp : p.Prime)
    (hd : p ∣ z+i) (hl : p^2 < z+i) (hk : p ≤ k+1) :
    (sieve z k).1.testBit i = true := by
  induction k with
  | zero => have := hp.two_le; omega
  | succ k ih =>
    rw [sieve]
    dsimp only [Nat.add_eq]
    by_cases e : p = k+2
    · subst p
      rw [divisor_enabled hp,cond_true]
      change ((sieve z k).1 ||| trim (multiples z (k+2)) ((k+2)*(k+2)+1-z)).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (trimmed hp.pos hi (by simpa [pow_two] using hl) hd)
    · have h := ih (by omega)
      cases useDivisor (k+2) with
      | false => exact h
      | true =>
        change ((sieve z k).1 ||| _).testBit i = true
        rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl h

lemma twice {z i p q k : ℕ} (hi : i < width) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hb : p ≤ 300) (hl : q^2 < z+i) (hd : p*q ∣ z+i)
    (hk : q ≤ k+1) : (sieve z k).2.testBit i = true := by
  induction k with
  | zero => have := hq.two_le;omega
  | succ k ih =>
    rw [sieve]
    dsimp only [Nat.add_eq]
    by_cases e : q = k+2
    · subst q
      rw [divisor_enabled hq,cond_true]
      let d := k+2
      let c := d*d+1-z
      change ((sieve z k).2 ||| (((sieve z k).1 &&& trim (multiples z d) c) |||
        (bif Nat.ble (k+2) 300 then trim (multiples z (d*d)) c else 0))).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
      right
      rcases hpq.eq_or_lt with he|ht
      · subst p
        rw [show Nat.ble (k+2) 300 = true from Nat.ble_eq.mpr hb,cond_true]
        exact Or.inr (trimmed (Nat.mul_pos hq.pos hq.pos) hi (by simpa [pow_two] using hl) hd)
      · left
        rw [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨seen hi hp (dvd_trans (dvd_mul_right _ _) hd)
          ((Nat.pow_le_pow_left hpq _).trans_lt hl) (by omega),
          trimmed hq.pos hi (by simpa [pow_two] using hl) (dvd_trans (dvd_mul_left _ _) hd)⟩
    · have h := ih (by omega)
      cases useDivisor (k+2) with
      | false => exact h
      | true =>
        change ((sieve z k).2 ||| _).testBit i = true
        rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl h

end CubeSum

namespace CubeSum

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b0 : Block := by
  refine ⟨0,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b1 : Block := by
  refine ⟨1,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b2 : Block := by
  refine ⟨2,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b3 : Block := by
  refine ⟨3,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b4 : Block := by
  refine ⟨4,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b5 : Block := by
  refine ⟨5,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b6 : Block := by
  refine ⟨6,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b7 : Block := by
  refine ⟨7,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b8 : Block := by
  refine ⟨8,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b9 : Block := by
  refine ⟨9,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b10 : Block := by
  refine ⟨10,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b11 : Block := by
  refine ⟨11,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b12 : Block := by
  refine ⟨12,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b13 : Block := by
  refine ⟨13,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b14 : Block := by
  refine ⟨14,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b15 : Block := by
  refine ⟨15,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b16 : Block := by
  refine ⟨16,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b17 : Block := by
  refine ⟨17,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b18 : Block := by
  refine ⟨18,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b19 : Block := by
  refine ⟨19,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b20 : Block := by
  refine ⟨20,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b21 : Block := by
  refine ⟨21,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b22 : Block := by
  refine ⟨22,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b23 : Block := by
  refine ⟨23,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b24 : Block := by
  refine ⟨24,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b25 : Block := by
  refine ⟨25,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b26 : Block := by
  refine ⟨26,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b27 : Block := by
  refine ⟨27,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b28 : Block := by
  refine ⟨28,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b29 : Block := by
  refine ⟨29,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b30 : Block := by
  refine ⟨30,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b31 : Block := by
  refine ⟨31,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b32 : Block := by
  refine ⟨32,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b33 : Block := by
  refine ⟨33,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b34 : Block := by
  refine ⟨34,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b35 : Block := by
  refine ⟨35,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b36 : Block := by
  refine ⟨36,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b37 : Block := by
  refine ⟨37,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b38 : Block := by
  refine ⟨38,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b39 : Block := by
  refine ⟨39,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b40 : Block := by
  refine ⟨40,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b41 : Block := by
  refine ⟨41,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b42 : Block := by
  refine ⟨42,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b43 : Block := by
  refine ⟨43,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b44 : Block := by
  refine ⟨44,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b45 : Block := by
  refine ⟨45,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b46 : Block := by
  refine ⟨46,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b47 : Block := by
  refine ⟨47,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b48 : Block := by
  refine ⟨48,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b49 : Block := by
  refine ⟨49,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b50 : Block := by
  refine ⟨50,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b51 : Block := by
  refine ⟨51,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
def b52 : Block := by
  refine ⟨52,?_,?_⟩
  case refine_2 => conv_rhs => whnf

def block (j : Nat) : Block :=
  (cond (Nat.ble j 26) (cond (Nat.ble j 13) (cond (Nat.ble j 6) (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0) b0 b1) (cond (Nat.ble j 2) b2 b3)) (cond (Nat.ble j 5) (cond (Nat.ble j 4) b4 b5) b6)) (cond (Nat.ble j 10) (cond (Nat.ble j 8) (cond (Nat.ble j 7) b7 b8) (cond (Nat.ble j 9) b9 b10)) (cond (Nat.ble j 12) (cond (Nat.ble j 11) b11 b12) b13))) (cond (Nat.ble j 20) (cond (Nat.ble j 17) (cond (Nat.ble j 15) (cond (Nat.ble j 14) b14 b15) (cond (Nat.ble j 16) b16 b17)) (cond (Nat.ble j 19) (cond (Nat.ble j 18) b18 b19) b20)) (cond (Nat.ble j 23) (cond (Nat.ble j 22) (cond (Nat.ble j 21) b21 b22) b23) (cond (Nat.ble j 25) (cond (Nat.ble j 24) b24 b25) b26)))) (cond (Nat.ble j 39) (cond (Nat.ble j 33) (cond (Nat.ble j 30) (cond (Nat.ble j 28) (cond (Nat.ble j 27) b27 b28) (cond (Nat.ble j 29) b29 b30)) (cond (Nat.ble j 32) (cond (Nat.ble j 31) b31 b32) b33)) (cond (Nat.ble j 36) (cond (Nat.ble j 35) (cond (Nat.ble j 34) b34 b35) b36) (cond (Nat.ble j 38) (cond (Nat.ble j 37) b37 b38) b39))) (cond (Nat.ble j 46) (cond (Nat.ble j 43) (cond (Nat.ble j 41) (cond (Nat.ble j 40) b40 b41) (cond (Nat.ble j 42) b42 b43)) (cond (Nat.ble j 45) (cond (Nat.ble j 44) b44 b45) b46)) (cond (Nat.ble j 49) (cond (Nat.ble j 48) (cond (Nat.ble j 47) b47 b48) b49) (cond (Nat.ble j 51) (cond (Nat.ble j 50) b50 b51) b52)))))
end CubeSum

namespace CubeSum
lemma ones_eq (n : ℕ) : ones n = 2^n-1 := by
  change (1 : ℕ) <<< n - 1 = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma ones_bit (n i : ℕ) : (ones n).testBit i = decide (i < n) := by
  rw [ones_eq,Nat.testBit_two_pow_sub_one]

lemma good_spec {z i : ℕ} (h : (good z).testBit i = true) :
    i < width ∧ 0 < z+i ∧ (z+i < endAt → (z+i).primeFactorsList.length ≤ 2) := by
  change (trim (ones width ^^^ (ones width &&& (sieve z 3699).2)) (1-z)).testBit i = true at h
  rw [trim_ok,Nat.testBit_xor,Nat.testBit_and,ones_bit] at h
  obtain ⟨hl,h⟩ := h
  by_cases hi : i < width
  · have hn : 0 < z+i := by omega
    refine ⟨hi,hn,fun hu => ?_⟩
    by_contra! hbad
    obtain ⟨p,q,hp,hq,hpq,hb,hd,hs,hm⟩ := small_pair hn hu hbad
    have he := twice (k := 3699) hi hp hq hpq hb hs hm hd
    simp [hi,he] at h
  · simp [hi] at h

/- A pair of consecutive blocks contains every possible remainder
for the second block since 72³ is less than the block width. -/
def window (j : Nat) :=
  Nat.lor (Nat.shiftLeft (block j).bits width)
    (bif Nat.beq j 0 then 0 else (block (Nat.sub j 1)).bits)

def cover (v : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => Nat.lor (cover v x) (Nat.shiftLeft v (Nat.pow (x+1) 3))

def target (j : Nat) :=
  let n := Nat.sub endAt (Nat.mul j width)
  ones (bif Nat.ble n width then n else width)

def covered (j : Nat) :=
  Nat.lor (bif Nat.beq j 0 then 3 else 0) (Nat.shiftRight (cover (window j) 72) width)

def check (j : Nat) :=
  Nat.beq (block j).index j && Nat.beq (Nat.land (covered j) (target j)) (target j)

def all : Nat → Bool
  | 0 => true
  | k+1 => all k && check k

set_option maxHeartbeats 800000 in
theorem passes : all 53 = true := by decide +kernel

lemma checked {j k : ℕ} (hj : j < k) (h : all k = true) :
    (block j).index = j ∧ (covered j &&& target j) = target j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [all,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
    · exact ih hl h.1
    · have h' := h.2
      rw [check,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h'
      exact h'

lemma cover_spec {v i k : ℕ} (h : (cover v k).testBit i = true) :
    ∃ x, 0 < x ∧ x ≤ k ∧ x^3 ≤ i ∧ v.testBit (i-x^3) = true := by
  induction k with
  | zero => simp [cover] at h
  | succ k ih =>
    change (cover v k ||| (v <<< (k+1)^3)).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hl,h⟩
    · obtain ⟨x,hx,hb,he,hf⟩ := ih h
      exact ⟨x,hx,hb.trans (Nat.le_succ _),he,hf⟩
    · exact ⟨k+1,by omega,le_rfl,hl,h⟩
end CubeSum

namespace CubeSum

lemma read_bit {j i : ℕ} (hj : j < 53) (h : (block j).bits.testBit i = true) :
    i < width ∧ 0 < j*width+i ∧
      (j*width+i < endAt → (j*width+i).primeFactorsList.length ≤ 2) := by
  rw [(block j).eq,(checked hj passes).1] at h
  exact good_spec h

lemma window_spec {j i : ℕ} (hj : j < 53) (h : (window j).testBit i = true) :
    ∃ a : ℕ, 0 < a ∧ a+width = j*width+i ∧
      (a < endAt → a.primeFactorsList.length ≤ 2) := by
  change (((block j).bits <<< width) |||
    (bif Nat.beq j 0 then 0 else (block (j-1)).bits)).testBit i = true at h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hw,h⟩|h
  · obtain ⟨_,hp,ha⟩ := read_bit hj h
    exact ⟨_,hp,by omega,ha⟩
  · cases j with
    | zero =>
      change (0 : ℕ).testBit i = true at h
      simp at h
    | succ j =>
      change (block j).bits.testBit i = true at h
      obtain ⟨_,hp,ha⟩ := read_bit (show j < 53 by omega) h
      exact ⟨_,hp,by rw [Nat.succ_mul];omega,ha⟩

lemma bit_cover {j i : ℕ} (hj : j < 53) (hi : i < width)
    (hl : 1 < j*width+i) (hu : j*width+i < endAt) :
    (cover (window j) 72).testBit (width+i) = true := by
  have ht : (target j).testBit i = true := by
    rw [target,ones_bit,decide_eq_true_eq]
    dsimp only [Nat.sub_eq,Nat.mul_eq]
    cases Nat.ble (endAt-j*width) width <;> simp only [cond_true,cond_false] <;> omega
  have hh := congrArg (fun v : ℕ => v.testBit i) (checked hj passes).2
  change (covered j &&& target j).testBit i = (target j).testBit i at hh
  rw [Nat.testBit_and,ht,Bool.and_true] at hh
  change ((bif Nat.beq j 0 then 3 else 0) |||
    (cover (window j) 72 >>> width)).testBit i = true at hh
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hh
  refine hh.resolve_left ?_
  intro h
  cases j with
  | zero =>
    change (3 : ℕ).testBit i = true at h
    rw [show (3:ℕ) = 2^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
    simp only [zero_mul,zero_add] at hl
    omega
  | succ j =>
    change (0 : ℕ).testBit i = true at h
    simp at h

theorem bounded {n : ℕ} (hl : 1 < n) (hu : n < endAt) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 72 ∧ x^3 < n ∧ (n-x^3).primeFactorsList.length ≤ 2 := by
  let j := n/width
  let i := n%width
  have hj : j < 53 := by unfold j width;unfold endAt at hu;omega
  have hi : i < width := Nat.mod_lt n (by decide)
  have hn : j*width+i = n := by rw [mul_comm,add_comm]; exact Nat.mod_add_div n width
  obtain ⟨x,hx,hb,ht,hw⟩ := cover_spec (bit_cover hj hi (hn.symm ▸ hl) (hn.symm ▸ hu))
  obtain ⟨a,ha,he,hs⟩ := window_spec hj hw
  have hn' : n = x^3+a := by omega
  refine ⟨x,hx,hb,by omega,?_⟩
  rw [show n-x^3 = a by omega]
  exact hs (by omega)

theorem requested : OMA.R_oeis_a276825_R1_H2_R1_H2_R1.H1 := by
  intro k t hk _ ht hb hn
  have hmax : k^3+t < (k+1)^3 := by nlinarith
  have hu : k^3+t < endAt := hmax.trans_le
    (Nat.pow_le_pow_left (show k+1 ≤ 301 by omega) 3)
  obtain ⟨x,hx,_,hl,hm⟩ := bounded (show 1 < k^3+t by omega) hu
  have hle : x ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_left (show k+1 ≤ x by omega) 3
    omega
  refine ⟨x,hx,hle,?_⟩
  have := Nat.pow_le_pow_left hle 3
  rwa [show k^3-x^3+t = k^3+t-x^3 by omega]

end CubeSum

namespace CubeSum

/- The bound 72 cannot be lowered, even on the noncubes in the
problem. For the input 24069625 we give three factors greater
than 1 for each of the 71 smaller candidate remainders. -/
def extreme : ℕ := 24069625

lemma nonempty_count {a : ℕ} (h : 1 < a) : 0 < a.primeFactorsList.length :=
  List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil a).mpr h)

lemma many {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    2 < (a*b*c).primeFactorsList.length := by
  have ha' : a ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero ha' hb') (show c ≠ 0 by omega)).length_eq,
    List.length_append,(Nat.perm_primeFactorsList_mul ha' hb').length_eq,List.length_append]
  have := nonempty_count ha
  have := nonempty_count hb
  have := nonempty_count hc
  omega

def rejects : Nat → List (Nat × Nat × Nat) → Bool
  | 0,_ => true
  | _+1,[] => false
  | k+1,(a,b,c)::l =>
    decide (1 < a ∧ 1 < b ∧ 1 < c ∧ extreme-(k+1)^3 = a*b*c) && rejects k l

lemma rejected {k : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : rejects k l = true)
    (x : ℕ) (hx : 0 < x) (hk : x ≤ k) : 2 < (extreme-x^3).primeFactorsList.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rcases l with _|⟨⟨a,b,c⟩,l⟩
    · simp [rejects] at h
    rw [rejects,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨ha,hb,hc,he⟩,hl⟩
    rcases hk.eq_or_lt with rfl|hlt
    · rw [he]
      exact many ha hb hc
    · exact ih hl (by omega)

def factors : List (ℕ × ℕ × ℕ) :=
  [(2,13,911989), (3,5,1581775), (2,2,5935279), (7,11,308509),
   (2,3,3961477), (7,19,178813), (2,2,5948750), (3,409,19403),
   (2,19,626831), (7,7,486353), (2,2,5960661), (5,5,954145),
   (2,7,1704589), (3,13,612167), (2,2,5971108), (67,503,709),
   (2,3,3983875), (7,13,262771), (2,2,5980187), (3,7,1139477),
   (2,23,520369), (5,5,957785), (2,2,5987994), (7,239,14321),
   (2,7,1711843), (3,11,726433), (2,2,5994625), (13,19,97103),
   (2,3,3998353), (19,41,30803), (2,2,6000176), (3,5,1600375),
   (2,31,387263), (7,7,490097), (2,2,6004743), (47,89,5743),
   (2,5,2402675), (3,7,1144301), (2,2,6008422), (13,157,11777),
   (2,3,4006639), (5,5,961705), (2,2,6011309), (3,13,616607),
   (2,7,1717853), (7,29,118483), (2,2,6013500), (7,11,312413),
   (2,19,633091), (3,263,30493), (2,2,6015091), (5,5,962465),
   (2,3,4010461), (13,73,25357), (2,2,6016178), (3,67,119729),
   (2,5,2406625), (31,127,6113), (2,2,6016857), (7,127,27073),
   (2,17,707891), (3,5,1604575), (2,2,6017224), (31,113,6871),
   (2,3,4011547), (7,13,264499), (2,2,6017375), (3,19,422273),
   (2,7,1719257), (11,13,168319), (2,2,6017406)]

theorem sharp : IsLeast {u : ℕ | ∀ n : ℕ, 1 < n → n < endAt →
    ∃ x : ℕ, 0 < x ∧ x ≤ u ∧ x^3 < n ∧ (n-x^3).primeFactorsList.length ≤ 2} 72 := by
  refine ⟨fun _ hl hu => bounded hl hu, ?_⟩
  intro u hu
  obtain ⟨x,hx,hb,_,hm⟩ := hu extreme (by decide) (by decide)
  by_contra! h
  have hl : rejects 71 factors = true := by decide +kernel
  exact (not_le.mpr (rejected hl x hx (by omega))) hm

end CubeSum

theorem OMA.solution : OMA.R_oeis_a276825_R1_H2_R1_H2_R1.H1 := by
  exact CubeSum.requested
