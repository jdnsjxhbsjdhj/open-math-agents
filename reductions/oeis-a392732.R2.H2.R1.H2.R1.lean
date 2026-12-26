import OMAReductions.R_oeis_a392732_R2_H2_R1

-- Credit: @AvPrince26
-- Source: https://oeis.org/A392732, conjecture (ii), n at least 128.

/-!
# Triangular powers and safe primes

A safe prime 2q+1 with q at least 2n-1 works for every permitted base.
In the reverse direction, take c = 9 and n = 2^(12*(t+1)). The
composite 8n works, but every prime below it that works is a safe
prime in the required window. Thus the original step already implies
the existence of arbitrarily large Sophie Germain primes.

The independent period argument extends the parent cutoff from
D+12 ≤ 6n to D+12 < 8n. The only possible composite minimum in
the larger range is D = 7n with n = 2^k+1 prime above 65537.
The first two hypotheses are equivalent to coverage of all the
windows [2n-1,4n-7] for n at least 128. The third gives a shorter
window at precisely the lengths left by the period argument.

The proof of necessity concerns H1 alone. Neither gap condition
is assumed to follow from the original problem.
-/

open ArithmeticFunction OMA.S_oeis_a392732 OMA.R_oeis_a392732_R2_H2_R1

namespace OMA.R_oeis_a392732_R2_H2_R1_H2_R1

/-- A safe prime in each of a sparse family of dyadic windows. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧
    2*2^(12*(t+1)) ≤ q+1 ∧ q < 4*2^(12*(t+1))

/-- A downward Bertrand bound among Sophie Germain primes. -/
def H2 : Prop :=
  ∀ b : ℕ, 505 < b → b.Prime → (2*b+1).Prime →
    ∃ a : ℕ, a.Prime ∧ (2*a+1).Prime ∧ a < b ∧ b < 2*a

/-- Only at primes above 65537 one more than a power of two, require a safe prime below 7n. -/
def H3 : Prop :=
  ∀ k n : ℕ, n = 2^k+1 → 65537 < n → n.Prime →
    ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 2*n ≤ q+1 ∧ 2*q+1 < 7*n

/-- A square with an odd square root congruent to 3 modulo 8
has the required full dyadic period. We use 9. -/
lemma nine_sep (k : ℕ) (hk : 1 ≤ k) :
    Separates 9 (2^k) (8*2^k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show 8*2^(r+1) = 2^(r+4) by rw [pow_add, pow_add]; ring]
  have h := OMA.R_oeis_a392732_R2.order_signed_three 3 (by decide) r
  have he : orderOf ((9:ℤ) : ZMod (2^(r+4))) = 2^(r+1) := by
    rw [show (9:ℤ) = 3^2 by decide, Int.cast_pow, orderOf_pow' _ (by decide : 2 ≠ (0:ℕ)), h,
      show 2^(r+2) = 2 * 2^(r+1) by rw [pow_succ'],
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)]
  exact prime_separates _ _ _ (by rw [he]; positivity) (by rw [he])

/-- Split p-1 into two factors of opposite parity. If their sum is
small they are a gap and a shifted sum of two indices. -/
lemma sum_bound {n p : ℕ} (hp : p.Prime) (hs : Separates 9 n p)
    (h3 : 3 < p) (x y : ℕ) (hx : 0 < x) (hlt : x < y) (ho : Odd (x+y))
    (hprod : p-1 = x*y) : 2*n ≤ x+y := by
  by_contra! h
  obtain ⟨t,ht⟩ := ho
  let i := (y+1-x)/2
  let j := i+x
  have hij : j+i-1 = y := by dsimp [j,i]; omega
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hj : j ≤ n := by dsimp [j,i]; omega
  have hij' : i < j := by dsimp [j]; omega
  have he : j*(j-1) = i*(i-1) + (p-1) := by
    rw [hprod, ← hij]
    zify [hi, show 1 ≤ j by omega, show 1 ≤ j+i by omega]
    dsimp [j]
    ring
  let : Fact p.Prime := ⟨hp⟩
  have hu : (3:ZMod p) ≠ 0 := by
    have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) h3
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp hh
  have heq (a : ℕ) : ((9:ℤ) : ZMod p)^(a*(a-1)/2) = (3:ZMod p)^(a*(a-1)) := by
    rw [show (9:ℤ) = 3^2 by decide, Int.cast_pow, ← pow_mul, mul_comm 2,
      Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd]
    norm_num
  apply hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩) hij'.ne
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [Int.cast_pow, Int.cast_pow, heq, heq, he, pow_add, ZMod.pow_card_sub_one_eq_one hu, mul_one]

lemma factor_bound {n p : ℕ} (hp : p.Prime) (hs : Separates 9 n p)
    (h3 : 3 < p) (a b : ℕ) (ha : 0 < a) (hb : Odd b)
    (he : p = 2*(a*b)+1) : 2*n ≤ 2*a+b := by
  rw [Nat.odd_iff] at hb
  have ht : p-1 = 2*a*b := by rw [mul_assoc]; omega
  by_cases h : 2*a < b
  · exact sum_bound hp hs h3 _ _ (by omega) h (by rw [Nat.odd_iff]; omega) ht
  rw [add_comm]
  exact sum_bound hp hs h3 _ _ (by omega) (by omega) (by rw [Nat.odd_iff]; omega)
    (by rw [mul_comm b]; exact ht)

/-- Nontrivial odd factors can be put on opposite sides, with the
smaller factor doubled. -/
lemma odd_split {n p : ℕ} (hp : p.Prime) (hs : Separates 9 n p)
    (h3 : 3 < p) (hn : 128 ≤ n) (hl : p < 8*n)
    (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (ho : Odd (a*b))
    (he : p = 2*(a*b)+1) : False := by
  obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
  rw [Nat.odd_iff] at oa
  have hh := factor_bound hp hs h3 a b (by omega) ob he
  have hu := Nat.mul_le_mul_right b (show 3 ≤ a by omega)
  have ht : 4*a ≤ n := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left a hab, Nat.mul_le_mul h.le h.le, Nat.mul_le_mul_left n hn]
  omega

lemma odd_half {n p q : ℕ} (hp : p.Prime) (hs : Separates 9 n p)
    (h3 : 3 < p) (hn : 128 ≤ n) (hl : p < 8*n)
    (ho : Odd q) (he : p = 2*q+1) : q.Prime ∧ 2*n ≤ q+1 := by
  have h := factor_bound hp hs h3 1 q (by decide) ho (by rwa [one_mul])
  have hq := Nat.odd_iff.mp ho
  refine ⟨Nat.prime_def_lt'.mpr ⟨by omega,?_⟩, by omega⟩
  rintro a ha hlt ⟨b,hb⟩
  have hb' : 2 ≤ b := by
    by_contra! h'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show b ≤ 1 by omega) with hb0 | hb1
    · rw [hb0, mul_zero] at hb; omega
    · rw [hb1, mul_one] at hb; omega
  rw [hb] at ho he
  rcases le_total a b with hab | hba
  · exact odd_split hp hs h3 hn hl a b ha hab ho he
  · rw [mul_comm a b] at ho he
    exact odd_split hp hs h3 hn hl b a hb' hba ho he

/-- The only possible odd prime moduli with even half-period below
8n are 2n+1, 4n+1, 6n+1, 8n-3 and 8n-11. The progression
n = 1 mod 105 eliminates all five by 3, 5 and 7. -/
lemma classify {n p k : ℕ} (hk : n = 2^k) (hn : 128 ≤ n) (hr : n % 105 = 1)
    (hp : p.Prime) (hl : p < 8*n) (hs : Separates 9 n p) :
    ∃ q : ℕ, q.Prime ∧ p = 2*q+1 ∧ 2*n ≤ q+1 ∧ q < 4*n := by
  have h3 : 3 < p := by
    have h := hs 2 (Finset.mem_Icc.mpr (by omega)) 3 (Finset.mem_Icc.mpr (by omega)) (by decide)
    have := hp.two_le
    by_contra! hle
    interval_cases p <;> exact h (by decide)
  obtain ⟨q,hq⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd (show q ≠ 0 by omega)
  have heq : p = 2*(2^j*d)+1 := by omega
  have hb := factor_bound hp hs h3 _ _ (by positivity) hd heq
  have hodd := Nat.odd_iff.mp hd
  have hnot (a : ℕ) (ha : 2 ≤ a) (ha' : a < p) : ¬ a ∣ p :=
    (Nat.prime_def_lt'.mp hp).2 a ha ha'
  by_cases hj : k ≤ j
  · have hdv : n ∣ q := by rw [he,hk]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _
    obtain ⟨r,rr⟩ := hdv
    have hr4 : r < 4 := by
      by_contra! ht
      have := Nat.mul_le_mul_left n ht
      omega
    exfalso
    interval_cases r
    · rw [mul_zero] at rr; omega
    · rw [mul_one] at rr; exact hnot 3 (by decide) (by omega) (by omega)
    · exact hnot 5 (by decide) (by omega) (by omega)
    · exact hnot 7 (by decide) (by omega) (by omega)
  have hu : 2*2^j ≤ n := by
    rw [hk, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hj2 : 2 ≤ j
  · have hv : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj2
    have := Nat.mul_le_mul_right d hv
    omega
  interval_cases j
  · rw [pow_zero,one_mul] at he
    rw [← he] at hd
    obtain ⟨hprime,hbound⟩ := odd_half hp hs h3 hn hl hd hq
    exact ⟨q,hprime,hq,hbound,by omega⟩
  · exfalso
    rw [pow_one] at he hb
    by_cases h : d+3 = 2*n
    · exact hnot 3 (by decide) (by omega) (by omega)
    · exact hnot 5 (by decide) (by omega) (by omega)

/-- The sparse windows are necessary, independent of either gap bound. -/
theorem necessary (h : OMA.R_oeis_a392732_R2_H2_R1.H2) : H1 := by
  intro t
  let k := 12*(t+1)
  let n : ℕ := 2^k
  have hk : 12 ≤ k := by dsimp [k]; omega
  have hn : 128 ≤ n := by
    have hh : 2^12 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have hr : n % 105 = 1 := by
    have hh : (2:ℕ)^12 ≡ 1 [MOD 105] := by decide
    have hr' := hh.pow (t+1)
    rw [← pow_mul,one_pow] at hr'
    exact hr'
  have hm : ¬ (8*n).Prime :=
    fun hp => (Nat.prime_def_lt'.mp hp).2 8 (by decide) (by omega) (dvd_mul_right _ _)
  obtain ⟨p,hp,hl,hs⟩ := h 9 (by decide) (by decide) (by decide) n
    (by change 10 < n; omega) hn (8*n) (by omega) hm (nine_sep k (by omega))
  obtain ⟨q,hq,rfl,hlo,hhi⟩ := classify (k := k) rfl hn hr hp hl hs
  exact ⟨q,hq,hp,hlo,hhi⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L18-L46 (via LTS Wiki)
lemma wide_pair (m N x y L : ℕ) (hn : 128 ≤ N) (hm : m < 8*N)
    (hx : 0 < x) (hl : 4*x + N ≤ 4*y) (hu : x+y+1 ≤ 2*N)
    (ho : Odd (x+y)) (hd : 2 * L ∣ x*y) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ N ∧ m < 2^(i*(i-1)/2) ∧
      L ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r, hr⟩ := ho
  let i := (y+1-x)/2
  let j := i+x
  have hij : j+i-1 = y := by dsimp [j,i]; omega
  have hi : N ≤ 8*i := by dsimp [i]; omega
  have hle : j ≤ N := by dsimp [j,i]; omega
  have hij' : i < j := by dsimp [j]; omega
  refine ⟨i, j, by omega, hij', hle, ?_, ?_⟩
  · have hbig := Nat.mul_le_mul_left i (show 6 ≤ i-1 by omega)
    have hpow : i < 2^i := Nat.lt_two_pow_self
    have hle' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+6 ≤ i*(i-1)/2 by omega)
    rw [pow_add] at hle'
    norm_num at hle'
    omega
  · have he : j*(j-1) = i*(i-1) + x*y := by
      rw [← hij]
      zify [show 1 ≤ i by omega, show 1 ≤ j by omega, show 1 ≤ j+i by omega]
      dsimp [j]
      ring
    have hi2 := Nat.div_mul_cancel (Nat.even_mul_pred_self i).two_dvd
    have hj2 := Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rwa [show 2*(j*(j-1)/2 - i*(i-1)/2) = x*y by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L51-L97 (via LTS Wiki)
lemma wide_collision (m n P d : ℕ) (hn : 128 ≤ n) (hm : m < 8*n)
    (hp : 0 < P) (hd : Odd d) (hpd : P*d < 4*n) (hs : P+1 ≤ n)
    (hodd : d+5 ≤ 2*n) (hex : P+1 = n → d ≠ 3) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ m < 2^(i*(i-1)/2) ∧
      P*d ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r,hr⟩ := hd
  by_cases hh : n < 2*d
  · have ht : P < 8 := by
      by_contra! hu
      have := Nat.mul_le_mul_right d hu
      omega
    have hsum : 2*P+d+1 ≤ 2*n := by
      by_cases hw : P ≤ 2
      · omega
      have := Nat.mul_le_mul_right d (show 3 ≤ P by omega)
      omega
    refine wide_pair m n (2*P) d (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [mul_assoc]
  by_cases hl : n ≤ 4*P
  · have ht : d < 16 := by
      by_contra! hu
      have := Nat.mul_le_mul_left P hu
      omega
    have hsum : d+2*P+1 ≤ 2*n := by
      by_cases h2 : 5*P ≤ 4*n
      · omega
      have hsmall : d < 5 := by
        by_contra! hh'
        have := Nat.mul_le_mul_left P hh'
        omega
      by_cases h3 : P+2 ≤ n
      · omega
      have := hex (by omega)
      omega
    refine wide_pair m n d (2*P) (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [mul_comm d _, mul_assoc]
  let y := (n - n % (2*P)) + 2*P
  have hy : 2*P ∣ y := dvd_add (Nat.dvd_sub_mod n) (dvd_refl _)
  have hy' : 2 ∣ y := (dvd_mul_right 2 P).trans hy
  have hrange : n < y ∧ y ≤ n+2*P := by
    have := Nat.mod_lt n (by omega : 0 < 2*P)
    dsimp [y]; omega
  refine wide_pair m n d y (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [Nat.odd_iff]; omega
  · rw [← mul_assoc, mul_comm d _]
    exact Nat.mul_dvd_mul_right hy d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L201-L238 (via LTS Wiki)
lemma wide_period (m k : ℕ) (c : ℤ) (hm : 0 < m) (hn : 64 ≤ 2^k)
    (hl : m < 8*2^k) (hmix : ¬ IsPrimePow m) (f : ℕ → ℕ)
    (hf : ∀ p ∈ m.primeFactors, f p ∣ carmichael (p^m.factorization p))
    (he : ∀ p ∈ m.primeFactors, f p = if (p : ℤ) ∣ c then 1 else
      orderOf (c : ZMod (p^m.factorization p)))
    (hd : 2^k ∣ m.primeFactors.lcm f) :
    ∃ p j : ℕ, p.Prime ∧ p ∣ m ∧ 1 ≤ j ∧ j ≤ 3 ∧ p = j*2^k+1 ∧
      0 < orderOf (c : ZMod p) ∧ 2^k ∣ orderOf (c : ZMod p) := by
  have hpos (p : ℕ) (hp : p ∈ m.primeFactors) : f p ≠ 0 :=
    (Nat.pos_of_dvd_of_pos (hf p hp)
      (car_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))).ne'
  have hkp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hn
    omega
  have hne : m.primeFactors.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr hpos
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hne, Finset.factorization_lcm hpos] at hd
  have hw : ∃ p ∈ m.primeFactors, k ≤ (f p).factorization 2 := by
    by_contra! h
    exact hd.not_gt ((Finset.sup_lt_iff hkp).mpr h)
  obtain ⟨p,hp,hk⟩ := hw
  have hpk := (Nat.prime_two.pow_dvd_iff_le_factorization (hpos p hp)).mpr hk
  obtain ⟨hpr,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have hlt : p^m.factorization p < 4*2^k := by
    by_contra! hh
    have heq := Nat.eq_of_dvd_of_lt_two_mul hm.ne' (Nat.ordProj_dvd m p) (by omega)
    exact hmix ((isPrimePow_nat_iff m).mpr
      ⟨p,_,hpr,hpr.factorization_pos_of_dvd hm.ne' hpm,heq.symm⟩)
  obtain ⟨he1,j,hj,hju,hej⟩ := large_local k p (m.factorization p) (by omega) hpr
    (hpr.factorization_pos_of_dvd hm.ne' hpm) (by omega) (hpk.trans (hf p hp))
  have hnp := hpos p hp
  rw [he p hp, he1, pow_one] at hpk hnp
  split at hpk
  · have := Nat.le_of_dvd (by decide : 0 < 1) hpk
    omega
  next hpc =>
    rw [if_neg hpc] at hnp
    exact ⟨p,j,hpr,hpm,hj,hju,hej,Nat.pos_of_ne_zero hnp,hpk⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L400-L438 (via LTS Wiki)
lemma wide_two_power (c : ℤ) (n e : ℕ) (hn : 128 ≤ n)
    (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (hl : 2^e < 8*n) : ¬ Separates c n (2^e) := by
  let r := e-4
  let P : ℕ := 2^(r+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hsmall : P < n := by
    by_cases he : 4 ≤ e
    · have hm : 2^e = 8*P := by
        change 2^e = 8*2^(r+1)
        conv => lhs; rw [show e = 3+(r+1) by dsimp [r]; omega, pow_add]
        rfl
      omega
    · have : P = 2 := by simp [P,r, Nat.sub_eq_zero_of_le (by omega : e ≤ 4)]
      omega
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ := wide_collision (2^e) n P 1 hn
    (by omega) hp odd_one (by omega) (by omega) (by omega) (by omega)
  rw [mul_one] at hdiv
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  intro hs
  apply hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩) hij.ne
  by_cases hc : (2:ℤ) ∣ c
  · rw [Int.modEq_iff_dvd]
    push_cast
    have he : e ≤ i*(i-1)/2 := by
      by_contra! hh
      exact hsize.not_ge (Nat.pow_le_pow_right (by decide) hh.le)
    have hd := (pow_dvd_pow_of_dvd hc e).trans (pow_dvd_pow c he)
    exact dvd_sub (hd.trans (pow_dvd_pow c hle)) hd
  have hu : 1 ≡ c^P [ZMOD (↑(2^e : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    push_cast
    exact (pow_dvd_pow (2:ℤ) (by dsimp [r]; omega : e ≤ r+4)).trans (lift_square c hc h h' r)
  obtain ⟨t,ht⟩ := hdiv
  have hh := (hu.pow t).mul_left (c^(i*(i-1)/2))
  rw [one_pow,mul_one,← pow_mul,← pow_add,
    show i*(i-1)/2+P*t = j*(j-1)/2 by omega] at hh
  exact hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L321-L376 (via LTS Wiki)
/-- Adapted from `OMA.R_oeis_a392732_R2_H2_R1.odd_power`.
When p = 3 and q = p^e exceeds 3n/2, transfer a factor of three
from the shifted sum to the gap to keep both indices in range. -/
lemma wide_odd_power (c : ℤ) (n p e : ℕ) (hn : 128 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hl : p^(e+1) < 8*n) : ¬ Separates c n (p^(e+1)) := by
  let q := p^e
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : p ≤ q := by simpa using Nat.pow_le_pow_right hp.pos he
  have hmul : p*q < 8*n := by simpa [q,pow_succ'] using hl
  have hqo : Odd q := (hp.odd_of_ne_two hp2).pow (n := e)
  have hpo := hp.odd_of_ne_two hp2
  rw [Nat.odd_iff] at hqo hpo
  have hphi : (p^(e+1)).totient = q*(p-1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
  have use_pair (x y : ℕ) (hx : 0 < x) (hlo : 4*x+n ≤ 4*y)
      (hup : x+y+1 ≤ 2*n) (ho : Odd (x+y)) (hd : 2*(q*(p-1)) ∣ x*y) :
      ¬ Separates c n (p^(e+1)) := by
    obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ := wide_pair (p^(e+1)) n x y
      (p^(e+1)).totient hn hl hx hlo hup ho (by rwa [hphi])
    have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
    intro hs
    exact hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
      hij.ne (OMA.R_oeis_a392732_R2.tail_period c _ _ _ (pow_pos hp.pos _) hle hsize
        ((carmichael_dvd_totient _).trans hdiv))
  by_cases hlarge : p = 3 ∧ 3*n < 2*q
  · obtain ⟨h3,hh⟩ := hlarge
    have hd : 3 ∣ q := by rw [← h3]; exact dvd_pow_self p he.ne'
    obtain ⟨t,ht⟩ := hd
    have hu : 3*q < 8*n := by rwa [← h3]
    refine use_pair 12 t (by decide) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [ht, show p-1 = 2 by omega]
      exact dvd_of_eq (by ring)
  have hy : ∃ y : ℕ, q ∣ y ∧ y%2 = 1 ∧ 4*(2*(p-1))+n ≤ 4*y ∧
      2*(p-1)+y+1 ≤ 2*n := by
    by_cases hh : n < 2*q
    · have hs : p < 16 := by
        by_contra! h
        have := Nat.mul_le_mul_right q h
        omega
      refine ⟨q,dvd_refl _,hqo,by omega,?_⟩
      by_cases ht : p = 3
      · omega
      have := Nat.mul_le_mul_right q (by omega : 5 ≤ p)
      omega
    let y := n-n%(2*q)+q
    have hdiv : 2*q ∣ n-n%(2*q) := Nat.dvd_sub_mod _
    have hmod := Nat.mod_lt n (by omega : 0 < 2*q)
    have hy : n < y+q ∧ y ≤ n+q := by dsimp [y]; omega
    have hp4 : 4*p ≤ n := by
      by_contra! h
      have := Nat.mul_le_mul_left p (by omega : 32 ≤ q)
      omega
    refine ⟨y,dvd_add ((dvd_mul_left q 2).trans hdiv) (dvd_refl _),?_,?_,by omega⟩
    · have := (dvd_mul_right 2 q).trans hdiv
      dsimp [y]; omega
    by_cases ht : 4*q ≤ n
    · omega
    have he' : 2 ≤ e := by
      by_contra! h
      have : q = p := by dsimp [q]; rw [show e = 1 by omega, pow_one]
      omega
    have hp8 : 8*p ≤ n := by
      by_contra! h
      have hpow : p^2 ≤ q := Nat.pow_le_pow_right hp.pos he'
      have h64 : 64 ≤ q :=
        (Nat.pow_le_pow_left (by omega : 8 ≤ p) 2).trans hpow
      have := Nat.mul_le_mul_left p h64
      omega
    omega
  obtain ⟨y,hd,ho,hlow,hup⟩ := hy
  refine use_pair (2*(p-1)) y (by omega) hlow hup (by rw [Nat.odd_iff]; omega) ?_
  rw [mul_comm q,← mul_assoc]
  exact Nat.mul_dvd_mul_left _ hd

/-- At the first index past a dyadic block, a prime with the full
dyadic order can only repeat the immediately preceding term.
A cofactor at most six cannot distinguish these two terms either. -/
lemma cofactor_sep (c : ℤ) (p k r : ℕ) (hk : 128 ≤ 2^k+1) (hp : p.Prime)
    (hl : 2^k < p) (hr : 0 < r) (hr' : r ≤ 6) (ho : 0 < orderOf (c : ZMod p))
    (hd : 2^k ∣ orderOf (c : ZMod p)) (hs : Separates c (2^k+1) (p*r)) :
    Separates c (2^k+1) p := by
  have hstep : (2^k+1)*(2^k+1-1)/2 = (2:ℕ)^k*(2^k-1)/2 + 2^k := by
    have hmul : (2^k+1)*(2^k+1-1) = (2:ℕ)^k*(2^k-1) + 2^k*2 := by
      zify [show 1 ≤ (2:ℕ)^k by omega, show 1 ≤ (2:ℕ)^k+1 by omega]
      ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
  have ht : r.totient ∣ 4 := by interval_cases r <;> decide
  have h4 : 4 ∣ (2:ℕ)^k := by
    have h2 : (2:ℕ)^2 ≤ 2^k := by change 4 ≤ (2:ℕ)^k; omega
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2)
  have hsize : r < 2^(2^k*(2^k-1)/2 : ℕ) := by
    have := Nat.mul_le_mul (show 16 ≤ (2:ℕ)^k by omega) (show 1 ≤ (2:ℕ)^k-1 by omega)
    exact lt_trans (by omega) Nat.lt_two_pow_self
  have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hr (by omega))
  have aux (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 2^k+1)
      (h : c^(i*(i-1)/2) ≡ c^(j*(j-1)/2) [ZMOD (p:ℤ)]) : False := by
    have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
    push_cast at he
    have hm := Nat.ModEq.of_dvd hd ((orderOf_pos_iff.mp ho).pow_eq_pow_iff_modEq.mp he)
    by_cases hle : j ≤ 2^k
    · exact OMA.R_oeis_a392732_R2.tri_no_collision k i j hi hij hle hm
    have hj' : j = 2^k+1 := by omega
    subst j
    rw [hstep] at hm
    have hlast : 2^k*(2^k-1)/2 ≡ 2^k*(2^k-1)/2 + 2^k [MOD 2^k] := by
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hi' : i = 2^k := by
      by_contra hne
      exact OMA.R_oeis_a392732_R2.tri_no_collision k i _ hi (by omega) le_rfl
        (hm.trans hlast.symm)
    subst i
    apply hs (2^k) (Finset.mem_Icc.mpr (by omega)) (2^k+1)
      (Finset.mem_Icc.mpr (by omega)) (by omega)
    have hrmod := OMA.R_oeis_a392732_R2.tail_period c _ (2^k*(2^k-1)/2 + 2^k) r hr
      (Nat.le_add_right _ _) hsize (by
        rw [Nat.add_sub_cancel_left]
        exact (carmichael_dvd_totient r).trans (ht.trans h4))
    rw [hstep] at h ⊢
    rw [Int.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast] at h hrmod ⊢
    exact hc.mul_dvd_of_dvd_of_dvd h hrmod
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hi hlt hj' h
  · exact aux j i hj hgt hi' h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L292-L318 (via LTS Wiki)
/-- Below 8n-12 the only mixed exception left by the period
argument is 7n at a prime n one more than a power of two. -/
lemma wide_mixed (c : ℤ) (n m : ℕ) (hn : 128 ≤ n) (hm : 1 < m)
    (hl : m+12 < 8*n) (hs : Separates c n m) (hmix : ¬ IsPrimePow m)
    (hex : ∀ k : ℕ, n = 2^k+1 → n.Prime → m ≠ 7*n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ Separates c n p := by
  obtain ⟨u,hu,hcar,heven,hhalf⟩ := half_period m hm hmix
  obtain ⟨f,hf,he,hper⟩ := period_data m (by omega) c
  have hd : m.primeFactors.lcm f ∣ u := Finset.lcm_dvd fun p hp =>
    (hf p hp).trans ((carmichael_dvd (Nat.ordProj_dvd m p)).trans hcar)
  obtain ⟨k,d,hodd,heq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_dvd_of_pos hd hu).ne'
  rw [heq] at hd
  by_cases hh : n ≤ 2^k+1
  · obtain ⟨p,j,hp,hpm,hj,_,hj',ho,hk⟩ := wide_period m k c (by omega) (by omega)
      (by omega) hmix f hf he (by rw [heq]; exact dvd_mul_right _ _)
    refine ⟨p,hp,hpm,?_⟩
    by_cases hlt : n ≤ 2^k
    · intro i hi l hl'
      exact prime_separates c p k ho hk i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans hlt⟩) l
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl').1,(Finset.mem_Icc.mp hl').2.trans hlt⟩)
    have hn' : n = 2^k+1 := by omega
    obtain ⟨r,rfl⟩ := hpm
    have hr : 0 < r := Nat.pos_of_mul_pos_left (by omega : 0 < p*r)
    have hnp : n ≤ p := by have := Nat.mul_le_mul_right (2^k) hj; omega
    have hr' : r ≤ 6 := by
      by_contra! h
      by_cases h8 : 8 ≤ r
      · have := Nat.mul_le_mul hnp h8; omega
      rw [show r = 7 by omega] at hl hex
      have hpn : p = n := by
        by_cases he' : j = 1
        · rw [he',one_mul] at hj'; omega
        have := Nat.mul_le_mul_right (2^k) (show 2 ≤ j by omega)
        omega
      apply hex k hn' (hpn ▸ hp)
      rw [hpn,mul_comm]
    rw [hn'] at hs ⊢
    exact cofactor_sep c p k r (by omega) hp (by omega) hr hr' ho hk hs
  have hpd := Nat.le_of_dvd hu hd
  have hb := Nat.le_of_dvd hu ((Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
    heven ((dvd_mul_left d (2^k)).trans hd))
  have hd' := Nat.odd_iff.mp hodd
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ :=
    wide_collision m n (2^k) d hn (by omega) (by positivity) hodd
      (by omega) (by omega) (by omega) (by omega)
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  rw [heq] at hper
  exact (hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
    hij.ne (hper _ _ hle hsize hdiv)).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a392732.R2.H2.R1.lean#L472-L492 (via LTS Wiki)
theorem wide_prime (c : ℤ) (n : ℕ) (hc : 1 < |c|) (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (hn : 128 ≤ n) (hl : D c n + 12 < 8*n)
    (hex : ∀ k : ℕ, n = 2^k+1 → n.Prime → D c n ≠ 7*n) : (D c n).Prime := by
  obtain ⟨hm,hs⟩ := attained c n hc
  have h1 : 1 < D c n := by
    by_contra! hh
    rw [show D c n = 1 by omega] at hs
    exact hs 1 (Finset.mem_Icc.mpr (by omega)) 2 (Finset.mem_Icc.mpr (by omega))
      (by decide) (by simp [Int.ModEq])
  by_cases hpow : IsPrimePow (D c n)
  · obtain ⟨p,k,hp,hk,heq⟩ := (isPrimePow_nat_iff _).mp hpow
    rw [← heq] at hs hl ⊢
    by_cases h2 : p = 2
    · subst p; exact (wide_two_power c n k hn h h' (by omega) hs).elim
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases he : e = 0
    · simpa [he] using hp
    exact (wide_odd_power c n p e hn hp h2 (by omega) (show p ^ e.succ < 8*n by omega) hs).elim
  obtain ⟨p,hp,hdiv,hsep⟩ := wide_mixed c n _ hn h1 hl hs hpow hex
  have hle : D c n ≤ p := Nat.sInf_le
    (show p ∈ {m : ℕ | 0 < m ∧ Separates c n m} from ⟨hp.pos,hsep⟩)
  rwa [le_antisymm hle (Nat.le_of_dvd hm hdiv)]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/333294
/-- At a safe prime the square of every permitted base has order q.
The doubled triangular differences are products of positive factors below q. -/
theorem safe_sep (c : ℤ) (n q p : ℕ) (hc : 1 < |c|) (hn : c.natAbs+1 < n)
    (hq : q.Prime) (hp : p.Prime) (hpq : p=2*q+1) (hq2 : 2*n ≤ q+1) :
    Separates c n p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_natAbs] at hc
  have avoid (a : ℤ) (ha : -1 ≤ a) (ha' : a ≤ 1) : (c : ZMod p) ≠ (a : ZMod p) := by
    intro he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  have h0 : (c : ZMod p) ≠ 0 := by simpa using avoid 0 (by decide) (by decide)
  have hsq : (c : ZMod p)^2 ≠ 1 := by
    intro hs
    rcases sq_eq_one_iff.mp hs with h | h
    · exact avoid 1 (by decide) (by decide) (by simpa using h)
    · exact avoid (-1) (by decide) (by decide) (by simpa using h)
  have ho : orderOf ((c : ZMod p)^2) = q := by
    have hh : ((c : ZMod p)^2)^q = 1 := by
      rw [← pow_mul, show 2*q = p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one h0
    exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hh)).resolve_left
      (fun he => hsq (orderOf_eq_one_iff.mp he))
  have hf : IsOfFinOrder ((c : ZMod p)^2) := orderOf_pos_iff.mp (by rw [ho]; exact hq.pos)
  have distinct (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
      ¬ a*(a-1)/2 ≡ b*(b-1)/2 [MOD q] := by
    intro he
    have he' := he.mul_right 2
    rw [Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd,
        Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd] at he'
    have hprod : b*(b-1) = a*(a-1)+(b-a)*(b+a-1) := by
      zify [show 1 ≤ b by omega, ha, hab.le, show 1 ≤ b+a by omega]
      ring
    rw [hprod, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at he'
    rcases hq.dvd_mul.mp he' with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  push_cast at he
  have hs := congrArg (fun x : ZMod p => x^2) he
  rw [pow_right_comm, pow_right_comm (c : ZMod p) (j*(j-1)/2)] at hs
  have hm := hf.pow_eq_pow_iff_modEq.mp hs
  rw [ho] at hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact distinct i j hi hlt hj' hm
  · exact distinct j i hj hgt hi' hm.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Both exceptional lengths up to 65537 have explicit safe primes. -/
lemma small_fermat (k n : ℕ) (hk : n = 2^k+1) (hn : 128 ≤ n) (hp : n.Prime)
    (hu : n ≤ 65537) :
    ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 2*n ≤ q+1 ∧ 2*q+1 < 7*n := by
  subst n
  have hlo : 7 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 6 by omega)
    omega
  have hhi : k ≤ 16 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  by_cases h : k = 8
  · subst k
    refine ⟨593, ?_, ?_, ?_, ?_⟩ <;> norm_num
  by_cases h' : k = 16
  · subst k
    refine ⟨131321, ?_, ?_, ?_, ?_⟩ <;> norm_num
  exfalso
  interval_cases k <;> first | exact h rfl | exact h' rfl | (norm_num at hp)

/-- Even with no gap assumptions, every composite minimum below
8n-12 is 7n at a prime n = 2^k+1 larger than 65537. -/
theorem obstruction (c : ℤ) (n : ℕ) (hc : 1 < |c|) (h : c % 8 ≠ 3)
    (h' : (-c) % 8 ≠ 3) (hn : c.natAbs+1 < n) (hn' : 128 ≤ n)
    (hl : D c n + 12 < 8*n) (hcomp : ¬ (D c n).Prime) :
    ∃ k : ℕ, n = 2^k+1 ∧ n.Prime ∧ 65537 < n ∧ D c n = 7*n := by
  by_contra he
  apply hcomp
  apply wide_prime c n hc h h' hn' hl
  intro k hk hpr hd
  by_cases hu : n ≤ 65537
  · obtain ⟨q,hq,hp,hlo,hhi⟩ := small_fermat k n hk hn' hpr hu
    have hu' : D c n ≤ 2*q+1 :=
      Nat.sInf_le (show 2*q+1 ∈ {r : ℕ | 0 < r ∧ Separates c n r} from
        ⟨hp.pos,safe_sep c n q _ hc hn hq hp rfl hlo⟩)
    omega
  exact he ⟨k,hk,hpr,by omega,hd⟩

/-- In particular, even this step alone implies arbitrarily large
Sophie Germain primes and hence arbitrarily large safe primes. -/
theorem unbounded (ha : H1) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ (2*q+1).Prime := by
  obtain ⟨q,hq,hp,hl,_⟩ := ha N
  have hh : 12*(N+1) < (2:ℕ)^(12*(N+1)) := Nat.lt_two_pow_self
  exact ⟨q,by omega,hq,hp⟩

/-- The gap hypothesis lets us descend from the sparse windows.
Use the first Sophie Germain prime above the lower cutoff. -/
lemma cover (ha : H1) (hb : H2) (n : ℕ) (hn : 128 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 2*n ≤ q+1 ∧ q+7 ≤ 4*n := by
  have he : ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 2*n ≤ q+1 := by
    obtain ⟨q,hl,hq,hp⟩ := unbounded ha (2*n)
    exact ⟨q,hq,hp,by omega⟩
  let b := Nat.find he
  obtain ⟨hq,hp,hl⟩ := Nat.find_spec he
  refine ⟨b,hq,hp,hl,?_⟩
  by_cases h : b ≤ 505
  · omega
  obtain ⟨a,ha',hp',hlt,hu⟩ := hb b (by omega) hq hp
  have hsmall : ¬ 2*n ≤ a+1 := fun hh =>
    hlt.not_ge (Nat.find_min' he (m := a) ⟨ha',hp',hh⟩)
  have := Nat.odd_iff.mp (ha'.odd_of_ne_two (by omega))
  omega

/-- Conversely the exact uniform coverage window recovers both
hypotheses, including the first index at which the gap bound is used. -/
theorem cover_iff : (H1 ∧ H2) ↔
    ∀ n : ℕ, 128 ≤ n →
      ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 2*n ≤ q+1 ∧ q+7 ≤ 4*n := by
  constructor
  · rintro ⟨ha,hb⟩
    exact cover ha hb
  intro h
  constructor
  · intro t
    have hh : (2:ℕ)^7 ≤ 2^(12*(t+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨q,hq,hp,hl,hu⟩ := h (2^(12*(t+1))) hh
    exact ⟨q,hq,hp,hl,by omega⟩
  · intro b hb _ _
    obtain ⟨q,hq,hp,hl,hu⟩ := h ((b+6)/4) (by omega)
    exact ⟨q,hq,hp,by omega,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a392732_R2_H2_R1.H2 := by
  intro ha hb he c hc h h' n hn hn' m hlarge hcomp hsep
  have upper (q : ℕ) (hq : q.Prime) (hp : (2*q+1).Prime) (hl : 2*n ≤ q+1) :
      D c n ≤ 2*q+1 :=
    Nat.sInf_le (show 2*q+1 ∈ {r : ℕ | 0 < r ∧ Separates c n r} from
      ⟨hp.pos,safe_sep c n q _ hc hn hq hp rfl hl⟩)
  obtain ⟨q,hq,hp,hl,hu⟩ := cover ha hb n hn'
  have dh := upper q hq hp hl
  have hprime : (D c n).Prime := by
    by_contra hh
    obtain ⟨k,hk,hpr,hbig,hd⟩ := obstruction c n hc h h' hn hn' (by omega) hh
    obtain ⟨a,ha',hp',hl',hu'⟩ := he k n hk hbig hpr
    exact ((upper a ha' hp' hl').trans_lt hu').ne hd
  have hm : 0 < m := by omega
  have hd : D c n ≤ m :=
    Nat.sInf_le (show m ∈ {r : ℕ | 0 < r ∧ Separates c n r} from ⟨hm,hsep⟩)
  exact ⟨D c n,hprime,lt_of_le_of_ne hd (fun hdm => hcomp (hdm ▸ hprime)),(attained c n hc).2⟩

end OMA.R_oeis_a392732_R2_H2_R1_H2_R1
