import OMAReductions.R_oeis_a392732_R2_H1_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Credit: @AvPrince26
-- Source: https://oeis.org/A392732, conjecture (i).
-- Background: Mauricio Montiel, https://doi.org/10.5281/zenodo.24634298
-- Parent: https://lefttosolve.com/r/98288#reductions/oeis-a392732.R2.H1.R1.lean

/-!
# Orders at Fermat and multiplier-three Proth primes

Montiel's fixed bases 3 and 5 give obstructions from Fermat primes
and certain exponent classes modulo four. Here we use a family of
bases indexed by one fixed depth at a time. If the order condition
holds, then for every a, every sufficiently large k with 3*2^k+1
prime is divisible by 2310^a. The cutoff is allowed to depend on a.

The key test uses x = 2^h and Q = x^t+1. For k = h*(2*t*u+t+1)
the symbol of 3*2^k+1 modulo Q reduces to that of 3^t+1 modulo
3*x-1. A negative sign rules out all large exponents of this form.
Tests for t = 2,3 lift the factor 6. The later steps use t = 5,7,11.

To read the lifting tables, write k = B*C*v and choose h = B*d.
Each d divides C/2. When v is nonzero modulo t, the table offers
a d congruent to C*v modulo t. Thus k/h is even and congruent to
1 modulo t, exactly the forbidden class. The table for 7 uses a
multiplier of 14 between depths to keep B fixed modulo 546.

Conversely, only the classes compatible with all the divisibilities
need further testing at each odd prime q. This leaves no tests at all
when q-1 divides some power of 2310. Each step is conditional. The
argument does not decide the infinitude of either family of primes.
-/

open Filter

namespace OMA.R_oeis_a392732_R2_H1_R1_H1_R1

/-- Finiteness of Fermat primes, written using all exponents. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ¬ (2^k+1).Prime

/-- Eventual divisibility at every fixed depth. -/
def H2 : Prop :=
  ∀ a : ℕ, ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 2310^a ∣ k

/-- Exclude nonsquare classes among the exponent residues compatible
with divisibility by every fixed power of 2310. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r : Fin (q-1),
    (∀ a : ℕ, Nat.gcd (2310^a) (q-1) ∣ r.val) →
    ¬ IsSquare (3*2^r.val+1 : ZMod q) →
    ∀ᶠ k : ℕ in atTop, k % (q-1) = r.val → ¬ (3*2^k+1).Prime

/-- At odd multipliers the order condition is Euler's square test. -/
lemma order_iff {p j k : ℕ} [Fact p.Prime] (he : p-1 = j*2^k)
    (hj : Odd j) (h2 : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) :
    (¬ 2^k ∣ orderOf x) ↔ IsSquare x := by
  have hp := (Fact.out : p.Prime)
  have ho := hp.eq_two_or_odd.resolve_left h2
  have hf := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  rw [ZMod.euler_criterion p hx, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := hf
    have hev : 2 ∣ r := by
      by_contra hn
      have hor : Odd r := by rw [Nat.odd_iff]; omega
      apply h
      apply ((Nat.coprime_two_left.mpr hor).pow_left k).dvd_of_dvd_mul_right
      rw [← hr,he]
      exact dvd_mul_left _ _
    obtain ⟨s,rfl⟩ := hev
    refine ⟨s,?_⟩
    rw [mul_left_comm] at hr
    omega
  · intro h hd
    obtain ⟨r,hr⟩ := hd.trans h
    have hq : j*2^k = (2*r)*2^k := by
      calc
        _ = 2*(2^k*r) := by omega
        _ = _ := by ring
    have := Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^k by positivity) hq
    rw [Nat.odd_iff] at hj
    omega

lemma pow_eight (k : ℕ) (hk : 3 ≤ k) : 8 ∣ (2:ℕ)^k :=
  pow_dvd_pow 2 hk

/-- The order hypothesis at one fixed base eventually forces every
odd-multiplier prime to see that base as a square. -/
lemma force_square (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (c : ℤ) (hc : 1 < |c|) :
    ∀ᶠ k : ℕ in atTop, ∀ p j : ℕ, p.Prime → 1 ≤ j → j ≤ 3 → Odd j →
      p = j*2^k+1 → IsSquare (c : ZMod p) := by
  obtain ⟨B,hB⟩ := H c hc
  filter_upwards [eventually_ge_atTop (B+3)] with k hk p j hp hj hu ho he
  let : Fact p.Prime := ⟨hp⟩
  have hlo : k < 2^k := Nat.lt_two_pow_self
  have hl := Nat.mul_le_mul_right (2^k) hj
  by_cases hx : (c : ZMod p) = 0
  · rw [hx]; exact IsSquare.zero
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  have hpos := Nat.pos_of_dvd_of_pos hd (show 0 < p-1 by omega)
  exact (order_iff (k := k) (by omega : p-1 = j*2^k) ho (by omega) hx).mp
    (hB k p j (by omega) hp hj hu he hpos)

/-- The Jacobi tests below can use composite odd denominators. -/
lemma test (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (d : ℕ) (hd : Odd d) (hl : 1 < d) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → jacobiSym (3*(2:ℤ)^k+1) d ≠ -1 := by
  filter_upwards [force_square H (d:ℤ) (by rw [Int.abs_natCast]; omega),
    eventually_ge_atTop 3] with k hh hk hp
  let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
  have hv := pow_eight k hk
  have hs := hh _ 3 hp (by decide) (by decide) (by decide) rfl
  have h4 : (3*2^k+1) % 4 = 1 := by omega
  rw [show 3*(2:ℤ)^k+1 = ((3*2^k+1:ℕ) : ℤ) by push_cast; rfl,
    jacobiSym.quadratic_reciprocity_one_mod_four h4 hd]
  exact fun h => (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp h) hs

/-- The base 3 rules out arbitrarily large Fermat primes. -/
theorem fermat (H : OMA.R_oeis_a392732_R2_H1_R1.H1) : H1 := by
  filter_upwards [force_square H 3 (by decide), eventually_ge_atTop 3] with k hh hk hp
  have h8 := pow_eight k hk
  have hlo : k < 2^k := Nat.lt_two_pow_self
  have h3 : Nat.Prime 3 := by decide
  have h0 := (Nat.prime_def_lt'.mp hp).2 3 (by decide) (by omega)
  have h1 : ¬ 3 ∣ 2^k := fun h => (by decide : ¬3 ∣ 2) (h3.dvd_of_dvd_pow h)
  have hp3 : (2^k+1) % 3 = 2 := by omega
  let : Fact (Nat.Prime (2^k+1)) := ⟨hp⟩
  have hs := hh _ 1 hp (by decide) (by decide) odd_one (by rw [one_mul])
  have he : jacobiSym 3 (2^k+1) = -1 := by
    have h4 : (2^k+1) % 4 = 1 := by omega
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by decide,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h4 (by decide : Odd 3)]
    rw [jacobiSym.mod_left' (show ((2^k+1:ℕ):ℤ) % (↑(3:ℕ):ℤ) = (2:ℤ) % ↑(3:ℕ) by omega)]
    norm_num
  exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp he) hs

/-- The two small tests supply the start of the divisibility induction. -/
lemma base12 (H : OMA.R_oeis_a392732_R2_H1_R1.H1) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 12 ∣ k := by
  filter_upwards [test H 5 (by decide) (by decide),test H 7 (by decide) (by decide),
    eventually_ge_atTop 3] with k h5 h7 hk hp
  have hl : k < 2^k := Nat.lt_two_pow_self
  have hn5 := (Nat.prime_def_lt'.mp hp).2 5 (by decide) (by omega)
  have hn7 := (Nat.prime_def_lt'.mp hp).2 7 (by decide) (by omega)
  have h4 : 4 ∣ k := by
    have hh := (show (2:ℤ)^4 ≡ 1 [ZMOD 5] by decide).pow (k/4)
    rw [← pow_mul,one_pow] at hh
    have ht := ((hh.mul_left ((2:ℤ)^(k%4))).mul_left 3).add_right 1
    rw [← pow_add,Nat.mod_add_div,mul_one] at ht
    have h := h5 hp
    rw [jacobiSym.mod_left' (b := 5) ht] at h
    have hne : ¬ (5:ℤ) ∣ 3*2^k+1 := by exact_mod_cast hn5
    have hr := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases he : k%4
    · omega
    · norm_num at h
    · norm_num at h
    · exact (hne (Int.modEq_zero_iff_dvd.mp (ht.trans (by decide)))).elim
  have h3 : 3 ∣ k := by
    have hh := (show (2:ℤ)^3 ≡ 1 [ZMOD 7] by decide).pow (k/3)
    rw [← pow_mul,one_pow] at hh
    have ht := ((hh.mul_left ((2:ℤ)^(k%3))).mul_left 3).add_right 1
    rw [← pow_add,Nat.mod_add_div,mul_one] at ht
    have h := h7 hp
    rw [jacobiSym.mod_left' (b := 7) ht] at h
    have hne : ¬ (7:ℤ) ∣ 3*2^k+1 := by exact_mod_cast hn7
    have hr := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases he : k%3
    · omega
    · exact (hne (Int.modEq_zero_iff_dvd.mp (ht.trans (by decide)))).elim
    · norm_num at h
  omega

set_option maxHeartbeats 600000 in
/-- Put x = 2^h. Modulo Q = x^t+1 the Proth number in this
progression reduces to -(3x-1). Reciprocity then moves Q to the
numerator modulo 3x-1, where multiplying by 3^t reduces it to 3^t+1. -/
lemma jac_test (h t u : ℕ) (ht : 0 < t) (h4 : 4 ≤ h) :
    jacobiSym (3*(2:ℤ)^(h*(2*t*u+t+1))+1) ((2^h)^t+1) =
      jacobiSym ((3:ℤ)^t+1) (3*2^h-1) := by
  let B : ℕ := 3*2^h-1
  let Q : ℕ := (2^h)^t+1
  let x : ℤ := 2^h
  have hx : 16 ∣ (2:ℕ)^h := pow_dvd_pow 2 h4
  have hx' : 0 < (2:ℕ)^h := by positivity
  have hb : B % 12 = 11 := by dsimp [B]; omega
  have hbo : Odd B := by rw [Nat.odd_iff]; omega
  have hq : Q % 4 = 1 := by
    have hv := (show 4 ∣ (2:ℕ)^h by omega).trans (dvd_pow_self _ ht.ne')
    dsimp [Q]; omega
  have hqo : Odd Q := by rw [Nat.odd_iff]; omega
  have hB : (B : ℤ) = 3*x-1 := by
    dsimp [B,x]
    rw [Nat.cast_sub (by omega : 1 ≤ 3*(2:ℕ)^h)]
    simp
  have hQ : (Q : ℤ) = x^t+1 := by simp [Q,x]
  have jn : jacobiSym (-1) Q = 1 := by
    rw [jacobiSym.mod_right (-1) hqo]
    change jacobiSym (-1) (Q % 4) = 1
    rw [hq,jacobiSym.one_right]
  have j3 : jacobiSym 3 B = 1 := by
    rw [jacobiSym.mod_right 3 hbo]
    change jacobiSym 3 (B % 12) = 1
    rw [hb]
    norm_num
  have hp : 3*(2:ℤ)^(h*(2*t*u+t+1))+1 ≡ -1*(B:ℤ) [ZMOD (Q:ℤ)] := by
    have hm : x^t ≡ -1 [ZMOD (Q:ℤ)] := by
      rw [Int.modEq_iff_dvd,hQ]
      exact ⟨-1,by ring⟩
    have he := (((hm.pow (2*u+1)).mul_right x).mul_left 3).add_right 1
    rw [show (-1:ℤ)^(2*u+1) = -1 by rw [pow_succ,pow_mul]; norm_num] at he
    rw [show 2*t*u+t+1 = t*(2*u+1)+1 by ring, pow_mul,
      show -1*(B:ℤ) = 3*(-1*x)+1 by rw [hB]; ring]
    change 3*x^(t*(2*u+1)+1)+1 ≡ _ [ZMOD (Q:ℤ)]
    rw [pow_succ, pow_mul]
    exact he
  have hm : (3:ℤ)^t*(Q:ℤ) ≡ 3^t+1 [ZMOD (B:ℤ)] := by
    have h3x : 3*x ≡ 1 [ZMOD (B:ℤ)] := by
      rw [Int.modEq_iff_dvd,hB]
      exact ⟨-1,by ring⟩
    have he := (h3x.pow t).add_left ((3:ℤ)^t)
    rw [one_pow] at he
    rw [hQ,mul_add,mul_one,add_comm,← mul_pow]
    exact he
  calc
    _ = jacobiSym (-1*(B:ℤ)) Q := by apply jacobiSym.mod_left'; exact hp
    _ = jacobiSym (B:ℤ) Q := by rw [jacobiSym.mul_left,jn,one_mul]
    _ = jacobiSym (Q:ℤ) B := jacobiSym.quadratic_reciprocity_one_mod_four' hbo hq
    _ = jacobiSym ((3:ℤ)^t*(Q:ℤ)) B := by
      rw [jacobiSym.mul_left,jacobiSym.pow_left,j3,one_pow,one_mul]
    _ = jacobiSym ((3:ℤ)^t+1) B := by apply jacobiSym.mod_left'; exact hm

/-- Two fixed congruences for the small Jacobi numerator. -/
lemma jac_bad (h t u : ℕ) (ht : t=2 ∨ t=3) (hd : t ∣ h) (h4 : 4 ≤ h)
    (h2 : t=2 → 4 ∣ h) :
    jacobiSym (3*(2:ℤ)^(h*(2*t*u+t+1))+1) ((2^h)^t+1) = -1 := by
  rw [jac_test h t u (by omega) h4]
  have hx : 16 ∣ (2:ℕ)^h := pow_dvd_pow 2 h4
  have hx' : 0 < (2:ℕ)^h := by positivity
  have hb : Odd (3*2^h-1 : ℕ) := by rw [Nat.odd_iff]; omega
  rcases ht with rfl | rfl
  · obtain ⟨r,hr⟩ := h2 rfl
    have he := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow r
    rw [← pow_mul,← hr,one_pow] at he
    have h5 : (2:ℕ)^h % 5 = 1 := he
    have h40 : (3*2^h-1 : ℕ) % 40 = 7 := by omega
    change jacobiSym 10 (3*2^h-1) = -1
    rw [jacobiSym.mod_right 10 hb]
    change jacobiSym 10 ((3*2^h-1) % 40) = -1
    rw [h40]
    norm_num
  · obtain ⟨r,hr⟩ := hd
    have he := (show (2:ℕ)^3 ≡ 1 [MOD 7] by decide).pow r
    rw [← pow_mul,← hr,one_pow] at he
    have h7 : (2:ℕ)^h % 7 = 1 := he
    have h112 : (3*2^h-1 : ℕ) % 112 = 79 := by omega
    change jacobiSym 28 (3*2^h-1) = -1
    rw [jacobiSym.mod_right 28 hb]
    change jacobiSym 28 ((3*2^h-1) % 112) = -1
    rw [h112]
    norm_num

/-- A fixed Jacobi test rules out an entire class of exponents,
up to finitely many exceptions. -/
lemma exclude_class (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (h t : ℕ)
    (ht : 0 < t) (h4 : 4 ≤ h)
    (hj : ∀ u : ℕ, jacobiSym (3*(2:ℤ)^(h*(2*t*u+t+1))+1) ((2^h)^t+1) = -1) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → ∀ u : ℕ, k ≠ h*(2*t*u+t+1) := by
  have he := (pow_eight h (by omega)).trans (dvd_pow_self _ ht.ne')
  have ho : Odd ((2^h)^t+1 : ℕ) := by rw [Nat.odd_iff]; omega
  have hl : 1 < (2^h)^t+1 := by
    have : 0 < ((2:ℕ)^h)^t := by positivity
    omega
  filter_upwards [test H _ ho hl] with k hk hp u heq
  apply hk hp
  rw [heq]
  exact hj u

lemma bad (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (h t : ℕ)
    (ht : t=2 ∨ t=3) (hd : t ∣ h) (h4 : 4 ≤ h) (h2 : t=2 → 4 ∣ h) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → ∀ u : ℕ, k ≠ h*(2*t*u+t+1) :=
  exclude_class H h t (by omega) h4 (fun u => jac_bad h t u ht hd h4 h2)

/-- The five possible residues of 2^h modulo 4·244 at multiples of 12. -/
lemma cycle5 (r : ℕ) :
    let x := (2:ℕ)^(12*(r+1)) % 976
    x = 192 ∨ x = 752 ∨ x = 912 ∨ x = 400 ∨ x = 672 := by
  induction r with
  | zero => decide
  | succ r ih =>
    dsimp only at ih ⊢
    rw [show 12*(r.succ+1) = 12*(r+1)+12 by omega,pow_add,Nat.mul_mod]
    rcases ih with H|H|H|H|H <;> rw [H] <;> decide

lemma bad5 (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (h : ℕ) (hd : 12 ∣ h) (hh : 0 < h) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → ∀ u : ℕ, k ≠ h*(10*u+6) := by
  have h4 : 4 ≤ h := by omega
  have htest := exclude_class H h 5 (by decide) h4
  have hsign : jacobiSym 244 (3*2^h-1) = -1 := by
    have he := pow_eight h (by omega)
    have hp : 0 < (2:ℕ)^h := by positivity
    have hb : Odd (3*2^h-1 : ℕ) := by rw [Nat.odd_iff]; omega
    rw [jacobiSym.mod_right 244 hb]
    change jacobiSym 244 ((3*2^h-1) % 976) = -1
    obtain ⟨s,rfl⟩ := hd
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have hr := cycle5 r
    dsimp only at hr
    have hx : (3*2^(12*(r+1))-1:ℕ) % 976 = 575 ∨ (3*2^(12*(r+1))-1:ℕ) % 976 = 303 ∨
        (3*2^(12*(r+1))-1:ℕ) % 976 = 783 ∨ (3*2^(12*(r+1))-1:ℕ) % 976 = 223 ∨
        (3*2^(12*(r+1))-1:ℕ) % 976 = 63 := by omega
    rcases hx with e|e|e|e|e <;> rw [e] <;> norm_num
  have hbad := htest (fun u => by rw [jac_test h 5 u (by decide) h4]; exact hsign)
  filter_upwards [hbad] with k hk hp u
  rw [show 10*u+6 = 2*5*u+5+1 by omega]
  exact hk hp u

/-- The four forbidden progressions lift divisibility by 12r to
divisibility by 72r. The threshold may depend on the fixed exponent a. -/
theorem six (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 6^a ∣ k := by
  have lift_all (n : ℕ) : ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 12*6^n ∣ k := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using base12 H
    | succ n ih =>
      let r := 6^n
      have hr : 0 < r := by dsimp [r]; positivity
      filter_upwards [ih,
        bad H (4*r) 2 (Or.inl rfl) (by omega) (by omega) (by omega),
        bad H (12*r) 2 (Or.inl rfl) (by omega) (by omega) (by omega),
        bad H (6*r) 3 (Or.inr rfl) (by omega) (by omega) (by omega),
        bad H (12*r) 3 (Or.inr rfl) (by omega) (by omega) (by omega)]
        with k hk h1 h2 h3 h4 hp
      obtain ⟨z,hz⟩ := hk hp
      have he : 2 ∣ z := by
        by_contra ho
        rcases (show z = 4*(z/4)+1 ∨ z = 4*(z/4)+3 by omega) with hv | hv
        · apply h1 hp (3*(z/4))
          exact hz.trans ((congrArg (fun t => 12*r*t) hv).trans (by ring))
        · apply h2 hp (z/4)
          exact hz.trans ((congrArg (fun t => 12*r*t) hv).trans (by ring))
      obtain ⟨y,hy⟩ := he
      have hky : k = 24*r*y := by rw [hz,hy]; dsimp [r]; ring
      have hd : 3 ∣ y := by
        by_contra ho
        rcases (show y = 3*(y/3)+1 ∨ y = 3*(y/3)+2 by omega) with hv | hv
        · apply h3 hp (2*(y/3))
          exact hky.trans ((congrArg (fun t => 24*r*t) hv).trans (by ring))
        · apply h4 hp (y/3)
          exact hky.trans ((congrArg (fun t => 24*r*t) hv).trans (by ring))
      obtain ⟨x,hx⟩ := hd
      refine ⟨x,?_⟩
      rw [hky,hx,pow_succ]
      dsimp [r]
      ring
  filter_upwards [lift_all a] with k hk hp
  exact (dvd_mul_left (6^a) 12).trans (hk hp)

/-- Once 288 and 5^a divide k, write k = 288 * 5^a * v.
The four nonzero residues of v modulo 5 give forbidden progressions
with multipliers 4, 3, 2 and 1, respectively. -/
theorem thirty (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 30^a ∣ k := by
  have five (b : ℕ) : ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 5^b ∣ k := by
    induction b with
    | zero =>
      filter_upwards with k _
      simp
    | succ b ih =>
      have forbid (r : ℕ) (hr : 0 < r) := bad5 H (12*5^b*r)
        (by rw [mul_assoc]; exact dvd_mul_right _ _) (by positivity)
      filter_upwards [ih, six H 5, forbid 1 (by decide), forbid 2 (by decide),
        forbid 3 (by decide), forbid 4 (by decide)] with k h5 h6 h1 h2 h3 h4 hp
      have hd : 288 ∣ k := (by decide : 288 ∣ (6:ℕ)^5).trans (h6 hp)
      have hc := (by decide : Nat.Coprime 288 5).pow_right b
      obtain ⟨v,hv⟩ := hc.mul_dvd_of_dvd_of_dvd hd (h5 hp)
      have hv5 : 5 ∣ v := by
        by_contra hn
        have hw : ∃ w : ℕ, v = 5*w+1 ∨ v = 5*w+2 ∨ v = 5*w+3 ∨ v = 5*w+4 :=
          ⟨v/5,by omega⟩
        obtain ⟨w,hw⟩ := hw
        rcases hw with he | he | he | he
        · exact h4 hp (3*w) (by rw [hv,he]; ring)
        · exact h3 hp (4*w+1) (by rw [hv,he]; ring)
        · exact h2 hp (6*w+3) (by rw [hv,he]; ring)
        · exact h1 hp (12*w+9) (by rw [hv,he]; ring)
      obtain ⟨t,ht⟩ := hv5
      exact ⟨288*t,by rw [hv,ht,pow_succ]; ring⟩
  filter_upwards [six H a,five a] with k h6 h5 hp
  have hc := ((by decide : Nat.Coprime 6 5).pow_left a).pow_right a
  rw [show (30:ℕ) = 6*5 by decide,mul_pow]
  exact hc.mul_dvd_of_dvd_of_dvd (h6 hp) (h5 hp)

set_option maxHeartbeats 1200000 in
/-- The six starting exponents and the progression used for all
further lifts have the same negative Jacobi sign. The denominator
is reduced modulo 4·2188 before evaluating each of the seven tests. -/
lemma sign7 (h : ℕ) (h4 : 4 ≤ h)
    (he : h % 546 = 252 ∨ h = 6 ∨ h = 54 ∨ h = 270 ∨ h = 486 ∨ h = 30 ∨ h = 36) :
    jacobiSym 2188 (3*2^h-1) = -1 := by
  have hx : 16 ∣ (2:ℕ)^h := pow_dvd_pow 2 h4
  have hp : 0 < (2:ℕ)^h := by positivity
  have hb : Odd (3*2^h-1 : ℕ) := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right 2188 hb]
  change jacobiSym 2188 ((3*2^h-1) % 8752) = -1
  rcases he with he | rfl | rfl | rfl | rfl | rfl | rfl
  · have period (u : ℕ) : (2:ℕ)^(546*u+252) % 8752 = 4816 := by
      induction u with
      | zero => decide +kernel
      | succ u ih =>
        rw [show 546*u.succ+252 = (546*u+252)+546 by omega, pow_add, Nat.mul_mod, ih]
        decide +kernel
    have hr : (2:ℕ)^h % 8752 = 4816 := by
      rw [show h = 546*(h/546)+252 by omega]
      exact period _
    rw [show (3*2^h-1 : ℕ) % 8752 = 5695 by omega]
    norm_num
  · rw [show (3*2^6-1 : ℕ) % 8752 = 191 by decide +kernel]
    norm_num
  · rw [show (3*2^54-1 : ℕ) % 8752 = 7967 by decide +kernel]
    norm_num
  · rw [show (3*2^270-1 : ℕ) % 8752 = 2255 by decide +kernel]
    norm_num
  · rw [show (3*2^486-1 : ℕ) % 8752 = 7439 by decide +kernel]
    norm_num
  · rw [show (3*2^30-1 : ℕ) % 8752 = 8111 by decide +kernel]
    norm_num
  · rw [show (3*2^36-1 : ℕ) % 8752 = 2799 by decide +kernel]
    norm_num

/-- At multiplier seven the final test is periodic in h modulo 546
after the initial powers of two. -/
lemma bad7 (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (h : ℕ)
    (he : h % 546 = 252 ∨ h = 6 ∨ h = 54 ∨ h = 270 ∨ h = 486 ∨ h = 30 ∨ h = 36) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → ∀ u : ℕ, k ≠ h*(14*u+8) := by
  have h4 : 4 ≤ h := by omega
  have ht := exclude_class H h 7 (by decide) h4 (fun u => by
    rw [jac_test h 7 u (by decide) h4]
    exact sign7 h h4 he)
  filter_upwards [ht] with k hk hp u
  rw [show 14*u+8 = 2*7*u+7+1 by omega]
  exact hk hp u

lemma seven_cases (v : ℕ) (hv : ¬7 ∣ v) :
    ∃ w : ℕ, v = 7*w+1 ∨ v = 7*w+2 ∨ v = 7*w+3 ∨
      v = 7*w+4 ∨ v = 7*w+5 ∨ v = 7*w+6 :=
  ⟨v/7,by omega⟩

/-- All six nonzero residues of k/9720 give forbidden classes. -/
lemma seven_start (H : OMA.R_oeis_a392732_R2_H1_R1.H1) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 7 ∣ k := by
  filter_upwards [thirty H 5,bad7 H 270 (by decide),bad7 H 36 (by decide),
    bad7 H 54 (by decide),bad7 H 30 (by decide),bad7 H 6 (by decide),bad7 H 486 (by decide)]
    with k hk h1 h2 h3 h4 h5 h6 hp
  obtain ⟨v,hv⟩ := (show 9720 ∣ k from (by decide : 9720 ∣ (30:ℕ)^5).trans (hk hp))
  have hd : 7 ∣ v := by
    by_contra hn
    obtain ⟨w,hw⟩ := seven_cases v hn
    rcases hw with he | he | he | he | he | he
    · exact h1 hp (18*w+2) (by omega)
    · exact h2 hp (135*w+38) (by omega)
    · exact h3 hp (90*w+38) (by omega)
    · exact h4 hp (162*w+92) (by omega)
    · exact h5 hp (810*w+578) (by omega)
    · exact h6 hp (10*w+8) (by omega)
  exact hd.trans (by rw [hv]; exact dvd_mul_left _ _)

/-- The multipliers 27, 40, 144, 2250, 625 and 1 are 1 modulo 13.
All preserve the test residue of h, but they visit all units modulo 7. -/
lemma seven_lift (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (h : ℕ) (hh : h % 546 = 252) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 540000*h ∣ k → 7*(540000*h) ∣ k := by
  filter_upwards [bad7 H (27*h) (Or.inl (by omega)),bad7 H (40*h) (Or.inl (by omega)),
    bad7 H (144*h) (Or.inl (by omega)),bad7 H (2250*h) (Or.inl (by omega)),
    bad7 H (625*h) (Or.inl (by omega)),bad7 H h (Or.inl hh)]
    with k h1 h2 h3 h4 h5 h6 hp hk
  obtain ⟨v,hv⟩ := hk
  have hd : 7 ∣ v := by
    by_contra hn
    obtain ⟨w,hw⟩ := seven_cases v hn
    rcases hw with he | he | he | he | he | he
    · exact h1 hp (10000*w+1428) (by rw [hv,he]; ring)
    · exact h2 hp (6750*w+1928) (by rw [hv,he]; ring)
    · exact h3 hp (1875*w+803) (by rw [hv,he]; ring)
    · exact h4 hp (120*w+68) (by rw [hv,he]; ring)
    · exact h5 hp (432*w+308) (by rw [hv,he]; ring)
    · exact h6 hp (270000*w+231428) (by rw [hv,he]; ring)
  obtain ⟨z,hz⟩ := hd
  exact ⟨z,by rw [hv,hz]; ring⟩

/-- Multiplication by 14 preserves the residue 252 modulo 546 and
introduces one more factor of 7. Powers of 30 supply all the other
factors required by the lifting test. -/
theorem two_ten (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 210^a ∣ k := by
  have hr (b : ℕ) : (252*14^b : ℕ) % 546 = 252 := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ,← mul_assoc,Nat.mul_mod,ih]
  have seven (b : ℕ) : ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 7^(b+1) ∣ k := by
    induction b with
    | zero => simpa only [zero_add,pow_one] using seven_start H
    | succ b ih =>
      have he : (540000*(252*14^b) : ℕ) = (2^b*(540000*36))*7^(b+1) := by
        rw [show (14:ℕ) = 2*7 by decide,mul_pow,pow_succ]
        ring
      have hd : 2^b*(540000*36) ∣ (30:ℕ)^(b+10) := by
        rw [pow_add]
        exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : (2:ℕ) ∣ 30) b) (by decide)
      have hc := ((by decide : Nat.Coprime 30 7).pow_left (b+10)).pow_right (b+1)
      filter_upwards [ih,thirty H (b+10),seven_lift H (252*14^b) (hr b)]
        with k hk h30 hl hp
      have hm : 540000*(252*14^b) ∣ k := by
        rw [he]
        exact (Nat.mul_dvd_mul hd (dvd_refl (7^(b+1)))).trans
          (hc.mul_dvd_of_dvd_of_dvd (h30 hp) (hk hp))
      have hv := hl hp hm
      rw [he,mul_left_comm] at hv
      rw [pow_succ']
      exact (dvd_mul_left _ _).trans hv
  filter_upwards [thirty H a,seven a] with k h30 h7 hp
  have hc := ((by decide : Nat.Coprime 30 7).pow_left a).pow_right a
  rw [show (210:ℕ) = 30*7 by decide,mul_pow]
  exact hc.mul_dvd_of_dvd_of_dvd (h30 hp) ((pow_dvd_pow 7 (Nat.le_succ a)).trans (h7 hp))

set_option maxHeartbeats 2400000 in
/-- The ten starting classes have the same negative Jacobi sign
as every positive multiple of 660. Reduction of the denominator
modulo 4·177148 leaves a single value for the latter family. -/
lemma sign11 (h : ℕ) (h4 : 4 ≤ h)
    (he : 660 ∣ h ∨ h = 12 ∨ h = 24 ∨ h = 245 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨
      h = 40 ∨ h = 8 ∨ h = 9 ∨ h = 10) :
    jacobiSym 177148 (3*2^h-1) = -1 := by
  have hx : 16 ∣ (2:ℕ)^h := pow_dvd_pow 2 h4
  have hp : 0 < (2:ℕ)^h := by positivity
  have hb : Odd (3*2^h-1 : ℕ) := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right 177148 hb]
  change jacobiSym 177148 ((3*2^h-1) % 708592) = -1
  rcases he with he | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have period (u : ℕ) : (2:ℕ)^(660*u+660) % 708592 = 44288 := by
      induction u with
      | zero => decide +kernel
      | succ u ih =>
        rw [show 660*u.succ+660 = (660*u+660)+660 by omega, pow_add, Nat.mul_mod, ih]
        decide +kernel
    have hr : (2:ℕ)^h % 708592 = 44288 := by
      rw [show h = 660*(h/660-1)+660 by omega]
      exact period _
    rw [show (3*2^h-1 : ℕ) % 708592 = 132863 by omega]
    norm_num
  · rw [show (3*2^12-1 : ℕ) % 708592 = 12287 by decide +kernel]
    norm_num
  · rw [show (3*2^24-1 : ℕ) % 708592 = 21615 by decide +kernel]
    norm_num
  · rw [show (3*2^245-1 : ℕ) % 708592 = 517935 by decide +kernel]
    norm_num
  · rw [show (3*2^4-1 : ℕ) % 708592 = 47 by decide +kernel]
    norm_num
  · rw [show (3*2^5-1 : ℕ) % 708592 = 95 by decide +kernel]
    norm_num
  · rw [show (3*2^6-1 : ℕ) % 708592 = 191 by decide +kernel]
    norm_num
  · rw [show (3*2^40-1 : ℕ) % 708592 = 150767 by decide +kernel]
    norm_num
  · rw [show (3*2^8-1 : ℕ) % 708592 = 767 by decide +kernel]
    norm_num
  · rw [show (3*2^9-1 : ℕ) % 708592 = 1535 by decide +kernel]
    norm_num
  · rw [show (3*2^10-1 : ℕ) % 708592 = 3071 by decide +kernel]
    norm_num

/-- The same ten multipliers work both at the start and at every
higher power of 11. At later stages all exponents h are multiples of
660, so the final Jacobi calculation has just one case. -/
lemma eleven_lift (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (B : ℕ)
    (hb : B=1 ∨ 660 ∣ B) (h0 : 0 < B) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 35280*B ∣ k → 11*(35280*B) ∣ k := by
  have forbid (d : ℕ)
      (hd : d=12 ∨ d=24 ∨ d=245 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=40 ∨ d=8 ∨ d=9 ∨ d=10) :
      ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → ∀ u : ℕ, k ≠ d*B*(22*u+12) := by
    have h4 : 4 ≤ d*B := Nat.mul_le_mul (by omega : 4 ≤ d) (show 1 ≤ B by omega)
    have hj : jacobiSym 177148 (3*2^(d*B)-1) = -1 := by
      apply sign11 _ h4
      rcases hb with rfl | h
      · exact Or.inr (by rwa [mul_one])
      · exact Or.inl (h.trans (dvd_mul_left _ _))
    have ht := exclude_class H (d*B) 11 (by decide) h4 (fun u => by
      rw [jac_test _ 11 u (by decide) h4]
      exact hj)
    filter_upwards [ht] with k hk hp u
    rw [show 22*u+12 = 2*11*u+11+1 by omega]
    exact hk hp u
  filter_upwards [forbid 245 (by decide),
    forbid 6 (by decide),
    forbid 9 (by decide),
    forbid 12 (by decide),
    forbid 4 (by decide),
    forbid 40 (by decide),
    forbid 10 (by decide),
    forbid 24 (by decide),
    forbid 5 (by decide),
    forbid 8 (by decide)]
    with k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hp hk
  obtain ⟨v,hv⟩ := hk
  have hd : 11 ∣ v := by
    by_contra hn
    obtain ⟨w,hw⟩ : ∃ w : ℕ, v=11*w+1 ∨ v=11*w+2 ∨ v=11*w+3 ∨ v=11*w+4 ∨ v=11*w+5 ∨ v=11*w+6 ∨ v=11*w+7 ∨ v=11*w+8 ∨ v=11*w+9 ∨ v=11*w+10 :=
      ⟨v/11,by omega⟩
    rcases hw with he | he | he | he | he | he | he | he | he | he
    · exact h1 hp (72*w+6) (by rw [hv,he]; ring)
    · exact h2 hp (2940*w+534) (by rw [hv,he]; ring)
    · exact h3 hp (1960*w+534) (by rw [hv,he]; ring)
    · exact h4 hp (1470*w+534) (by rw [hv,he]; ring)
    · exact h5 hp (4410*w+2004) (by rw [hv,he]; ring)
    · exact h6 hp (441*w+240) (by rw [hv,he]; ring)
    · exact h7 hp (1764*w+1122) (by rw [hv,he]; ring)
    · exact h8 hp (735*w+534) (by rw [hv,he]; ring)
    · exact h9 hp (3528*w+2886) (by rw [hv,he]; ring)
    · exact h10 hp (2205*w+2004) (by rw [hv,he]; ring)
  obtain ⟨z,hz⟩ := hd
  exact ⟨z,by rw [hv,hz]; ring⟩

/-- All five prime factors of 2310 are now forced to every fixed depth. -/
theorem primorial_dvd (H : OMA.R_oeis_a392732_R2_H1_R1.H1) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 2310^a ∣ k := by
  have eleven (b : ℕ) : ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → 11^(b+1) ∣ k := by
    induction b with
    | zero =>
      filter_upwards [two_ten H 6,eleven_lift H 1 (Or.inl rfl) (by decide)] with k ht hl hp
      have hh := hl hp ((by decide : 35280*1 ∣ (210:ℕ)^6).trans (ht hp))
      exact (by decide : (11:ℕ)^(0+1) ∣ 11*(35280*1)).trans hh
    | succ b ih =>
      have he : 35280*(660*11^b) = (35280*60:ℕ)*11^(b+1) := by rw [pow_succ]; ring
      have hc := ((by decide : Nat.Coprime 210 11).pow_left 6).pow_right (b+1)
      filter_upwards [ih,two_ten H 6,eleven_lift H (660*11^b) (Or.inr (dvd_mul_right _ _))
        (by positivity)] with k hk ht hl hp
      have hm : 35280*(660*11^b) ∣ k := by
        rw [he]
        exact (Nat.mul_dvd_mul (by decide : 35280*60 ∣ (210:ℕ)^6) (dvd_refl _)).trans
          (hc.mul_dvd_of_dvd_of_dvd (ht hp) (hk hp))
      have hv := hl hp hm
      rw [he,mul_left_comm] at hv
      rw [pow_succ']
      exact (dvd_mul_left _ _).trans hv
  filter_upwards [two_ten H a,eleven a] with k h210 h11 hp
  have hc := ((by decide : Nat.Coprime 210 11).pow_left a).pow_right a
  rw [show (2310:ℕ) = 210*11 by decide,mul_pow]
  exact hc.mul_dvd_of_dvd_of_dvd (h210 hp) ((pow_dvd_pow 11 (Nat.le_succ a)).trans (h11 hp))

/-- Reduce the Proth number modulo a fixed odd prime. -/
lemma reduce_pow {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (k : ℕ) :
    ((3*2^k+1:ℕ) : ZMod q) = 3*2^(k % (q-1))+1 := by
  have hp := (Fact.out : q.Prime)
  have hn := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr hq
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hn
  have he : (2:ZMod q)^k = 2^(k % (q-1)) := by
    conv => lhs; rw [← Nat.mod_add_div k (q-1),pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one h2,one_pow,mul_one]
  push_cast
  rw [he]

/-- Every remaining forbidden class is necessary by reciprocity. -/
theorem forbidden (H : OMA.R_oeis_a392732_R2_H1_R1.H1) : H3 := by
  intro q hq hq2 r _ hns
  let : Fact q.Prime := ⟨hq⟩
  have hc : 1 < |(q:ℤ)| := by rw [Int.abs_natCast]; exact_mod_cast hq.one_lt
  filter_upwards [force_square H (q:ℤ) hc,eventually_ge_atTop 3] with k hh hk hr hp
  let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
  have h8 := pow_eight k hk
  have hp4 : (3*2^k+1)%4 = 1 := by omega
  have hs := hh _ 3 hp (by decide) (by decide) (by decide) rfl
  push_cast at hs
  have he := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2).mp hs
  rw [reduce_pow hq2,hr] at he
  exact hns he

/-- Primes q with predecessor dividing a power of 2310 require no
residual tests. The only possible exponent class gives 4. -/
lemma smooth {q : ℕ} (r : Fin (q-1)) (h : ∀ a : ℕ, Nat.gcd (2310^a) (q-1) ∣ r.val)
    (a : ℕ) (hd : q-1 ∣ 2310^a) : IsSquare (3*2^r.val+1 : ZMod q) := by
  have he := h a
  rw [Nat.gcd_eq_right hd] at he
  have hr : r.val = 0 := by
    by_contra hn
    exact r.isLt.not_ge (Nat.le_of_dvd (by omega) he)
  rw [hr,pow_zero]
  exact ⟨2,by ring⟩

theorem necessary (H : OMA.R_oeis_a392732_R2_H1_R1.H1) : H1 ∧ H2 ∧ H3 :=
  ⟨fermat H,primorial_dvd H,forbidden H⟩

/-- At each fixed q there are only finitely many exponent classes.
An incompatible class is eliminated by one fixed depth. -/
lemma local_square (hb : H2) (hc : H3) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → IsSquare ((3*2^k+1:ℕ) : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have hall : ∀ᶠ k : ℕ in atTop, ∀ r : Fin (q-1),
      k % (q-1) = r.val → (3*2^k+1).Prime → IsSquare (3*2^r.val+1 : ZMod q) := by
    apply eventually_all.mpr
    intro r
    by_cases h : ∀ a : ℕ, Nat.gcd (2310^a) (q-1) ∣ r.val
    · by_cases hs : IsSquare (3*2^r.val+1 : ZMod q)
      · exact Eventually.of_forall fun _ _ _ => hs
      filter_upwards [hc q hq hq2 r h hs] with k hk he hp
      exact (hk he hp).elim
    push Not at h
    obtain ⟨a,ha⟩ := h
    filter_upwards [hb a] with k hk he hp
    exfalso
    apply ha
    rw [← he,Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans (hk hp))
      ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
  filter_upwards [hall] with k hk hp
  have hpq := hq.two_le
  rw [reduce_pow hq2]
  exact hk ⟨k % (q-1),Nat.mod_lt _ (by omega)⟩ rfl hp

/-- Transfer the local tests back to any fixed base, first for natural
numbers by multiplication and then for either sign. -/
lemma natural_square (hb : H2) (hc : H3) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → IsSquare (d : ZMod (3*2^k+1)) := by
  induction d using Nat.recOnMul with
  | zero => exact Eventually.of_forall fun _ _ => by rw [Nat.cast_zero]; exact IsSquare.zero
  | one => exact Eventually.of_forall fun _ _ => by rw [Nat.cast_one]; exact IsSquare.one
  | mul a b ha hb' =>
    filter_upwards [ha,hb'] with k ha' hb'' hp
    rw [Nat.cast_mul]
    exact (ha' hp).mul (hb'' hp)
  | prime q hq =>
    let : Fact q.Prime := ⟨hq⟩
    by_cases h2 : q = 2
    · subst q
      filter_upwards [eventually_ge_atTop 3] with k hk hp
      let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
      have h8 := pow_eight k hk
      have hl : k < 2^k := Nat.lt_two_pow_self
      rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff (by omega : 3*2^k+1 ≠ 2)).mpr (Or.inl (by omega))
    filter_upwards [local_square hb hc q hq h2,eventually_ge_atTop 3] with k hh hk hp
    let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
    have h8 := pow_eight k hk
    have h4 : (3*2^k+1)%4 = 1 := by omega
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 h2).mpr (hh hp)

lemma signed_square (hb : H2) (hc : H3) (c : ℤ) :
    ∀ᶠ k : ℕ in atTop, (3*2^k+1).Prime → IsSquare (c : ZMod (3*2^k+1)) := by
  filter_upwards [natural_square hb hc c.natAbs,eventually_ge_atTop 3] with k hh hk hp
  let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
  have h8 := pow_eight k hk
  have hneg : IsSquare (-1 : ZMod (3*2^k+1)) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs : IsSquare ((|c|:ℤ) : ZMod (3*2^k+1)) := by
    rw [← Int.natCast_natAbs,Int.cast_natCast]
    exact hh hp
  rcases le_total 0 c with h | h
  · rwa [abs_of_nonneg h] at hs
  · rw [abs_of_nonpos h,Int.cast_neg] at hs
    simpa using hneg.mul hs

theorem main : H1 → H2 → H3 → OMA.R_oeis_a392732_R2_H1_R1.H1 := by
  intro ha hb hc c _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.and (signed_square hb hc c))
  refine ⟨2^(N+3),?_⟩
  intro k p j hk hp hj hu he ho
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hk
  have hl : k < 2^k := Nat.lt_two_pow_self
  interval_cases j
  · rw [one_mul] at he
    exact ((hN k (by omega)).1 (he ▸ hp)).elim
  · rw [← pow_succ'] at he
    exact ((hN (k+1) (by omega)).1 (he ▸ hp)).elim
  · subst p
    let : Fact (Nat.Prime (3*2^k+1)) := ⟨hp⟩
    exact (order_iff (p := 3*2^k+1) (j := 3) (k := k) (by omega)
      (by decide) (by omega) (orderOf_pos_iff.mp ho).isUnit.ne_zero).mpr
      ((hN k (by omega)).2 hp)

theorem equivalent : OMA.R_oeis_a392732_R2_H1_R1.H1 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary,fun ⟨ha,hb,hc⟩ => main ha hb hc⟩

end OMA.R_oeis_a392732_R2_H1_R1_H1_R1
