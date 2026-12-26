import OMAReductions.R_oeis_a351871_R1_H1_R1_H2_R3
import Mathlib

-- Step oeis-a351871.R1.H1.R1.H2.R3.H3: hypothesis H3 of reduction oeis-a351871.R1.H1.R1.H2.R3
-- Credit: @marchandb
-- H3 := ∀ r s : ℕ, Nat.Prime r → Nat.Prime s →     13*r ≤ 8*s → (11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧       ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨ Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7))) →     ∀ a b p : ℕ, Odd a → Odd b → 0 < p → st a b p=(a,b) →     ∀ i : ℕ, (st a b i).1=r*s → ∃ j < p, r*s < (st a b j).1

/-!
# OEIS A351871

Source: https://oeis.org/A351871
Credit: Sudharsan Rajendiran
Conjecture: Robert Gerbicz (Sep 2022)

Step oeis-a351871.R1.H1.R1.H2.R3.H3.
-/

namespace OMA.S_oeis_a351871

private def val (x y : ℕ) : ℕ :=
  Nat.gcd x y + (x+y) / Nat.gcd x y

set_option maxHeartbeats 4000000 in
private lemma advance (a b n : ℕ) :
    st a b (n+1) = ((st a b n).2, val (st a b n).1 (st a b n).2) := by
  simp only [st, val]

set_option maxHeartbeats 4000000 in
private lemma odd_factor {x d : ℕ} (hx : x % 2 = 1) (hd : d ∣ x) :
    d % 2 = 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_mod] at hx
  by_contra hn
  have hz : d % 2 = 0 := by omega
  simp [hz] at hx

set_option maxHeartbeats 4000000 in
private lemma val_spec {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    val x y % 2 = 1 ∧
    Nat.gcd x y * val x y = Nat.gcd x y * Nat.gcd x y + (x+y) := by
  let d := Nat.gcd x y
  have hd : d % 2 = 1 := odd_factor hx (Nat.gcd_dvd_left x y)
  have hdv : d ∣ x+y := by
    obtain ⟨i, hi⟩ : d ∣ x := Nat.gcd_dvd_left x y
    obtain ⟨j, hj⟩ : d ∣ y := Nat.gcd_dvd_right x y
    refine ⟨i+j, ?_⟩
    rw [Nat.mul_add, ← hi, ← hj]
  have he : d * ((x+y)/d) = x+y := Nat.mul_div_cancel' hdv
  have hq : (d * ((x+y)/d)) % 2 = (x+y) % 2 :=
    congrArg (fun n : ℕ => n % 2) he
  rw [Nat.mul_mod, hd, one_mul, Nat.mod_mod] at hq
  change (d + (x+y)/d) % 2 = 1 ∧ d * (d + (x+y)/d) = d*d + (x+y)
  constructor
  · omega
  · rw [mul_add, he]

private structure Jump (m x y z d : ℕ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  xle : x ≤ m
  odd : d % 2 = 1
  leftDvd : d ∣ x
  rightDvd : d ∣ y
  lt : d < z
  eqn : d*z = d*d + (x+y)

private structure Trail (m : ℕ) (C : ℕ → ℕ → Prop) : Prop where
  info : ∀ {x y : ℕ}, C x y → x % 2 = 1 ∧ x ≤ m
  forward : ∀ {x y : ℕ}, C x y → ∃ z d, C y z ∧ Jump m x y z d
  backward : ∀ {y z : ℕ}, C y z → ∃ x d, C x y ∧ Jump m x y z d

set_option maxHeartbeats 4000000 in
private lemma makeTrail {a b p m : ℕ}
    (ha : Odd a) (hb : Odd b) (hp : 0 < p) (hcycle : st a b p = (a,b))
    (hmax : ∀ j, j < p → (st a b j).1 ≤ m) :
    Trail m (fun x y => ∃ n, st a b n = (x,y)) := by
  have hodd : ∀ n, (st a b n).1 % 2 = 1 ∧ (st a b n).2 % 2 = 1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      simp only [st]
      constructor <;> omega
    | succ n ih =>
      rw [advance]
      exact ⟨ih.2, (val_spec ih.1 ih.2).1⟩
  have shift : ∀ n, st a b (p+n) = st a b n := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero, st] using hcycle
    | succ n ih =>
      rw [Nat.add_succ, advance, advance, ih]
  have hall : ∀ n, (st a b n).1 ≤ m := by
    suffices aux : ∀ k n : ℕ, n < k → (st a b n).1 ≤ m from
      fun n => aux (n+1) n (by omega)
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      by_cases h : n < p
      · exact hmax n h
      · have he : st a b n = st a b (n-p) := by
          calc
            st a b n = st a b (p+(n-p)) := by
              rw [Nat.add_sub_of_le (by omega : p ≤ n)]
            _ = st a b (n-p) := shift _
        rw [he]
        exact ih (n-p) (by omega)
  have spec : ∀ n, Jump m (st a b n).1 (st a b n).2
      (val (st a b n).1 (st a b n).2)
      (Nat.gcd (st a b n).1 (st a b n).2) := by
    intro n
    have hx := (hodd n).1
    have hy := (hodd n).2
    have he := (val_spec hx hy).2
    refine ⟨by omega, by omega, hall n,
      odd_factor hx (Nat.gcd_dvd_left _ _),
      Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, ?_, he⟩
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (Nat.gcd (st a b n).1 (st a b n).2) hn
    omega
  constructor
  · rintro x y ⟨n, hn⟩
    have ho := (hodd n).1
    have hl := hall n
    rw [hn] at ho hl
    exact ⟨ho, hl⟩
  · rintro x y ⟨n, hn⟩
    have hs := spec n
    rw [hn] at hs
    refine ⟨val x y, Nat.gcd x y, ⟨n+1, ?_⟩, hs⟩
    rw [advance, hn]
  · rintro y z ⟨n, hn⟩
    obtain ⟨j, hj⟩ : ∃ j, st a b (j+1) = (y,z) := by
      cases n with
      | zero =>
        refine ⟨p-1, ?_⟩
        rw [Nat.sub_add_cancel hp, hcycle]
        exact hn
      | succ n => exact ⟨n, hn⟩
    rw [advance] at hj
    obtain ⟨hy, hz⟩ := Prod.mk.inj hj
    subst y
    subst z
    exact ⟨_, _, ⟨j, rfl⟩, spec j⟩

/- A large divisor d would have to be very close to the output z.
   The interval for y then excludes every possible multiple of d. -/
set_option maxHeartbeats 4000000 in
private lemma cut {m x y z d : ℕ} (J : Jump m x y z d) (k l : ℕ)
    (hbig : m+y+k*k < k*z)
    (hlo : l*z ≤ y)
    (hhi : y+(l+1)*k ≤ (l+1)*z) : d < k := by
  by_contra! hd
  have hz : z < d+k := by
    by_contra! hn
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hn
    have hp : k*z+d*d ≤ d*z+k*k := by
      rw [hb, ha]
      nlinarith only [Nat.zero_le (a*b)]
    have he := J.eqn
    have hx := J.xle
    omega
  obtain ⟨b, hb⟩ := J.rightDvd
  have hbpos : 0 < b := by
    by_contra! hn
    have h0 : b = 0 := by omega
    rw [h0, mul_zero] at hb
    have := J.ypos
    omega
  have hl : l < b := by
    by_contra! hn
    have ha := Nat.mul_lt_mul_of_pos_right J.lt hbpos
    have hc := Nat.mul_le_mul_left z hn
    rw [mul_comm z l] at hc
    omega
  have ha : d*(l+1) ≤ y := by
    rw [hb]
    exact Nat.mul_le_mul_left d (show l+1 ≤ b from hl)
  have hbound : (l+1)*(d+k) ≤ (l+1)*z := by
    rw [mul_add, mul_comm (l+1) d]
    exact le_trans (Nat.add_le_add ha (le_refl _)) hhi
  exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left hz (Nat.succ_pos l))

set_option maxHeartbeats 4000000 in
private lemma factors {r s d : ℕ} (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hd : d ∣ r*s) : d = 1 ∨ d = r ∨ d = s ∨ d = r*s := by
  obtain ⟨u, hu⟩ := hd
  have hdiv : r ∣ d*u := ⟨s, hu.symm⟩
  rcases hr.dvd_mul.mp hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, mul_assoc] at hu
    have he := Nat.eq_of_mul_eq_mul_left hr.pos hu
    have hd' : k ∣ s := ⟨u, he⟩
    rcases (Nat.dvd_prime hs).mp hd' with h | h
    · right; left; simpa [h] using hk
    · right; right; right; simpa [h] using hk
  · rw [hk, mul_left_comm d r k] at hu
    have he := Nat.eq_of_mul_eq_mul_left hr.pos hu
    have hd' : d ∣ s := ⟨k, he⟩
    rcases (Nat.dvd_prime hs).mp hd' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

set_option maxHeartbeats 4000000 in
private lemma triple {k y : ℕ} (hy : y%2 = 1) (hd : k ∣ y)
    (hl : k < y) (hu : y < 5*k) : y = 3*k := by
  obtain ⟨b, rfl⟩ := hd
  have ho := odd_factor hy (show b ∣ k*b from ⟨k, mul_comm k b⟩)
  have h1 : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left k h
    omega
  have h5 : b < 5 := by
    by_contra! h
    have ht := Nat.mul_le_mul_left k h
    rw [mul_comm k 5] at ht
    omega
  have hb : b = 3 := by omega
  rw [hb, mul_comm]

set_option maxHeartbeats 4000000 in
private lemma span {m x y d : ℕ} (J : Jump m x m y d) (c : ℕ)
    (hm : m = d*c) : d+c < y ∧ y ≤ d+2*c := by
  have he := J.eqn
  have hx := J.xpos
  have hx' := J.xle
  have ho := J.odd
  have hp : 0 < d := by omega
  constructor
  · by_contra! h
    nlinarith only [he, hx, hm, Nat.mul_le_mul_left d h]
  · by_contra! h
    nlinarith only [he, hx', hm, Nat.mul_lt_mul_of_pos_left h hp]

set_option maxHeartbeats 4000000 in
private lemma splitMax {r s : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hrs : r < s) (hsr : s < 2*r) {y : ℕ} (H : C (r*s) y) :
    ∃ x, C x (r*s) ∧ (x+r*s = 2*(r*r) ∨ x+s*s = 2*(r*s)) := by
  obtain ⟨x, d, Hx, J⟩ := T.backward H
  obtain ⟨z, e, Hz, K⟩ := T.forward H
  have hy := (T.info Hz).1
  have hyl := (T.info Hz).2
  obtain ⟨u, f, Hu, _⟩ := T.forward Hz
  have hzl := (T.info Hu).2
  have he := J.eqn
  have hx := J.xpos
  have hd : d = r ∨ d = s := by
    rcases factors hr hs J.rightDvd with h | h | h | h
    · rw [h] at he
      omega
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at he
      have := Nat.mul_le_mul_left (r*s) hyl
      omega
  have hlim : s < y ∧ y < 3*s ∧ y < 5*r := by
    rcases hd with h | h
    · have hl := span J s (by rw [h])
      omega
    · have hl := span J r (by rw [h, mul_comm])
      omega
  have hdiv : r ∣ y ∨ s ∣ y := by
    have hk := K.eqn
    rcases factors hr hs K.leftDvd with h | h | h | h
    · rw [h] at hk
      omega
    · left
      rw [← h]
      exact K.rightDvd
    · right
      rw [← h]
      exact K.rightDvd
    · left
      have hv : r ∣ e := ⟨s, h⟩
      exact dvd_trans hv K.rightDvd
  have hy3 : y = 3*r := by
    rcases hdiv with h | h
    · exact triple hy h (by omega) hlim.2.2
    · have := triple hy h hlim.1 (by omega)
      omega
  refine ⟨x, Hx, ?_⟩
  rw [hy3] at he
  rcases hd with h | h
  · left
    rw [h] at he
    nlinarith only [he]
  · right
    rw [h] at he
    nlinarith only [he]

set_option maxHeartbeats 4000000 in
private lemma no_three {r : ℕ} (hr : Nat.Prime r) (hl : 19 ≤ r) :
    ¬ 3 ∣ r := by
  intro h
  rcases (Nat.dvd_prime hr).mp h with h | h <;> omega

set_option maxHeartbeats 4000000 in
private lemma square_three {r : ℕ} (hr : Nat.Prime r) (hl : 19 ≤ r) :
    (r*r)%3 = 1 := by
  have hn := no_three hr hl
  have hm : r%3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  rw [Nat.mul_mod]
  rcases (show r%3 = 1 ∨ r%3 = 2 by omega) with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
private lemma caseB {r s x w : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hrl : 19 ≤ r) (hsl : 19 ≤ s) (hm : 580 ≤ r*s)
    (hlo : 13*(r*s) ≤ 8*(s*s)) (hhi : 45*(s*s) < 74*(r*s))
    (hx : x+s*s = 2*(r*s)) (hw : w+x+1 = r*s) (H : C w x) : False := by
  obtain ⟨v, e, _, J⟩ := T.backward H
  have he : e < 5 := cut J 5 1 (by omega) (by omega) (by omega)
  have ho := J.odd
  have hv := J.xpos
  have hj := J.eqn
  have he3 : e = 3 := by
    by_contra hn
    have he1 : e = 1 := by omega
    rw [he1] at hj
    omega
  have hd := J.rightDvd
  rw [he3] at hd
  have hsq := square_three hs hsl
  have hdiv : 3 ∣ r*s := by omega
  exact ((Nat.prime_three.dvd_mul).mp hdiv).elim
    (no_three hr hrl) (no_three hs hsl)

set_option maxHeartbeats 4000000 in
private lemma caseFive {r s v w : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hrl : 19 ≤ r)
    (_hm : 580 ≤ r*s) (hlo : 13*(r*r) ≤ 8*(r*s))
    (hhi : 45*(r*s)+167 < 74*(r*r))
    (hw : w+2*(r*r)+1 = 2*(r*s))
    (hv : v+7*(r*s)+24 = 12*(r*r)) (H : C v w) : False := by
  obtain ⟨u, g, Hu, J⟩ := T.backward H
  have hg : g < 3 := cut J 3 0 (by omega) (by omega) (by omega)
  have ho := J.odd
  have hg1 : g = 1 := by omega
  have hj := J.eqn
  rw [hg1] at hj
  have hu : u+14*(r*r) = 9*(r*s)+22 := by omega
  obtain ⟨t, d, _, K⟩ := T.backward Hu
  have hd : d < 5 := cut K 5 1 (by omega) (by omega) (by omega)
  have hodd := K.odd
  have hk := K.eqn
  have ht := K.xpos
  have hd3 : d = 3 := by
    by_contra hn
    have hd1 : d = 1 := by omega
    rw [hd1] at hk
    omega
  have hdv := K.rightDvd
  rw [hd3] at hdv
  have hsq := square_three hr hrl
  omega

set_option maxHeartbeats 4000000 in
private lemma twice_bound (d r : ℕ) : d*(2*r) ≤ d*d+r*r := by
  rcases le_total d r with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk]
    nlinarith only [Nat.zero_le (k*k)]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk]
    nlinarith only [Nat.zero_le (k*k)]

set_option maxHeartbeats 4000000 in
private lemma short_case {r s q t u d : ℕ}
    (hr : Nat.Prime r) (hrl : 19 ≤ r)
    (hor : r%2 = 1) (hos : s%2 = 1)
    (hshort : 11*s ≤ 18*r+2)
    (hu : u+18*(r*r) = 11*(r*s)+46)
    (ht : t+20*(r*s)+95 = 34*(r*r))
    (J : Jump (r*s) q t u d) : False := by
  have hrr : 361 ≤ r*r := by
    have := Nat.mul_le_mul hrl hrl
    omega
  have hb : u ≤ 2*r ∧ r*r ≤ t := by
    by_cases h : 11*s ≤ 18*r
    · have hstrict : 11*s+1 ≤ 18*r := by omega
      have hmul : 11*(r*s)+r ≤ 18*(r*r) := by
        nlinarith only [Nat.mul_le_mul_left r hstrict]
      constructor <;> omega
    · have he : 11*s = 18*r+1 := by omega
      have hn : r ≠ 25 := by
        intro h25
        have hd : 5 ∣ r := ⟨5, by omega⟩
        rcases (Nat.dvd_prime hr).mp hd with hh | hh <;> omega
      have hr46 : 46 ≤ r := by
        by_contra! hsmall
        have ha : 3*s+2 ≤ 5*r := by omega
        have hc : 5*r ≤ 3*s+3 := by omega
        rcases (show 5*r = 3*s+2 ∨ 5*r = 3*s+3 by omega) with h1 | h1 <;> omega
      have hmul : 11*(r*s) = 18*(r*r)+r := by
        nlinarith only [congrArg (fun n : ℕ => r*n) he]
      have hrr' := Nat.mul_le_mul_right r hr46
      constructor <;> omega
  have he := J.eqn
  have hq := J.xpos
  have hmul := Nat.mul_le_mul_left d hb.1
  have hsq := twice_bound d r
  omega

set_option maxHeartbeats 4000000 in
private lemma prime_case {m q t u d : ℕ}
    (hp : Nat.Prime (t/7)) (hd7 : 7 ∣ t) (hbig : 7*u < t)
    (J : Jump m q t u d) : False := by
  have h7 : 7*(t/7) = t := Nat.mul_div_cancel' hd7
  obtain ⟨k, hk⟩ := J.rightDvd
  have hpdiv : t/7 ∣ d*k := by
    refine ⟨7, ?_⟩
    rw [← hk, mul_comm (t/7) 7, h7]
  rcases hp.dvd_mul.mp hpdiv with h | h
  · have hdpos : 0 < d := by
      have := J.odd
      omega
    have hl := Nat.le_of_dvd hdpos h
    have hlt := J.lt
    omega
  · have hkpos : 0 < k := by
      by_contra! hn
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hk
      omega
    have hl := Nat.le_of_dvd hkpos h
    have hd : d ≤ 7 := by
      by_contra! hn
      have h1 := Nat.mul_lt_mul_of_pos_right hn hp.pos
      have h2 := Nat.mul_le_mul_left d hl
      omega
    have hdu := Nat.mul_le_mul_right u hd
    have he := J.eqn
    omega

set_option maxHeartbeats 4000000 in
private lemma caseSeven {r s v w : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hrl : 19 ≤ r)
    (hor : r%2 = 1) (hos : s%2 = 1) (hrs : r < s) (hsr : s < 2*r)
    (hm : 580 ≤ r*s) (hlo : 13*(r*r) ≤ 8*(r*s))
    (hhi : 45*(r*s)+167 < 74*(r*r))
    (hw : w+2*(r*r)+1 = 2*(r*s))
    (hv : v+9*(r*s)+48 = 16*(r*r))
    (hdw : 7 ∣ w) (hdv : 7 ∣ v)
    (hcond : 11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧
      ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨
        Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7)))
    (H : C v w) : False := by
  obtain ⟨u, g, Hu, J⟩ := T.backward H
  have hg : g < 3 := by
    by_cases h : v < w
    · have hgap : v+7 ≤ w := by omega
      exact cut J 3 0 (by omega) (by omega) (by omega)
    · exact cut J 3 1 (by omega) (by omega) (by omega)
  have ho := J.odd
  have hg1 : g = 1 := by omega
  have hj := J.eqn
  rw [hg1] at hj
  have hu : u+18*(r*r) = 11*(r*s)+46 := by omega
  obtain ⟨t, e, Ht, K⟩ := T.backward Hu
  have he : e < 3 := cut K 3 0 (by omega) (by omega) (by omega)
  have heo := K.odd
  have he1 : e = 1 := by omega
  have hk := K.eqn
  rw [he1] at hk
  have ht : t+20*(r*s)+95 = 34*(r*r) := by omega
  have htw : t+w = 2*v := by omega
  have hdt : 7 ∣ t := by omega
  have hbig : 7*u < t := by omega
  obtain ⟨q, d, _, L⟩ := T.backward Ht
  have hres : (2*r*(s-r))%7 = 1 := by
    have hsum : r*(s-r)+r*r = r*s := by
      rw [← mul_add, Nat.sub_add_cancel hrs.le]
    have hid : 2*r*(s-r) = w+1 := by
      rw [mul_assoc]
      omega
    rw [hid]
    omega
  have hsub : r*(2*r-s)+r*s = 2*(r*r) := by
    rw [← mul_add, Nat.sub_add_cancel hsr.le]
    ring
  have hid : 17*(r*(2*r-s))-3*(r*s)-95 = t := by omega
  rcases hcond with h | ⟨_, h | h | h⟩
  · exact short_case hr hrl hor hos (by omega) hu ht L
  · exact h hres
  · exact short_case hr hrl hor hos h hu ht L
  · rw [hid] at h
    exact prime_case h hdt hbig L

set_option maxHeartbeats 4000000 in
private lemma caseA {r s x w : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hrl : 19 ≤ r)
    (hor : r%2 = 1) (hos : s%2 = 1) (hrs : r < s) (hsr : s < 2*r)
    (hm : 580 ≤ r*s) (hlo : 13*(r*r) ≤ 8*(r*s))
    (hhi : 45*(r*s)+167 < 74*(r*r))
    (hx : x+r*s = 2*(r*r)) (hw : w+x+1 = r*s)
    (hcond : 11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧
      ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨
        Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7)))
    (H : C w x) : False := by
  have hw' : w+2*(r*r)+1 = 2*(r*s) := by omega
  obtain ⟨v, e, Hv, J⟩ := T.backward H
  have he : e < 9 := cut J 9 3 (by omega) (by omega) (by omega)
  have ho := J.odd
  have hj := J.eqn
  have hvp := J.xpos
  have hel : e = 5 ∨ e = 7 := by
    by_contra hn
    rcases (show e = 1 ∨ e = 3 by omega) with h | h
    · rw [h] at hj
      omega
    · rw [h] at hj
      omega
  rcases hel with h | h
  · rw [h] at hj
    have hv : v+7*(r*s)+24 = 12*(r*r) := by omega
    exact caseFive T hr hrl hm hlo hhi hw' hv Hv
  · have hdw := J.rightDvd
    have hdv := J.leftDvd
    rw [h] at hj hdw hdv
    have hv : v+9*(r*s)+48 = 16*(r*r) := by omega
    exact caseSeven T hr hrl hor hos hrs hsr hm hlo hhi hw' hv hdw hdv hcond Hv

set_option maxHeartbeats 4000000 in
private lemma lower_bound {r s : ℕ} (hor : r%2 = 1) (hos : s%2 = 1)
    (hlo : 13*r ≤ 8*s) (hhi : 45*s < 74*r) : 19 ≤ r := by
  by_contra! hn
  have hu : r ≤ 18 := by omega
  interval_cases r <;> omega

set_option maxHeartbeats 4000000 in
private lemma impossible {r s : ℕ} {C : ℕ → ℕ → Prop}
    (T : Trail (r*s) C) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hlo : 13*r ≤ 8*s)
    (hcond : 11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧
      ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨
        Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7)))
    {y : ℕ} (H : C (r*s) y) : False := by
  have hom := (T.info H).1
  have hor := odd_factor hom (show r ∣ r*s from ⟨s, rfl⟩)
  have hos := odd_factor hom (show s ∣ r*s from ⟨r, mul_comm r s⟩)
  have hrp := hr.pos
  have hsp := hs.pos
  have h45 : 45*s < 74*r := by
    rcases hcond with h | ⟨h, _⟩
    · omega
    · by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn, mul_zero] at h
      omega
  have hrl := lower_bound hor hos hlo h45
  have hrs : r < s := by omega
  have hsr : s < 2*r := by omega
  have hsl : 19 ≤ s := by omega
  have hrr : 361 ≤ r*r := by
    have := Nat.mul_le_mul hrl hrl
    omega
  have hloR : 13*(r*r) ≤ 8*(r*s) := by
    nlinarith only [Nat.mul_le_mul_left r hlo]
  have hloS : 13*(r*s) ≤ 8*(s*s) := by
    nlinarith only [Nat.mul_le_mul_right s hlo]
  have hhiS : 45*(s*s) < 74*(r*s) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right h45 hsp]
  have hm : 580 ≤ r*s := by omega
  have hhiR : 45*(r*s)+167 < 74*(r*r) := by
    rcases hcond with h | ⟨h, _⟩
    · have hstrict : 11*s+1 ≤ 18*r := by omega
      have hmul : 11*(r*s)+r ≤ 18*(r*r) := by
        nlinarith only [Nat.mul_le_mul_left r hstrict]
      omega
    · have hid : r*(74*r-45*s)+45*(r*s) = 74*(r*r) := by
        calc
          r*(74*r-45*s)+45*(r*s) = r*((74*r-45*s)+45*s) := by ring
          _ = 74*(r*r) := by
            rw [Nat.sub_add_cancel h45.le]
            ring
      omega
  obtain ⟨x, Hx, hx⟩ := splitMax T hr hs hrs hsr H
  obtain ⟨w, d, Hw, J⟩ := T.backward Hx
  have hxb : 8*x ≤ 3*(r*s) := by
    rcases hx with h | h <;> omega
  have hd : d < 3 := cut J 3 0 (by omega) (by omega) (by omega)
  have hdo := J.odd
  have hd1 : d = 1 := by omega
  have hj := J.eqn
  rw [hd1] at hj
  have hw : w+x+1 = r*s := by omega
  rcases hx with h | h
  · exact caseA T hr hrl hor hos hrs hsr hm hloR hhiR h hw hcond Hw
  · exact caseB T hr hs hrl hsl hm hloS hhiS h hw Hw

end OMA.S_oeis_a351871

open OMA.S_oeis_a351871

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a351871_R1_H1_R1_H2_R3.H3 := by
  intro r s hr hs hlo hcond a b p ha hb hp hcycle i hi
  by_contra hn
  have hmax : ∀ j, j < p → (st a b j).1 ≤ r*s := by
    intro j hj
    by_contra! h
    exact hn ⟨j, hj, h⟩
  have T := makeTrail ha hb hp hcycle hmax
  have H : ∃ n, st a b n = (r*s, (st a b i).2) := by
    refine ⟨i, ?_⟩
    rw [← hi]
  exact impossible T hr hs hlo hcond H
