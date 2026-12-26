import OMAReductions.R_oeis_a305315_R1

/-!
Reduction of oeis-a305315.R1.H2 by @AvPrince26.
Source https://oeis.org/A305315, Lang's conjecture about ordered triples.

For the Fibonacci maximum in OEIS A305315, eliminate the entire branch x = 2.
First force the odd index into four residue classes modulo 60. At each doubling
a Jacobi symbol rules out one of the two lifts of each class. For x ≥ 3 compare
the two Markoff quadratics and force the odd prime powers into small factors.
-/

namespace OMA.R_oeis_a305315_R1_H2_R1

open Nat OMA.S_oeis_a305315

private theorem fib_shift_sq (d m n : ℕ) (h0 : (fib m : ZMod d) = 0)
    (h1 : (fib (m+1) : ZMod d)^2 = 1) :
    (fib (n+m) : ZMod d)^2 = (fib n : ZMod d)^2 := by
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [show n.succ + m = n + m + 1 by omega, fib_add]
    push_cast
    rw [h0, mul_zero, zero_add, mul_pow, h1, mul_one]

private theorem cass_even (t : ℕ) (ht : Even t) :
    fib (t+1)^2 = fib t * fib (t+1) + fib t ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ := ht
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + k.succ = k + k + 2 by omega,
      show k+k+2+1 = k+k+1+2 by omega, fib_add_two (n := k+k+1), fib_add_two (n := k+k)]
    nlinarith only [ih]

private theorem fib_lift_formulas (t : ℕ) (ht : Even t) :
    fib (3*t) = (5 * fib t ^ 2 + 3) * fib t ∧
    fib (3*t+1) = (5 * fib t ^ 2 + 1) * fib (t+1) + fib t ∧
    fib (2*t) ^ 2 = fib t ^ 2 * (5 * fib t ^ 2 + 4) := by
  have hc := cass_even t ht
  have hd : fib (2*t) + fib t ^ 2 = 2 * fib t * fib (t+1) := by
    rw [fib_two_mul, sq, ← Nat.mul_add,
      Nat.sub_add_cancel (by have := fib_le_fib_succ (n := t); omega)]
    ring
  have hq := fib_two_mul_add_one t
  have h3 := fib_add (2*t) t
  rw [show 2*t+t = 3*t by omega] at h3
  have h4 := fib_add (2*t) (t+1)
  rw [show 2*t+(t+1)+1 = 3*t+2 by omega, fib_add_two (n := 3*t), fib_add_two (n := t)] at h4
  have h31 : fib (3*t+1) = (5 * fib t ^ 2 + 1) * fib (t+1) + fib t := by
    nlinarith only [h3, congrArg (· * fib t) hd, congrArg (· * fib (t+1)) hq,
      congrArg (· * fib (t+1)) hc, congrArg (· * fib t) hc]
  refine ⟨?_, h31, ?_⟩
  · nlinarith only [h31, h4, congrArg (· * fib (t+1)) hd,
      congrArg (· * (fib t + fib (t+1))) hq,
      congrArg (· * fib t) hc, congrArg (· * fib (t+1)) hc]
  · nlinarith only [congrArg (· ^ 2) hd, congrArg (· * fib t ^ 2) hd,
      congrArg (· * fib t ^ 2) hc]

private theorem mark_base_test (p u n r : ℕ) (hp : Nat.Prime p) (hu : 2 * u + 1 = p)
    (hr : r ^ 2 + 1 = 2 * fib n ^ 2)
    (h0 : (fib 60 : ZMod p) = 0) (h1 : (fib 61 : ZMod p) ^ 2 = 1) :
    let a := 2 * fib (n % 60) ^ 2 + (p - 1)
    (a % p) ^ (u + 1) % p = a % p := by
  let : Fact p.Prime := ⟨hp⟩
  have hper : ∀ j : ℕ, (fib (n % 60 + 60 * j) : ZMod p) ^ 2 =
      (fib (n % 60) : ZMod p) ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, fib_shift_sq p 60 _ h0 h1, ih]
  have he := hper (n / 60)
  rw [Nat.mod_add_div] at he
  have hcast := congrArg (fun b : ℕ => (b : ZMod p)) hr
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul] at hcast
  rw [he] at hcast
  let a := 2 * fib (n % 60) ^ 2 + (p - 1)
  have ha : (a : ZMod p) = (r : ZMod p) ^ 2 := by
    unfold a
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p by omega),
      ZMod.natCast_self, Nat.cast_one, ← hcast]
    ring
  have hf : (r : ZMod p) ^ p = (r : ZMod p) := by
    simpa only [ZMod.card] using FiniteField.pow_card (r : ZMod p)
  have hc : ((a ^ (u + 1) : ℕ) : ZMod p) = (a : ZMod p) := by
    rw [Nat.cast_pow, ha, ← pow_mul, show 2 * (u + 1) = p + 1 by omega,
      pow_succ, hf, sq]
  have out : a ^ (u + 1) % p = a % p := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hc
  rw [Nat.pow_mod] at out
  exact out

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem mark_base (n r : ℕ) (hn : Odd n) (hr : r ^ 2 + 1 = 2 * fib n ^ 2) :
    n % 60 = 1 ∨ n % 60 = 5 ∨ n % 60 = 55 ∨ n % 60 = 59 := by
  have h31 := mark_base_test 31 15 n r (by norm_num) rfl hr
    (by decide +kernel) (by decide +kernel)
  have h41 := mark_base_test 41 20 n r (by norm_num) rfl hr
    (by decide +kernel) (by decide +kernel)
  have h2521 := mark_base_test 2521 1260 n r (by norm_num) rfl hr
    (by decide +kernel) (by decide +kernel)
  have table : ∀ i : Fin 60, i.val % 2 = 1 →
      let a := 2 * fib i.val ^ 2
      ((a + 30) % 31) ^ 16 % 31 = (a + 30) % 31 →
      ((a + 40) % 41) ^ 21 % 41 = (a + 40) % 41 →
      ((a + 2520) % 2521) ^ 1261 % 2521 = (a + 2520) % 2521 →
      i.val = 1 ∨ i.val = 5 ∨ i.val = 55 ∨ i.val = 59 := by
    decide +kernel
  obtain ⟨k, hk⟩ := hn
  have hodd : n % 60 % 2 = 1 := by omega
  exact table ⟨n % 60, Nat.mod_lt _ (by decide)⟩ hodd h31 h41 h2521

-- The two Jacobi symbols have periods 140 and 4940 in the odd denominator.
private theorem mark_jac (d : ℕ)
    (hd : d % 34580 = 22423 ∨ d % 34580 = 5723 ∨ d % 34580 = 22383 ∨ d % 34580 = 17483) :
    (¬ IsSquare ((-35 : ℤ) : ZMod d)) ∧ (¬ IsSquare ((-1235 : ℤ) : ZMod d)) := by
  have ho : Odd d := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd d (show 2 ∣ 34580 by decide)]
    rcases hd with h | h | h | h <;> rw [h]
  constructor
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
    rw [jacobiSym.mod_right (-35) ho]
    change jacobiSym (-35) (d % 140) = -1
    rw [← Nat.mod_mod_of_dvd d (show 140 ∣ 34580 by decide)]
    rcases hd with h | h | h | h <;> rw [h] <;> norm_num
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
    rw [jacobiSym.mod_right (-1235) ho]
    change jacobiSym (-1235) (d % 4940) = -1
    rw [← Nat.mod_mod_of_dvd d (show 4940 ∣ 34580 by decide)]
    rcases hd with h | h | h | h <;> rw [h] <;> norm_num

-- After one step the residues cycle through 5723, 22383 and 17483.
private theorem mark_next (d e : ℕ) (he : e + 1 = 2*d^2+2*d)
    (hd : d % 34580 = 22423 ∨ d % 34580 = 5723 ∨ d % 34580 = 22383 ∨ d % 34580 = 17483) :
    e % 34580 = 22423 ∨ e % 34580 = 5723 ∨ e % 34580 = 22383 ∨ e % 34580 = 17483 := by
  have step (r s : ℕ) (h : d % 34580 = r)
      (hp : 2*r^2 + 2*r ≡ s + 1 [MOD 34580]) (hs : s < 34580) : e % 34580 = s := by
    have hr := (Nat.mod_modEq d 34580).symm
    rw [h] at hr
    refine Nat.mod_eq_of_modEq (Nat.ModEq.add_right_cancel' 1 ?_) hs
    rw [he]
    exact (((hr.pow 2).mul_left 2).add (hr.mul_left 2)).trans hp
  rcases hd with h | h | h | h
  · exact Or.inr (Or.inl (step 22423 5723 h (by decide) (by decide)))
  · exact Or.inr (Or.inr (Or.inl (step 5723 22383 h (by decide) (by decide))))
  · exact Or.inr (Or.inr (Or.inr (step 22383 17483 h (by decide) (by decide))))
  · exact Or.inr (Or.inl (step 17483 5723 h (by decide) (by decide)))

private theorem mul_shift (d m n : ℕ) (h0 : (fib m : ZMod d) = 0)
    (h1 : (fib (m+1) : ZMod d) = -1) :
    (fib (n+m) : ZMod d) = -(fib n : ZMod d) := by
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [show n.succ + m = n + m + 1 by omega, fib_add]
    push_cast
    rw [h0, mul_zero, zero_add, h1, mul_neg_one]

-- At an odd multiple of 3t, the consecutive Fibonacci pair is ±(2u,u).
private theorem mark_pair (t d j : ℕ) (ht : Even t) (hd : 5 * fib t ^ 2 + 1 = 2*d) :
    (fib (3*t*(2*j+1)) : ZMod d) = 2 * (fib (3*t*(2*j+1)+1) : ZMod d) ∧
    5 * (fib (3*t*(2*j+1)+1) : ZMod d)^2 = -1 := by
  have hz : 5 * (fib t : ZMod d)^2 + 1 = 0 := by
    have e := congrArg (fun a : ℕ => (a : ZMod d)) hd
    push_cast at e
    simpa using e
  obtain ⟨ha,hb,_⟩ := fib_lift_formulas t ht
  have hu : (fib (3*t) : ZMod d) = 2 * (fib t : ZMod d) := by
    rw [ha]
    push_cast
    linear_combination (fib t : ZMod d) * hz
  have hv : (fib (3*t+1) : ZMod d) = (fib t : ZMod d) := by
    rw [hb]
    push_cast
    rw [hz, zero_mul, zero_add]
  induction j with
  | zero =>
    simp only [mul_zero, zero_add, mul_one, hu, hv]
    exact ⟨True.intro, eq_neg_of_add_eq_zero_left hz⟩
  | succ j ih =>
    have h0 : (fib (2*(3*t)) : ZMod d) = 0 := by
      rw [fib_two_mul, Nat.cast_mul, Nat.cast_sub (by
        have := fib_le_fib_succ (n := 3*t)
        omega)]
      push_cast
      rw [hu,hv,sub_self,mul_zero]
    have h1 : (fib (2*(3*t)+1) : ZMod d) = -1 := by
      rw [fib_two_mul_add_one]
      push_cast
      rw [hu,hv]
      linear_combination hz
    rw [show 3*t*(2*j.succ+1) = 3*t*(2*j+1)+2*(3*t) by rw [Nat.succ_eq_add_one]; ring,
      show 3*t*(2*j+1)+2*(3*t)+1 = 3*t*(2*j+1)+1+2*(3*t) by ring,
      mul_shift d _ _ h0 h1, mul_shift d _ _ h0 h1, ih.1, mul_neg, neg_sq]
    exact ⟨rfl, ih.2⟩

private theorem mark_plus_five (n : ℕ) :
    fib (n+5) = 3 * fib n + 5 * fib (n+1) ∧
    fib (n+5+1) = 5 * fib n + 8 * fib (n+1) := by
  have h := fib_add n 4
  have h' := fib_add n 5
  rw [show fib 4 = 3 by decide, show fib (4+1) = 5 by decide] at h
  rw [show fib 5 = 5 by decide, show fib (5+1) = 8 by decide] at h'
  constructor <;> nlinarith only [h,h']

private theorem mark_bad (d m n r : ℕ) (hr : r^2+1 = 2*fib n^2)
    (hu : (fib m : ZMod d) = 2 * (fib (m+1) : ZMod d))
    (hv : 5 * (fib (m+1) : ZMod d)^2 = -1)
    (hj : (¬ IsSquare ((-35 : ℤ) : ZMod d)) ∧ (¬ IsSquare ((-1235 : ℤ) : ZMod d)))
    (hs : n = m+1 ∨ n = m+5 ∨ n+5 = m ∨ n+1 = m) : False := by
  have hh : (r : ZMod d)^2+1 = 2*(fib n : ZMod d)^2 := by
    have h := congrArg (fun a : ℕ => (a : ZMod d)) hr
    push_cast at h
    exact h
  have hsq : (fib n : ZMod d)^2 = (fib (m+1) : ZMod d)^2 ∨
      (fib n : ZMod d)^2 = 121 * (fib (m+1) : ZMod d)^2 := by
    rcases hs with h | h | h | h
    · exact Or.inl (by rw [h])
    · right
      rw [h, (mark_plus_five m).1]
      push_cast
      rw [hu]
      ring
    · right
      have hb : (fib n : ZMod d) + 8 * (fib m : ZMod d) = 5 * (fib (m+1) : ZMod d) := by
        rw [← h, (mark_plus_five n).1, (mark_plus_five n).2]
        push_cast
        ring
      rw [hu] at hb
      have he : (fib n : ZMod d) = -11 * (fib (m+1) : ZMod d) := by
        linear_combination hb
      rw [he]
      ring
    · left
      have hb : (fib n : ZMod d) + (fib m : ZMod d) = (fib (m+1) : ZMod d) := by
        rw [← h, show n+1+1 = n+2 by rfl, fib_add_two, Nat.cast_add]
      rw [hu] at hb
      have he : (fib n : ZMod d) = -(fib (m+1) : ZMod d) := by
        linear_combination hb
      rw [he, neg_sq]
  rcases hsq with h | h <;> rw [h] at hh
  · apply hj.1
    refine ⟨5 * (r : ZMod d), ?_⟩
    push_cast
    linear_combination -25 * hh - 10 * hv
  · apply hj.2
    refine ⟨5 * (r : ZMod d), ?_⟩
    push_cast
    linear_combination -25 * hh - 1210 * hv

-- Halve the quotient, doubling the period. The odd quotient would force
-- a square with Jacobi symbol -1. The quotient stays positive since n > 5.
private theorem mark_descent (n r : ℕ) (hn : 5 < n) (hr : r^2+1 = 2*fib n^2)
    (q t d : ℕ) (ht : Even t) (hd : 5 * fib t ^ 2 + 1 = 2*d)
    (hc : d % 34580 = 22423 ∨ d % 34580 = 5723 ∨ d % 34580 = 22383 ∨ d % 34580 = 17483)
    (hs : n = 3*t*q+1 ∨ n = 3*t*q+5 ∨ n+5 = 3*t*q ∨ n+1 = 3*t*q) : False := by
  induction q using Nat.strong_induction_on generalizing t d with
  | h q ih =>
    have hq : 0 < q := by
      by_contra! h
      rw [show q = 0 by omega, mul_zero] at hs
      omega
    rcases Nat.even_or_odd q with ⟨j, hj⟩ | ⟨j, hj⟩
    · let e := 2*d^2+2*d-1
      have hdpos : 0 < d := by omega
      have he : e + 1 = 2*d^2+2*d := by unfold e; omega
      have hd' : 5 * fib (2*t) ^ 2 + 1 = 2*e := by
        rw [(fib_lift_formulas t ht).2.2]
        nlinarith only [he, hd, congrArg (· ^ 2) hd]
      rw [hj, show 3*t*(j+j) = 3*(2*t)*j by ring] at hs
      exact ih j (by omega) (2*t) e (even_two_mul t) hd' (mark_next d e he hc) hs
    · rw [hj] at hs
      have h := mark_pair t d j ht hd
      exact mark_bad d _ n r hr h.1 h.2 (mark_jac d hc) hs

theorem mark_no_pell (n r : ℕ) (hn : Odd n) (hbig : 5 < n)
    (hr : r^2+1 = 2*fib n^2) : False := by
  have descend (q : ℕ) (hs : n = 60*q+1 ∨ n = 60*q+5 ∨ n+5 = 60*q ∨ n+1 = 60*q) :
      False := by
    exact mark_descent n r hbig hr q 20 114413063 (by decide)
      (by decide +kernel) (by decide) hs
  rcases mark_base n r hn hr with h | h | h | h
  · exact descend (n/60) (by omega)
  · exact descend (n/60) (by omega)
  · exact descend (n/60+1) (by omega)
  · exact descend (n/60+1) (by omega)

private theorem mark_two (k y : ℕ) (hk : 4 < k)
    (h : IsOrderedMarkoff 2 y (fib (2*k+1))) : False := by
  let z := fib (2*k+1)
  have hy : y ≤ z := h.2.2.1
  have he : 2^2 + y^2 + z^2 = 3*2*y*z := h.2.2.2
  have hd : (3*z-y)^2 + 4 = 8*z^2 := by
    have hh : 3*z-y+y = 3*z := by omega
    nlinarith only [he, congrArg (· ^ 2) hh, congrArg (· * y) hh]
  rcases Nat.even_or_odd (3*z-y) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr] at hd
    exact mark_no_pell (2*k+1) r ⟨k, rfl⟩ (by omega) (by change r^2+1 = 2*z^2; nlinarith)
  · rw [hr] at hd
    have : 4 * (r^2 + r + 1) + 1 = 8*z^2 := by nlinarith only [hd]
    omega

/- The Vieta move at the largest entry gives a short coprimality proof.
   If a prime divided all entries, the smallest would be at least two,
   so the new entry would be strictly smaller than the middle one. -/

private theorem markoff_large {x y z : ℕ} (hx : 2 ≤ x) (h : IsOrderedMarkoff x y z) :
    2 * x * y ≤ z := by
  obtain ⟨_, hxy, hyz, he⟩ := h
  have hz : 0 < z := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hz
  linarith only [he, Nat.mul_le_mul hxy (hxy.trans hyz), Nat.mul_le_mul_left y hyz,
    Nat.mul_le_mul_right (y * z) hx]

private theorem markoff_no_common {p : ℕ} (hp : Nat.Prime p) (z : ℕ) :
    ∀ x y : ℕ, IsOrderedMarkoff x y z → p ∣ x → p ∣ y → p ∣ z → False := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro x y h hpx hpy hpz
    have hx : 2 ≤ x := hp.two_le.trans (Nat.le_of_dvd h.1 hpx)
    have hlarge := markoff_large hx h
    obtain ⟨hpos, hxy, hyz, he⟩ := h
    have hy : 0 < y := hpos.trans_le hxy
    have hz : 0 < z := hy.trans_le hyz
    have h4 : 4 * y ≤ z := by
      linarith only [hlarge, Nat.mul_le_mul_right y hx]
    have hyz' : y < z := by omega
    let t := 3 * x * y - z
    have hz' : z ≤ 3 * x * y := by
      refine Nat.le_of_mul_le_mul_right ?_ hz
      linarith only [he, Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2)]
    have ht : t + z = 3 * x * y := Nat.sub_add_cancel hz'
    have htz : t * z = x ^ 2 + y ^ 2 := by
      linarith only [he, congrArg (fun u : ℕ => u * z) ht]
    have htpos : 0 < t := by
      by_contra hn
      have hx2 : 0 < x ^ 2 := Nat.pow_pos hpos
      rw [show t = 0 by omega, Nat.zero_mul] at htz
      omega
    have hty : t < y := by
      refine Nat.lt_of_mul_lt_mul_right (a := z) ?_
      have hh : 2 * y < z := by omega
      linarith only [htz, Nat.mul_le_mul hxy hxy, Nat.mul_lt_mul_of_pos_left hh hy]
    have hpt : p ∣ t := Nat.dvd_sub (dvd_mul_of_dvd_right hpy (3 * x)) hpz
    have ht2 : t ^ 2 + x ^ 2 + y ^ 2 = 3 * t * x * y := by
      linarith only [htz, congrArg (fun u : ℕ => u * t) ht]
    rcases le_total t x with htx | hxt
    · exact ih y hyz' t x ⟨htpos, htx, hxy, ht2⟩ hpt hpx hpy
    · exact ih y hyz' x t ⟨hpos, hxt, hty.le, by linarith only [ht2]⟩ hpx hpt hpy

private theorem markoff_coprime {x y z : ℕ} (h : IsOrderedMarkoff x y z) :
    Nat.Coprime x z := by
  apply Nat.coprime_of_dvd
  intro p hp hpx hpz
  refine markoff_no_common hp z x y h hpx ?_ hpz
  apply hp.dvd_of_dvd_pow (n := 2)
  apply (Nat.dvd_add_right (dvd_pow hpx (by decide : (2 : ℕ) ≠ 0))).mp
  apply (Nat.dvd_add_left (dvd_pow hpz (by decide : (2 : ℕ) ≠ 0))).mp
  rw [h.2.2.2]
  exact dvd_mul_of_dvd_right hpz _

private theorem markoff_fib_eq (r : ℕ) :
    1 + fib (2 * r + 1) ^ 2 + fib (2 * r + 3) ^ 2 =
      3 * fib (2 * r + 1) * fib (2 * r + 3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    let a := 2 * r + 1
    have e : fib a + fib (a + 4) = 3 * fib (a + 2) := by
      have h₀ : fib (a + 2) = fib a + fib (a + 1) := fib_add_two
      have h₁ : fib (a + 3) = fib (a + 1) + fib (a + 2) := fib_add_two (n := a + 1)
      have h₂ : fib (a + 4) = fib (a + 2) + fib (a + 3) := fib_add_two (n := a + 2)
      omega
    change 1 + fib a ^ 2 + fib (a + 2) ^ 2 = 3 * fib a * fib (a + 2) at ih
    rw [show 2 * (r + 1) + 1 = a + 2 by omega, show 2 * (r + 1) + 3 = a + 4 by omega]
    linarith only [ih, congrArg (fun u : ℕ => u * fib a) e,
      congrArg (fun u : ℕ => u * fib (a + 4)) e]

private theorem markoff_fib_bounds {k : ℕ} (hk : 4 < k) :
    2 * fib (2 * k - 1) < fib (2 * k + 1) ∧ fib (2 * k + 1) < 3 * fib (2 * k - 1) := by
  let a := 2 * k - 2
  have h₁ : fib a < fib (a + 1) := fib_lt_fib_succ (by omega)
  have h₂ : fib (a + 1) < fib (a + 2) := fib_lt_fib_succ (n := a + 1) (by omega)
  have h₃ : fib (a + 2) = fib a + fib (a + 1) := fib_add_two
  have h₄ : fib (a + 3) = fib (a + 1) + fib (a + 2) := fib_add_two (n := a + 1)
  rw [show 2 * k - 1 = a + 1 by omega, show 2 * k + 1 = a + 3 by omega]
  omega

/- Each odd prime power in z contributes its entire square to one side.
   The two factors cannot share the prime because their difference is
   congruent to -2*x*w modulo z and x and w are both coprime to z. -/
private theorem markoff_prime_square {A B x w z p e : ℕ} (hc : Nat.Coprime x z)
    (hf : 1 + w ^ 2 + z ^ 2 = 3 * w * z)
    (hd : B + 2 * x * w = A + 3 * x * z) (hab : A * B = (x ^ 2 - 1) * z ^ 2)
    (hp : Nat.Prime p) (h2 : 2 < p) (he : 0 < e) (hz : p ^ e ∣ z) :
    (p ^ e) ^ 2 ∣ A ∨ (p ^ e) ^ 2 ∣ B := by
  have hpz : p ∣ z := dvd_trans (dvd_pow (dvd_refl p) he.ne') hz
  have hboth : (p ^ e) ^ 2 ∣ A * B := by
    rw [hab]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 2) _
  by_cases ha : p ∣ A
  · have hb : ¬ p ∣ B := by
      intro hb
      have hsum : p ∣ B + 2 * x * w := by
        rw [hd]
        exact dvd_add ha (dvd_mul_of_dvd_right hpz _)
      rcases hp.dvd_mul.mp ((Nat.dvd_add_right hb).mp hsum) with h2x | hw
      · rcases hp.dvd_mul.mp h2x with htwo | hpx
        · exact (not_le_of_gt h2) (Nat.le_of_dvd (by decide : 0 < 2) htwo)
        · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpx hpz)
      · apply hp.not_dvd_one
        have hw2 : p ∣ w ^ 2 := dvd_pow hw (by decide)
        have hz2 : p ∣ z ^ 2 := dvd_pow hpz (by decide)
        apply (Nat.dvd_add_left hw2).mp
        apply (Nat.dvd_add_left hz2).mp
        rw [hf]
        exact dvd_mul_of_dvd_right hpz _
    have hco := (hp.coprime_iff_not_dvd.mpr hb).pow_left e
    exact Or.inl ((hco.pow_left 2).dvd_of_dvd_mul_right hboth)
  · have hco := (hp.coprime_iff_not_dvd.mpr ha).pow_left e
    exact Or.inr ((hco.pow_left 2).dvd_of_dvd_mul_left hboth)

-- The integrality of the Vieta partner makes y larger than 5x/2.
-- The resulting separation makes each of our two factors less than z^(3/2).
private theorem mark_gap {x y z : ℕ} (h : IsOrderedMarkoff x y z) (hx : 13 ≤ x) :
    64 * x^2 < 9 * z := by
  have hlarge := markoff_large (by omega : 2 ≤ x) h
  obtain ⟨hpos,hxy,hyz,he⟩ := h
  have hz : 0 < z := by omega
  have hs : z ∣ x ^ 2 + y ^ 2 := by
    apply (Nat.dvd_add_left (dvd_pow (dvd_refl z) (by decide : (2 : ℕ) ≠ 0))).mp
    rw [he]
    exact dvd_mul_left _ _
  have hb : z ≤ x^2 + y^2 := Nat.le_of_dvd (by positivity) hs
  have hl : 3*x*y ≤ x^2 + y^2 + 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ hz
    zify at he hb hz ⊢
    linarith only [he, mul_nonneg (sub_nonneg.mpr hb)
      (sub_nonneg.mpr (show (1 : ℤ) ≤ z by omega))]
  have hw : 5*x < 2*y := by
    by_contra! hle
    have hx2 := Nat.mul_le_mul hx hx
    have hu := Nat.mul_le_mul_left x hle
    zify at hl hx2 hu hxy hle
    linarith only [hl, hx2, hu, mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hle)]
  have h26 : 26 * y ≤ z := by linarith only [hlarge, Nat.mul_le_mul_right y hx]
  have hm : 39*x*y ≤ 13*z+y := by
    refine Nat.le_of_mul_le_mul_right ?_ hz
    linarith only [he, Nat.mul_le_mul hxy hxy, Nat.mul_le_mul_left y h26]
  linarith only [hm, Nat.mul_le_mul_right y hx, Nat.mul_lt_mul_of_pos_left hw hpos,
    Nat.mul_le_mul hx hx]

theorem markoff_split {k x y : ℕ} (hk : 4 < k) (hx : 13 ≤ x)
    (h : IsOrderedMarkoff x y (fib (2 * k + 1))) :
    let z := fib (2 * k + 1)
    let w := fib (2 * k - 1)
    x.Coprime z ∧ 64 * x ^ 2 < 9 * z ∧
      (∀ p e : ℕ, Nat.Prime p → 2 < p → 0 < e → p ^ e ∣ z → (p ^ e) ^ 4 < z ^ 3) ∧
      ∃ A B : ℕ, 0 < A ∧ 2 * A < x * z ∧ 0 < B ∧ B ^ 2 < z ^ 3 ∧
        B + 2 * x * w = A + 3 * x * z ∧ A * B = (x ^ 2 - 1) * z ^ 2 ∧
        (∀ p e : ℕ, Nat.Prime p → 2 < p → 0 < e → p ^ e ∣ z → (p ^ e) ^ 2 ∣ A ∨ (p ^ e) ^ 2 ∣ B) := by
  let z := fib (2 * k + 1)
  let w := fib (2 * k - 1)
  change IsOrderedMarkoff x y z at h
  have hc := markoff_coprime h
  have hb := mark_gap h hx
  obtain ⟨hpos, hxy, hyz, he⟩ := h
  have hz : 0 < z := by omega
  have hf : 1 + w ^ 2 + z ^ 2 = 3 * w * z := by
    have hf' := markoff_fib_eq (k - 1)
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega, show 2 * (k - 1) + 3 = 2 * k + 1 by omega] at hf'
    exact hf'
  obtain ⟨hw1, hw2⟩ : 2 * w < z ∧ z < 3 * w := markoff_fib_bounds hk
  have hyw : y < x * w := lt_of_le_of_lt hyz (hw2.trans_le (Nat.mul_le_mul_right w (show 3 ≤ x by omega)))
  have hxw : 2 * (x * w) < x * z := by
    linarith only [Nat.mul_lt_mul_of_pos_left hw1 hpos]
  let A := x * w - y
  let B := 3 * x * z - (x * w + y)
  have hA : A + y = x * w := Nat.sub_add_cancel hyw.le
  have hB0 : x * w + y < 3 * x * z := by linarith only [hyw, hxw, Nat.zero_le (x * z)]
  have hB : B + (x * w + y) = 3 * x * z := Nat.sub_add_cancel hB0.le
  have hAp : 0 < A := Nat.sub_pos_of_lt hyw
  have hBp : 0 < B := Nat.sub_pos_of_lt hB0
  have hAs : 2 * A < x * z := by omega
  have hBs : B ^ 2 < z ^ 3 := by
    have hlt : 3 * B < 8 * x * z := by
      linarith only [hB, Nat.mul_lt_mul_of_pos_left hw2 hpos, Nat.zero_le y]
    linarith only [Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0),
      Nat.mul_lt_mul_of_pos_right hb (show 0 < z ^ 2 by positivity)]
  have hd : B + 2 * x * w = A + 3 * x * z := by linarith only [hA, hB]
  have hab : A * B = (x ^ 2 - 1) * z ^ 2 := by
    rw [Nat.sub_mul (x ^ 2) 1 (z ^ 2), Nat.one_mul]
    apply Nat.eq_sub_of_add_eq
    linarith only [he, congrArg (fun u : ℕ => x ^ 2 * u) hf, congrArg (fun u : ℕ => u * B) hA,
      congrArg (fun u : ℕ => x * w * u) hB, congrArg (fun u : ℕ => y * u) hB]
  have hs := fun (p e : ℕ) => markoff_prime_square (p := p) (e := e) hc hf hd hab
  refine ⟨hc, hb, ?_, A, B, hAp, hAs, hBp, hBs, hd, hab, hs⟩
  intro p e hp h2 hpowe hpz
  have hq : (p ^ e) ^ 2 ≤ B := by
    rcases hs p e hp h2 hpowe hpz with ha | hb'
    · have hAB : A ≤ B := by linarith only [hAs, hd, hxw, Nat.zero_le (x*z)]
      exact (Nat.le_of_dvd hAp ha).trans hAB
    · exact Nat.le_of_dvd hBp hb'
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hq 2) hBs

-- Three small congruences remove all the intervening values of x.
private theorem mark_small {x y z : ℕ} (h : IsOrderedMarkoff x y z) :
    x = 1 ∨ x = 2 ∨ x = 5 ∨ 13 ≤ x := by
  have hc := markoff_coprime h
  have hm (p : ℕ) :
      ((x%p)^2 + (y%p)^2 + (z%p)^2) % p = (3*(x%p)*(y%p)*(z%p)) % p := by
    have a := (Nat.mod_modEq x p).pow 2
    have b := (Nat.mod_modEq y p).pow 2
    have c := (Nat.mod_modEq z p).pow 2
    have l := (a.add b).add c
    rw [h.2.2.2] at l
    exact l.trans ((((Nat.mod_modEq x p).mul_left 3).mul (Nat.mod_modEq y p)).mul
      (Nat.mod_modEq z p)).symm
  have hh (p : ℕ) (hp : 1 < p) (ha : x % p = 0) (hb : z % p = 0) : False :=
    hp.ne' (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))
  have h3 : x % 3 ≠ 0 := by
    intro hx
    apply hh 3 (by decide) hx
    have ht : ∀ a b c : Fin 3, (a.val^2 + b.val^2 + c.val^2) % 3 =
        (3*a.val*b.val*c.val) % 3 → a.val = 0 → c.val = 0 := by decide +kernel
    exact ht ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩
      ⟨_,Nat.mod_lt z (by decide)⟩ (hm 3) hx
  have h4 : x % 4 ≠ 0 := by
    intro hx
    have ht : ∀ a b c : Fin 4, (a.val^2 + b.val^2 + c.val^2) % 4 =
        (3*a.val*b.val*c.val) % 4 → a.val = 0 → c.val % 2 = 0 := by decide +kernel
    have hz := ht ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩
      ⟨_,Nat.mod_lt z (by decide)⟩ (hm 4) hx
    change z % 4 % 2 = 0 at hz
    exact hh 2 (by decide) (by omega) (by omega)
  have ht : ∀ a b c : Fin 7, (a.val^2 + b.val^2 + c.val^2) % 7 =
      (3*a.val*b.val*c.val) % 7 → (a.val = 0 → c.val = 0 → False) →
      a.val = 1 ∨ a.val = 2 ∨ a.val = 5 ∨ a.val = 6 := by decide +kernel
  have hx : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 :=
    ht ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩
      ⟨_,Nat.mod_lt z (by decide)⟩ (hm 7) (hh 7 (by decide))
  omega

/-- The remaining small branch is a negative Pell equation with a Fibonacci coordinate. -/
def H1 : Prop := ∀ k r : ℕ, 4 < k → r ^ 2 + 100 = 221 * fib (2 * k + 1) ^ 2 → False

theorem mark_five (h1 : H1) (k y : ℕ) (hk : 4 < k)
    (h : IsOrderedMarkoff 5 y (fib (2*k+1))) : False := by
  let z := fib (2*k+1)
  have hy : y ≤ z := h.2.2.1
  have he : 5^2 + y^2 + z^2 = 3*5*y*z := h.2.2.2
  have hh : 15*z-2*y+2*y = 15*z := by omega
  apply h1 k (15*z-2*y) hk
  change (15*z-2*y)^2 + 100 = 221*z^2
  nlinarith only [he, congrArg (· ^ 2) hh, congrArg (· * y) hh]

private theorem h1_of_target (h : OMA.R_oeis_a305315_R1.H2) : H1 := by
  intro k r hk hr
  let z := fib (2 * k + 1)
  change r ^ 2 + 100 = 221 * z ^ 2 at hr
  have hz : 89 ≤ z := by
    calc
      89 = fib 11 := by decide
      _ ≤ z := fib_mono (by omega : 11 ≤ 2 * k + 1)
  have hpar : r % 2 = z % 2 := by
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Nat.even_or_odd z with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rw [ha, hb] at hr <;> ring_nf at hr <;> omega
  have hlo : 13 * z < r := by
    by_contra! ht
    nlinarith only [hr, Nat.mul_le_mul ht ht, Nat.mul_le_mul hz hz]
  have hle : r ≤ 15 * z := by
    by_contra! ht
    nlinarith only [hr, Nat.mul_le_mul ht.le ht.le, Nat.zero_le (z ^ 2)]
  have hhi : r + 10 < 15 * z := by
    by_contra! ht
    nlinarith only [hr, Nat.mul_le_mul ht ht, hle, Nat.mul_le_mul_right z hz, hz]
  let y := (15 * z - r) / 2
  have hy : 2 * y + r = 15 * z := by unfold y; omega
  have he : 5 ^ 2 + y ^ 2 + z ^ 2 = 3 * 5 * y * z := by
    nlinarith only [hr, congrArg (· ^ 2) hy, congrArg (· * y) hy]
  have hs : IsOrderedMarkoff 5 y z := ⟨by decide, by omega, by omega, he⟩
  have hx := h k 5 y hk hs
  omega

/-- A root modulo z² cannot have a very small least nonnegative multiple in this range.
Only maxima with no large odd prime power need to be considered. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 < k →
    let z := fib (2*k+1)
    (∀ p e : ℕ, Nat.Prime p → 2 < p → 0 < e → p^e ∣ z → (p^e)^4 < z^3) →
    ∀ R : ℕ, R < z^2 → R^2 + 1 ≡ 3*z*R [MOD z^2] →
    ∀ x : ℕ, 13 ≤ x → 64*x^2 < 9*z → x.Coprime z → z < 2*x*((x*R) % z^2)

theorem mark_root {x y z : ℕ} (h : IsOrderedMarkoff x y z) (hx : 13 ≤ x)
    (hc : Nat.Coprime x z) :
    ∃ R : ℕ, R < z^2 ∧ R^2 + 1 ≡ 3*z*R [MOD z^2] ∧ (x*R) % z^2 = y := by
  obtain ⟨_,hxy,hyz,he⟩ := h
  have hz : 0 < z := by omega
  let : NeZero (z^2) := ⟨by positivity⟩
  let u := (x : ZMod (z^2))⁻¹
  have hi : (x : ZMod (z^2)) * u = 1 := ZMod.coe_mul_inv_eq_one x (hc.pow_right 2)
  have he' : (x : ZMod (z^2))^2 + (y : ZMod (z^2))^2 = 3*x*y*z := by
    have hh := congrArg (fun a : ℕ => (a : ZMod (z^2))) he
    have h0 : (z : ZMod (z^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    push_cast at hh
    rwa [h0, add_zero] at hh
  refine ⟨((y : ZMod (z^2)) * u).val, ZMod.val_lt _, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination u^2 * he' + (3*(y : ZMod (z^2))*z*u - ((x : ZMod (z^2))*u+1)) * hi
  · apply Nat.mod_eq_of_modEq _ (by nlinarith : y < z^2)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_left_comm, hi, mul_one]

theorem main : H1 → H2 → OMA.R_oeis_a305315_R1.H2 := by
  intro h1 h2 k x y hk h
  rcases mark_small h with rfl | rfl | rfl | hx
  · rfl
  · exact (mark_two k y hk h).elim
  · exact (mark_five h1 k y hk h).elim
  · obtain ⟨hc, hb, hp, _⟩ := markoff_split hk hx h
    obtain ⟨R, hR, hroot, hr⟩ := mark_root h hx hc
    have hlo := h2 k hk hp R hR hroot x hx hb hc
    rw [hr] at hlo
    exact (not_lt_of_ge (markoff_large (by omega : 2 ≤ x) h) hlo).elim

-- Conversely the congruence determines an exact equality. Its positive
-- difference is a multiple of z² strictly below 2z².
private theorem mark_recover {x y z : ℕ} (hx : 13 ≤ x) (hb : 64*x^2 < 9*z)
    (hy : 2*x*y ≤ z) (hc : x^2 + y^2 ≡ 3*x*y*z [MOD z^2]) :
    IsOrderedMarkoff x y z := by
  have hxz : x < z := by nlinarith
  have hz : 0 < z := by omega
  have hp : 0 < y := by
    by_contra! h
    rw [show y = 0 by omega, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, mul_zero, zero_mul] at hc
    have := hc.eq_of_lt_of_lt (Nat.pow_lt_pow_left hxz (by decide)) (by positivity)
    nlinarith
  have hyz : y ≤ z := by nlinarith
  have hlo : x^2 + y^2 < 3*x*y*z := by
    have hx1 : x ≤ x*y := by nlinarith
    have hy1 : y ≤ x*y := by nlinarith
    linarith only [Nat.mul_le_mul hx1 hxz.le, Nat.mul_le_mul hy1 hyz,
      show 0 < x*y*z by positivity]
  have hhi : 3*x*y*z < 2*z^2 := by
    linarith only [Nat.mul_le_mul_right z hy, show 0 < z^2 by positivity]
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hlo.le).mp hc
  have hq1 : q = 1 := by
    by_cases h : q = 0
    · rw [h, mul_zero] at hq
      omega
    by_contra! hn
    have hh := Nat.mul_le_mul_left (z^2) (show 2 ≤ q by omega)
    rw [← hq, mul_comm (z^2) 2] at hh
    omega
  rw [hq1, mul_one] at hq
  have he : x^2 + y^2 + z^2 = 3*x*y*z := by omega
  have hd : z ∣ x^2 + y^2 := by
    apply (Nat.dvd_add_left (dvd_pow (dvd_refl z) (by decide : (2 : ℕ) ≠ 0))).mp
    rw [he]
    exact dvd_mul_left _ _
  have hxy : x ≤ y := by
    have := Nat.le_of_dvd (by positivity) hd
    by_contra! h
    nlinarith
  exact ⟨by omega, hxy, hyz, he⟩

private theorem h2_of_target (h : OMA.R_oeis_a305315_R1.H2) : H2 := by
  intro k hk z _ R _ hR x hx hb _
  by_contra! hy
  let y := (x*R) % z^2
  have hc : x^2 + y^2 ≡ 3*x*y*z [MOD z^2] := by
    have hm : y ≡ x*R [MOD z^2] := Nat.mod_modEq _ _
    calc
      x^2 + y^2 ≡ x^2 + (x*R)^2 [MOD z^2] := (hm.pow 2).add_left _
      _ = x^2 * (R^2 + 1) := by ring
      _ ≡ x^2 * (3*z*R) [MOD z^2] := hR.mul_left _
      _ = 3*x*(x*R)*z := by ring
      _ ≡ 3*x*y*z [MOD z^2] := (hm.symm.mul_left _).mul_right _
  have := h k x y hk (mark_recover hx hb hy hc)
  omega

theorem exact_reduction : OMA.R_oeis_a305315_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨h1_of_target h, h2_of_target h⟩, fun h => main h.1 h.2⟩

end OMA.R_oeis_a305315_R1_H2_R1
