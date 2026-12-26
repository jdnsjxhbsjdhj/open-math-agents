import OMAReductions.R_mo_461569_R2_H1_R1_H3_R1

-- Step mo-461569.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction mo-461569.R2.H1.R1.H3.R1
-- Credit: @dchaplinsky
-- H1 := ∀ C r : ℕ, (Nat.digits 10 C).sum = 5 → ¬1000 ∣ C → r^2 = 1 + 25*C →     r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5*10^a + 1

/-!
# Five decimal units with fewer than three trailing zeros

For r ≤ 27776 the roots are 24, 51, 174, 501 and 5001. For larger r,
the last five digits exclude even r. If r is odd, 8 divides C.
Only the suffix 200 survives the single and double power tests, so

    r² = 5001 + 25 (10^a + 10^b + 10^c),    a,b,c ≥ 3.

Successive square-residue tests leave three unordered possibilities for
(a,b,c) modulo 554400. Choose representatives (0,1,3), (2,2,6) or
(2,2,−6). The differences from these representatives are nonnegative
multiples of 554400, at least one positive. In the last case multiply
the equation by 200² to clear the negative power.

Extract the largest common power 2^k from the differences. For any
d dividing 17325, working modulo 10^(2^k d) + 1 replaces each shifted
factor by a sign according to its remaining exponent's parity. This
gives seventeen possible absolute constants. For each constant the
cycle certificates exhibit a divisor d giving Jacobi symbol −1.
Because the modulus is 1 modulo 4, changing the sign has no effect.
This contradicts the square on the left.

The exponent lifting and Jacobi argument adapt the method used by
@georgevenven for the three-unit case in the parent reduction.
-/

namespace FiveTails

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/369069 (same author)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368970 (odd case, same author)

-- The final five decimal digits determine the residue modulo 32.
private theorem residue32 (x m : ℕ) (hx : Even x) (he : x^2 = 1 + 25*m) :
    m % 32 = 7 ∨ m % 32 = 23 ∨ m % 32 = 27 := by
  have t : ∀ i j : Fin 32, i.val % 2 = 0 →
      i.val ^ 2 ≡ 1 + 25 * j.val [MOD 32] →
      j.val = 7 ∨ j.val = 23 ∨ j.val = 27 := by decide +kernel
  obtain ⟨y,hy⟩ := hx
  apply t ⟨x % 32, by omega⟩ ⟨m % 32, by omega⟩ (by dsimp; omega)
  apply ((Nat.mod_modEq x 32).pow 2).trans
  rw [he]
  exact ((Nat.mod_modEq m 32).symm.mul_left 25).add_left 1

-- The leading part is nonzero, leaving a budget of at most four for the last five digits.
set_option maxHeartbeats 1600000 in
private theorem suffixes :
    ∀ a b c d e : Fin 5,
      let w := a.val + b.val + c.val + d.val + e.val
      let v := a.val + 10*(b.val + 10*(c.val + 10*(d.val + 10*e.val)))
      w ≤ 4 → (v % 32 = 7 ∨ v % 32 = 23 ∨ v % 32 = 27) →
      (v = 103 ∧ w = 4) ∨ (v = 1111 ∧ w = 4) ∨
      (v = 2011 ∧ w = 4) ∨ (v = 10011 ∧ w = 3) := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/OeisA195441.conjecture.R1.H2.R1.H2.R1.lean#L15-L23 (via LTS Wiki)
private theorem powers_of_digits (b : ℕ) (ds : List ℕ) :
    ∃ es : List ℕ, es.length = ds.sum ∧ (es.map (b ^ ·)).sum = Nat.ofDigits b ds := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨es, hlen, hsum⟩ := ih
    refine ⟨List.replicate d 0 ++ es.map Nat.succ, by simp [hlen], ?_⟩
    simp [List.map_append, List.map_map, Function.comp_def, pow_succ',
      List.sum_map_mul_left, hsum, Nat.ofDigits_cons]

private theorem shapes (m : ℕ) (hm : 100000 ≤ m)
    (hr : m % 32 = 7 ∨ m % 32 = 23 ∨ m % 32 = 27)
    (hs : (Nat.digits 10 m).sum = 5) :
    ∃ a b : ℕ, m = 103 + 10^b ∨ m = 1111 + 10^b ∨
      m = 2011 + 10^b ∨ m = 10011 + 10^a + 10^b := by
  have eq := Nat.ofDigits_digits 10 m
  have de : ∃ a b c d e l, Nat.digits 10 m = a :: b :: c :: d :: e :: l := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m ≠ 0 by omega)]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 / 10 / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 / 10 / 10 / 10 ≠ 0 by omega)]
    exact ⟨_,_,_,_,_,_,rfl⟩
  obtain ⟨a,b,c,d,e,l,hl⟩ := de
  rw [hl] at eq hs
  simp only [Nat.ofDigits_cons] at eq
  simp only [List.sum_cons] at hs
  obtain ⟨es, hlen, hp⟩ := powers_of_digits 10 l
  have hne : 0 < es.length := by
    by_contra! h
    have hn : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hn] at hp
    omega
  have t := suffixes ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ ⟨e, by omega⟩
  dsimp only at t
  specialize t (by omega) (by omega)
  by_cases h : es.length = 1
  · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp h
    simp [hi] at hp
    refine ⟨0,i+5,?_⟩
    rw [pow_add]
    norm_num
    omega
  · obtain ⟨i,j,hij⟩ := List.length_eq_two.mp (show es.length = 2 by omega)
    simp [hij] at hp
    refine ⟨i+5,j+5, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [pow_add, pow_add]
    norm_num
    omega

-- The moduli 7, 13 and 37 all divide 10^6 - 1.
private theorem tenPeriod (n : ℕ) : 10 ^ n ≡ 10 ^ (n % 6) [MOD 3367] := by
  have h : 10 ^ 6 ≡ 1 [MOD 3367] := by decide
  have ht := (h.pow (n / 6)).mul_left (10 ^ (n % 6))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at ht
  exact ht

private theorem checkSquare {x m r : ℕ} (e : x ^ 2 = 1 + 25 * m)
    (h : m ≡ r [MOD 3367]) :
    (1 + 25 * r) ^ 3 % 7 ≤ 1 ∧ (1 + 25 * r) ^ 6 % 13 ≤ 1 ∧
      (1 + 25 * r) ^ 18 % 37 ≤ 1 := by
  have test (p d : ℕ) (hp : 0 < p) (hd : p ∣ 3367)
      (table : ∀ i : Fin p, (i.val ^ 2) ^ d % p ≤ 1) :
      (1 + 25 * r) ^ d % p ≤ 1 := by
    have hg : x ^ 2 ≡ 1 + 25 * r [MOD p] := by
      rw [e]
      exact ((h.of_dvd hd).mul_left 25).add_left 1
    have he : ((x % p) ^ 2) ^ d % p = (1 + 25 * r) ^ d % p :=
      (((Nat.mod_modEq x p).pow 2).trans hg).pow d
    rw [← he]
    exact table ⟨x % p, Nat.mod_lt _ hp⟩
  exact ⟨test 7 3 (by decide) (by decide) (by decide),
    test 13 6 (by decide) (by decide) (by decide),
    test 37 18 (by decide) (by decide) (by decide)⟩

private theorem sieve (x a b : ℕ) :
    (x^2 = 1 + 25 * (103 + 10^b) → b % 2 = 0) ∧
    (x^2 = 1 + 25 * (1111 + 10^b) → b % 2 = 0) ∧
    (x^2 ≠ 1 + 25 * (2011 + 10^b)) ∧
    (x^2 ≠ 1 + 25 * (10011 + 10^a + 10^b)) := by
  let passes := fun m : ℕ =>
    (1 + 25 * m) ^ 3 % 7 ≤ 1 ∧ (1 + 25 * m) ^ 6 % 13 ≤ 1 ∧ (1 + 25 * m) ^ 18 % 37 ≤ 1
  have rows : ∀ j : Fin 6,
      (passes (103 + 10^j.val) → j.val % 2 = 0) ∧
      (passes (1111 + 10^j.val) → j.val % 2 = 0) ∧
      ¬ passes (2011 + 10^j.val) ∧
      ∀ i : Fin 6, ¬ passes (10011 + 10^i.val + 10^j.val) := by
    dsimp only [passes]
    decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := rows ⟨b % 6, by omega⟩
  rw [← Nat.mod_mod_of_dvd b (show 2 ∣ 6 by decide)]
  exact ⟨fun e => h₁ (checkSquare e ((tenPeriod b).add_left 103)),
    fun e => h₂ (checkSquare e ((tenPeriod b).add_left 1111)),
    fun e => h₃ (checkSquare e ((tenPeriod b).add_left 2011)),
    fun e => h₄ ⟨a % 6, by omega⟩
      (checkSquare e (((tenPeriod a).add_left 10011).add (tenPeriod b)))⟩

-- When the exponent is even the two squares would be closer than the gap below x^2.
private theorem gap {x d b : ℕ} (hx : 27776 < x) (hd : d ≤ 1111)
    (hb : b % 2 = 0) (he : x^2 = 1 + 25 * (d + 10^b)) : False := by
  let y := 5 * 10^(b/2)
  have heq : x^2 = y^2 + (1 + 25*d) := by
    have ep : 10^b = (10^(b/2))^2 := by
      rw [← pow_mul, show b / 2 * 2 = b by omega]
    rw [he, ep]
    dsimp [y]
    ring
  have hlt : y < x := by
    by_contra! h
    nlinarith
  nlinarith [Nat.mul_le_mul_right x (show y + 1 ≤ x by omega),
    Nat.mul_le_mul_left y (show y ≤ x by omega)]

-- This disposes of even roots independently of the trailing zeros.
private theorem digit_sum_ne_five (x m : ℕ) (hx : 27776 < x) (hev : Even x)
    (he : x^2 = 1 + 25*m) : (Nat.digits 10 m).sum ≠ 5 := by
  intro hs
  have hm : 100000 ≤ m := by nlinarith
  obtain ⟨a,b,hcases⟩ := shapes _ hm (residue32 x m hev he) hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sieve x a b
  rcases hcases with hc | hc | hc | hc <;> rw [hc] at he
  · exact gap hx (by decide : 103 ≤ 1111) (h₁ he) he
  · exact gap hx le_rfl (h₂ he) he
  · exact h₃ he
  · exact h₄ he

private theorem decCycle (p n : ℕ) (h : 10 ^ 60 ≡ 1 [MOD p]) :
    10 ^ n ≡ 10 ^ (n % 60) [MOD p] := by
  have ht := (h.pow (n / 60)).mul_left (10 ^ (n % 60))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at ht
  exact ht

-- Each modulus divides 10^60 - 1. The finite tests use the fact that
-- square residues raised to (p-1)/2 are either zero or one.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem twelve (x a b : ℕ) : x^2 ≠ 1 + 250*(12 + 10^a + 10^b) := by
  intro e
  let ok := fun (i j p : ℕ) =>
    ((1 + 250 * (12 + 10^i + 10^j)) % p) ^ ((p-1)/2) % p ≤ 1
  have test (p : ℕ) (hp : 0 < p) (hd : 10 ^ 60 ≡ 1 [MOD p])
      (table : ∀ i : Fin p, (i.val ^ 2) ^ ((p-1)/2) % p ≤ 1) :
      ok (a % 60) (b % 60) p := by
    have hg : x ^ 2 ≡ 1 + 250 * (12 + 10 ^ (a % 60) + 10 ^ (b % 60)) [MOD p] := by
      rw [e]
      exact ((((decCycle p a hd).add_left 12).add (decCycle p b hd)).mul_left 250).add_left 1
    have he : ((x % p) ^ 2) ^ ((p-1)/2) % p =
        (1 + 250 * (12 + 10 ^ (a % 60) + 10 ^ (b % 60))) ^ ((p-1)/2) % p :=
      (((Nat.mod_modEq x p).pow 2).trans hg).pow _
    dsimp only [ok]
    rw [← Nat.pow_mod, ← he]
    exact table ⟨x % p, Nat.mod_lt _ hp⟩
  have exclude : ∀ i j : Fin 60,
      ok i.val j.val 7 → ok i.val j.val 13 → ok i.val j.val 37 →
      ok i.val j.val 31 → ok i.val j.val 211 → ok i.val j.val 271 →
      ok i.val j.val 101 → ok i.val j.val 61 → False := by
    dsimp only [ok]
    decide +kernel
  exact exclude ⟨a % 60, by omega⟩ ⟨b % 60, by omega⟩
    (test 7 (by decide) (by decide) (by decide +kernel))
    (test 13 (by decide) (by decide) (by decide +kernel))
    (test 37 (by decide) (by decide) (by decide +kernel))
    (test 31 (by decide) (by decide) (by decide +kernel))
    (test 211 (by decide) (by decide) (by decide +kernel))
    (test 271 (by decide) (by decide) (by decide +kernel))
    (test 101 (by decide) (by decide) (by decide +kernel))
    (test 61 (by decide) (by decide) (by decide +kernel))

private theorem oneTwelve (x b : ℕ) : x^2 ≠ 1 + 25*(112 + 10^b) := by
  intro e
  have h := checkSquare e ((tenPeriod b).add_left 112)
  have he : x^2 ≡ 1 + 25*(112 + 10^(b%6)) [MOD 11] := by
    rw [e]
    have h6 : 10^6 ≡ 1 [MOD 11] := by decide
    have ht := (h6.pow (b/6)).mul_left (10^(b%6))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at ht
    exact ((ht.add_left 112).mul_left 25).add_left 1
  have tab : ∀ i : Fin 6, ∀ y : Fin 11,
      y.val^2 ≡ 1 + 25*(112 + 10^i.val) [MOD 11] →
      (1 + 25*(112 + 10^i.val))^3 % 7 ≤ 1 →
      (1 + 25*(112 + 10^i.val))^6 % 13 ≤ 1 →
      (1 + 25*(112 + 10^i.val))^18 % 37 ≤ 1 → False := by decide +kernel
  exact tab ⟨b%6, by omega⟩ ⟨x%11, by omega⟩
    (((Nat.mod_modEq x 11).pow 2).trans he) h.1 h.2.1 h.2.2

-- An ending of 040 or 400 leaves room for a single higher power.
-- It has even exponent, so the gap to the adjacent square is too large.
private theorem forty (x b d : ℕ) (hx : 27776 < x) (hd : d=40 ∨ d=400)
    (e : x^2 = 1 + 25*(d + 10^b)) : False := by
  apply gap hx (by omega) _ e
  have t := checkSquare e ((tenPeriod b).add_left d)
  have row : ∀ i : Fin 6, ∀ u : Fin 2,
      let m := (if u.val = 0 then 40 else 400) + 10^i.val
      (1 + 25*m)^3%7 ≤ 1 → (1 + 25*m)^6%13 ≤ 1 → (1 + 25*m)^18%37 ≤ 1 →
      i.val%2 = 0 := by decide +kernel
  rw [← Nat.mod_mod_of_dvd b (show 2 ∣ 6 by decide)]
  rcases hd with rfl|rfl
  · exact row ⟨b%6, by omega⟩ 0 t.1 t.2.1 t.2.2
  · exact row ⟨b%6, by omega⟩ 1 t.1 t.2.1 t.2.2

private theorem threeDigits :
    ∀ a b c : Fin 5,
      let w := a.val + b.val + c.val
      let v := a.val + 10*(b.val + 10*c.val)
      w ≤ 4 → v % 8 = 0 → v % 1000 ≠ 0 →
      ((v = 40 ∨ v = 400) ∧ w = 4) ∨ (v = 112 ∧ w = 4) ∨
        (v = 120 ∧ w = 3) ∨ (v = 200 ∧ w = 2) := by decide +kernel

private theorem largeOdd (x m : ℕ) (hx : 27776 < x)
    (he : x^2 = 1 + 25*m) (hd : m % 8 = 0) (hn : ¬1000 ∣ m)
    (hs : (Nat.digits 10 m).sum = 5)
    (triple : ∀ a b c : ℕ, 3 ≤ a → 3 ≤ b → 3 ≤ c →
      x^2 = 5001+25*(10^a+10^b+10^c) → False) : False := by
  have hm : 1000 ≤ m := by nlinarith
  have eq := Nat.ofDigits_digits 10 m
  have de : ∃ a b c l, Nat.digits 10 m = a :: b :: c :: l := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show m / 10 / 10 ≠ 0 by omega)]
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨a,b,c,l,hl⟩ := de
  rw [hl] at eq hs
  simp only [Nat.ofDigits_cons] at eq
  simp only [List.sum_cons] at hs
  obtain ⟨es, hlen, hp⟩ := powers_of_digits 10 l
  have hne : 0 < es.length := by
    by_contra! h
    have hnil : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil] at hp
    omega
  have t := threeDigits ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
  dsimp only at t

  rw [Nat.dvd_iff_mod_eq_zero] at hn
  rcases t (by omega) (by omega) (by omega) with
    ⟨hv,hw⟩ | ⟨hv,hw⟩ | ⟨hv,hw⟩ | ⟨hv,hw⟩
  · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (show es.length = 1 by omega)
    simp [hi] at hp
    apply forty x (i+3) (a + 10*(b + 10*c)) hx hv
    rw [he, pow_add]
    norm_num
    omega
  · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (show es.length = 1 by omega)
    simp [hi] at hp
    apply oneTwelve x (i+3)
    rw [he, pow_add]
    norm_num
    omega
  · obtain ⟨i,j,hij⟩ := List.length_eq_two.mp (show es.length = 2 by omega)
    simp [hij] at hp
    apply twelve x (i+2) (j+2)
    rw [he, pow_add, pow_add]
    norm_num
    omega

  · obtain ⟨i,j,k,hijk⟩ := List.length_eq_three.mp (show es.length = 3 by omega)
    simp [hijk] at hp
    apply triple (i+3) (j+3) (k+3) (by omega) (by omega) (by omega)
    rw [he, pow_add, pow_add, pow_add]
    norm_num
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/mo-461569.R1.lean#L20-L24 (via LTS Wiki)
private theorem one_digit (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases hz : x = 0
  · simp [hz]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons]

private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 10 + weight k (n/10)

private theorem weight_eq (k n : ℕ) (h : n < 10^k) :
    (Nat.digits 10 n).sum = weight k n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, weight]
  | succ k ih =>
    rw [pow_succ] at h
    rw [one_digit, weight, ih (n/10) (by omega)]

-- Modulo 25 only the roots 1 and 24 can occur. Eight digits suffice for C.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem small5_table : ∀ q : Fin 1112,
    (weight 8 ((25*q.val + 1)^2 / 25) = 5 →
      25*q.val + 1 = 51 ∨ 25*q.val + 1 = 501 ∨ 25*q.val + 1 = 5001) ∧
    (weight 8 ((25*q.val + 24)^2 / 25) = 5 →
      25*q.val + 24 = 24 ∨ 25*q.val + 24 = 174) := by
  decide +kernel

theorem small5 (C r : ℕ) (hr : r ≤ 27776) (hs : (Nat.digits 10 C).sum = 5)
    (he : r^2 = 1 + 25*C) :
    r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5*10^a + 1 := by
  have roots : ∀ i : Fin 25, i.val^2 % 25 = 1 → i.val = 1 ∨ i.val = 24 := by
    decide
  have hr' : (r%25)^2 % 25 = 1 := by rw [← Nat.pow_mod]; omega
  have hc : C < 10^8 := by nlinarith
  rw [weight_eq 8 _ hc, show C = r^2 / 25 by omega] at hs
  obtain ⟨h₁,h₂⟩ := small5_table ⟨r / 25, by omega⟩
  dsimp only at h₁ h₂
  rcases roots ⟨r%25, by omega⟩ hr' with h | h <;> dsimp only at h
  · rw [show 25 * (r / 25) + 1 = r by omega] at h₁
    right
    right
    rcases h₁ hs with rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  · rw [show 25 * (r / 25) + 24 = r by omega] at h₂
    exact (h₂ hs).imp_right Or.inl

theorem classify (m x : ℕ) (hs : (Nat.digits 10 m).sum = 5) (hn : ¬1000 ∣ m)
    (he : x^2 = 1 + 25*m)
    (triple : ∀ a b c : ℕ, 3 ≤ a → 3 ≤ b → 3 ≤ c →
      x^2 = 5001+25*(10^a+10^b+10^c) → False) :
    x = 24 ∨ x = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ x = 5*10^a + 1 := by
  rcases le_or_gt x 27776 with hx | hx
  · exact small5 m x hx hs he
  exfalso
  rcases Nat.even_or_odd x with heven | hodd
  · exact digit_sum_ne_five x m hx heven he hs
  have t : ∀ i : Fin 8, i.val % 2 = 1 → i.val^2 % 8 = 1 := by decide
  have ht : (x%8)^2 % 8 = 1 := t ⟨x%8, by omega⟩ (by dsimp; obtain ⟨y,hy⟩ := hodd; omega)
  rw [← Nat.pow_mod] at ht
  exact largeOdd x m hx he (by omega) hn hs triple

end FiveTails

namespace FiveSieve

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6610a4e46d926461493c144e3897a9dcb65e1b2d/reductions/mo-461569.R2.H1.R1.H3.R1.lean (via LTS Wiki)
-- Credit: @georgevenven
-- Adapted from ThreeSieve, following @Aranduil in PR #273944 and
-- the period lifting argument in mo-461569.R1.H3.R1.H1.R1.
-- Reduce the powers before summing to keep the large-period tests small.
private def ten (n p : ℕ) : ℕ :=
  (10 ^ (n % 1000) * (10 ^ 1000 % p) ^ (n / 1000)) % p

private theorem ten_eq (n p : ℕ) : ten n p ≡ 10 ^ n [MOD p] := by
  have ht := ((Nat.mod_modEq (10^1000) p).pow (n / 1000)).mul_left (10 ^ (n % 1000))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at ht
  exact (Nat.mod_modEq _ p).trans ht

private def passes (ps : List ℕ) (a b c : ℕ) : Bool :=
  ps.all fun p =>
    let x := (5001 + 25 * (ten a p + ten b p + ten c p)) % p
    x ^ ((p+1)/2) % p == x

private theorem passes_of_square {a b c W D : ℕ} {ps : List ℕ}
    (hs : W^2 = 5001 + 25*(10^a + 10^b + 10^c))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ p%2 = 1 ∧ 10^D%p = 1%p) :
    passes ps (a%D) (b%D) (c%D) = true := by
  apply List.all_eq_true.mpr
  intro p h
  obtain ⟨prime, odd, period⟩ := hp p h
  have per (n : ℕ) : 10^n ≡ ten (n%D) p [MOD p] := by
    have H : 10^D ≡ 1 [MOD p] := period
    have t := (H.pow (n/D)).mul_left (10^(n%D))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
    exact t.trans (ten_eq _ _).symm
  have t := ((((per a).add (per b)).add (per c)).mul_left 25).add_left 5001
  rw [← hs] at t
  have fermat : W^p ≡ W [MOD p] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self prime W
  apply beq_iff_eq.mpr
  rw [← Nat.pow_mod]
  refine ((t.pow _).symm.trans ?_).trans t
  rw [← pow_mul, show 2*((p+1)/2) = p+1 by omega, pow_succ, pow_two]
  exact fermat.mul_right W

private abbrev Fits (xs : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Prop :=
  (a,b,c) ∈ xs ∨ (a,c,b) ∈ xs ∨ (b,a,c) ∈ xs ∨
  (b,c,a) ∈ xs ∨ (c,a,b) ∈ xs ∨ (c,b,a) ∈ xs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/mo-461569.R2.H1.R1.H3.R1.lean#L173-L204 (via LTS Wiki)
private theorem liftStep {a b c W s n : ℕ} {ps : List ℕ} {xs ys : List (ℕ × ℕ × ℕ)}
    (hs : W^2 = 5001 + 25*(10^a + 10^b + 10^c))
    (old : Fits xs (a%s) (b%s) (c%s))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ p%2 = 1 ∧ 10^(s*n)%p = 1%p)
    (ht : (xs.all fun q => (List.range n).all fun i => (List.range n).all fun j =>
        (List.range n).all fun k =>
      let x := q.1+s*i
      let y := q.2.1+s*j
      let z := q.2.2+s*k
      !passes ps x y z || decide (Fits ys x y z)) = true)
    (hn : 0 < n := by decide) (sp : 0 < s := by decide) :
    Fits ys (a%(s*n)) (b%(s*n)) (c%(s*n)) := by
  have dec (x : ℕ) : ∃ i : Fin n, x%(s*n) = x%s+s*i.val := by
    have h := Nat.mod_lt x (Nat.mul_pos sp hn)
    refine ⟨⟨x%(s*n)/s, (Nat.div_lt_iff_lt_mul sp).mpr (by rwa [mul_comm n])⟩, ?_⟩
    have t := Nat.mod_add_div (x%(s*n)) s
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right s n)] at t
    exact t.symm
  have orient (x y z : ℕ) (h : W^2 = 5001 + 25*(10^x + 10^y + 10^z))
      (mem : (x%s,y%s,z%s) ∈ xs) :
      Fits ys (x%(s*n)) (y%(s*n)) (z%(s*n)) := by
    obtain ⟨i,hi⟩ := dec x
    obtain ⟨j,hj⟩ := dec y
    obtain ⟨k,hk⟩ := dec z
    have row := List.all_eq_true.mp ht _ mem
    have col := List.all_eq_true.mp row i.val (List.mem_range.mpr i.isLt)
    have dep := List.all_eq_true.mp col j.val (List.mem_range.mpr j.isLt)
    have t := List.all_eq_true.mp dep k.val (List.mem_range.mpr k.isLt)
    dsimp only at t
    rw [← hi, ← hj, ← hk, passes_of_square h hp] at t
    exact of_decide_eq_true t
  rcases old with h|h|h|h|h|h
  · exact orient a b c hs h
  · have t := orient a c b (by simpa only [add_left_comm, add_comm, add_assoc] using hs) h
    unfold Fits at t ⊢
    tauto
  · have t := orient b a c (by simpa only [add_left_comm, add_comm, add_assoc] using hs) h
    unfold Fits at t ⊢
    tauto
  · have t := orient b c a (by simpa only [add_left_comm, add_comm, add_assoc] using hs) h
    unfold Fits at t ⊢
    tauto
  · have t := orient c a b (by simpa only [add_left_comm, add_comm, add_assoc] using hs) h
    unfold Fits at t ⊢
    tauto
  · have t := orient c b a (by simpa only [add_left_comm, add_comm, add_assoc] using hs) h
    unfold Fits at t ⊢
    tauto

local instance (priority := high) (p : ℕ) : Decidable (Nat.Prime p) :=
  decidable_of_iff' _ Nat.prime_def_le_sqrt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem sieve (x a b c : ℕ) (e : x^2 = 5001+25*(10^a+10^b+10^c))
    (hab : a%554400 ≤ b%554400) (hbc : b%554400 ≤ c%554400) :
    (a%554400=0 ∧ b%554400=1 ∧ c%554400=3) ∨
    (a%554400=2 ∧ b%554400=2 ∧ c%554400=6) ∨
    (a%554400=2 ∧ b%554400=2 ∧ c%554400=554394) := by
  have h1 : Fits [(0,0,0)] (a%1) (b%1) (c%1) := by simp [Fits, Nat.mod_one]
  have h6 : Fits [(0,1,3),(0,2,2),(1,1,4),(1,3,3),(4,4,4)] (a%6) (b%6) (c%6) :=
    liftStep (n:=6) (ps:=[7,11,13,37]) e h1 (by decide +kernel) (by decide +kernel)
  have h30 : Fits [(0,1,3),(2,2,6),(2,2,24),(4,13,25),(7,27,27)] (a%30) (b%30) (c%30) :=
    liftStep (n:=5) (ps:=[31,41,211,241,271,2161,9091]) e h6 (by decide +kernel) (by decide +kernel)
  have h60 : Fits [(0,1,3),(2,2,6),(2,2,54)] (a%60) (b%60) (c%60) :=
    liftStep (n:=2) (ps:=[61,101,3541,9901,27961]) e h30 (by decide +kernel) (by decide +kernel)
  have h660 : Fits [(0,1,3),(2,2,6),(2,2,654)] (a%660) (b%660) (c%660) :=
    liftStep (n:=11) (ps:=[23,67,89,331,661,1321,4093,5171,8779,18041,21649])
      e h60 (by decide +kernel) (by decide +kernel)
  have h4620 : Fits [(0,1,3),(2,2,6),(2,2,4614)] (a%4620) (b%4620) (c%4620) :=
    liftStep (n:=7) (ps:=[29,43,71,127,239,281,421,463,3851])
      e h660 (by decide +kernel) (by decide +kernel)
  have h23100 : Fits [(0,1,3),(2,2,6),(2,2,23094)] (a%23100) (b%23100) (c%23100) :=
    liftStep (n:=5) (ps:=[151,251,601,701,1051,3301,4201,7151])
      e h4620 (by decide +kernel) (by decide +kernel)
  have h69300 : Fits [(0,1,3),(2,2,6),(2,2,69294)] (a%69300) (b%69300) (c%69300) :=
    liftStep (n:=3) (ps:=[19,181,199,397,631]) e h23100 (by decide +kernel) (by decide +kernel)
  have h : Fits [(0,1,3),(2,2,6),(2,2,554394)] (a%554400) (b%554400) (c%554400) :=
    liftStep (n:=8) (ps:=[17,73,97,113,137,337,353,401,449,641,1201])
      e h69300 (by decide +kernel) (by decide +kernel)
  rcases h with h|h|h|h|h|h <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega

end FiveSieve

/-!
The common power extraction, sign and Jacobi lemmas below are adapted
to three shifts from ThreeBasic in the parent reduction by @georgevenven.
That work in turn credits Guillaume Baud, the Left to Solve contributors,
the sibling reduction PR 296048 and @Aranduil in PR 273944.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6610a4e46d926461493c144e3897a9dcb65e1b2d/reductions/mo-461569.R2.H1.R1.H3.R1.lean#L374-L419 (via LTS Wiki)
namespace FiveDescent
open scoped NumberTheorySymbols

private lemma oddr {r : ℕ} (hr : r ∣ 17325) : r%2 = 1 := by
  by_contra h
  have hd : 2 ∣ r := by omega
  exact (by decide : ¬2 ∣ (17325:ℕ)) (hd.trans hr)

private lemma power {M k r u : ℕ} (hr : r ∣ 17325) (hu : 17325 ∣ u)
    (w : ZMod M) (h : (10:ZMod M)^(2^k*r) = w) :
    (10:ZMod M)^(2^k*u) = w^(u/r) := by
  obtain ⟨y,rfl⟩ := hr.trans hu
  rw [← mul_assoc, pow_mul, h, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hr (by decide))]

private lemma signPow {M k r u : ℕ} (hr : r ∣ 17325) (hu : 17325 ∣ u)
    (h : (10:ZMod M)^(2^k*r) = -1) :
    (10:ZMod M)^(2^k*u) = (-1)^(u%2) := by
  have hq : u%2 = (u/r)%2 := by
    conv_lhs => rw [← Nat.mul_div_cancel' (hr.trans hu), Nat.mul_mod, oddr hr, one_mul, Nat.mod_mod]
  rw [power hr hu _ h, hq]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem extractAux (u v w : ℕ) (hu : 17325 ∣ u) (hv : 17325 ∣ v) (hw : 17325 ∣ w)
    (hp : 0 < u ∨ 0 < v ∨ 0 < w) :
    ∃ k i j l : ℕ, 17325 ∣ i ∧ 17325 ∣ j ∧ 17325 ∣ l ∧
      (i%2=1 ∨ j%2=1 ∨ l%2=1) ∧ u = 2^k*i ∧ v = 2^k*j ∧ w = 2^k*l := by
  generalize hn : u + v + w = n
  induction n using Nat.strong_induction_on generalizing u v w with
  | h n ih =>
    by_cases h : u%2=1 ∨ v%2=1 ∨ w%2=1
    · exact ⟨0,u,v,w,hu,hv,hw,h,by simp,by simp,by simp⟩
    have half (z : ℕ) (hz : 17325 ∣ z) (he : z%2 ≠ 1) : 17325 ∣ z/2 := by
      apply (by decide : Nat.Coprime 17325 2).dvd_of_dvd_mul_left
      rwa [show 2*(z/2)=z by clear hz hu hv hw; omega]
    obtain ⟨k,i,j,l,hi,hj,hl,hijl,eu,ev,ew⟩ := ih (u/2+v/2+w/2)
      (by clear hu hv hw; omega) (u/2) (v/2) (w/2)
      (half u hu (by tauto)) (half v hv (by tauto)) (half w hw (by tauto))
      (by clear hu hv hw; omega) rfl
    refine ⟨k+1,i,j,l,hi,hj,hl,hijl,?_,?_,?_⟩
    · rw [pow_succ', mul_assoc, ← eu]; clear hu hv hw hi hj hl; omega
    · rw [pow_succ', mul_assoc, ← ev]; clear hu hv hw hi hj hl; omega
    · rw [pow_succ', mul_assoc, ← ew]; clear hu hv hw hi hj hl; omega

private theorem extract {u v w : ℕ} (hu : 554400 ∣ u) (hv : 554400 ∣ v) (hw : 554400 ∣ w)
    (hp : 0 < u ∨ 0 < v ∨ 0 < w) :
    ∃ k i j l : ℕ, 4 ≤ k ∧ 17325 ∣ i ∧ 17325 ∣ j ∧ 17325 ∣ l ∧
      (i%2=1 ∨ j%2=1 ∨ l%2=1) ∧ u = 2^k*i ∧ v = 2^k*j ∧ w = 2^k*l := by
  obtain ⟨k,i,j,l,hi,hj,hl,ho,eu,ev,ew⟩ := extractAux (u/16) (v/16) (w/16)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨4+k,i,j,l,by omega,hi,hj,hl,ho,?_,?_,?_⟩
  · rw [pow_add,mul_assoc,← eu]; omega
  · rw [pow_add,mul_assoc,← ev]; omega
  · rw [pow_add,mul_assoc,← ew]; omega

def Cert (p : ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ r : ℕ, r ∣ 17325 ∧ J(p | 10^(2^k*r)+1) = -1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6610a4e46d926461493c144e3897a9dcb65e1b2d/reductions/mo-461569.R2.H1.R1.H3.R1.lean#L456-L486 (via LTS Wiki)
private theorem reject {C A B D p k i j l W : ℕ} (hk : 4 ≤ k) (hi : 17325 ∣ i) (hj : 17325 ∣ j) (hl : 17325 ∣ l)
    (hs : W^2 = C + A*10^(2^k*i) + B*10^(2^k*j) + D*10^(2^k*l))
    (cert : Cert p)
    (row : (C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) + D*(-1)^(l%2) = p ∨
           (C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) + D*(-1)^(l%2) = -(p:ℤ)) : False := by
  obtain ⟨r,hr,h⟩ := cert k hk
  let M := (10:ℕ)^(2^k*r)+1
  have hm : M%4 = 1 := by
    have hp := Nat.pos_of_dvd_of_pos hr (by decide)
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hd : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)))
    unfold M
    omega
  have hh : (10:ZMod M)^(2^k*r) = -1 := by
    have hz : (M : ZMod M) = 0 := ZMod.natCast_self _
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast hz
  have hJ : J((C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) + D*(-1)^(l%2) | M) = -1 := by
    rcases row with e|e
    · rw [e]; exact h
    · rw [e, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_mod_four, hm]
      simpa using h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨W, ?_⟩
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) hs
  push_cast at hx
  rw [signPow hr hi hh, signPow hr hj hh, signPow hr hl hh] at hx
  rw [← sq, hx]
  push_cast
  rfl

private lemma parities {i j l : ℕ} (h : i%2=1 ∨ j%2=1 ∨ l%2=1) :
    (i%2=0 ∧ j%2=0 ∧ l%2=1) ∨
    (i%2=0 ∧ j%2=1 ∧ l%2=0) ∨
    (i%2=0 ∧ j%2=1 ∧ l%2=1) ∨
    (i%2=1 ∧ j%2=0 ∧ l%2=0) ∨
    (i%2=1 ∧ j%2=0 ∧ l%2=1) ∨
    (i%2=1 ∧ j%2=1 ∧ l%2=0) ∨
    (i%2=1 ∧ j%2=1 ∧ l%2=1) := by omega

def constants : List ℕ :=
  [19724, 29776, 20224, 30226, 19774, 29726, 20274,
    24989999, 25005001, 24994999, 25000001, 24999999,
    400039999, 200040001, 200039999, 40001, 39999]

private theorem first (certs : ∀ p ∈ constants, Cert p)
    {u v w W : ℕ} (hu : 554400 ∣ u) (hv : 554400 ∣ v) (hw : 554400 ∣ w)
    (hp : 0 < u ∨ 0 < v ∨ 0 < w)
    (hs : W^2 = 5001 + 25*10^u + 250*10^v + 25000*10^w) : False := by
  obtain ⟨k,i,j,l,hk,hi,hj,hl,ho,rfl,rfl,rfl⟩ := extract hu hv hw hp
  rcases parities ho with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact reject hk hi hj hl hs (certs 19724 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 29776 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 20224 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 30226 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 19774 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 29726 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 20274 (by decide)) (by rw [a,b,c]; decide)

private theorem second (certs : ∀ p ∈ constants, Cert p)
    {u v w W : ℕ} (hu : 554400 ∣ u) (hv : 554400 ∣ v) (hw : 554400 ∣ w)
    (hp : 0 < u ∨ 0 < v ∨ 0 < w)
    (hs : W^2 = 5001 + 2500*10^u + 2500*10^v + 25000000*10^w) : False := by
  obtain ⟨k,i,j,l,hk,hi,hj,hl,ho,rfl,rfl,rfl⟩ := extract hu hv hw hp
  rcases parities ho with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact reject hk hi hj hl hs (certs 24989999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 25005001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 24994999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 25005001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 24994999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 25000001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 24999999 (by decide)) (by rw [a,b,c]; decide)

private theorem third (certs : ∀ p ∈ constants, Cert p)
    {u v w W : ℕ} (hu : 554400 ∣ u) (hv : 554400 ∣ v) (hw : 554400 ∣ w)
    (hp : 0 < u ∨ 0 < v ∨ 0 < w)
    (hs : W^2 = 200040000 + 100000000*10^u + 100000000*10^v + 1*10^w) : False := by
  obtain ⟨k,i,j,l,hk,hi,hj,hl,ho,rfl,rfl,rfl⟩ := extract hu hv hw hp
  rcases parities ho with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact reject hk hi hj hl hs (certs 400039999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 200040001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 200039999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 200040001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 200039999 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 40001 (by decide)) (by rw [a,b,c]; decide)
  · exact reject hk hi hj hl hs (certs 39999 (by decide)) (by rw [a,b,c]; decide)

def Lifts : Prop := ∀ x a b c : ℕ, x^2 = 5001+25*(10^a+10^b+10^c) →
    a%554400 ≤ b%554400 → b%554400 ≤ c%554400 →
    (a%554400=0 ∧ b%554400=1 ∧ c%554400=3) ∨
    (a%554400=2 ∧ b%554400=2 ∧ c%554400=6) ∨
    (a%554400=2 ∧ b%554400=2 ∧ c%554400=554394)

private theorem ordered (certs : ∀ p ∈ constants, Cert p) (lift : Lifts)
    (x a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (e : x^2 = 5001+25*(10^a+10^b+10^c))
    (hab : a%554400 ≤ b%554400) (hbc : b%554400 ≤ c%554400) : False := by
  rcases lift x a b c e hab hbc with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · apply first certs (u:=a) (v:=b-1) (w:=c-3) (W:=x)
      (by omega) (by omega) (by omega) (by omega)
    rw [e, show 10^b = 10^(b-1)*10 from by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      show 10^c = 10^(c-3)*10^3 from by rw [← pow_add, Nat.sub_add_cancel hc]]
    ring
  · apply second certs (u:=a-2) (v:=b-2) (w:=c-6) (W:=x)
      (by omega) (by omega) (by omega) (by omega)
    rw [e, show 10^a = 10^(a-2)*10^2 from by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      show 10^b = 10^(b-2)*10^2 from by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      show 10^c = 10^(c-6)*10^6 from by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    ring
  · apply third certs (u:=a-2) (v:=b-2) (w:=c+6) (W:=200*x)
      (by omega) (by omega) (by omega) (by omega)
    rw [mul_pow, e, show 10^a = 10^(a-2)*10^2 from by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      show 10^b = 10^(b-2)*10^2 from by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      pow_add 10 c 6]
    ring

theorem triple (certs : ∀ p ∈ constants, Cert p) (lift : Lifts)
    (x a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (e : x^2 = 5001+25*(10^a+10^b+10^c)) : False := by
  by_cases h0 : a%554400 ≤ b%554400 ∧ b%554400 ≤ c%554400
  · exact ordered certs lift x a b c ha hb hc e h0.1 h0.2
  by_cases h1 : a%554400 ≤ c%554400 ∧ c%554400 ≤ b%554400
  · exact ordered certs lift x a c b ha hc hb (by rw [e]; ring) h1.1 h1.2
  by_cases h2 : b%554400 ≤ a%554400 ∧ a%554400 ≤ c%554400
  · exact ordered certs lift x b a c hb ha hc (by rw [e]; ring) h2.1 h2.2
  by_cases h3 : b%554400 ≤ c%554400 ∧ c%554400 ≤ a%554400
  · exact ordered certs lift x b c a hb hc ha (by rw [e]; ring) h3.1 h3.2
  by_cases h4 : c%554400 ≤ a%554400 ∧ a%554400 ≤ b%554400
  · exact ordered certs lift x c a b hc ha hb (by rw [e]; ring) h4.1 h4.2
  have h5 : c%554400 ≤ b%554400 ∧ b%554400 ≤ a%554400 := by omega
  exact ordered certs lift x c b a hc hb ha (by rw [e]; ring) h5.1 h5.2

end FiveDescent

-- Credit: @georgevenven for the Jacobi certificate method and the Lean lemmas below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6610a4e46d926461493c144e3897a9dcb65e1b2d/reductions/mo-461569.R2.H1.R1.H3.R1.lean (via LTS Wiki)
/-!
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The Jacobi evaluator, cycle and reciprocity lemmas
are adapted from lefttosolve2/open-math-agents, reductions/mo-461569.R1.H3.R1.H1.R1.lean
(which credits sibling reduction #296048). See also @Aranduil's exponent sieve
in #273944.
We use modulus 4p for reciprocity in each constant test.
-/

namespace FiveShort
open scoped NumberTheorySymbols

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]

private def rs := [1,3,5,7,9,11,15,21,25,33,35,45]

private def pm (z r m : ℕ) := z^r % m

private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]

private def simple (p z : ℕ) := rs.any fun r => hit p ((pm z r (4*p) + 1) % (4*p))

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

private def Path (f : ℕ → Bool) (m z w : ℕ) : Prop :=
  ∀ k : ℕ, f ((step m)^[k] z) = true ∨ ∃ j < k, (step m)^[k] z = (step m)^[j] w

private theorem segment {f : ℕ → Bool} {m z w n : ℕ} (h : scan f m w n z = true) :
    Path f m z w := by
  induction n generalizing z with
  | zero =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_|k)
    · exact .inl h.1
    · exact .inr ⟨k,by omega,by rw [Function.iterate_succ_apply,h.2]⟩
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rintro (_|k)
    · exact .inl h.1
    · rw [Function.iterate_succ_apply]
      rcases ih h.2 k with a|⟨j,hj,e⟩
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩

private theorem Path.join {f : ℕ → Bool} {m z w u : ℕ}
    (h : Path f m z w) (g : Path f m w u) : Path f m z u := by
  intro k
  rcases h k with a|⟨j,hj,e⟩
  · exact .inl a
  rw [e]
  rcases g j with b|⟨i,hi,t⟩
  · exact .inl b
  exact .inr ⟨i,by omega,t⟩

private theorem cycle {f : ℕ → Bool} {m z : ℕ} (h : Path f m z z) (n : ℕ) :
    f ((step m)^[n] z) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases h n with a|⟨j,hj,e⟩
    · exact a
    rw [e]; exact ih j hj

private theorem states {f : ℕ → Bool} {m : ℕ}
    (h : ∀ n : ℕ, f ((step m)^[n] (10^16%m)) = true)
    (k : ℕ) (hk : 4 ≤ k) : f (10^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (10^16%m) = 10^(2^(4+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm

private theorem divisor {r : ℕ} (hr : r ∈ rs) : r ∣ 17325 := by
  have h : ∀ i ∈ rs, i ∣ 17325 := by decide
  exact h _ hr

private theorem hit_full {p b : ℕ} (h : hit p (b%(4*p)) = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  rw [jacobiSym.mod_right' p (Nat.odd_iff.mpr hb)]
  apply hit_ok h
  rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _)]

private theorem simple_ok {p k : ℕ} (hk : 4 ≤ k)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^16%(4*p))) = true) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(p | 10^(2^k*r)+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, hit_full ?_ ?_⟩
  · rw [pow_mul]
    have he : (10^(2^k))^r ≡ pm (10^(2^k)%(4*p)) r (4*p) [MOD 4*p] := by
      unfold Nat.ModEq pm
      rw [Nat.mod_mod, Nat.pow_mod]
    rw [show _ % (4*p) = _ % (4*p) from he.add (Nat.ModEq.refl 1)]
    exact h
  · have hpos := Nat.pos_of_dvd_of_pos (divisor hr) (by decide)
    have h4 : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
                         exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hpos)))
    omega

set_option maxHeartbeats 5000000 in
private def path19724_0 : {w : ℕ // Path (simple 19724) 78896 67920 w} :=
  ⟨67920, segment (n := 55) (by decide +kernel)⟩

theorem cert19724 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(19724 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path19724_0.property

set_option maxHeartbeats 5000000 in
private def path29776_0 : {w : ℕ // Path (simple 29776) 119104 3072 w} :=
  ⟨3072, segment (n := 19) (by decide +kernel)⟩

theorem cert29776 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(29776 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path29776_0.property

set_option maxHeartbeats 5000000 in
private def path20224_0 : {w : ℕ // Path (simple 20224) 80896 9216 w} :=
  ⟨9216, segment (n := 11) (by decide +kernel)⟩

theorem cert20224 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(20224 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path20224_0.property

set_option maxHeartbeats 5000000 in
private def path30226_0 : {w : ℕ // Path (simple 30226) 120904 13584 w} :=
  ⟨13584, segment (n := 5) (by decide +kernel)⟩

theorem cert30226 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(30226 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path30226_0.property

set_option maxHeartbeats 5000000 in
private def path19774_0 : {w : ℕ // Path (simple 19774) 79096 40392 w} :=
  ⟨30192, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_1 : {w : ℕ // Path (simple 19774) 79096 30192 w} :=
  ⟨8048, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_2 : {w : ℕ // Path (simple 19774) 79096 8048 w} :=
  ⟨33136, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_3 : {w : ℕ // Path (simple 19774) 79096 33136 w} :=
  ⟨31008, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_4 : {w : ℕ // Path (simple 19774) 79096 31008 w} :=
  ⟨75440, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_5 : {w : ℕ // Path (simple 19774) 79096 75440 w} :=
  ⟨34936, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_6 : {w : ℕ // Path (simple 19774) 79096 34936 w} :=
  ⟨63896, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_7 : {w : ℕ // Path (simple 19774) 79096 63896 w} :=
  ⟨78176, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_8 : {w : ℕ // Path (simple 19774) 79096 78176 w} :=
  ⟨42552, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_9 : {w : ℕ // Path (simple 19774) 79096 42552 w} :=
  ⟨31912, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_10 : {w : ℕ // Path (simple 19774) 79096 31912 w} :=
  ⟨45936, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_11 : {w : ℕ // Path (simple 19774) 79096 45936 w} :=
  ⟨52040, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path19774_12 : {w : ℕ // Path (simple 19774) 79096 52040 w} :=
  ⟨40392, segment (n := 166) (by decide +kernel)⟩

theorem cert19774 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(19774 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact Path.join path19774_0.property
    (Path.join path19774_1.property
    (Path.join path19774_2.property
    (Path.join path19774_3.property
    (Path.join path19774_4.property
    (Path.join path19774_5.property
    (Path.join path19774_6.property
    (Path.join path19774_7.property
    (Path.join path19774_8.property
    (Path.join path19774_9.property
    (Path.join path19774_10.property
    (Path.join path19774_11.property path19774_12.property)))))))))))

set_option maxHeartbeats 5000000 in
private def path29726_0 : {w : ℕ // Path (simple 29726) 118904 41096 w} :=
  ⟨103248, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path29726_1 : {w : ℕ // Path (simple 29726) 118904 103248 w} :=
  ⟨36848, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path29726_2 : {w : ℕ // Path (simple 29726) 118904 36848 w} :=
  ⟨41096, segment (n := 25) (by decide +kernel)⟩

theorem cert29726 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(29726 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact Path.join path29726_0.property
    (Path.join path29726_1.property path29726_2.property)

set_option maxHeartbeats 5000000 in
private def path20274_0 : {w : ℕ // Path (simple 20274) 81096 65296 w} :=
  ⟨65296, segment (n := 35) (by decide +kernel)⟩

theorem cert20274 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(20274 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path20274_0.property

set_option maxHeartbeats 5000000 in
private def path25005001_0 : {w : ℕ // Path (simple 25005001) 100020004 80000 w} :=
  ⟨80000, segment (n := 71) (by decide +kernel)⟩

theorem cert25005001 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(25005001 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path25005001_0.property

set_option maxHeartbeats 5000000 in
private def path24994999_0 : {w : ℕ // Path (simple 24994999) 99979996 240032 w} :=
  ⟨47167352, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path24994999_1 : {w : ℕ // Path (simple 24994999) 99979996 47167352 w} :=
  ⟨57586744, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path24994999_2 : {w : ℕ // Path (simple 24994999) 99979996 57586744 w} :=
  ⟨29723832, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path24994999_3 : {w : ℕ // Path (simple 24994999) 99979996 29723832 w} :=
  ⟨55586524, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path24994999_4 : {w : ℕ // Path (simple 24994999) 99979996 55586524 w} :=
  ⟨80837772, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path24994999_5 : {w : ℕ // Path (simple 24994999) 99979996 80837772 w} :=
  ⟨240032, segment (n := 51) (by decide +kernel)⟩

theorem cert24994999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(24994999 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact Path.join path24994999_0.property
    (Path.join path24994999_1.property
    (Path.join path24994999_2.property
    (Path.join path24994999_3.property
    (Path.join path24994999_4.property path24994999_5.property))))

set_option maxHeartbeats 5000000 in
private def path25000001_0 : {w : ℕ // Path (simple 25000001) 100000004 16 w} :=
  ⟨16, segment (n := 119) (by decide +kernel)⟩

theorem cert25000001 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(25000001 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path25000001_0.property

set_option maxHeartbeats 5000000 in
private def path24999999_0 : {w : ℕ // Path (simple 24999999) 99999996 16 w} :=
  ⟨16, segment (n := 167) (by decide +kernel)⟩

theorem cert24999999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(24999999 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path24999999_0.property

set_option maxHeartbeats 5000000 in
private def path200040001_0 : {w : ℕ // Path (simple 200040001) 800160004 350010000 w} :=
  ⟨29285400, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_1 : {w : ℕ // Path (simple 200040001) 800160004 29285400 w} :=
  ⟨737537476, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_2 : {w : ℕ // Path (simple 200040001) 800160004 737537476 w} :=
  ⟨369326584, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_3 : {w : ℕ // Path (simple 200040001) 800160004 369326584 w} :=
  ⟨780237448, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_4 : {w : ℕ // Path (simple 200040001) 800160004 780237448 w} :=
  ⟨334013264, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_5 : {w : ℕ // Path (simple 200040001) 800160004 334013264 w} :=
  ⟨218128264, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_6 : {w : ℕ // Path (simple 200040001) 800160004 218128264 w} :=
  ⟨321111564, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_7 : {w : ℕ // Path (simple 200040001) 800160004 321111564 w} :=
  ⟨221466928, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_8 : {w : ℕ // Path (simple 200040001) 800160004 221466928 w} :=
  ⟨579743756, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_9 : {w : ℕ // Path (simple 200040001) 800160004 579743756 w} :=
  ⟨108435296, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_10 : {w : ℕ // Path (simple 200040001) 800160004 108435296 w} :=
  ⟨694123868, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_11 : {w : ℕ // Path (simple 200040001) 800160004 694123868 w} :=
  ⟨361077336, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_12 : {w : ℕ // Path (simple 200040001) 800160004 361077336 w} :=
  ⟨784812284, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_13 : {w : ℕ // Path (simple 200040001) 800160004 784812284 w} :=
  ⟨673791024, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_14 : {w : ℕ // Path (simple 200040001) 800160004 673791024 w} :=
  ⟨347266980, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_15 : {w : ℕ // Path (simple 200040001) 800160004 347266980 w} :=
  ⟨267284476, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_16 : {w : ℕ // Path (simple 200040001) 800160004 267284476 w} :=
  ⟨497216192, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_17 : {w : ℕ // Path (simple 200040001) 800160004 497216192 w} :=
  ⟨154151316, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_18 : {w : ℕ // Path (simple 200040001) 800160004 154151316 w} :=
  ⟨795685776, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_19 : {w : ℕ // Path (simple 200040001) 800160004 795685776 w} :=
  ⟨141421116, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_20 : {w : ℕ // Path (simple 200040001) 800160004 141421116 w} :=
  ⟨554330984, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_21 : {w : ℕ // Path (simple 200040001) 800160004 554330984 w} :=
  ⟨494261688, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_22 : {w : ℕ // Path (simple 200040001) 800160004 494261688 w} :=
  ⟨704757652, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_23 : {w : ℕ // Path (simple 200040001) 800160004 704757652 w} :=
  ⟨354329252, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_24 : {w : ℕ // Path (simple 200040001) 800160004 354329252 w} :=
  ⟨702391540, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_25 : {w : ℕ // Path (simple 200040001) 800160004 702391540 w} :=
  ⟨102678972, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_26 : {w : ℕ // Path (simple 200040001) 800160004 102678972 w} :=
  ⟨98334828, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_27 : {w : ℕ // Path (simple 200040001) 800160004 98334828 w} :=
  ⟨167628668, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_28 : {w : ℕ // Path (simple 200040001) 800160004 167628668 w} :=
  ⟨196160388, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_29 : {w : ℕ // Path (simple 200040001) 800160004 196160388 w} :=
  ⟨505141256, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_30 : {w : ℕ // Path (simple 200040001) 800160004 505141256 w} :=
  ⟨463868360, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_31 : {w : ℕ // Path (simple 200040001) 800160004 463868360 w} :=
  ⟨189639468, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_32 : {w : ℕ // Path (simple 200040001) 800160004 189639468 w} :=
  ⟨64954460, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_33 : {w : ℕ // Path (simple 200040001) 800160004 64954460 w} :=
  ⟨549392176, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_34 : {w : ℕ // Path (simple 200040001) 800160004 549392176 w} :=
  ⟨484695124, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_35 : {w : ℕ // Path (simple 200040001) 800160004 484695124 w} :=
  ⟨85065432, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_36 : {w : ℕ // Path (simple 200040001) 800160004 85065432 w} :=
  ⟨318676852, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_37 : {w : ℕ // Path (simple 200040001) 800160004 318676852 w} :=
  ⟨38503084, segment (n := 191) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private def path200040001_38 : {w : ℕ // Path (simple 200040001) 800160004 38503084 w} :=
  ⟨350010000, segment (n := 179) (by decide +kernel)⟩

theorem cert200040001 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(200040001 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact Path.join path200040001_0.property
    (Path.join path200040001_1.property
    (Path.join path200040001_2.property
    (Path.join path200040001_3.property
    (Path.join path200040001_4.property
    (Path.join path200040001_5.property
    (Path.join path200040001_6.property
    (Path.join path200040001_7.property
    (Path.join path200040001_8.property
    (Path.join path200040001_9.property
    (Path.join path200040001_10.property
    (Path.join path200040001_11.property
    (Path.join path200040001_12.property
    (Path.join path200040001_13.property
    (Path.join path200040001_14.property
    (Path.join path200040001_15.property
    (Path.join path200040001_16.property
    (Path.join path200040001_17.property
    (Path.join path200040001_18.property
    (Path.join path200040001_19.property
    (Path.join path200040001_20.property
    (Path.join path200040001_21.property
    (Path.join path200040001_22.property
    (Path.join path200040001_23.property
    (Path.join path200040001_24.property
    (Path.join path200040001_25.property
    (Path.join path200040001_26.property
    (Path.join path200040001_27.property
    (Path.join path200040001_28.property
    (Path.join path200040001_29.property
    (Path.join path200040001_30.property
    (Path.join path200040001_31.property
    (Path.join path200040001_32.property
    (Path.join path200040001_33.property
    (Path.join path200040001_34.property
    (Path.join path200040001_35.property
    (Path.join path200040001_36.property
    (Path.join path200040001_37.property path200040001_38.property)))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 5000000 in
private def path200039999_0 : {w : ℕ // Path (simple 200039999) 800159996 449990000 w} :=
  ⟨449990000, segment (n := 65) (by decide +kernel)⟩

theorem cert200039999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(200039999 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path200039999_0.property

set_option maxHeartbeats 5000000 in
private def path40001_0 : {w : ℕ // Path (simple 40001) 160004 9844 w} :=
  ⟨9844, segment (n := 11) (by decide +kernel)⟩

theorem cert40001 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(40001 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path40001_0.property

set_option maxHeartbeats 5000000 in
private def path39999_0 : {w : ℕ // Path (simple 39999) 159996 10156 w} :=
  ⟨10156, segment (n := 29) (by decide +kernel)⟩

theorem cert39999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(39999 | 10^(2^k*r)+1) = -1 := by
  apply simple_ok hk
  apply cycle
  exact path39999_0.property

end FiveShort

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6610a4e46d926461493c144e3897a9dcb65e1b2d/reductions/mo-461569.R2.H1.R1.H3.R1.lean (via LTS Wiki)
-- Path certificates and Euler's criterion adapted from @georgevenven.
namespace FiveLong
open scoped NumberTheorySymbols

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

private def Path (f : ℕ → Bool) (m z w : ℕ) : Prop :=
  ∀ k : ℕ, f ((step m)^[k] z) = true ∨ ∃ j < k, (step m)^[k] z = (step m)^[j] w

private theorem segment {f : ℕ → Bool} {m z w n : ℕ} (h : scan f m w n z = true) :
    Path f m z w := by
  induction n generalizing z with
  | zero =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_|k)
    · exact .inl h.1
    · exact .inr ⟨k,by omega,by rw [Function.iterate_succ_apply,h.2]⟩
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rintro (_|k)
    · exact .inl h.1
    · rw [Function.iterate_succ_apply]
      rcases ih h.2 k with a|⟨j,hj,e⟩
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩

private theorem Path.join {f : ℕ → Bool} {m z w u : ℕ}
    (h : Path f m z w) (g : Path f m w u) : Path f m z u := by
  intro k
  rcases h k with a|⟨j,hj,e⟩
  · exact .inl a
  rw [e]
  rcases g j with b|⟨i,hi,t⟩
  · exact .inl b
  exact .inr ⟨i,by omega,t⟩

private theorem cycle {f : ℕ → Bool} {m z : ℕ} (h : Path f m z z) (n : ℕ) :
    f ((step m)^[n] z) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases h n with a|⟨j,hj,e⟩
    · exact a
    rw [e]; exact ih j hj

private theorem states {f : ℕ → Bool} {m u : ℕ}
    (h : ∀ n : ℕ, f ((step m)^[n] (u^16%m)) = true)
    (k : ℕ) (hk : 4 ≤ k) : f (u^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (u^16%m) = u^(2^(4+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm

-- For x < p, this tests x^((p+1)/2) = -x mod p and excludes x = 0.
-- Split the exponent into four short powers for kernel reduction.
private def neg (p a b c d x : ℕ) : Bool :=
  ((((x^a%p)^b%p)^c%p)^d%p + x == p)

private lemma num (b p : ℕ) [Fact (Nat.Prime p)] :
    (b % p)^(p/2) % p = ((J(b | p) : ℤ) : ZMod p).val := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast, ← Nat.cast_pow,
      ZMod.val_natCast, Nat.pow_mod b]

private lemma neg_ok {p a b c d x : ℕ} (hp : Nat.Prime p) (ho : p%2 = 1)
    (he : a*(b*(c*d)) = p/2+1) (h : neg p a b c d (x%p) = true) :
    J(x | p) = -1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h₁ := ((Nat.mod_modEq ((x%p)^a) p).pow b)
  have h₂ := ((Nat.mod_modEq _ _).trans h₁).pow c
  have h₃ := ((Nat.mod_modEq _ _).trans h₂).pow d
  rw [← pow_mul, ← pow_mul, ← pow_mul, he] at h₃
  have H := beq_iff_eq.mp h
  change ((((x%p)^a%p)^b%p)^c%p)^d%p + x%p = p at H
  unfold Nat.ModEq at h₃
  rw [h₃, pow_succ, Nat.mul_mod, num, Nat.mod_mod] at H
  rcases jacobiSym.trichotomy x p with h0|h1|hn
  · rw [h0] at H
    simp at H
    exact ((Nat.mod_lt x hp.pos).ne H).elim
  · rw [h1] at H
    simp [ZMod.val_one'' hp.ne_one] at H
    omega
  · exact hn

-- The divisors below suffice over the two orbits. For the second,
-- start from 10^15 to force the symbol modulo 31 to be positive.
private def rs1 : List ℕ := [1,3,5,7,9,11,15,21,25,33,35,45,55,63,75,77,99,105,165,175,225,231]
private def rs2 : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385]

private def test (rs : List ℕ) (p a b c d z : ℕ) : Bool :=
  rs.any fun r => neg p a b c d ((z^r%p+1)%p)

private def t1 := test rs1 400039999 125 160 73 137
private def t2 := test rs2 806129 65 117 53 1

private theorem tested {rs : List ℕ} {p a b c d z : ℕ}
    (hp : Nat.Prime p) (ho : p%2 = 1) (he : a*(b*(c*d)) = p/2+1)
    (h : test rs p a b c d (z%p) = true) :
    ∃ r ∈ rs, J(↑(z^r+1 : ℕ) | p) = -1 := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  refine ⟨r, hr, neg_ok hp ho he ?_⟩
  have eq : ((z%p)^r%p+1)%p = (z^r+1)%p :=
    ((Nat.mod_modEq _ _).trans ((Nat.mod_modEq z p).pow r)).add_right 1
  rwa [← eq]

private theorem mod4 {k r : ℕ} (hk : 4 ≤ k) (hr : r ∣ 17325) :
    (10^(2^k*r)+1)%4=1 := by
  have hpos := Nat.pos_of_dvd_of_pos hr (by decide)
  have h4 : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
    (pow_dvd_pow _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
                       exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hpos)))
  omega

set_option maxHeartbeats 5000000 in
private theorem hp1 : Nat.Prime 400039999 := by
  have h : Nat.Coprime 400039999 (Nat.factorial 20001) := by
    rw [Nat.factorial_eq_factorialBinarySplitting]
    decide +kernel
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, ?_⟩
  intro m hm hm' hd
  have h' := Nat.dvd_factorial (show m > 0 by omega) (hm'.trans (show (400039999:ℕ).sqrt ≤ 20001 by exact Nat.le_of_lt (Nat.sqrt_lt.mpr (by decide : 400039999 < 20001 * 20001))))
  exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_coprimes h hd h')

private theorem hp2 : Nat.Prime 806129 := by norm_num

-- Break the cycle into blocks of 1100 consecutive squarings. Each block
-- computes the endpoint and certifies every state up to that endpoint.
-- Computing one block at a time bounds peak memory.
set_option maxHeartbeats 5000000 in
private def g1_0 : {w : ℕ // Path t1 400039999 124997500 w} :=
  ⟨367864053, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_1 : {w : ℕ // Path t1 400039999 367864053 w} :=
  ⟨212702271, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_2 : {w : ℕ // Path t1 400039999 212702271 w} :=
  ⟨390904663, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_3 : {w : ℕ // Path t1 400039999 390904663 w} :=
  ⟨218094116, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_4 : {w : ℕ // Path t1 400039999 218094116 w} :=
  ⟨371886322, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_5 : {w : ℕ // Path t1 400039999 371886322 w} :=
  ⟨239645218, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_6 : {w : ℕ // Path t1 400039999 239645218 w} :=
  ⟨192838686, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_7 : {w : ℕ // Path t1 400039999 192838686 w} :=
  ⟨375978178, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_8 : {w : ℕ // Path t1 400039999 375978178 w} :=
  ⟨323069873, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_9 : {w : ℕ // Path t1 400039999 323069873 w} :=
  ⟨162917525, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_10 : {w : ℕ // Path t1 400039999 162917525 w} :=
  ⟨190018272, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_11 : {w : ℕ // Path t1 400039999 190018272 w} :=
  ⟨300005407, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_12 : {w : ℕ // Path t1 400039999 300005407 w} :=
  ⟨3545117, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_13 : {w : ℕ // Path t1 400039999 3545117 w} :=
  ⟨383723196, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_14 : {w : ℕ // Path t1 400039999 383723196 w} :=
  ⟨358913534, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_15 : {w : ℕ // Path t1 400039999 358913534 w} :=
  ⟨25805384, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_16 : {w : ℕ // Path t1 400039999 25805384 w} :=
  ⟨255990916, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_17 : {w : ℕ // Path t1 400039999 255990916 w} :=
  ⟨37625440, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_18 : {w : ℕ // Path t1 400039999 37625440 w} :=
  ⟨18803963, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_19 : {w : ℕ // Path t1 400039999 18803963 w} :=
  ⟨375652146, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_20 : {w : ℕ // Path t1 400039999 375652146 w} :=
  ⟨49671706, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_21 : {w : ℕ // Path t1 400039999 49671706 w} :=
  ⟨182854493, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_22 : {w : ℕ // Path t1 400039999 182854493 w} :=
  ⟨396750399, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_23 : {w : ℕ // Path t1 400039999 396750399 w} :=
  ⟨246837625, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_24 : {w : ℕ // Path t1 400039999 246837625 w} :=
  ⟨179832454, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_25 : {w : ℕ // Path t1 400039999 179832454 w} :=
  ⟨13976462, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_26 : {w : ℕ // Path t1 400039999 13976462 w} :=
  ⟨294805456, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_27 : {w : ℕ // Path t1 400039999 294805456 w} :=
  ⟨202366250, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_28 : {w : ℕ // Path t1 400039999 202366250 w} :=
  ⟨131458413, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_29 : {w : ℕ // Path t1 400039999 131458413 w} :=
  ⟨62750478, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_30 : {w : ℕ // Path t1 400039999 62750478 w} :=
  ⟨192368556, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_31 : {w : ℕ // Path t1 400039999 192368556 w} :=
  ⟨449328, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_32 : {w : ℕ // Path t1 400039999 449328 w} :=
  ⟨352645213, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_33 : {w : ℕ // Path t1 400039999 352645213 w} :=
  ⟨102592640, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_34 : {w : ℕ // Path t1 400039999 102592640 w} :=
  ⟨357384626, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_35 : {w : ℕ // Path t1 400039999 357384626 w} :=
  ⟨104338566, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_36 : {w : ℕ // Path t1 400039999 104338566 w} :=
  ⟨386040767, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_37 : {w : ℕ // Path t1 400039999 386040767 w} :=
  ⟨124184383, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_38 : {w : ℕ // Path t1 400039999 124184383 w} :=
  ⟨34418774, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_39 : {w : ℕ // Path t1 400039999 34418774 w} :=
  ⟨114667522, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_40 : {w : ℕ // Path t1 400039999 114667522 w} :=
  ⟨287072010, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_41 : {w : ℕ // Path t1 400039999 287072010 w} :=
  ⟨332005586, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_42 : {w : ℕ // Path t1 400039999 332005586 w} :=
  ⟨306899802, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_43 : {w : ℕ // Path t1 400039999 306899802 w} :=
  ⟨229622527, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_44 : {w : ℕ // Path t1 400039999 229622527 w} :=
  ⟨241559525, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_45 : {w : ℕ // Path t1 400039999 241559525 w} :=
  ⟨194916336, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_46 : {w : ℕ // Path t1 400039999 194916336 w} :=
  ⟨399049465, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_47 : {w : ℕ // Path t1 400039999 399049465 w} :=
  ⟨278507263, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_48 : {w : ℕ // Path t1 400039999 278507263 w} :=
  ⟨53202580, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_49 : {w : ℕ // Path t1 400039999 53202580 w} :=
  ⟨397546335, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_50 : {w : ℕ // Path t1 400039999 397546335 w} :=
  ⟨5985463, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_51 : {w : ℕ // Path t1 400039999 5985463 w} :=
  ⟨199212011, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_52 : {w : ℕ // Path t1 400039999 199212011 w} :=
  ⟨130230768, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_53 : {w : ℕ // Path t1 400039999 130230768 w} :=
  ⟨280678513, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_54 : {w : ℕ // Path t1 400039999 280678513 w} :=
  ⟨273515368, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_55 : {w : ℕ // Path t1 400039999 273515368 w} :=
  ⟨319269191, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_56 : {w : ℕ // Path t1 400039999 319269191 w} :=
  ⟨138110913, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_57 : {w : ℕ // Path t1 400039999 138110913 w} :=
  ⟨335963520, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_58 : {w : ℕ // Path t1 400039999 335963520 w} :=
  ⟨335484007, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_59 : {w : ℕ // Path t1 400039999 335484007 w} :=
  ⟨312744083, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_60 : {w : ℕ // Path t1 400039999 312744083 w} :=
  ⟨58021511, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_61 : {w : ℕ // Path t1 400039999 58021511 w} :=
  ⟨279017489, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_62 : {w : ℕ // Path t1 400039999 279017489 w} :=
  ⟨62628747, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_63 : {w : ℕ // Path t1 400039999 62628747 w} :=
  ⟨79639102, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_64 : {w : ℕ // Path t1 400039999 79639102 w} :=
  ⟨74423472, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_65 : {w : ℕ // Path t1 400039999 74423472 w} :=
  ⟨291085436, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_66 : {w : ℕ // Path t1 400039999 291085436 w} :=
  ⟨280542090, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_67 : {w : ℕ // Path t1 400039999 280542090 w} :=
  ⟨133636751, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_68 : {w : ℕ // Path t1 400039999 133636751 w} :=
  ⟨198876065, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_69 : {w : ℕ // Path t1 400039999 198876065 w} :=
  ⟨162139351, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_70 : {w : ℕ // Path t1 400039999 162139351 w} :=
  ⟨341249685, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_71 : {w : ℕ // Path t1 400039999 341249685 w} :=
  ⟨196680574, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_72 : {w : ℕ // Path t1 400039999 196680574 w} :=
  ⟨76890385, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_73 : {w : ℕ // Path t1 400039999 76890385 w} :=
  ⟨151277887, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_74 : {w : ℕ // Path t1 400039999 151277887 w} :=
  ⟨80934910, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_75 : {w : ℕ // Path t1 400039999 80934910 w} :=
  ⟨366552459, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_76 : {w : ℕ // Path t1 400039999 366552459 w} :=
  ⟨293485977, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_77 : {w : ℕ // Path t1 400039999 293485977 w} :=
  ⟨124509302, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_78 : {w : ℕ // Path t1 400039999 124509302 w} :=
  ⟨214856170, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_79 : {w : ℕ // Path t1 400039999 214856170 w} :=
  ⟨377017916, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_80 : {w : ℕ // Path t1 400039999 377017916 w} :=
  ⟨243164912, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_81 : {w : ℕ // Path t1 400039999 243164912 w} :=
  ⟨11459897, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_82 : {w : ℕ // Path t1 400039999 11459897 w} :=
  ⟨193296444, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_83 : {w : ℕ // Path t1 400039999 193296444 w} :=
  ⟨307968754, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_84 : {w : ℕ // Path t1 400039999 307968754 w} :=
  ⟨27636515, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_85 : {w : ℕ // Path t1 400039999 27636515 w} :=
  ⟨30224357, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_86 : {w : ℕ // Path t1 400039999 30224357 w} :=
  ⟨371095542, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_87 : {w : ℕ // Path t1 400039999 371095542 w} :=
  ⟨142901744, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_88 : {w : ℕ // Path t1 400039999 142901744 w} :=
  ⟨142534212, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_89 : {w : ℕ // Path t1 400039999 142534212 w} :=
  ⟨100113670, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_90 : {w : ℕ // Path t1 400039999 100113670 w} :=
  ⟨367149547, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_91 : {w : ℕ // Path t1 400039999 367149547 w} :=
  ⟨190267524, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_92 : {w : ℕ // Path t1 400039999 190267524 w} :=
  ⟨246157226, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_93 : {w : ℕ // Path t1 400039999 246157226 w} :=
  ⟨301910128, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_94 : {w : ℕ // Path t1 400039999 301910128 w} :=
  ⟨92264082, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_95 : {w : ℕ // Path t1 400039999 92264082 w} :=
  ⟨144631413, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_96 : {w : ℕ // Path t1 400039999 144631413 w} :=
  ⟨377382787, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_97 : {w : ℕ // Path t1 400039999 377382787 w} :=
  ⟨261722796, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_98 : {w : ℕ // Path t1 400039999 261722796 w} :=
  ⟨94672030, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_99 : {w : ℕ // Path t1 400039999 94672030 w} :=
  ⟨144865486, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_100 : {w : ℕ // Path t1 400039999 144865486 w} :=
  ⟨287397782, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_101 : {w : ℕ // Path t1 400039999 287397782 w} :=
  ⟨198421981, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_102 : {w : ℕ // Path t1 400039999 198421981 w} :=
  ⟨349988626, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_103 : {w : ℕ // Path t1 400039999 349988626 w} :=
  ⟨73757524, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_104 : {w : ℕ // Path t1 400039999 73757524 w} :=
  ⟨114737596, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_105 : {w : ℕ // Path t1 400039999 114737596 w} :=
  ⟨7308596, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_106 : {w : ℕ // Path t1 400039999 7308596 w} :=
  ⟨115454929, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_107 : {w : ℕ // Path t1 400039999 115454929 w} :=
  ⟨135670727, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_108 : {w : ℕ // Path t1 400039999 135670727 w} :=
  ⟨330109549, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_109 : {w : ℕ // Path t1 400039999 330109549 w} :=
  ⟨38275954, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_110 : {w : ℕ // Path t1 400039999 38275954 w} :=
  ⟨368040813, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_111 : {w : ℕ // Path t1 400039999 368040813 w} :=
  ⟨212793631, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_112 : {w : ℕ // Path t1 400039999 212793631 w} :=
  ⟨102744863, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_113 : {w : ℕ // Path t1 400039999 102744863 w} :=
  ⟨193708613, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_114 : {w : ℕ // Path t1 400039999 193708613 w} :=
  ⟨163334397, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_115 : {w : ℕ // Path t1 400039999 163334397 w} :=
  ⟨64187285, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_116 : {w : ℕ // Path t1 400039999 64187285 w} :=
  ⟨169644813, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_117 : {w : ℕ // Path t1 400039999 169644813 w} :=
  ⟨65825321, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_118 : {w : ℕ // Path t1 400039999 65825321 w} :=
  ⟨63137740, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_119 : {w : ℕ // Path t1 400039999 63137740 w} :=
  ⟨26054955, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_120 : {w : ℕ // Path t1 400039999 26054955 w} :=
  ⟨205310223, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_121 : {w : ℕ // Path t1 400039999 205310223 w} :=
  ⟨147595794, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_122 : {w : ℕ // Path t1 400039999 147595794 w} :=
  ⟨317198514, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_123 : {w : ℕ // Path t1 400039999 317198514 w} :=
  ⟨215089350, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_124 : {w : ℕ // Path t1 400039999 215089350 w} :=
  ⟨228950656, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_125 : {w : ℕ // Path t1 400039999 228950656 w} :=
  ⟨183564352, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_126 : {w : ℕ // Path t1 400039999 183564352 w} :=
  ⟨196560668, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_127 : {w : ℕ // Path t1 400039999 196560668 w} :=
  ⟨7624159, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_128 : {w : ℕ // Path t1 400039999 7624159 w} :=
  ⟨110459842, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_129 : {w : ℕ // Path t1 400039999 110459842 w} :=
  ⟨342923820, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_130 : {w : ℕ // Path t1 400039999 342923820 w} :=
  ⟨365274144, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_131 : {w : ℕ // Path t1 400039999 365274144 w} :=
  ⟨15317208, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_132 : {w : ℕ // Path t1 400039999 15317208 w} :=
  ⟨152123280, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_133 : {w : ℕ // Path t1 400039999 152123280 w} :=
  ⟨38908813, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_134 : {w : ℕ // Path t1 400039999 38908813 w} :=
  ⟨224814645, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_135 : {w : ℕ // Path t1 400039999 224814645 w} :=
  ⟨102754258, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_136 : {w : ℕ // Path t1 400039999 102754258 w} :=
  ⟨177928622, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_137 : {w : ℕ // Path t1 400039999 177928622 w} :=
  ⟨385720669, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_138 : {w : ℕ // Path t1 400039999 385720669 w} :=
  ⟨372987837, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_139 : {w : ℕ // Path t1 400039999 372987837 w} :=
  ⟨385089762, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_140 : {w : ℕ // Path t1 400039999 385089762 w} :=
  ⟨337904602, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_141 : {w : ℕ // Path t1 400039999 337904602 w} :=
  ⟨196213132, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_142 : {w : ℕ // Path t1 400039999 196213132 w} :=
  ⟨198660685, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_143 : {w : ℕ // Path t1 400039999 198660685 w} :=
  ⟨382640158, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_144 : {w : ℕ // Path t1 400039999 382640158 w} :=
  ⟨245765998, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_145 : {w : ℕ // Path t1 400039999 245765998 w} :=
  ⟨237809777, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_146 : {w : ℕ // Path t1 400039999 237809777 w} :=
  ⟨242169742, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_147 : {w : ℕ // Path t1 400039999 242169742 w} :=
  ⟨276302130, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_148 : {w : ℕ // Path t1 400039999 276302130 w} :=
  ⟨342095350, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_149 : {w : ℕ // Path t1 400039999 342095350 w} :=
  ⟨182182529, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_150 : {w : ℕ // Path t1 400039999 182182529 w} :=
  ⟨135649363, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_151 : {w : ℕ // Path t1 400039999 135649363 w} :=
  ⟨186090323, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_152 : {w : ℕ // Path t1 400039999 186090323 w} :=
  ⟨127181040, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_153 : {w : ℕ // Path t1 400039999 127181040 w} :=
  ⟨393572948, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_154 : {w : ℕ // Path t1 400039999 393572948 w} :=
  ⟨235657287, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_155 : {w : ℕ // Path t1 400039999 235657287 w} :=
  ⟨36430439, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_156 : {w : ℕ // Path t1 400039999 36430439 w} :=
  ⟨295375147, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_157 : {w : ℕ // Path t1 400039999 295375147 w} :=
  ⟨246612447, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_158 : {w : ℕ // Path t1 400039999 246612447 w} :=
  ⟨271655034, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_159 : {w : ℕ // Path t1 400039999 271655034 w} :=
  ⟨373846179, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_160 : {w : ℕ // Path t1 400039999 373846179 w} :=
  ⟨32208807, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_161 : {w : ℕ // Path t1 400039999 32208807 w} :=
  ⟨314185065, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_162 : {w : ℕ // Path t1 400039999 314185065 w} :=
  ⟨248497003, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_163 : {w : ℕ // Path t1 400039999 248497003 w} :=
  ⟨81851651, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_164 : {w : ℕ // Path t1 400039999 81851651 w} :=
  ⟨189123512, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_165 : {w : ℕ // Path t1 400039999 189123512 w} :=
  ⟨228385324, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_166 : {w : ℕ // Path t1 400039999 228385324 w} :=
  ⟨282461224, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_167 : {w : ℕ // Path t1 400039999 282461224 w} :=
  ⟨53958010, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_168 : {w : ℕ // Path t1 400039999 53958010 w} :=
  ⟨389060445, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_169 : {w : ℕ // Path t1 400039999 389060445 w} :=
  ⟨346676723, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_170 : {w : ℕ // Path t1 400039999 346676723 w} :=
  ⟨355425330, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_171 : {w : ℕ // Path t1 400039999 355425330 w} :=
  ⟨182848364, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_172 : {w : ℕ // Path t1 400039999 182848364 w} :=
  ⟨267479983, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_173 : {w : ℕ // Path t1 400039999 267479983 w} :=
  ⟨175951471, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_174 : {w : ℕ // Path t1 400039999 175951471 w} :=
  ⟨88889509, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_175 : {w : ℕ // Path t1 400039999 88889509 w} :=
  ⟨22577513, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_176 : {w : ℕ // Path t1 400039999 22577513 w} :=
  ⟨73110783, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_177 : {w : ℕ // Path t1 400039999 73110783 w} :=
  ⟨395640187, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_178 : {w : ℕ // Path t1 400039999 395640187 w} :=
  ⟨360065511, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_179 : {w : ℕ // Path t1 400039999 360065511 w} :=
  ⟨37615800, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_180 : {w : ℕ // Path t1 400039999 37615800 w} :=
  ⟨209573904, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_181 : {w : ℕ // Path t1 400039999 209573904 w} :=
  ⟨255620063, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_182 : {w : ℕ // Path t1 400039999 255620063 w} :=
  ⟨387323917, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_183 : {w : ℕ // Path t1 400039999 387323917 w} :=
  ⟨275741783, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_184 : {w : ℕ // Path t1 400039999 275741783 w} :=
  ⟨364123491, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_185 : {w : ℕ // Path t1 400039999 364123491 w} :=
  ⟨205792494, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_186 : {w : ℕ // Path t1 400039999 205792494 w} :=
  ⟨227759345, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_187 : {w : ℕ // Path t1 400039999 227759345 w} :=
  ⟨383999446, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_188 : {w : ℕ // Path t1 400039999 383999446 w} :=
  ⟨125874594, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_189 : {w : ℕ // Path t1 400039999 125874594 w} :=
  ⟨316896786, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_190 : {w : ℕ // Path t1 400039999 316896786 w} :=
  ⟨205274958, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_191 : {w : ℕ // Path t1 400039999 205274958 w} :=
  ⟨107838675, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_192 : {w : ℕ // Path t1 400039999 107838675 w} :=
  ⟨111669135, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_193 : {w : ℕ // Path t1 400039999 111669135 w} :=
  ⟨164459938, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_194 : {w : ℕ // Path t1 400039999 164459938 w} :=
  ⟨120616393, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_195 : {w : ℕ // Path t1 400039999 120616393 w} :=
  ⟨175192637, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_196 : {w : ℕ // Path t1 400039999 175192637 w} :=
  ⟨243472361, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_197 : {w : ℕ // Path t1 400039999 243472361 w} :=
  ⟨142904147, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_198 : {w : ℕ // Path t1 400039999 142904147 w} :=
  ⟨367661207, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_199 : {w : ℕ // Path t1 400039999 367661207 w} :=
  ⟨327327327, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_200 : {w : ℕ // Path t1 400039999 327327327 w} :=
  ⟨296532778, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_201 : {w : ℕ // Path t1 400039999 296532778 w} :=
  ⟨340590419, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_202 : {w : ℕ // Path t1 400039999 340590419 w} :=
  ⟨264673374, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_203 : {w : ℕ // Path t1 400039999 264673374 w} :=
  ⟨179727350, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_204 : {w : ℕ // Path t1 400039999 179727350 w} :=
  ⟨102847347, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_205 : {w : ℕ // Path t1 400039999 102847347 w} :=
  ⟨19618639, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_206 : {w : ℕ // Path t1 400039999 19618639 w} :=
  ⟨112307287, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_207 : {w : ℕ // Path t1 400039999 112307287 w} :=
  ⟨362046349, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_208 : {w : ℕ // Path t1 400039999 362046349 w} :=
  ⟨292352608, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_209 : {w : ℕ // Path t1 400039999 292352608 w} :=
  ⟨258742468, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_210 : {w : ℕ // Path t1 400039999 258742468 w} :=
  ⟨200712360, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_211 : {w : ℕ // Path t1 400039999 200712360 w} :=
  ⟨167101099, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_212 : {w : ℕ // Path t1 400039999 167101099 w} :=
  ⟨162509805, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_213 : {w : ℕ // Path t1 400039999 162509805 w} :=
  ⟨113223207, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_214 : {w : ℕ // Path t1 400039999 113223207 w} :=
  ⟨269097773, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_215 : {w : ℕ // Path t1 400039999 269097773 w} :=
  ⟨105813074, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_216 : {w : ℕ // Path t1 400039999 105813074 w} :=
  ⟨22280677, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_217 : {w : ℕ // Path t1 400039999 22280677 w} :=
  ⟨171140573, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_218 : {w : ℕ // Path t1 400039999 171140573 w} :=
  ⟨61629315, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_219 : {w : ℕ // Path t1 400039999 61629315 w} :=
  ⟨201468746, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_220 : {w : ℕ // Path t1 400039999 201468746 w} :=
  ⟨364717093, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_221 : {w : ℕ // Path t1 400039999 364717093 w} :=
  ⟨372771164, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_222 : {w : ℕ // Path t1 400039999 372771164 w} :=
  ⟨222925500, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_223 : {w : ℕ // Path t1 400039999 222925500 w} :=
  ⟨282827193, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_224 : {w : ℕ // Path t1 400039999 282827193 w} :=
  ⟨99880386, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_225 : {w : ℕ // Path t1 400039999 99880386 w} :=
  ⟨97109512, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_226 : {w : ℕ // Path t1 400039999 97109512 w} :=
  ⟨236341962, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_227 : {w : ℕ // Path t1 400039999 236341962 w} :=
  ⟨376403063, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_228 : {w : ℕ // Path t1 400039999 376403063 w} :=
  ⟨10759826, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_229 : {w : ℕ // Path t1 400039999 10759826 w} :=
  ⟨208946713, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_230 : {w : ℕ // Path t1 400039999 208946713 w} :=
  ⟨397125915, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_231 : {w : ℕ // Path t1 400039999 397125915 w} :=
  ⟨73024504, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_232 : {w : ℕ // Path t1 400039999 73024504 w} :=
  ⟨138883560, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_233 : {w : ℕ // Path t1 400039999 138883560 w} :=
  ⟨183751667, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_234 : {w : ℕ // Path t1 400039999 183751667 w} :=
  ⟨137910409, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_235 : {w : ℕ // Path t1 400039999 137910409 w} :=
  ⟨331473889, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_236 : {w : ℕ // Path t1 400039999 331473889 w} :=
  ⟨355064883, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_237 : {w : ℕ // Path t1 400039999 355064883 w} :=
  ⟨175189129, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_238 : {w : ℕ // Path t1 400039999 175189129 w} :=
  ⟨68604704, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_239 : {w : ℕ // Path t1 400039999 68604704 w} :=
  ⟨202986823, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_240 : {w : ℕ // Path t1 400039999 202986823 w} :=
  ⟨93610101, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_241 : {w : ℕ // Path t1 400039999 93610101 w} :=
  ⟨373129487, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_242 : {w : ℕ // Path t1 400039999 373129487 w} :=
  ⟨176420246, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_243 : {w : ℕ // Path t1 400039999 176420246 w} :=
  ⟨295035610, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_244 : {w : ℕ // Path t1 400039999 295035610 w} :=
  ⟨355598010, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_245 : {w : ℕ // Path t1 400039999 355598010 w} :=
  ⟨77333085, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_246 : {w : ℕ // Path t1 400039999 77333085 w} :=
  ⟨268122013, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_247 : {w : ℕ // Path t1 400039999 268122013 w} :=
  ⟨170501855, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_248 : {w : ℕ // Path t1 400039999 170501855 w} :=
  ⟨315974925, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_249 : {w : ℕ // Path t1 400039999 315974925 w} :=
  ⟨19460605, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_250 : {w : ℕ // Path t1 400039999 19460605 w} :=
  ⟨180186260, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_251 : {w : ℕ // Path t1 400039999 180186260 w} :=
  ⟨325699494, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_252 : {w : ℕ // Path t1 400039999 325699494 w} :=
  ⟨286854258, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_253 : {w : ℕ // Path t1 400039999 286854258 w} :=
  ⟨68859564, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_254 : {w : ℕ // Path t1 400039999 68859564 w} :=
  ⟨399776621, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_255 : {w : ℕ // Path t1 400039999 399776621 w} :=
  ⟨220624574, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_256 : {w : ℕ // Path t1 400039999 220624574 w} :=
  ⟨353392548, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_257 : {w : ℕ // Path t1 400039999 353392548 w} :=
  ⟨325171370, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_258 : {w : ℕ // Path t1 400039999 325171370 w} :=
  ⟨178663048, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_259 : {w : ℕ // Path t1 400039999 178663048 w} :=
  ⟨215139656, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_260 : {w : ℕ // Path t1 400039999 215139656 w} :=
  ⟨276774521, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_261 : {w : ℕ // Path t1 400039999 276774521 w} :=
  ⟨310334484, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_262 : {w : ℕ // Path t1 400039999 310334484 w} :=
  ⟨247072140, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_263 : {w : ℕ // Path t1 400039999 247072140 w} :=
  ⟨285968249, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_264 : {w : ℕ // Path t1 400039999 285968249 w} :=
  ⟨285818665, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_265 : {w : ℕ // Path t1 400039999 285818665 w} :=
  ⟨240298342, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_266 : {w : ℕ // Path t1 400039999 240298342 w} :=
  ⟨302731979, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_267 : {w : ℕ // Path t1 400039999 302731979 w} :=
  ⟨181793527, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_268 : {w : ℕ // Path t1 400039999 181793527 w} :=
  ⟨377482636, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_269 : {w : ℕ // Path t1 400039999 377482636 w} :=
  ⟨12917046, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_270 : {w : ℕ // Path t1 400039999 12917046 w} :=
  ⟨236498425, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_271 : {w : ℕ // Path t1 400039999 236498425 w} :=
  ⟨190509598, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_272 : {w : ℕ // Path t1 400039999 190509598 w} :=
  ⟨156120981, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_273 : {w : ℕ // Path t1 400039999 156120981 w} :=
  ⟨167302252, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_274 : {w : ℕ // Path t1 400039999 167302252 w} :=
  ⟨354783724, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_275 : {w : ℕ // Path t1 400039999 354783724 w} :=
  ⟨43306129, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_276 : {w : ℕ // Path t1 400039999 43306129 w} :=
  ⟨108850060, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_277 : {w : ℕ // Path t1 400039999 108850060 w} :=
  ⟨357429418, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_278 : {w : ℕ // Path t1 400039999 357429418 w} :=
  ⟨62192410, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_279 : {w : ℕ // Path t1 400039999 62192410 w} :=
  ⟨390345872, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_280 : {w : ℕ // Path t1 400039999 390345872 w} :=
  ⟨175059792, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_281 : {w : ℕ // Path t1 400039999 175059792 w} :=
  ⟨384803930, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_282 : {w : ℕ // Path t1 400039999 384803930 w} :=
  ⟨38138024, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_283 : {w : ℕ // Path t1 400039999 38138024 w} :=
  ⟨196802898, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_284 : {w : ℕ // Path t1 400039999 196802898 w} :=
  ⟨300300444, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_285 : {w : ℕ // Path t1 400039999 300300444 w} :=
  ⟨224157122, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_286 : {w : ℕ // Path t1 400039999 224157122 w} :=
  ⟨92869164, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_287 : {w : ℕ // Path t1 400039999 92869164 w} :=
  ⟨278955277, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_288 : {w : ℕ // Path t1 400039999 278955277 w} :=
  ⟨360059584, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_289 : {w : ℕ // Path t1 400039999 360059584 w} :=
  ⟨345545754, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_290 : {w : ℕ // Path t1 400039999 345545754 w} :=
  ⟨40773822, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_291 : {w : ℕ // Path t1 400039999 40773822 w} :=
  ⟨390821621, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_292 : {w : ℕ // Path t1 400039999 390821621 w} :=
  ⟨93677822, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_293 : {w : ℕ // Path t1 400039999 93677822 w} :=
  ⟨340562852, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_294 : {w : ℕ // Path t1 400039999 340562852 w} :=
  ⟨242332287, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_295 : {w : ℕ // Path t1 400039999 242332287 w} :=
  ⟨99107976, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_296 : {w : ℕ // Path t1 400039999 99107976 w} :=
  ⟨349713638, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_297 : {w : ℕ // Path t1 400039999 349713638 w} :=
  ⟨40077358, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_298 : {w : ℕ // Path t1 400039999 40077358 w} :=
  ⟨77413526, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_299 : {w : ℕ // Path t1 400039999 77413526 w} :=
  ⟨73357190, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_300 : {w : ℕ // Path t1 400039999 73357190 w} :=
  ⟨299740937, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_301 : {w : ℕ // Path t1 400039999 299740937 w} :=
  ⟨198435541, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_302 : {w : ℕ // Path t1 400039999 198435541 w} :=
  ⟨111761453, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_303 : {w : ℕ // Path t1 400039999 111761453 w} :=
  ⟨114091548, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_304 : {w : ℕ // Path t1 400039999 114091548 w} :=
  ⟨239816374, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_305 : {w : ℕ // Path t1 400039999 239816374 w} :=
  ⟨3698891, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_306 : {w : ℕ // Path t1 400039999 3698891 w} :=
  ⟨151598741, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_307 : {w : ℕ // Path t1 400039999 151598741 w} :=
  ⟨282701981, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_308 : {w : ℕ // Path t1 400039999 282701981 w} :=
  ⟨369215776, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_309 : {w : ℕ // Path t1 400039999 369215776 w} :=
  ⟨216926851, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_310 : {w : ℕ // Path t1 400039999 216926851 w} :=
  ⟨236610338, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_311 : {w : ℕ // Path t1 400039999 236610338 w} :=
  ⟨100708399, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_312 : {w : ℕ // Path t1 400039999 100708399 w} :=
  ⟨73556491, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_313 : {w : ℕ // Path t1 400039999 73556491 w} :=
  ⟨269489328, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_314 : {w : ℕ // Path t1 400039999 269489328 w} :=
  ⟨98884653, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_315 : {w : ℕ // Path t1 400039999 98884653 w} :=
  ⟨178314764, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_316 : {w : ℕ // Path t1 400039999 178314764 w} :=
  ⟨191574411, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_317 : {w : ℕ // Path t1 400039999 191574411 w} :=
  ⟨57196883, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_318 : {w : ℕ // Path t1 400039999 57196883 w} :=
  ⟨226420684, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_319 : {w : ℕ // Path t1 400039999 226420684 w} :=
  ⟨308989036, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_320 : {w : ℕ // Path t1 400039999 308989036 w} :=
  ⟨91775610, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_321 : {w : ℕ // Path t1 400039999 91775610 w} :=
  ⟨350150760, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_322 : {w : ℕ // Path t1 400039999 350150760 w} :=
  ⟨256243684, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_323 : {w : ℕ // Path t1 400039999 256243684 w} :=
  ⟨107535823, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_324 : {w : ℕ // Path t1 400039999 107535823 w} :=
  ⟨13250722, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_325 : {w : ℕ // Path t1 400039999 13250722 w} :=
  ⟨10454471, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_326 : {w : ℕ // Path t1 400039999 10454471 w} :=
  ⟨71051421, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_327 : {w : ℕ // Path t1 400039999 71051421 w} :=
  ⟨185557524, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_328 : {w : ℕ // Path t1 400039999 185557524 w} :=
  ⟨338687466, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_329 : {w : ℕ // Path t1 400039999 338687466 w} :=
  ⟨335401181, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_330 : {w : ℕ // Path t1 400039999 335401181 w} :=
  ⟨378011429, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_331 : {w : ℕ // Path t1 400039999 378011429 w} :=
  ⟨87653236, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_332 : {w : ℕ // Path t1 400039999 87653236 w} :=
  ⟨15857579, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_333 : {w : ℕ // Path t1 400039999 15857579 w} :=
  ⟨6909185, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_334 : {w : ℕ // Path t1 400039999 6909185 w} :=
  ⟨384049493, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_335 : {w : ℕ // Path t1 400039999 384049493 w} :=
  ⟨229179667, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_336 : {w : ℕ // Path t1 400039999 229179667 w} :=
  ⟨111798297, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_337 : {w : ℕ // Path t1 400039999 111798297 w} :=
  ⟨292465163, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_338 : {w : ℕ // Path t1 400039999 292465163 w} :=
  ⟨84803400, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_339 : {w : ℕ // Path t1 400039999 84803400 w} :=
  ⟨157301161, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_340 : {w : ℕ // Path t1 400039999 157301161 w} :=
  ⟨72635446, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_341 : {w : ℕ // Path t1 400039999 72635446 w} :=
  ⟨365344655, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_342 : {w : ℕ // Path t1 400039999 365344655 w} :=
  ⟨26117586, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_343 : {w : ℕ // Path t1 400039999 26117586 w} :=
  ⟨314847256, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_344 : {w : ℕ // Path t1 400039999 314847256 w} :=
  ⟨369374269, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_345 : {w : ℕ // Path t1 400039999 369374269 w} :=
  ⟨83672757, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_346 : {w : ℕ // Path t1 400039999 83672757 w} :=
  ⟨210097821, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_347 : {w : ℕ // Path t1 400039999 210097821 w} :=
  ⟨99182199, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_348 : {w : ℕ // Path t1 400039999 99182199 w} :=
  ⟨14183283, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_349 : {w : ℕ // Path t1 400039999 14183283 w} :=
  ⟨204081589, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_350 : {w : ℕ // Path t1 400039999 204081589 w} :=
  ⟨196983970, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_351 : {w : ℕ // Path t1 400039999 196983970 w} :=
  ⟨306110935, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_352 : {w : ℕ // Path t1 400039999 306110935 w} :=
  ⟨364094764, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_353 : {w : ℕ // Path t1 400039999 364094764 w} :=
  ⟨349929392, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_354 : {w : ℕ // Path t1 400039999 349929392 w} :=
  ⟨384215881, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_355 : {w : ℕ // Path t1 400039999 384215881 w} :=
  ⟨327882706, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_356 : {w : ℕ // Path t1 400039999 327882706 w} :=
  ⟨161220488, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_357 : {w : ℕ // Path t1 400039999 161220488 w} :=
  ⟨363077976, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_358 : {w : ℕ // Path t1 400039999 363077976 w} :=
  ⟨379705330, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_359 : {w : ℕ // Path t1 400039999 379705330 w} :=
  ⟨15819486, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_360 : {w : ℕ // Path t1 400039999 15819486 w} :=
  ⟨340239026, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_361 : {w : ℕ // Path t1 400039999 340239026 w} :=
  ⟨250029710, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_362 : {w : ℕ // Path t1 400039999 250029710 w} :=
  ⟨343427117, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_363 : {w : ℕ // Path t1 400039999 343427117 w} :=
  ⟨317384273, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_364 : {w : ℕ // Path t1 400039999 317384273 w} :=
  ⟨183720890, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_365 : {w : ℕ // Path t1 400039999 183720890 w} :=
  ⟨104732570, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_366 : {w : ℕ // Path t1 400039999 104732570 w} :=
  ⟨25339779, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_367 : {w : ℕ // Path t1 400039999 25339779 w} :=
  ⟨39411840, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_368 : {w : ℕ // Path t1 400039999 39411840 w} :=
  ⟨186126247, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_369 : {w : ℕ // Path t1 400039999 186126247 w} :=
  ⟨116632390, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_370 : {w : ℕ // Path t1 400039999 116632390 w} :=
  ⟨103671710, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_371 : {w : ℕ // Path t1 400039999 103671710 w} :=
  ⟨182869145, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_372 : {w : ℕ // Path t1 400039999 182869145 w} :=
  ⟨369061733, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_373 : {w : ℕ // Path t1 400039999 369061733 w} :=
  ⟨316950595, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_374 : {w : ℕ // Path t1 400039999 316950595 w} :=
  ⟨336445465, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_375 : {w : ℕ // Path t1 400039999 336445465 w} :=
  ⟨317069358, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_376 : {w : ℕ // Path t1 400039999 317069358 w} :=
  ⟨370596075, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_377 : {w : ℕ // Path t1 400039999 370596075 w} :=
  ⟨42390643, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_378 : {w : ℕ // Path t1 400039999 42390643 w} :=
  ⟨105304602, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_379 : {w : ℕ // Path t1 400039999 105304602 w} :=
  ⟨367068832, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_380 : {w : ℕ // Path t1 400039999 367068832 w} :=
  ⟨223913438, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_381 : {w : ℕ // Path t1 400039999 223913438 w} :=
  ⟨367869988, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_382 : {w : ℕ // Path t1 400039999 367869988 w} :=
  ⟨267959721, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_383 : {w : ℕ // Path t1 400039999 267959721 w} :=
  ⟨194074673, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_384 : {w : ℕ // Path t1 400039999 194074673 w} :=
  ⟨39805958, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_385 : {w : ℕ // Path t1 400039999 39805958 w} :=
  ⟨23451526, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_386 : {w : ℕ // Path t1 400039999 23451526 w} :=
  ⟨189961365, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_387 : {w : ℕ // Path t1 400039999 189961365 w} :=
  ⟨46363323, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_388 : {w : ℕ // Path t1 400039999 46363323 w} :=
  ⟨328963451, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_389 : {w : ℕ // Path t1 400039999 328963451 w} :=
  ⟨369221578, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_390 : {w : ℕ // Path t1 400039999 369221578 w} :=
  ⟨169230072, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_391 : {w : ℕ // Path t1 400039999 169230072 w} :=
  ⟨171788961, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_392 : {w : ℕ // Path t1 400039999 171788961 w} :=
  ⟨140114217, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_393 : {w : ℕ // Path t1 400039999 140114217 w} :=
  ⟨113581127, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_394 : {w : ℕ // Path t1 400039999 113581127 w} :=
  ⟨173420522, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_395 : {w : ℕ // Path t1 400039999 173420522 w} :=
  ⟨350142671, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_396 : {w : ℕ // Path t1 400039999 350142671 w} :=
  ⟨166221911, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_397 : {w : ℕ // Path t1 400039999 166221911 w} :=
  ⟨169053161, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_398 : {w : ℕ // Path t1 400039999 169053161 w} :=
  ⟨136966712, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_399 : {w : ℕ // Path t1 400039999 136966712 w} :=
  ⟨20731740, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_400 : {w : ℕ // Path t1 400039999 20731740 w} :=
  ⟨364074436, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_401 : {w : ℕ // Path t1 400039999 364074436 w} :=
  ⟨242502968, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_402 : {w : ℕ // Path t1 400039999 242502968 w} :=
  ⟨50210218, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_403 : {w : ℕ // Path t1 400039999 50210218 w} :=
  ⟨198276432, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_404 : {w : ℕ // Path t1 400039999 198276432 w} :=
  ⟨96627053, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_405 : {w : ℕ // Path t1 400039999 96627053 w} :=
  ⟨204216435, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_406 : {w : ℕ // Path t1 400039999 204216435 w} :=
  ⟨12492065, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_407 : {w : ℕ // Path t1 400039999 12492065 w} :=
  ⟨104265126, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_408 : {w : ℕ // Path t1 400039999 104265126 w} :=
  ⟨219627100, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_409 : {w : ℕ // Path t1 400039999 219627100 w} :=
  ⟨392179591, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_410 : {w : ℕ // Path t1 400039999 392179591 w} :=
  ⟨118923186, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_411 : {w : ℕ // Path t1 400039999 118923186 w} :=
  ⟨11409420, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_412 : {w : ℕ // Path t1 400039999 11409420 w} :=
  ⟨285565665, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_413 : {w : ℕ // Path t1 400039999 285565665 w} :=
  ⟨374359592, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_414 : {w : ℕ // Path t1 400039999 374359592 w} :=
  ⟨305874490, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_415 : {w : ℕ // Path t1 400039999 305874490 w} :=
  ⟨244058865, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_416 : {w : ℕ // Path t1 400039999 244058865 w} :=
  ⟨20590521, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_417 : {w : ℕ // Path t1 400039999 20590521 w} :=
  ⟨145391541, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_418 : {w : ℕ // Path t1 400039999 145391541 w} :=
  ⟨13030856, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_419 : {w : ℕ // Path t1 400039999 13030856 w} :=
  ⟨252297772, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_420 : {w : ℕ // Path t1 400039999 252297772 w} :=
  ⟨219718186, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_421 : {w : ℕ // Path t1 400039999 219718186 w} :=
  ⟨395367154, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_422 : {w : ℕ // Path t1 400039999 395367154 w} :=
  ⟨317736629, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_423 : {w : ℕ // Path t1 400039999 317736629 w} :=
  ⟨360389756, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_424 : {w : ℕ // Path t1 400039999 360389756 w} :=
  ⟨187207851, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_425 : {w : ℕ // Path t1 400039999 187207851 w} :=
  ⟨353228935, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_426 : {w : ℕ // Path t1 400039999 353228935 w} :=
  ⟨106413678, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_427 : {w : ℕ // Path t1 400039999 106413678 w} :=
  ⟨221356263, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_428 : {w : ℕ // Path t1 400039999 221356263 w} :=
  ⟨29131962, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_429 : {w : ℕ // Path t1 400039999 29131962 w} :=
  ⟨144577391, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_430 : {w : ℕ // Path t1 400039999 144577391 w} :=
  ⟨333643910, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_431 : {w : ℕ // Path t1 400039999 333643910 w} :=
  ⟨93740094, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_432 : {w : ℕ // Path t1 400039999 93740094 w} :=
  ⟨296153722, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_433 : {w : ℕ // Path t1 400039999 296153722 w} :=
  ⟨221114789, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_434 : {w : ℕ // Path t1 400039999 221114789 w} :=
  ⟨381217802, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_435 : {w : ℕ // Path t1 400039999 381217802 w} :=
  ⟨344669376, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_436 : {w : ℕ // Path t1 400039999 344669376 w} :=
  ⟨29937409, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_437 : {w : ℕ // Path t1 400039999 29937409 w} :=
  ⟨345836505, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_438 : {w : ℕ // Path t1 400039999 345836505 w} :=
  ⟨224582191, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_439 : {w : ℕ // Path t1 400039999 224582191 w} :=
  ⟨260495827, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_440 : {w : ℕ // Path t1 400039999 260495827 w} :=
  ⟨329512584, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_441 : {w : ℕ // Path t1 400039999 329512584 w} :=
  ⟨332634715, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_442 : {w : ℕ // Path t1 400039999 332634715 w} :=
  ⟨136382941, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_443 : {w : ℕ // Path t1 400039999 136382941 w} :=
  ⟨292017460, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_444 : {w : ℕ // Path t1 400039999 292017460 w} :=
  ⟨10594258, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_445 : {w : ℕ // Path t1 400039999 10594258 w} :=
  ⟨34533091, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_446 : {w : ℕ // Path t1 400039999 34533091 w} :=
  ⟨97336270, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_447 : {w : ℕ // Path t1 400039999 97336270 w} :=
  ⟨38140894, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_448 : {w : ℕ // Path t1 400039999 38140894 w} :=
  ⟨388735554, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_449 : {w : ℕ // Path t1 400039999 388735554 w} :=
  ⟨380658685, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_450 : {w : ℕ // Path t1 400039999 380658685 w} :=
  ⟨329550907, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_451 : {w : ℕ // Path t1 400039999 329550907 w} :=
  ⟨56553147, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_452 : {w : ℕ // Path t1 400039999 56553147 w} :=
  ⟨148956095, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_453 : {w : ℕ // Path t1 400039999 148956095 w} :=
  ⟨264320831, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_454 : {w : ℕ // Path t1 400039999 264320831 w} :=
  ⟨173599642, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_455 : {w : ℕ // Path t1 400039999 173599642 w} :=
  ⟨250811439, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_456 : {w : ℕ // Path t1 400039999 250811439 w} :=
  ⟨310531762, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_457 : {w : ℕ // Path t1 400039999 310531762 w} :=
  ⟨313811377, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_458 : {w : ℕ // Path t1 400039999 313811377 w} :=
  ⟨85917733, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_459 : {w : ℕ // Path t1 400039999 85917733 w} :=
  ⟨165636496, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_460 : {w : ℕ // Path t1 400039999 165636496 w} :=
  ⟨162254850, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_461 : {w : ℕ // Path t1 400039999 162254850 w} :=
  ⟨276317376, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_462 : {w : ℕ // Path t1 400039999 276317376 w} :=
  ⟨122148514, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_463 : {w : ℕ // Path t1 400039999 122148514 w} :=
  ⟨160159540, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_464 : {w : ℕ // Path t1 400039999 160159540 w} :=
  ⟨137690269, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_465 : {w : ℕ // Path t1 400039999 137690269 w} :=
  ⟨173293386, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_466 : {w : ℕ // Path t1 400039999 173293386 w} :=
  ⟨393105474, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_467 : {w : ℕ // Path t1 400039999 393105474 w} :=
  ⟨145856717, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_468 : {w : ℕ // Path t1 400039999 145856717 w} :=
  ⟨301095486, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_469 : {w : ℕ // Path t1 400039999 301095486 w} :=
  ⟨188811462, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_470 : {w : ℕ // Path t1 400039999 188811462 w} :=
  ⟨13421368, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_471 : {w : ℕ // Path t1 400039999 13421368 w} :=
  ⟨287165504, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_472 : {w : ℕ // Path t1 400039999 287165504 w} :=
  ⟨166740985, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_473 : {w : ℕ // Path t1 400039999 166740985 w} :=
  ⟨107761310, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_474 : {w : ℕ // Path t1 400039999 107761310 w} :=
  ⟨322157237, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_475 : {w : ℕ // Path t1 400039999 322157237 w} :=
  ⟨84118649, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_476 : {w : ℕ // Path t1 400039999 84118649 w} :=
  ⟨79281206, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_477 : {w : ℕ // Path t1 400039999 79281206 w} :=
  ⟨302278532, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_478 : {w : ℕ // Path t1 400039999 302278532 w} :=
  ⟨44882158, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_479 : {w : ℕ // Path t1 400039999 44882158 w} :=
  ⟨370519928, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_480 : {w : ℕ // Path t1 400039999 370519928 w} :=
  ⟨325364773, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_481 : {w : ℕ // Path t1 400039999 325364773 w} :=
  ⟨277750938, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_482 : {w : ℕ // Path t1 400039999 277750938 w} :=
  ⟨152287736, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_483 : {w : ℕ // Path t1 400039999 152287736 w} :=
  ⟨237138853, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_484 : {w : ℕ // Path t1 400039999 237138853 w} :=
  ⟨163696168, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_485 : {w : ℕ // Path t1 400039999 163696168 w} :=
  ⟨369601779, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_486 : {w : ℕ // Path t1 400039999 369601779 w} :=
  ⟨126979742, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_487 : {w : ℕ // Path t1 400039999 126979742 w} :=
  ⟨120364288, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_488 : {w : ℕ // Path t1 400039999 120364288 w} :=
  ⟨355568052, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_489 : {w : ℕ // Path t1 400039999 355568052 w} :=
  ⟨701997, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_490 : {w : ℕ // Path t1 400039999 701997 w} :=
  ⟨289978271, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_491 : {w : ℕ // Path t1 400039999 289978271 w} :=
  ⟨268709786, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_492 : {w : ℕ // Path t1 400039999 268709786 w} :=
  ⟨340937168, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_493 : {w : ℕ // Path t1 400039999 340937168 w} :=
  ⟨381237973, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_494 : {w : ℕ // Path t1 400039999 381237973 w} :=
  ⟨379029378, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_495 : {w : ℕ // Path t1 400039999 379029378 w} :=
  ⟨247803727, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_496 : {w : ℕ // Path t1 400039999 247803727 w} :=
  ⟨194618526, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_497 : {w : ℕ // Path t1 400039999 194618526 w} :=
  ⟨394146555, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_498 : {w : ℕ // Path t1 400039999 394146555 w} :=
  ⟨338525676, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_499 : {w : ℕ // Path t1 400039999 338525676 w} :=
  ⟨52199591, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_500 : {w : ℕ // Path t1 400039999 52199591 w} :=
  ⟨382375915, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_501 : {w : ℕ // Path t1 400039999 382375915 w} :=
  ⟨66191384, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_502 : {w : ℕ // Path t1 400039999 66191384 w} :=
  ⟨327664851, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_503 : {w : ℕ // Path t1 400039999 327664851 w} :=
  ⟨45368045, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_504 : {w : ℕ // Path t1 400039999 45368045 w} :=
  ⟨190297445, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_505 : {w : ℕ // Path t1 400039999 190297445 w} :=
  ⟨324483206, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_506 : {w : ℕ // Path t1 400039999 324483206 w} :=
  ⟨31620317, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_507 : {w : ℕ // Path t1 400039999 31620317 w} :=
  ⟨115483256, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_508 : {w : ℕ // Path t1 400039999 115483256 w} :=
  ⟨258088872, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_509 : {w : ℕ // Path t1 400039999 258088872 w} :=
  ⟨112304431, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_510 : {w : ℕ // Path t1 400039999 112304431 w} :=
  ⟨378202286, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_511 : {w : ℕ // Path t1 400039999 378202286 w} :=
  ⟨3478826, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_512 : {w : ℕ // Path t1 400039999 3478826 w} :=
  ⟨7115983, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_513 : {w : ℕ // Path t1 400039999 7115983 w} :=
  ⟨30660775, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_514 : {w : ℕ // Path t1 400039999 30660775 w} :=
  ⟨29680482, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_515 : {w : ℕ // Path t1 400039999 29680482 w} :=
  ⟨38844034, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_516 : {w : ℕ // Path t1 400039999 38844034 w} :=
  ⟨379654807, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_517 : {w : ℕ // Path t1 400039999 379654807 w} :=
  ⟨262731985, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_518 : {w : ℕ // Path t1 400039999 262731985 w} :=
  ⟨173451010, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_519 : {w : ℕ // Path t1 400039999 173451010 w} :=
  ⟨347614370, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_520 : {w : ℕ // Path t1 400039999 347614370 w} :=
  ⟨154008617, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_521 : {w : ℕ // Path t1 400039999 154008617 w} :=
  ⟨92568265, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_522 : {w : ℕ // Path t1 400039999 92568265 w} :=
  ⟨17076114, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_523 : {w : ℕ // Path t1 400039999 17076114 w} :=
  ⟨287234527, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_524 : {w : ℕ // Path t1 400039999 287234527 w} :=
  ⟨320399707, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_525 : {w : ℕ // Path t1 400039999 320399707 w} :=
  ⟨125838867, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_526 : {w : ℕ // Path t1 400039999 125838867 w} :=
  ⟨381765071, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_527 : {w : ℕ // Path t1 400039999 381765071 w} :=
  ⟨13531468, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_528 : {w : ℕ // Path t1 400039999 13531468 w} :=
  ⟨285092551, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_529 : {w : ℕ // Path t1 400039999 285092551 w} :=
  ⟨128726594, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_530 : {w : ℕ // Path t1 400039999 128726594 w} :=
  ⟨369142520, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_531 : {w : ℕ // Path t1 400039999 369142520 w} :=
  ⟨354611103, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_532 : {w : ℕ // Path t1 400039999 354611103 w} :=
  ⟨354222587, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_533 : {w : ℕ // Path t1 400039999 354222587 w} :=
  ⟨209294175, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_534 : {w : ℕ // Path t1 400039999 209294175 w} :=
  ⟨293887599, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_535 : {w : ℕ // Path t1 400039999 293887599 w} :=
  ⟨145032426, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_536 : {w : ℕ // Path t1 400039999 145032426 w} :=
  ⟨326645279, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_537 : {w : ℕ // Path t1 400039999 326645279 w} :=
  ⟨368885234, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_538 : {w : ℕ // Path t1 400039999 368885234 w} :=
  ⟨399945208, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_539 : {w : ℕ // Path t1 400039999 399945208 w} :=
  ⟨331641557, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_540 : {w : ℕ // Path t1 400039999 331641557 w} :=
  ⟨373775520, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_541 : {w : ℕ // Path t1 400039999 373775520 w} :=
  ⟨377973227, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_542 : {w : ℕ // Path t1 400039999 377973227 w} :=
  ⟨326227784, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_543 : {w : ℕ // Path t1 400039999 326227784 w} :=
  ⟨370501198, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_544 : {w : ℕ // Path t1 400039999 370501198 w} :=
  ⟨251086610, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_545 : {w : ℕ // Path t1 400039999 251086610 w} :=
  ⟨29657463, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_546 : {w : ℕ // Path t1 400039999 29657463 w} :=
  ⟨12383836, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_547 : {w : ℕ // Path t1 400039999 12383836 w} :=
  ⟨248700229, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_548 : {w : ℕ // Path t1 400039999 248700229 w} :=
  ⟨161634120, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_549 : {w : ℕ // Path t1 400039999 161634120 w} :=
  ⟨220754581, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_550 : {w : ℕ // Path t1 400039999 220754581 w} :=
  ⟨174557103, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_551 : {w : ℕ // Path t1 400039999 174557103 w} :=
  ⟨254342601, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_552 : {w : ℕ // Path t1 400039999 254342601 w} :=
  ⟨246952867, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_553 : {w : ℕ // Path t1 400039999 246952867 w} :=
  ⟨28799679, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_554 : {w : ℕ // Path t1 400039999 28799679 w} :=
  ⟨271530166, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_555 : {w : ℕ // Path t1 400039999 271530166 w} :=
  ⟨57161274, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_556 : {w : ℕ // Path t1 400039999 57161274 w} :=
  ⟨192617359, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_557 : {w : ℕ // Path t1 400039999 192617359 w} :=
  ⟨150700296, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_558 : {w : ℕ // Path t1 400039999 150700296 w} :=
  ⟨395719518, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_559 : {w : ℕ // Path t1 400039999 395719518 w} :=
  ⟨285372106, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_560 : {w : ℕ // Path t1 400039999 285372106 w} :=
  ⟨101697810, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_561 : {w : ℕ // Path t1 400039999 101697810 w} :=
  ⟨164949783, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_562 : {w : ℕ // Path t1 400039999 164949783 w} :=
  ⟨355603196, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_563 : {w : ℕ // Path t1 400039999 355603196 w} :=
  ⟨246923039, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_564 : {w : ℕ // Path t1 400039999 246923039 w} :=
  ⟨334820932, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_565 : {w : ℕ // Path t1 400039999 334820932 w} :=
  ⟨353818152, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_566 : {w : ℕ // Path t1 400039999 353818152 w} :=
  ⟨233531535, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_567 : {w : ℕ // Path t1 400039999 233531535 w} :=
  ⟨4636284, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_568 : {w : ℕ // Path t1 400039999 4636284 w} :=
  ⟨167022366, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_569 : {w : ℕ // Path t1 400039999 167022366 w} :=
  ⟨320990799, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_570 : {w : ℕ // Path t1 400039999 320990799 w} :=
  ⟨42734769, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_571 : {w : ℕ // Path t1 400039999 42734769 w} :=
  ⟨143924556, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_572 : {w : ℕ // Path t1 400039999 143924556 w} :=
  ⟨259982015, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_573 : {w : ℕ // Path t1 400039999 259982015 w} :=
  ⟨273320424, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_574 : {w : ℕ // Path t1 400039999 273320424 w} :=
  ⟨273317127, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_575 : {w : ℕ // Path t1 400039999 273317127 w} :=
  ⟨23801507, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_576 : {w : ℕ // Path t1 400039999 23801507 w} :=
  ⟨70480626, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_577 : {w : ℕ // Path t1 400039999 70480626 w} :=
  ⟨249833547, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_578 : {w : ℕ // Path t1 400039999 249833547 w} :=
  ⟨359558860, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_579 : {w : ℕ // Path t1 400039999 359558860 w} :=
  ⟨52473504, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_580 : {w : ℕ // Path t1 400039999 52473504 w} :=
  ⟨350757146, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_581 : {w : ℕ // Path t1 400039999 350757146 w} :=
  ⟨70916754, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_582 : {w : ℕ // Path t1 400039999 70916754 w} :=
  ⟨152294288, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_583 : {w : ℕ // Path t1 400039999 152294288 w} :=
  ⟨101413578, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_584 : {w : ℕ // Path t1 400039999 101413578 w} :=
  ⟨64235097, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_585 : {w : ℕ // Path t1 400039999 64235097 w} :=
  ⟨87686671, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_586 : {w : ℕ // Path t1 400039999 87686671 w} :=
  ⟨106084536, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_587 : {w : ℕ // Path t1 400039999 106084536 w} :=
  ⟨45095642, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_588 : {w : ℕ // Path t1 400039999 45095642 w} :=
  ⟨130226603, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_589 : {w : ℕ // Path t1 400039999 130226603 w} :=
  ⟨32506304, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_590 : {w : ℕ // Path t1 400039999 32506304 w} :=
  ⟨221897161, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_591 : {w : ℕ // Path t1 400039999 221897161 w} :=
  ⟨248930445, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_592 : {w : ℕ // Path t1 400039999 248930445 w} :=
  ⟨391997059, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_593 : {w : ℕ // Path t1 400039999 391997059 w} :=
  ⟨277653982, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_594 : {w : ℕ // Path t1 400039999 277653982 w} :=
  ⟨142392921, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_595 : {w : ℕ // Path t1 400039999 142392921 w} :=
  ⟨287079729, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_596 : {w : ℕ // Path t1 400039999 287079729 w} :=
  ⟨224249210, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_597 : {w : ℕ // Path t1 400039999 224249210 w} :=
  ⟨95989934, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_598 : {w : ℕ // Path t1 400039999 95989934 w} :=
  ⟨131790028, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_599 : {w : ℕ // Path t1 400039999 131790028 w} :=
  ⟨295772836, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_600 : {w : ℕ // Path t1 400039999 295772836 w} :=
  ⟨46429779, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_601 : {w : ℕ // Path t1 400039999 46429779 w} :=
  ⟨165286827, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_602 : {w : ℕ // Path t1 400039999 165286827 w} :=
  ⟨105194913, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_603 : {w : ℕ // Path t1 400039999 105194913 w} :=
  ⟨272584545, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_604 : {w : ℕ // Path t1 400039999 272584545 w} :=
  ⟨97978375, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_605 : {w : ℕ // Path t1 400039999 97978375 w} :=
  ⟨237230541, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_606 : {w : ℕ // Path t1 400039999 237230541 w} :=
  ⟨338284977, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_607 : {w : ℕ // Path t1 400039999 338284977 w} :=
  ⟨241219904, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_608 : {w : ℕ // Path t1 400039999 241219904 w} :=
  ⟨171685401, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_609 : {w : ℕ // Path t1 400039999 171685401 w} :=
  ⟨389128148, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_610 : {w : ℕ // Path t1 400039999 389128148 w} :=
  ⟨261009959, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_611 : {w : ℕ // Path t1 400039999 261009959 w} :=
  ⟨202174767, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_612 : {w : ℕ // Path t1 400039999 202174767 w} :=
  ⟨21099676, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_613 : {w : ℕ // Path t1 400039999 21099676 w} :=
  ⟨317812594, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_614 : {w : ℕ // Path t1 400039999 317812594 w} :=
  ⟨232060644, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_615 : {w : ℕ // Path t1 400039999 232060644 w} :=
  ⟨272257838, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_616 : {w : ℕ // Path t1 400039999 272257838 w} :=
  ⟨255055808, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_617 : {w : ℕ // Path t1 400039999 255055808 w} :=
  ⟨230497552, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_618 : {w : ℕ // Path t1 400039999 230497552 w} :=
  ⟨200395199, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_619 : {w : ℕ // Path t1 400039999 200395199 w} :=
  ⟨283462211, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_620 : {w : ℕ // Path t1 400039999 283462211 w} :=
  ⟨236945974, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_621 : {w : ℕ // Path t1 400039999 236945974 w} :=
  ⟨44568044, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_622 : {w : ℕ // Path t1 400039999 44568044 w} :=
  ⟨233983727, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_623 : {w : ℕ // Path t1 400039999 233983727 w} :=
  ⟨78356196, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_624 : {w : ℕ // Path t1 400039999 78356196 w} :=
  ⟨204213217, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_625 : {w : ℕ // Path t1 400039999 204213217 w} :=
  ⟨204812846, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_626 : {w : ℕ // Path t1 400039999 204812846 w} :=
  ⟨65050611, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_627 : {w : ℕ // Path t1 400039999 65050611 w} :=
  ⟨349535362, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_628 : {w : ℕ // Path t1 400039999 349535362 w} :=
  ⟨156537233, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_629 : {w : ℕ // Path t1 400039999 156537233 w} :=
  ⟨279801026, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_630 : {w : ℕ // Path t1 400039999 279801026 w} :=
  ⟨99259052, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_631 : {w : ℕ // Path t1 400039999 99259052 w} :=
  ⟨259703339, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_632 : {w : ℕ // Path t1 400039999 259703339 w} :=
  ⟨351004174, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_633 : {w : ℕ // Path t1 400039999 351004174 w} :=
  ⟨376155992, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_634 : {w : ℕ // Path t1 400039999 376155992 w} :=
  ⟨231655982, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_635 : {w : ℕ // Path t1 400039999 231655982 w} :=
  ⟨208039240, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_636 : {w : ℕ // Path t1 400039999 208039240 w} :=
  ⟨15921046, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_637 : {w : ℕ // Path t1 400039999 15921046 w} :=
  ⟨81822348, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_638 : {w : ℕ // Path t1 400039999 81822348 w} :=
  ⟨9904473, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_639 : {w : ℕ // Path t1 400039999 9904473 w} :=
  ⟨354929861, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_640 : {w : ℕ // Path t1 400039999 354929861 w} :=
  ⟨173322389, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_641 : {w : ℕ // Path t1 400039999 173322389 w} :=
  ⟨232794463, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_642 : {w : ℕ // Path t1 400039999 232794463 w} :=
  ⟨126754848, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_643 : {w : ℕ // Path t1 400039999 126754848 w} :=
  ⟨336189019, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_644 : {w : ℕ // Path t1 400039999 336189019 w} :=
  ⟨398810411, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_645 : {w : ℕ // Path t1 400039999 398810411 w} :=
  ⟨234425314, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_646 : {w : ℕ // Path t1 400039999 234425314 w} :=
  ⟨144945327, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_647 : {w : ℕ // Path t1 400039999 144945327 w} :=
  ⟨208108070, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_648 : {w : ℕ // Path t1 400039999 208108070 w} :=
  ⟨143756461, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_649 : {w : ℕ // Path t1 400039999 143756461 w} :=
  ⟨201904427, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_650 : {w : ℕ // Path t1 400039999 201904427 w} :=
  ⟨188812544, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_651 : {w : ℕ // Path t1 400039999 188812544 w} :=
  ⟨164045973, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_652 : {w : ℕ // Path t1 400039999 164045973 w} :=
  ⟨233907203, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_653 : {w : ℕ // Path t1 400039999 233907203 w} :=
  ⟨37517229, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_654 : {w : ℕ // Path t1 400039999 37517229 w} :=
  ⟨45188216, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_655 : {w : ℕ // Path t1 400039999 45188216 w} :=
  ⟨59131696, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_656 : {w : ℕ // Path t1 400039999 59131696 w} :=
  ⟨2475172, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_657 : {w : ℕ // Path t1 400039999 2475172 w} :=
  ⟨146610753, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_658 : {w : ℕ // Path t1 400039999 146610753 w} :=
  ⟨305399122, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_659 : {w : ℕ // Path t1 400039999 305399122 w} :=
  ⟨229856667, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_660 : {w : ℕ // Path t1 400039999 229856667 w} :=
  ⟨345402705, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_661 : {w : ℕ // Path t1 400039999 345402705 w} :=
  ⟨384106105, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_662 : {w : ℕ // Path t1 400039999 384106105 w} :=
  ⟨297169939, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_663 : {w : ℕ // Path t1 400039999 297169939 w} :=
  ⟨232637800, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_664 : {w : ℕ // Path t1 400039999 232637800 w} :=
  ⟨358351792, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_665 : {w : ℕ // Path t1 400039999 358351792 w} :=
  ⟨309347007, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_666 : {w : ℕ // Path t1 400039999 309347007 w} :=
  ⟨268862547, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_667 : {w : ℕ // Path t1 400039999 268862547 w} :=
  ⟨391905834, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_668 : {w : ℕ // Path t1 400039999 391905834 w} :=
  ⟨339852281, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_669 : {w : ℕ // Path t1 400039999 339852281 w} :=
  ⟨281491771, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_670 : {w : ℕ // Path t1 400039999 281491771 w} :=
  ⟨253985446, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_671 : {w : ℕ // Path t1 400039999 253985446 w} :=
  ⟨382474559, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_672 : {w : ℕ // Path t1 400039999 382474559 w} :=
  ⟨166334827, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_673 : {w : ℕ // Path t1 400039999 166334827 w} :=
  ⟨120029853, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_674 : {w : ℕ // Path t1 400039999 120029853 w} :=
  ⟨205855836, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_675 : {w : ℕ // Path t1 400039999 205855836 w} :=
  ⟨144902404, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_676 : {w : ℕ // Path t1 400039999 144902404 w} :=
  ⟨147783694, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_677 : {w : ℕ // Path t1 400039999 147783694 w} :=
  ⟨32245347, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_678 : {w : ℕ // Path t1 400039999 32245347 w} :=
  ⟨128338160, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_679 : {w : ℕ // Path t1 400039999 128338160 w} :=
  ⟨85021855, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_680 : {w : ℕ // Path t1 400039999 85021855 w} :=
  ⟨162602127, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_681 : {w : ℕ // Path t1 400039999 162602127 w} :=
  ⟨70980746, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_682 : {w : ℕ // Path t1 400039999 70980746 w} :=
  ⟨89661651, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_683 : {w : ℕ // Path t1 400039999 89661651 w} :=
  ⟨224581711, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_684 : {w : ℕ // Path t1 400039999 224581711 w} :=
  ⟨55146178, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_685 : {w : ℕ // Path t1 400039999 55146178 w} :=
  ⟨104777389, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_686 : {w : ℕ // Path t1 400039999 104777389 w} :=
  ⟨175709613, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_687 : {w : ℕ // Path t1 400039999 175709613 w} :=
  ⟨80069787, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_688 : {w : ℕ // Path t1 400039999 80069787 w} :=
  ⟨330646071, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_689 : {w : ℕ // Path t1 400039999 330646071 w} :=
  ⟨44848605, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_690 : {w : ℕ // Path t1 400039999 44848605 w} :=
  ⟨57692297, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_691 : {w : ℕ // Path t1 400039999 57692297 w} :=
  ⟨150125235, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_692 : {w : ℕ // Path t1 400039999 150125235 w} :=
  ⟨205166793, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_693 : {w : ℕ // Path t1 400039999 205166793 w} :=
  ⟨305026151, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_694 : {w : ℕ // Path t1 400039999 305026151 w} :=
  ⟨49628205, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_695 : {w : ℕ // Path t1 400039999 49628205 w} :=
  ⟨94956724, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_696 : {w : ℕ // Path t1 400039999 94956724 w} :=
  ⟨159134856, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_697 : {w : ℕ // Path t1 400039999 159134856 w} :=
  ⟨380200896, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_698 : {w : ℕ // Path t1 400039999 380200896 w} :=
  ⟨162123495, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_699 : {w : ℕ // Path t1 400039999 162123495 w} :=
  ⟨365569468, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_700 : {w : ℕ // Path t1 400039999 365569468 w} :=
  ⟨204266860, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_701 : {w : ℕ // Path t1 400039999 204266860 w} :=
  ⟨236147334, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_702 : {w : ℕ // Path t1 400039999 236147334 w} :=
  ⟨298866391, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_703 : {w : ℕ // Path t1 400039999 298866391 w} :=
  ⟨294405863, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_704 : {w : ℕ // Path t1 400039999 294405863 w} :=
  ⟨370942485, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_705 : {w : ℕ // Path t1 400039999 370942485 w} :=
  ⟨171712622, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_706 : {w : ℕ // Path t1 400039999 171712622 w} :=
  ⟨183905099, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_707 : {w : ℕ // Path t1 400039999 183905099 w} :=
  ⟨195844443, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_708 : {w : ℕ // Path t1 400039999 195844443 w} :=
  ⟨124327005, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_709 : {w : ℕ // Path t1 400039999 124327005 w} :=
  ⟨110948694, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_710 : {w : ℕ // Path t1 400039999 110948694 w} :=
  ⟨17645981, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_711 : {w : ℕ // Path t1 400039999 17645981 w} :=
  ⟨383556429, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_712 : {w : ℕ // Path t1 400039999 383556429 w} :=
  ⟨286731214, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_713 : {w : ℕ // Path t1 400039999 286731214 w} :=
  ⟨331320576, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_714 : {w : ℕ // Path t1 400039999 331320576 w} :=
  ⟨328230860, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_715 : {w : ℕ // Path t1 400039999 328230860 w} :=
  ⟨335800988, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_716 : {w : ℕ // Path t1 400039999 335800988 w} :=
  ⟨206229227, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_717 : {w : ℕ // Path t1 400039999 206229227 w} :=
  ⟨200705536, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_718 : {w : ℕ // Path t1 400039999 200705536 w} :=
  ⟨253754851, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_719 : {w : ℕ // Path t1 400039999 253754851 w} :=
  ⟨160440730, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_720 : {w : ℕ // Path t1 400039999 160440730 w} :=
  ⟨78923189, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_721 : {w : ℕ // Path t1 400039999 78923189 w} :=
  ⟨81982356, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_722 : {w : ℕ // Path t1 400039999 81982356 w} :=
  ⟨218707882, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_723 : {w : ℕ // Path t1 400039999 218707882 w} :=
  ⟨55137136, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_724 : {w : ℕ // Path t1 400039999 55137136 w} :=
  ⟨69459909, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_725 : {w : ℕ // Path t1 400039999 69459909 w} :=
  ⟨265525621, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_726 : {w : ℕ // Path t1 400039999 265525621 w} :=
  ⟨163223675, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_727 : {w : ℕ // Path t1 400039999 163223675 w} :=
  ⟨71768815, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_728 : {w : ℕ // Path t1 400039999 71768815 w} :=
  ⟨304743544, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_729 : {w : ℕ // Path t1 400039999 304743544 w} :=
  ⟨37796321, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_730 : {w : ℕ // Path t1 400039999 37796321 w} :=
  ⟨211958939, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_731 : {w : ℕ // Path t1 400039999 211958939 w} :=
  ⟨223797602, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_732 : {w : ℕ // Path t1 400039999 223797602 w} :=
  ⟨56678855, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_733 : {w : ℕ // Path t1 400039999 56678855 w} :=
  ⟨140007461, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_734 : {w : ℕ // Path t1 400039999 140007461 w} :=
  ⟨356618159, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_735 : {w : ℕ // Path t1 400039999 356618159 w} :=
  ⟨306014305, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_736 : {w : ℕ // Path t1 400039999 306014305 w} :=
  ⟨83375176, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_737 : {w : ℕ // Path t1 400039999 83375176 w} :=
  ⟨81729514, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_738 : {w : ℕ // Path t1 400039999 81729514 w} :=
  ⟨58749703, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_739 : {w : ℕ // Path t1 400039999 58749703 w} :=
  ⟨96793492, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_740 : {w : ℕ // Path t1 400039999 96793492 w} :=
  ⟨51733719, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_741 : {w : ℕ // Path t1 400039999 51733719 w} :=
  ⟨364156532, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_742 : {w : ℕ // Path t1 400039999 364156532 w} :=
  ⟨244850768, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_743 : {w : ℕ // Path t1 400039999 244850768 w} :=
  ⟨41804993, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_744 : {w : ℕ // Path t1 400039999 41804993 w} :=
  ⟨361450838, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_745 : {w : ℕ // Path t1 400039999 361450838 w} :=
  ⟨232632584, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_746 : {w : ℕ // Path t1 400039999 232632584 w} :=
  ⟨193944700, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_747 : {w : ℕ // Path t1 400039999 193944700 w} :=
  ⟨118589355, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_748 : {w : ℕ // Path t1 400039999 118589355 w} :=
  ⟨92862147, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_749 : {w : ℕ // Path t1 400039999 92862147 w} :=
  ⟨18964362, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_750 : {w : ℕ // Path t1 400039999 18964362 w} :=
  ⟨394441819, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_751 : {w : ℕ // Path t1 400039999 394441819 w} :=
  ⟨71252548, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_752 : {w : ℕ // Path t1 400039999 71252548 w} :=
  ⟨189237498, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_753 : {w : ℕ // Path t1 400039999 189237498 w} :=
  ⟨386461138, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_754 : {w : ℕ // Path t1 400039999 386461138 w} :=
  ⟨343093120, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_755 : {w : ℕ // Path t1 400039999 343093120 w} :=
  ⟨388848647, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_756 : {w : ℕ // Path t1 400039999 388848647 w} :=
  ⟨220565057, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_757 : {w : ℕ // Path t1 400039999 220565057 w} :=
  ⟨73650350, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_758 : {w : ℕ // Path t1 400039999 73650350 w} :=
  ⟨164245537, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_759 : {w : ℕ // Path t1 400039999 164245537 w} :=
  ⟨81218006, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_760 : {w : ℕ // Path t1 400039999 81218006 w} :=
  ⟨211786487, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_761 : {w : ℕ // Path t1 400039999 211786487 w} :=
  ⟨102202961, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_762 : {w : ℕ // Path t1 400039999 102202961 w} :=
  ⟨269102724, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_763 : {w : ℕ // Path t1 400039999 269102724 w} :=
  ⟨131237567, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_764 : {w : ℕ // Path t1 400039999 131237567 w} :=
  ⟨317262871, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_765 : {w : ℕ // Path t1 400039999 317262871 w} :=
  ⟨23947681, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_766 : {w : ℕ // Path t1 400039999 23947681 w} :=
  ⟨174056027, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_767 : {w : ℕ // Path t1 400039999 174056027 w} :=
  ⟨389467378, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_768 : {w : ℕ // Path t1 400039999 389467378 w} :=
  ⟨183560794, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_769 : {w : ℕ // Path t1 400039999 183560794 w} :=
  ⟨261301035, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_770 : {w : ℕ // Path t1 400039999 261301035 w} :=
  ⟨306189033, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_771 : {w : ℕ // Path t1 400039999 306189033 w} :=
  ⟨334886050, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_772 : {w : ℕ // Path t1 400039999 334886050 w} :=
  ⟨160521531, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_773 : {w : ℕ // Path t1 400039999 160521531 w} :=
  ⟨297697051, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_774 : {w : ℕ // Path t1 400039999 297697051 w} :=
  ⟨290295357, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_775 : {w : ℕ // Path t1 400039999 290295357 w} :=
  ⟨387760907, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_776 : {w : ℕ // Path t1 400039999 387760907 w} :=
  ⟨206012665, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_777 : {w : ℕ // Path t1 400039999 206012665 w} :=
  ⟨326085634, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_778 : {w : ℕ // Path t1 400039999 326085634 w} :=
  ⟨269562477, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_779 : {w : ℕ // Path t1 400039999 269562477 w} :=
  ⟨82991567, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_780 : {w : ℕ // Path t1 400039999 82991567 w} :=
  ⟨45445371, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_781 : {w : ℕ // Path t1 400039999 45445371 w} :=
  ⟨208830389, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_782 : {w : ℕ // Path t1 400039999 208830389 w} :=
  ⟨397855077, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_783 : {w : ℕ // Path t1 400039999 397855077 w} :=
  ⟨175315553, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_784 : {w : ℕ // Path t1 400039999 175315553 w} :=
  ⟨340360580, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_785 : {w : ℕ // Path t1 400039999 340360580 w} :=
  ⟨156015303, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_786 : {w : ℕ // Path t1 400039999 156015303 w} :=
  ⟨149669468, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_787 : {w : ℕ // Path t1 400039999 149669468 w} :=
  ⟨21735053, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_788 : {w : ℕ // Path t1 400039999 21735053 w} :=
  ⟨274274104, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_789 : {w : ℕ // Path t1 400039999 274274104 w} :=
  ⟨376940766, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_790 : {w : ℕ // Path t1 400039999 376940766 w} :=
  ⟨27942881, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_791 : {w : ℕ // Path t1 400039999 27942881 w} :=
  ⟨155882980, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_792 : {w : ℕ // Path t1 400039999 155882980 w} :=
  ⟨255558256, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_793 : {w : ℕ // Path t1 400039999 255558256 w} :=
  ⟨73946531, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_794 : {w : ℕ // Path t1 400039999 73946531 w} :=
  ⟨71657559, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_795 : {w : ℕ // Path t1 400039999 71657559 w} :=
  ⟨87176237, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_796 : {w : ℕ // Path t1 400039999 87176237 w} :=
  ⟨261018439, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_797 : {w : ℕ // Path t1 400039999 261018439 w} :=
  ⟨213038379, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_798 : {w : ℕ // Path t1 400039999 213038379 w} :=
  ⟨69041658, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_799 : {w : ℕ // Path t1 400039999 69041658 w} :=
  ⟨335746559, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_800 : {w : ℕ // Path t1 400039999 335746559 w} :=
  ⟨360803902, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_801 : {w : ℕ // Path t1 400039999 360803902 w} :=
  ⟨252877254, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_802 : {w : ℕ // Path t1 400039999 252877254 w} :=
  ⟨159860234, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_803 : {w : ℕ // Path t1 400039999 159860234 w} :=
  ⟨54721285, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_804 : {w : ℕ // Path t1 400039999 54721285 w} :=
  ⟨310697754, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_805 : {w : ℕ // Path t1 400039999 310697754 w} :=
  ⟨81736258, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_806 : {w : ℕ // Path t1 400039999 81736258 w} :=
  ⟨33795911, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_807 : {w : ℕ // Path t1 400039999 33795911 w} :=
  ⟨112922689, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_808 : {w : ℕ // Path t1 400039999 112922689 w} :=
  ⟨313143038, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_809 : {w : ℕ // Path t1 400039999 313143038 w} :=
  ⟨60889378, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_810 : {w : ℕ // Path t1 400039999 60889378 w} :=
  ⟨193391983, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_811 : {w : ℕ // Path t1 400039999 193391983 w} :=
  ⟨259716929, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_812 : {w : ℕ // Path t1 400039999 259716929 w} :=
  ⟨386609199, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_813 : {w : ℕ // Path t1 400039999 386609199 w} :=
  ⟨273753743, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_814 : {w : ℕ // Path t1 400039999 273753743 w} :=
  ⟨127843605, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_815 : {w : ℕ // Path t1 400039999 127843605 w} :=
  ⟨315839323, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_816 : {w : ℕ // Path t1 400039999 315839323 w} :=
  ⟨162748210, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_817 : {w : ℕ // Path t1 400039999 162748210 w} :=
  ⟨184423977, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_818 : {w : ℕ // Path t1 400039999 184423977 w} :=
  ⟨24937490, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_819 : {w : ℕ // Path t1 400039999 24937490 w} :=
  ⟨264724031, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_820 : {w : ℕ // Path t1 400039999 264724031 w} :=
  ⟨140177805, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_821 : {w : ℕ // Path t1 400039999 140177805 w} :=
  ⟨171353823, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_822 : {w : ℕ // Path t1 400039999 171353823 w} :=
  ⟨390895215, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_823 : {w : ℕ // Path t1 400039999 390895215 w} :=
  ⟨186656343, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_824 : {w : ℕ // Path t1 400039999 186656343 w} :=
  ⟨58320659, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_825 : {w : ℕ // Path t1 400039999 58320659 w} :=
  ⟨165065680, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_826 : {w : ℕ // Path t1 400039999 165065680 w} :=
  ⟨110682130, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_827 : {w : ℕ // Path t1 400039999 110682130 w} :=
  ⟨198999561, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_828 : {w : ℕ // Path t1 400039999 198999561 w} :=
  ⟨253389629, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_829 : {w : ℕ // Path t1 400039999 253389629 w} :=
  ⟨261019932, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_830 : {w : ℕ // Path t1 400039999 261019932 w} :=
  ⟨369233629, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_831 : {w : ℕ // Path t1 400039999 369233629 w} :=
  ⟨334683399, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_832 : {w : ℕ // Path t1 400039999 334683399 w} :=
  ⟨318248417, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_833 : {w : ℕ // Path t1 400039999 318248417 w} :=
  ⟨57600041, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_834 : {w : ℕ // Path t1 400039999 57600041 w} :=
  ⟨273293202, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_835 : {w : ℕ // Path t1 400039999 273293202 w} :=
  ⟨182166629, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_836 : {w : ℕ // Path t1 400039999 182166629 w} :=
  ⟨80301339, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_837 : {w : ℕ // Path t1 400039999 80301339 w} :=
  ⟨248202482, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_838 : {w : ℕ // Path t1 400039999 248202482 w} :=
  ⟨343880655, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_839 : {w : ℕ // Path t1 400039999 343880655 w} :=
  ⟨221489016, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_840 : {w : ℕ // Path t1 400039999 221489016 w} :=
  ⟨68648459, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g1_841 : {w : ℕ // Path t1 400039999 68648459 w} :=
  ⟨124997500, segment (n:=459) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem full1 : Path t1 400039999 124997500 124997500 :=
  (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_0.property (Path.join g1_1.property g1_2.property)) (Path.join g1_3.property (Path.join g1_4.property g1_5.property))) (Path.join (Path.join g1_6.property (Path.join g1_7.property g1_8.property)) (Path.join (Path.join g1_9.property g1_10.property) (Path.join g1_11.property g1_12.property)))) (Path.join (Path.join (Path.join g1_13.property (Path.join g1_14.property g1_15.property)) (Path.join g1_16.property (Path.join g1_17.property g1_18.property))) (Path.join (Path.join g1_19.property (Path.join g1_20.property g1_21.property)) (Path.join (Path.join g1_22.property g1_23.property) (Path.join g1_24.property g1_25.property))))) (Path.join (Path.join (Path.join (Path.join g1_26.property (Path.join g1_27.property g1_28.property)) (Path.join g1_29.property (Path.join g1_30.property g1_31.property))) (Path.join (Path.join g1_32.property (Path.join g1_33.property g1_34.property)) (Path.join (Path.join g1_35.property g1_36.property) (Path.join g1_37.property g1_38.property)))) (Path.join (Path.join (Path.join g1_39.property (Path.join g1_40.property g1_41.property)) (Path.join g1_42.property (Path.join g1_43.property g1_44.property))) (Path.join (Path.join g1_45.property (Path.join g1_46.property g1_47.property)) (Path.join (Path.join g1_48.property g1_49.property) (Path.join g1_50.property g1_51.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_52.property (Path.join g1_53.property g1_54.property)) (Path.join g1_55.property (Path.join g1_56.property g1_57.property))) (Path.join (Path.join g1_58.property (Path.join g1_59.property g1_60.property)) (Path.join (Path.join g1_61.property g1_62.property) (Path.join g1_63.property g1_64.property)))) (Path.join (Path.join (Path.join g1_65.property (Path.join g1_66.property g1_67.property)) (Path.join g1_68.property (Path.join g1_69.property g1_70.property))) (Path.join (Path.join g1_71.property (Path.join g1_72.property g1_73.property)) (Path.join (Path.join g1_74.property g1_75.property) (Path.join g1_76.property g1_77.property))))) (Path.join (Path.join (Path.join (Path.join g1_78.property (Path.join g1_79.property g1_80.property)) (Path.join g1_81.property (Path.join g1_82.property g1_83.property))) (Path.join (Path.join g1_84.property (Path.join g1_85.property g1_86.property)) (Path.join (Path.join g1_87.property g1_88.property) (Path.join g1_89.property g1_90.property)))) (Path.join (Path.join (Path.join g1_91.property (Path.join g1_92.property g1_93.property)) (Path.join (Path.join g1_94.property g1_95.property) (Path.join g1_96.property g1_97.property))) (Path.join (Path.join g1_98.property (Path.join g1_99.property g1_100.property)) (Path.join (Path.join g1_101.property g1_102.property) (Path.join g1_103.property g1_104.property))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_105.property (Path.join g1_106.property g1_107.property)) (Path.join g1_108.property (Path.join g1_109.property g1_110.property))) (Path.join (Path.join g1_111.property (Path.join g1_112.property g1_113.property)) (Path.join (Path.join g1_114.property g1_115.property) (Path.join g1_116.property g1_117.property)))) (Path.join (Path.join (Path.join g1_118.property (Path.join g1_119.property g1_120.property)) (Path.join g1_121.property (Path.join g1_122.property g1_123.property))) (Path.join (Path.join g1_124.property (Path.join g1_125.property g1_126.property)) (Path.join (Path.join g1_127.property g1_128.property) (Path.join g1_129.property g1_130.property))))) (Path.join (Path.join (Path.join (Path.join g1_131.property (Path.join g1_132.property g1_133.property)) (Path.join g1_134.property (Path.join g1_135.property g1_136.property))) (Path.join (Path.join g1_137.property (Path.join g1_138.property g1_139.property)) (Path.join (Path.join g1_140.property g1_141.property) (Path.join g1_142.property g1_143.property)))) (Path.join (Path.join (Path.join g1_144.property (Path.join g1_145.property g1_146.property)) (Path.join g1_147.property (Path.join g1_148.property g1_149.property))) (Path.join (Path.join g1_150.property (Path.join g1_151.property g1_152.property)) (Path.join (Path.join g1_153.property g1_154.property) (Path.join g1_155.property g1_156.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_157.property (Path.join g1_158.property g1_159.property)) (Path.join g1_160.property (Path.join g1_161.property g1_162.property))) (Path.join (Path.join g1_163.property (Path.join g1_164.property g1_165.property)) (Path.join (Path.join g1_166.property g1_167.property) (Path.join g1_168.property g1_169.property)))) (Path.join (Path.join (Path.join g1_170.property (Path.join g1_171.property g1_172.property)) (Path.join g1_173.property (Path.join g1_174.property g1_175.property))) (Path.join (Path.join g1_176.property (Path.join g1_177.property g1_178.property)) (Path.join (Path.join g1_179.property g1_180.property) (Path.join g1_181.property g1_182.property))))) (Path.join (Path.join (Path.join (Path.join g1_183.property (Path.join g1_184.property g1_185.property)) (Path.join g1_186.property (Path.join g1_187.property g1_188.property))) (Path.join (Path.join g1_189.property (Path.join g1_190.property g1_191.property)) (Path.join (Path.join g1_192.property g1_193.property) (Path.join g1_194.property g1_195.property)))) (Path.join (Path.join (Path.join g1_196.property (Path.join g1_197.property g1_198.property)) (Path.join (Path.join g1_199.property g1_200.property) (Path.join g1_201.property g1_202.property))) (Path.join (Path.join g1_203.property (Path.join g1_204.property g1_205.property)) (Path.join (Path.join g1_206.property g1_207.property) (Path.join g1_208.property g1_209.property)))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_210.property (Path.join g1_211.property g1_212.property)) (Path.join g1_213.property (Path.join g1_214.property g1_215.property))) (Path.join (Path.join g1_216.property (Path.join g1_217.property g1_218.property)) (Path.join (Path.join g1_219.property g1_220.property) (Path.join g1_221.property g1_222.property)))) (Path.join (Path.join (Path.join g1_223.property (Path.join g1_224.property g1_225.property)) (Path.join g1_226.property (Path.join g1_227.property g1_228.property))) (Path.join (Path.join g1_229.property (Path.join g1_230.property g1_231.property)) (Path.join (Path.join g1_232.property g1_233.property) (Path.join g1_234.property g1_235.property))))) (Path.join (Path.join (Path.join (Path.join g1_236.property (Path.join g1_237.property g1_238.property)) (Path.join g1_239.property (Path.join g1_240.property g1_241.property))) (Path.join (Path.join g1_242.property (Path.join g1_243.property g1_244.property)) (Path.join (Path.join g1_245.property g1_246.property) (Path.join g1_247.property g1_248.property)))) (Path.join (Path.join (Path.join g1_249.property (Path.join g1_250.property g1_251.property)) (Path.join g1_252.property (Path.join g1_253.property g1_254.property))) (Path.join (Path.join g1_255.property (Path.join g1_256.property g1_257.property)) (Path.join (Path.join g1_258.property g1_259.property) (Path.join g1_260.property g1_261.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_262.property (Path.join g1_263.property g1_264.property)) (Path.join g1_265.property (Path.join g1_266.property g1_267.property))) (Path.join (Path.join g1_268.property (Path.join g1_269.property g1_270.property)) (Path.join (Path.join g1_271.property g1_272.property) (Path.join g1_273.property g1_274.property)))) (Path.join (Path.join (Path.join g1_275.property (Path.join g1_276.property g1_277.property)) (Path.join g1_278.property (Path.join g1_279.property g1_280.property))) (Path.join (Path.join g1_281.property (Path.join g1_282.property g1_283.property)) (Path.join (Path.join g1_284.property g1_285.property) (Path.join g1_286.property g1_287.property))))) (Path.join (Path.join (Path.join (Path.join g1_288.property (Path.join g1_289.property g1_290.property)) (Path.join g1_291.property (Path.join g1_292.property g1_293.property))) (Path.join (Path.join g1_294.property (Path.join g1_295.property g1_296.property)) (Path.join (Path.join g1_297.property g1_298.property) (Path.join g1_299.property g1_300.property)))) (Path.join (Path.join (Path.join g1_301.property (Path.join g1_302.property g1_303.property)) (Path.join (Path.join g1_304.property g1_305.property) (Path.join g1_306.property g1_307.property))) (Path.join (Path.join g1_308.property (Path.join g1_309.property g1_310.property)) (Path.join (Path.join g1_311.property g1_312.property) (Path.join g1_313.property g1_314.property))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_315.property (Path.join g1_316.property g1_317.property)) (Path.join g1_318.property (Path.join g1_319.property g1_320.property))) (Path.join (Path.join g1_321.property (Path.join g1_322.property g1_323.property)) (Path.join (Path.join g1_324.property g1_325.property) (Path.join g1_326.property g1_327.property)))) (Path.join (Path.join (Path.join g1_328.property (Path.join g1_329.property g1_330.property)) (Path.join g1_331.property (Path.join g1_332.property g1_333.property))) (Path.join (Path.join g1_334.property (Path.join g1_335.property g1_336.property)) (Path.join (Path.join g1_337.property g1_338.property) (Path.join g1_339.property g1_340.property))))) (Path.join (Path.join (Path.join (Path.join g1_341.property (Path.join g1_342.property g1_343.property)) (Path.join g1_344.property (Path.join g1_345.property g1_346.property))) (Path.join (Path.join g1_347.property (Path.join g1_348.property g1_349.property)) (Path.join (Path.join g1_350.property g1_351.property) (Path.join g1_352.property g1_353.property)))) (Path.join (Path.join (Path.join g1_354.property (Path.join g1_355.property g1_356.property)) (Path.join (Path.join g1_357.property g1_358.property) (Path.join g1_359.property g1_360.property))) (Path.join (Path.join g1_361.property (Path.join g1_362.property g1_363.property)) (Path.join (Path.join g1_364.property g1_365.property) (Path.join g1_366.property g1_367.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_368.property (Path.join g1_369.property g1_370.property)) (Path.join g1_371.property (Path.join g1_372.property g1_373.property))) (Path.join (Path.join g1_374.property (Path.join g1_375.property g1_376.property)) (Path.join (Path.join g1_377.property g1_378.property) (Path.join g1_379.property g1_380.property)))) (Path.join (Path.join (Path.join g1_381.property (Path.join g1_382.property g1_383.property)) (Path.join g1_384.property (Path.join g1_385.property g1_386.property))) (Path.join (Path.join g1_387.property (Path.join g1_388.property g1_389.property)) (Path.join (Path.join g1_390.property g1_391.property) (Path.join g1_392.property g1_393.property))))) (Path.join (Path.join (Path.join (Path.join g1_394.property (Path.join g1_395.property g1_396.property)) (Path.join g1_397.property (Path.join g1_398.property g1_399.property))) (Path.join (Path.join g1_400.property (Path.join g1_401.property g1_402.property)) (Path.join (Path.join g1_403.property g1_404.property) (Path.join g1_405.property g1_406.property)))) (Path.join (Path.join (Path.join g1_407.property (Path.join g1_408.property g1_409.property)) (Path.join (Path.join g1_410.property g1_411.property) (Path.join g1_412.property g1_413.property))) (Path.join (Path.join g1_414.property (Path.join g1_415.property g1_416.property)) (Path.join (Path.join g1_417.property g1_418.property) (Path.join g1_419.property g1_420.property))))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_421.property (Path.join g1_422.property g1_423.property)) (Path.join g1_424.property (Path.join g1_425.property g1_426.property))) (Path.join (Path.join g1_427.property (Path.join g1_428.property g1_429.property)) (Path.join (Path.join g1_430.property g1_431.property) (Path.join g1_432.property g1_433.property)))) (Path.join (Path.join (Path.join g1_434.property (Path.join g1_435.property g1_436.property)) (Path.join g1_437.property (Path.join g1_438.property g1_439.property))) (Path.join (Path.join g1_440.property (Path.join g1_441.property g1_442.property)) (Path.join (Path.join g1_443.property g1_444.property) (Path.join g1_445.property g1_446.property))))) (Path.join (Path.join (Path.join (Path.join g1_447.property (Path.join g1_448.property g1_449.property)) (Path.join g1_450.property (Path.join g1_451.property g1_452.property))) (Path.join (Path.join g1_453.property (Path.join g1_454.property g1_455.property)) (Path.join (Path.join g1_456.property g1_457.property) (Path.join g1_458.property g1_459.property)))) (Path.join (Path.join (Path.join g1_460.property (Path.join g1_461.property g1_462.property)) (Path.join g1_463.property (Path.join g1_464.property g1_465.property))) (Path.join (Path.join g1_466.property (Path.join g1_467.property g1_468.property)) (Path.join (Path.join g1_469.property g1_470.property) (Path.join g1_471.property g1_472.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_473.property (Path.join g1_474.property g1_475.property)) (Path.join g1_476.property (Path.join g1_477.property g1_478.property))) (Path.join (Path.join g1_479.property (Path.join g1_480.property g1_481.property)) (Path.join (Path.join g1_482.property g1_483.property) (Path.join g1_484.property g1_485.property)))) (Path.join (Path.join (Path.join g1_486.property (Path.join g1_487.property g1_488.property)) (Path.join g1_489.property (Path.join g1_490.property g1_491.property))) (Path.join (Path.join g1_492.property (Path.join g1_493.property g1_494.property)) (Path.join (Path.join g1_495.property g1_496.property) (Path.join g1_497.property g1_498.property))))) (Path.join (Path.join (Path.join (Path.join g1_499.property (Path.join g1_500.property g1_501.property)) (Path.join g1_502.property (Path.join g1_503.property g1_504.property))) (Path.join (Path.join g1_505.property (Path.join g1_506.property g1_507.property)) (Path.join (Path.join g1_508.property g1_509.property) (Path.join g1_510.property g1_511.property)))) (Path.join (Path.join (Path.join g1_512.property (Path.join g1_513.property g1_514.property)) (Path.join (Path.join g1_515.property g1_516.property) (Path.join g1_517.property g1_518.property))) (Path.join (Path.join g1_519.property (Path.join g1_520.property g1_521.property)) (Path.join (Path.join g1_522.property g1_523.property) (Path.join g1_524.property g1_525.property))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_526.property (Path.join g1_527.property g1_528.property)) (Path.join g1_529.property (Path.join g1_530.property g1_531.property))) (Path.join (Path.join g1_532.property (Path.join g1_533.property g1_534.property)) (Path.join (Path.join g1_535.property g1_536.property) (Path.join g1_537.property g1_538.property)))) (Path.join (Path.join (Path.join g1_539.property (Path.join g1_540.property g1_541.property)) (Path.join g1_542.property (Path.join g1_543.property g1_544.property))) (Path.join (Path.join g1_545.property (Path.join g1_546.property g1_547.property)) (Path.join (Path.join g1_548.property g1_549.property) (Path.join g1_550.property g1_551.property))))) (Path.join (Path.join (Path.join (Path.join g1_552.property (Path.join g1_553.property g1_554.property)) (Path.join g1_555.property (Path.join g1_556.property g1_557.property))) (Path.join (Path.join g1_558.property (Path.join g1_559.property g1_560.property)) (Path.join (Path.join g1_561.property g1_562.property) (Path.join g1_563.property g1_564.property)))) (Path.join (Path.join (Path.join g1_565.property (Path.join g1_566.property g1_567.property)) (Path.join g1_568.property (Path.join g1_569.property g1_570.property))) (Path.join (Path.join g1_571.property (Path.join g1_572.property g1_573.property)) (Path.join (Path.join g1_574.property g1_575.property) (Path.join g1_576.property g1_577.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_578.property (Path.join g1_579.property g1_580.property)) (Path.join g1_581.property (Path.join g1_582.property g1_583.property))) (Path.join (Path.join g1_584.property (Path.join g1_585.property g1_586.property)) (Path.join (Path.join g1_587.property g1_588.property) (Path.join g1_589.property g1_590.property)))) (Path.join (Path.join (Path.join g1_591.property (Path.join g1_592.property g1_593.property)) (Path.join g1_594.property (Path.join g1_595.property g1_596.property))) (Path.join (Path.join g1_597.property (Path.join g1_598.property g1_599.property)) (Path.join (Path.join g1_600.property g1_601.property) (Path.join g1_602.property g1_603.property))))) (Path.join (Path.join (Path.join (Path.join g1_604.property (Path.join g1_605.property g1_606.property)) (Path.join g1_607.property (Path.join g1_608.property g1_609.property))) (Path.join (Path.join g1_610.property (Path.join g1_611.property g1_612.property)) (Path.join (Path.join g1_613.property g1_614.property) (Path.join g1_615.property g1_616.property)))) (Path.join (Path.join (Path.join g1_617.property (Path.join g1_618.property g1_619.property)) (Path.join (Path.join g1_620.property g1_621.property) (Path.join g1_622.property g1_623.property))) (Path.join (Path.join g1_624.property (Path.join g1_625.property g1_626.property)) (Path.join (Path.join g1_627.property g1_628.property) (Path.join g1_629.property g1_630.property)))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_631.property (Path.join g1_632.property g1_633.property)) (Path.join g1_634.property (Path.join g1_635.property g1_636.property))) (Path.join (Path.join g1_637.property (Path.join g1_638.property g1_639.property)) (Path.join (Path.join g1_640.property g1_641.property) (Path.join g1_642.property g1_643.property)))) (Path.join (Path.join (Path.join g1_644.property (Path.join g1_645.property g1_646.property)) (Path.join g1_647.property (Path.join g1_648.property g1_649.property))) (Path.join (Path.join g1_650.property (Path.join g1_651.property g1_652.property)) (Path.join (Path.join g1_653.property g1_654.property) (Path.join g1_655.property g1_656.property))))) (Path.join (Path.join (Path.join (Path.join g1_657.property (Path.join g1_658.property g1_659.property)) (Path.join g1_660.property (Path.join g1_661.property g1_662.property))) (Path.join (Path.join g1_663.property (Path.join g1_664.property g1_665.property)) (Path.join (Path.join g1_666.property g1_667.property) (Path.join g1_668.property g1_669.property)))) (Path.join (Path.join (Path.join g1_670.property (Path.join g1_671.property g1_672.property)) (Path.join g1_673.property (Path.join g1_674.property g1_675.property))) (Path.join (Path.join g1_676.property (Path.join g1_677.property g1_678.property)) (Path.join (Path.join g1_679.property g1_680.property) (Path.join g1_681.property g1_682.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_683.property (Path.join g1_684.property g1_685.property)) (Path.join g1_686.property (Path.join g1_687.property g1_688.property))) (Path.join (Path.join g1_689.property (Path.join g1_690.property g1_691.property)) (Path.join (Path.join g1_692.property g1_693.property) (Path.join g1_694.property g1_695.property)))) (Path.join (Path.join (Path.join g1_696.property (Path.join g1_697.property g1_698.property)) (Path.join g1_699.property (Path.join g1_700.property g1_701.property))) (Path.join (Path.join g1_702.property (Path.join g1_703.property g1_704.property)) (Path.join (Path.join g1_705.property g1_706.property) (Path.join g1_707.property g1_708.property))))) (Path.join (Path.join (Path.join (Path.join g1_709.property (Path.join g1_710.property g1_711.property)) (Path.join g1_712.property (Path.join g1_713.property g1_714.property))) (Path.join (Path.join g1_715.property (Path.join g1_716.property g1_717.property)) (Path.join (Path.join g1_718.property g1_719.property) (Path.join g1_720.property g1_721.property)))) (Path.join (Path.join (Path.join g1_722.property (Path.join g1_723.property g1_724.property)) (Path.join (Path.join g1_725.property g1_726.property) (Path.join g1_727.property g1_728.property))) (Path.join (Path.join g1_729.property (Path.join g1_730.property g1_731.property)) (Path.join (Path.join g1_732.property g1_733.property) (Path.join g1_734.property g1_735.property))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join g1_736.property (Path.join g1_737.property g1_738.property)) (Path.join g1_739.property (Path.join g1_740.property g1_741.property))) (Path.join (Path.join g1_742.property (Path.join g1_743.property g1_744.property)) (Path.join (Path.join g1_745.property g1_746.property) (Path.join g1_747.property g1_748.property)))) (Path.join (Path.join (Path.join g1_749.property (Path.join g1_750.property g1_751.property)) (Path.join g1_752.property (Path.join g1_753.property g1_754.property))) (Path.join (Path.join g1_755.property (Path.join g1_756.property g1_757.property)) (Path.join (Path.join g1_758.property g1_759.property) (Path.join g1_760.property g1_761.property))))) (Path.join (Path.join (Path.join (Path.join g1_762.property (Path.join g1_763.property g1_764.property)) (Path.join g1_765.property (Path.join g1_766.property g1_767.property))) (Path.join (Path.join g1_768.property (Path.join g1_769.property g1_770.property)) (Path.join (Path.join g1_771.property g1_772.property) (Path.join g1_773.property g1_774.property)))) (Path.join (Path.join (Path.join g1_775.property (Path.join g1_776.property g1_777.property)) (Path.join (Path.join g1_778.property g1_779.property) (Path.join g1_780.property g1_781.property))) (Path.join (Path.join g1_782.property (Path.join g1_783.property g1_784.property)) (Path.join (Path.join g1_785.property g1_786.property) (Path.join g1_787.property g1_788.property)))))) (Path.join (Path.join (Path.join (Path.join (Path.join g1_789.property (Path.join g1_790.property g1_791.property)) (Path.join g1_792.property (Path.join g1_793.property g1_794.property))) (Path.join (Path.join g1_795.property (Path.join g1_796.property g1_797.property)) (Path.join (Path.join g1_798.property g1_799.property) (Path.join g1_800.property g1_801.property)))) (Path.join (Path.join (Path.join g1_802.property (Path.join g1_803.property g1_804.property)) (Path.join g1_805.property (Path.join g1_806.property g1_807.property))) (Path.join (Path.join g1_808.property (Path.join g1_809.property g1_810.property)) (Path.join (Path.join g1_811.property g1_812.property) (Path.join g1_813.property g1_814.property))))) (Path.join (Path.join (Path.join (Path.join g1_815.property (Path.join g1_816.property g1_817.property)) (Path.join g1_818.property (Path.join g1_819.property g1_820.property))) (Path.join (Path.join g1_821.property (Path.join g1_822.property g1_823.property)) (Path.join (Path.join g1_824.property g1_825.property) (Path.join g1_826.property g1_827.property)))) (Path.join (Path.join (Path.join g1_828.property (Path.join g1_829.property g1_830.property)) (Path.join (Path.join g1_831.property g1_832.property) (Path.join g1_833.property g1_834.property))) (Path.join (Path.join g1_835.property (Path.join g1_836.property g1_837.property)) (Path.join (Path.join g1_838.property g1_839.property) (Path.join g1_840.property g1_841.property))))))))))

set_option maxHeartbeats 5000000 in
private def g2_0 : {w : ℕ // Path t2 806129 115509 w} :=
  ⟨221122, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_1 : {w : ℕ // Path t2 806129 221122 w} :=
  ⟨739466, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_2 : {w : ℕ // Path t2 806129 739466 w} :=
  ⟨201926, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_3 : {w : ℕ // Path t2 806129 201926 w} :=
  ⟨668325, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_4 : {w : ℕ // Path t2 806129 668325 w} :=
  ⟨514735, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_5 : {w : ℕ // Path t2 806129 514735 w} :=
  ⟨48760, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_6 : {w : ℕ // Path t2 806129 48760 w} :=
  ⟨325894, segment (n:=1099) (by decide +kernel)⟩
set_option maxHeartbeats 5000000 in
private def g2_7 : {w : ℕ // Path t2 806129 325894 w} :=
  ⟨115509, segment (n:=696) (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
private theorem full2 : Path t2 806129 115509 115509 :=
  (Path.join (Path.join (Path.join g2_0.property g2_1.property) (Path.join g2_2.property g2_3.property)) (Path.join (Path.join g2_4.property g2_5.property) (Path.join g2_6.property g2_7.property)))

theorem cert400039999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(400039999 | 10^(2^k*r)+1) = -1 := by
  have h := states (u:=10) (cycle full1) k hk
  unfold t1 at h
  obtain ⟨r,hr,hn⟩ := tested hp1 (by decide) (by decide) h
  have hd : ∀ i ∈ rs1, i ∣ 17325 := by decide
  refine ⟨r, hd r hr, ?_⟩
  rw [← pow_mul] at hn
  rw [← Nat.cast_ofNat (n:=400039999),
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (mod4 hk (hd r hr))]
  exact hn

theorem cert24989999 (k : ℕ) (hk : 4 ≤ k) :
    ∃ r : ℕ, r ∣ 17325 ∧ J(24989999 | 10^(2^k*r)+1) = -1 := by
  have h := states (u:=10^15) (cycle full2) k hk
  unfold t2 at h
  obtain ⟨r,hr,hn⟩ := tested hp2 (by decide) (by decide) h
  have hd : ∀ i ∈ rs2, 15*i ∣ 17325 := by decide
  refine ⟨15*r, hd r hr, ?_⟩
  rw [← pow_mul, ← pow_mul, Nat.mul_left_comm 15 (2^k) r] at hn
  have hc : (10:ℕ)^(2^k*(15*r))+1 ≡ 2 [MOD 31] := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2^k) 15, Nat.mul_assoc, pow_mul]
    have h₀ : (10:ℕ)^15 ≡ 1 [MOD 31] := by decide
    simpa using (h₀.pow (2^k*r)).add_right 1
  have hj : J(↑((10:ℕ)^(2^k*(15*r))+1) | 31) = 1 := by
    have H : J(↑((10:ℕ)^(2^k*(15*r))+1) | 31) = J(↑(2:ℕ) | 31) := by
      apply jacobiSym.mod_left'
      rw [← Int.natCast_mod, ← Int.natCast_mod, show _%31 = _%31 from hc]
    rw [H]
    decide +kernel
  rw [← Nat.cast_ofNat (n:=24989999),
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (mod4 hk (hd r hr)),
    show (24989999:ℕ) = 31*806129 by decide, jacobiSym.mul_right, hj, hn, one_mul]

end FiveLong

namespace FiveDescent

private theorem certificates : ∀ p ∈ constants, Cert p := by
  intro p hp
  simp only [constants, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FiveShort.cert19724
  · exact FiveShort.cert29776
  · exact FiveShort.cert20224
  · exact FiveShort.cert30226
  · exact FiveShort.cert19774
  · exact FiveShort.cert29726
  · exact FiveShort.cert20274
  · exact FiveLong.cert24989999
  · exact FiveShort.cert25005001
  · exact FiveShort.cert24994999
  · exact FiveShort.cert25000001
  · exact FiveShort.cert24999999
  · exact FiveLong.cert400039999
  · exact FiveShort.cert200040001
  · exact FiveShort.cert200039999
  · exact FiveShort.cert40001
  · exact FiveShort.cert39999

end FiveDescent

theorem OMA.solution : OMA.R_mo_461569_R2_H1_R1_H3_R1.H1 := by
  intro m x hs hn he
  exact FiveTails.classify m x hs hn he
    (FiveDescent.triple FiveDescent.certificates FiveSieve.sieve x)
