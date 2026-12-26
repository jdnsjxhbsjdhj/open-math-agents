import OMAReductions.R_mo_461569_R1_H3_R1_H1_R1_H2_R1

-- Step mo-461569.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction mo-461569.R1.H3.R1.H1.R1.H2.R1
-- Credit: @dchaplinsky
-- H2 := ∀ k : ℕ, Odd k → 375501 < 50*k+2 →     3 ≤ ((Nat.digits 10 (k*(25*k+2))).filter (· != 0)).length →     (Nat.digits 10 (k*(25*k+2))).sum ≠ 5

namespace OddDecimal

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

private abbrev passes (m : ℕ) : Prop :=
  (1 + 25 * m) ^ 3 % 7 ≤ 1 ∧ (1 + 25 * m) ^ 6 % 13 ≤ 1 ∧
  (1 + 25 * m) ^ 18 % 37 ≤ 1

private theorem checkSquare {x m r : ℕ} (e : x ^ 2 = 1 + 25 * m)
    (h : m ≡ r [MOD 3367]) : passes r := by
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
  have rows : ∀ j : Fin 6,
      (passes (103 + 10^j.val) → j.val % 2 = 0) ∧
      (passes (1111 + 10^j.val) → j.val % 2 = 0) ∧
      ¬ passes (2011 + 10^j.val) ∧
      ∀ i : Fin 6, ¬ passes (10011 + 10^i.val + 10^j.val) := by decide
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

-- This applies to both signs in 50*k ± 2 for odd k, regardless of the number of nonzero digits.
theorem digit_sum_ne_five (x m : ℕ) (hx : 27776 < x) (hev : Even x)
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

end OddDecimal

theorem OMA.solution : OMA.R_mo_461569_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro k hk h _
  apply OddDecimal.digit_sum_ne_five (25*k+1) _ (by omega)
  · obtain ⟨j,hj⟩ := hk
    exact ⟨25*j+13, by omega⟩
  · ring
