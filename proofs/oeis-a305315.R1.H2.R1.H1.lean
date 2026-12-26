import OMAReductions.R_oeis_a305315_R1_H2_R1

/-!
# Proof of `oeis-a305315.R1.H2.R1.H1`

We show that the negative Pell equation `r ^ 2 + 100 = 221 * Nat.fib (2 * k + 1) ^ 2`
has no solutions for `k > 4` (i.e., odd indices `n = 2 * k + 1 ≥ 11`).

1. **Pisano prime screening**: Seven small primes (`11, 23, 71, 83, 167, 241, 1427`) whose
   Fibonacci square half-periods divide `840` force every odd solution index `n` into
   `n % 840 ∈ {1, 3, 7, 833, 837, 839}`. A single additional prime (`503`, half-period `504 ∣ 2520`)
   refines the `{7, 833}` classes to `n % 2520 ∈ {7, 2513}`.
2. **Lucas-Jacobi elimination**: Writing `n ± a = 2 ^ s * u` (`a ∈ {1, 3, 7}`, `s ≥ 3`, `u` odd,
   with `105 ∣ u` for `a ∈ {1, 3}` and `315 ∣ u` for `a = 7`), for every divisor `c ∣ u` and every
   odd divisor `d ∣ luc (c * 2 ^ s)` we obtain
   `(10 * r : ZMod d) ^ 2 = 4 * (-5 * (221 * luc a ^ 2 + 500))`.
   Since `luc (2 * m) = luc m ^ 2 - 2`, the residue `luc (2 ^ s) % (8 * |D_a|)` falls into a small
   finite cycle (lengths `7`, `6`, `157` for `a = 1, 3, 7`), and at every state at least one valid
   divisor `c` gives `jacobiSym D_a d = -1`, contradicting `ZMod.nonsquare_of_jacobiSym_eq_neg_one`.
-/

open Nat

-- Part 1: Modular Fibonacci and Pisano screening

private def fibStep (p : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.2, (ab.1 + ab.2) % p)

private def fibPairMod (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % p)
  | n + 1 => fibStep p (fibPairMod p n)

private lemma fibPairMod_add (p a b : ℕ) :
    fibPairMod p (a + b) = (fibStep p)^[b] (fibPairMod p a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, fibPairMod, ih, Function.iterate_succ_apply']

private lemma fibPairMod_spec (p n : ℕ) :
    (fibPairMod p n).1 = fib n % p ∧ (fibPairMod p n).2 = fib (n + 1) % p := by
  induction n with
  | zero => simp [fibPairMod]
  | succ n ih =>
    constructor
    · change (fibPairMod p n).2 = fib (n + 1) % p
      exact ih.2
    · change ((fibPairMod p n).1 + (fibPairMod p n).2) % p = fib (n + 2) % p
      rw [ih.1, ih.2, fib_add_two, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma fib_shift_sq_zmod (p m n : ℕ)
    (h0 : (fib m : ZMod p) = 0) (h1 : (fib (m + 1) : ZMod p) ^ 2 = 1) :
    (fib (n + m) : ZMod p) ^ 2 = (fib n : ZMod p) ^ 2 := by
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [show n.succ + m = n + m + 1 by omega, fib_add]
    push_cast
    rw [h0, mul_zero, zero_add, mul_pow, h1, mul_one]

private lemma fib_mod_sq_zmod (p m n : ℕ)
    (h0 : (fibPairMod p m).1 = 0) (h1 : ((fibPairMod p m).2 ^ 2) % p = 1) :
    (fib n : ZMod p) ^ 2 = (fib (n % m) : ZMod p) ^ 2 := by
  have h0z : (fib m : ZMod p) = 0 := by
    have hs := (fibPairMod_spec p m).1
    rw [h0] at hs
    rw [← ZMod.natCast_mod, ← hs, Nat.cast_zero]
  have h1z : (fib (m + 1) : ZMod p) ^ 2 = 1 := by
    have hs := (fibPairMod_spec p m).2
    rw [← ZMod.natCast_mod (fib (m + 1)) p, ← hs, ← Nat.cast_pow, ← ZMod.natCast_mod, h1,
      Nat.cast_one]
  have hq : ∀ q r : ℕ, (fib (r + m * q) : ZMod p) ^ 2 = (fib r : ZMod p) ^ 2 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + m * (q + 1) = (r + m * q) + m by ring,
        fib_shift_sq_zmod p m _ h0z h1z, ih r]
  have hdiv : n % m + m * (n / m) = n := Nat.mod_add_div n m
  conv_lhs => rw [← hdiv]
  exact hq (n / m) (n % m)

-- Structurally recursive modular exponentiation (reduces cleanly in `decide`)
private def powModFuel (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | fuel + 1, b, e =>
    if e = 0 then 1 % p
    else
      let half := powModFuel p fuel ((b * b) % p) (e / 2)
      if e % 2 = 0 then half else (b * half) % p

private lemma powModFuel_cast (p : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → (powModFuel p fuel b e : ZMod p) = (b : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    intro b e he
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih ((b * b) % p) (e / 2) hlt, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul,
        show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih ((b * b) % p) (e / 2) hlt, ZMod.natCast_mod,
        Nat.cast_mul, ← sq, ← pow_mul]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ]
      ring

private lemma euler_test (p m n r : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hp_lt : (p - 1) / 2 < 2 ^ 12)
    (h0 : (fibPairMod p m).1 = 0) (h1 : ((fibPairMod p m).2 ^ 2) % p = 1)
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2) :
    powModFuel p 12 ((221 * (fibPairMod p (n % m)).1 ^ 2 + 100 * p - 100) % p) ((p - 1) / 2) ≠
      p - 1 := by
  intro hbad
  have hsq : (r : ZMod p) ^ 2 =
      (((221 * (fibPairMod p (n % m)).1 ^ 2 + 100 * p - 100) % p : ℕ) : ZMod p) := by
    have hfz : (fib n : ZMod p) ^ 2 = ((fibPairMod p (n % m)).1 : ZMod p) ^ 2 := by
      rw [fib_mod_sq_zmod p m n h0 h1, (fibPairMod_spec p (n % m)).1, ZMod.natCast_mod]
    have hrz := congrArg (fun x : ℕ => (x : ZMod p)) hr
    push_cast at hrz
    rw [hfz] at hrz
    rw [ZMod.natCast_mod,
      Nat.cast_sub (by omega : 100 ≤ 221 * (fibPairMod p (n % m)).1 ^ 2 + 100 * p)]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero]
    linear_combination hrz
  have hp_odd : 2 * ((p - 1) / 2) = p - 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · omega
  have hpow : (r : ZMod p) ^ (p - 1) = (-1 : ZMod p) := by
    calc (r : ZMod p) ^ (p - 1)
        = ((r : ZMod p) ^ 2) ^ ((p - 1) / 2) := by rw [← pow_mul, hp_odd]
      _ = (((221 * (fibPairMod p (n % m)).1 ^ 2 + 100 * p - 100) % p : ℕ) : ZMod p) ^ ((p - 1) / 2) := by
            rw [hsq]
      _ = (powModFuel p 12 ((221 * (fibPairMod p (n % m)).1 ^ 2 + 100 * p - 100) % p) ((p - 1) / 2) : ZMod p) := by
            rw [powModFuel_cast p 12 _ _ hp_lt]
      _ = ((p - 1 : ℕ) : ZMod p) := by rw [hbad]
      _ = (-1 : ZMod p) := by rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hneg1_ne_zero : (-1 : ZMod p) ≠ 0 := by
    intro h
    have h10 : ((1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h10
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hneg1_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hd
    omega
  by_cases hr0 : (r : ZMod p) = 0
  · rw [hr0, zero_pow (by omega : p - 1 ≠ 0)] at hpow
    exact hneg1_ne_zero hpow.symm
  · have hflt : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
    rw [hflt] at hpow
    exact hneg1_ne_one hpow.symm

private def fibTableAux (p a b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => a :: fibTableAux p b ((a + b) % p) k

private lemma fibTableAux_getD (p k j : ℕ) (hj : j < k) (i : ℕ) :
    (fibTableAux p (fibPairMod p i).1 (fibPairMod p i).2 k).getD j 0 =
      (fibPairMod p (i + j)).1 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [fibTableAux]
    | succ j =>
      simp only [fibTableAux, List.getD_cons_succ]
      have hstep : ((fibPairMod p i).1 + (fibPairMod p i).2) % p = (fibPairMod p (i + 1)).2 := rfl
      have hstep1 : (fibPairMod p i).2 = (fibPairMod p (i + 1)).1 := rfl
      rw [hstep, hstep1, ih j (by omega) (i + 1), show i + 1 + j = i + (j + 1) by omega]

private def fibTable (p m : ℕ) : List ℕ :=
  fibTableAux p 0 (1 % p) m

private lemma fibTable_getD (p m r : ℕ) (hr : r < m) :
    (fibTable p m).getD r 0 = (fibPairMod p r).1 := by
  simpa [fibTable, fibPairMod] using fibTableAux_getD p m r hr 0

private def isBadAt (p : ℕ) (tbl : List ℕ) (r m : ℕ) : Bool :=
  let f := tbl.getD (r % m) 0
  powModFuel p 12 ((221 * f * f + 100 * p - 100) % p) ((p - 1) / 2) == p - 1

private def screen840Go (t11 t23 t71 t83 t167 t241 t1427 : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q =>
    let r := 2 * q + 1
    let ok := r == 1 || r == 3 || r == 7 || r == 833 || r == 837 || r == 839 ||
      isBadAt 11 t11 r 10 || isBadAt 23 t23 r 24 || isBadAt 71 t71 r 70 ||
      isBadAt 83 t83 r 84 || isBadAt 167 t167 r 168 || isBadAt 241 t241 r 120 ||
      isBadAt 1427 t1427 r 84
    ok && screen840Go t11 t23 t71 t83 t167 t241 t1427 k (q + 1)

private lemma screen840_go_sound (t11 t23 t71 t83 t167 t241 t1427 : List ℕ) :
    ∀ len start : ℕ,
      screen840Go t11 t23 t71 t83 t167 t241 t1427 len start = true →
      ∀ q, start ≤ q → q < start + len →
        let r := 2 * q + 1
        (r == 1 || r == 3 || r == 7 || r == 833 || r == 837 || r == 839 ||
          isBadAt 11 t11 r 10 || isBadAt 23 t23 r 24 || isBadAt 71 t71 r 70 ||
          isBadAt 83 t83 r 84 || isBadAt 167 t167 r 168 || isBadAt 241 t241 r 120 ||
          isBadAt 1427 t1427 r 84) = true := by
  intro len
  induction len with
  | zero => intro _ _ q h1 h2; omega
  | succ len ih =>
    intro start hgo q h1 h2
    unfold screen840Go at hgo
    simp only [Bool.and_eq_true] at hgo
    by_cases hq : q = start
    · subst hq; exact hgo.1
    · exact ih (start + 1) hgo.2 q (by omega) (by omega)

private lemma scr840_a :
    screen840Go (fibTable 11 10) (fibTable 23 24) (fibTable 71 70) (fibTable 83 84)
      (fibTable 167 168) (fibTable 241 120) (fibTable 1427 84) 140 0 = true := by decide
private lemma scr840_b :
    screen840Go (fibTable 11 10) (fibTable 23 24) (fibTable 71 70) (fibTable 83 84)
      (fibTable 167 168) (fibTable 241 120) (fibTable 1427 84) 140 140 = true := by decide
private lemma scr840_c :
    screen840Go (fibTable 11 10) (fibTable 23 24) (fibTable 71 70) (fibTable 83 84)
      (fibTable 167 168) (fibTable 241 120) (fibTable 1427 84) 140 280 = true := by decide

private lemma hp11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private lemma hp23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
private lemma hp71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
private lemma hp83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
private lemma hp167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩
private lemma hp241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
private lemma hp1427 : Fact (Nat.Prime 1427) := ⟨by norm_num⟩
private lemma hp503 : Fact (Nat.Prime 503) := ⟨by norm_num⟩

private lemma per11 : (fibPairMod 11 10).1 = 0 ∧ ((fibPairMod 11 10).2 ^ 2) % 11 = 1 := by decide
private lemma per23 : (fibPairMod 23 24).1 = 0 ∧ ((fibPairMod 23 24).2 ^ 2) % 23 = 1 := by decide
private lemma per71 : (fibPairMod 71 70).1 = 0 ∧ ((fibPairMod 71 70).2 ^ 2) % 71 = 1 := by decide
private lemma per83 : (fibPairMod 83 84).1 = 0 ∧ ((fibPairMod 83 84).2 ^ 2) % 83 = 1 := by decide
private lemma fib167_84 : fibPairMod 167 84 = (20, 10) := by decide
private lemma per167 : (fibPairMod 167 168).1 = 0 ∧ ((fibPairMod 167 168).2 ^ 2) % 167 = 1 := by
  have h : fibPairMod 167 168 = (fibStep 167)^[84] (20, 10) := by
    rw [show (168 : ℕ) = 84 + 84 by decide, fibPairMod_add, fib167_84]
  rw [h]; decide
private lemma per241 : (fibPairMod 241 120).1 = 0 ∧ ((fibPairMod 241 120).2 ^ 2) % 241 = 1 := by
  have h : fibPairMod 241 120 = (fibStep 241)^[60] (fibPairMod 241 60) := by
    rw [show (120 : ℕ) = 60 + 60 by decide, fibPairMod_add]
  rw [h]; decide
private lemma per1427 : (fibPairMod 1427 84).1 = 0 ∧ ((fibPairMod 1427 84).2 ^ 2) % 1427 = 1 := by decide
private lemma fib503_72 : fibPairMod 503 72 = (496, 444) := by decide
private lemma fib503_144 : fibPairMod 503 144 = (274, 9) := by
  rw [show (144 : ℕ) = 72 + 72 by decide, fibPairMod_add, fib503_72]; decide
private lemma fib503_216 : fibPairMod 503 216 = (276, 66) := by
  rw [show (216 : ℕ) = 144 + 72 by decide, fibPairMod_add, fib503_144]; decide
private lemma fib503_288 : fibPairMod 503 288 = (276, 210) := by
  rw [show (288 : ℕ) = 216 + 72 by decide, fibPairMod_add, fib503_216]; decide
private lemma fib503_360 : fibPairMod 503 360 = (274, 265) := by
  rw [show (360 : ℕ) = 288 + 72 by decide, fibPairMod_add, fib503_288]; decide
private lemma fib503_432 : fibPairMod 503 432 = (496, 52) := by
  rw [show (432 : ℕ) = 360 + 72 by decide, fibPairMod_add, fib503_360]; decide
private lemma fib503_504 : fibPairMod 503 504 = (0, 502) := by
  rw [show (504 : ℕ) = 432 + 72 by decide, fibPairMod_add, fib503_432]; decide
private lemma per503 : (fibPairMod 503 504).1 = 0 ∧ ((fibPairMod 503 504).2 ^ 2) % 503 = 1 := by
  rw [fib503_504]; decide

private lemma not_isBadAt (p m M n r : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hp_lt : (p - 1) / 2 < 2 ^ 12)
    (hm : 0 < m) (hdiv : m ∣ M)
    (hper : (fibPairMod p m).1 = 0 ∧ ((fibPairMod p m).2 ^ 2) % p = 1)
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2) :
    isBadAt p (fibTable p m) (n % M) m = false := by
  unfold isBadAt
  dsimp only
  rw [Nat.mod_mod_of_dvd n hdiv, fibTable_getD p m (n % m) (Nat.mod_lt n hm)]
  have hne := euler_test p m n r hp3 hp_lt hper.1 hper.2 hr
  have hsq : 221 * (fibPairMod p (n % m)).1 * (fibPairMod p (n % m)).1 =
      221 * (fibPairMod p (n % m)).1 ^ 2 := by ring
  rw [hsq]
  exact beq_false_of_ne hne

private lemma mod840_filter (n r : ℕ) (hodd : n % 2 = 1)
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2) :
    n % 840 = 1 ∨ n % 840 = 3 ∨ n % 840 = 7 ∨
    n % 840 = 833 ∨ n % 840 = 837 ∨ n % 840 = 839 := by
  have := hp11; have := hp23; have := hp71; have := hp83
  have := hp167; have := hp241; have := hp1427
  set q := (n % 840) / 2
  have hq : q < 420 := by omega
  have hr_eq : 2 * q + 1 = n % 840 := by omega
  have hall :
      let r0 := 2 * q + 1
      (r0 == 1 || r0 == 3 || r0 == 7 || r0 == 833 || r0 == 837 || r0 == 839 ||
        isBadAt 11 (fibTable 11 10) r0 10 || isBadAt 23 (fibTable 23 24) r0 24 ||
        isBadAt 71 (fibTable 71 70) r0 70 || isBadAt 83 (fibTable 83 84) r0 84 ||
        isBadAt 167 (fibTable 167 168) r0 168 || isBadAt 241 (fibTable 241 120) r0 120 ||
        isBadAt 1427 (fibTable 1427 84) r0 84) = true := by
    by_cases h1 : q < 140
    · exact screen840_go_sound _ _ _ _ _ _ _ 140 0 scr840_a q (by omega) (by omega)
    · by_cases h2 : q < 280
      · exact screen840_go_sound _ _ _ _ _ _ _ 140 140 scr840_b q (by omega) (by omega)
      · exact screen840_go_sound _ _ _ _ _ _ _ 140 280 scr840_c q (by omega) (by omega)
  dsimp only at hall
  rw [hr_eq] at hall
  rw [not_isBadAt 11 10 840 n r (by omega) (by decide) (by omega) (by decide) per11 hr,
      not_isBadAt 23 24 840 n r (by omega) (by decide) (by omega) (by decide) per23 hr,
      not_isBadAt 71 70 840 n r (by omega) (by decide) (by omega) (by decide) per71 hr,
      not_isBadAt 83 84 840 n r (by omega) (by decide) (by omega) (by decide) per83 hr,
      not_isBadAt 167 168 840 n r (by omega) (by decide) (by omega) (by decide) per167 hr,
      not_isBadAt 241 120 840 n r (by omega) (by decide) (by omega) (by decide) per241 hr,
      not_isBadAt 1427 84 840 n r (by omega) (by decide) (by omega) (by decide) per1427 hr] at hall
  simp only [Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hall
  omega

private lemma bad503_at (r0 : ℕ) (h : powModFuel 503 12 ((221 * (fibPairMod 503 (r0 % 504)).1 ^ 2 + 100 * 503 - 100) % 503) 251 = 502)
    {n r : ℕ} (hr : r ^ 2 + 100 = 221 * fib n ^ 2) (hn : n % 2520 = r0) : False := by
  have := hp503
  have hne := euler_test 503 504 n r (by omega) (by decide) per503.1 per503.2 hr
  have hmod : n % 504 = r0 % 504 := by rw [← hn, Nat.mod_mod_of_dvd n (by decide : 504 ∣ 2520)]
  rw [hmod] at hne
  exact hne h

private lemma mod2520_seven (n r : ℕ) (h840 : n % 840 = 7 ∨ n % 840 = 833)
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2) :
    n % 2520 = 7 ∨ n % 2520 = 2513 := by
  have hcases : n % 2520 = 7 ∨ n % 2520 = 847 ∨ n % 2520 = 1687 ∨
      n % 2520 = 833 ∨ n % 2520 = 1673 ∨ n % 2520 = 2513 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact Or.inl h
  · exfalso; apply bad503_at 847 _ hr h
    rw [show 847 % 504 = 288 + 55 by decide, fibPairMod_add, fib503_288]; decide
  · exfalso; apply bad503_at 1687 _ hr h
    rw [show 1687 % 504 = 144 + 31 by decide, fibPairMod_add, fib503_144]; decide
  · exfalso; apply bad503_at 833 _ hr h
    rw [show 833 % 504 = 288 + 41 by decide, fibPairMod_add, fib503_288]; decide
  · exfalso; apply bad503_at 1673 _ hr h
    rw [show 1673 % 504 = 144 + 17 by decide, fibPairMod_add, fib503_144]; decide
  · exact Or.inr h

-- Part 2: Lucas numbers and Fibonacci-Lucas identities

private def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc n + luc (n + 1)

private lemma luc_add_two (n : ℕ) : luc (n + 2) = luc n + luc (n + 1) := rfl

private lemma luc_eq_fib (n : ℕ) : luc n + fib n = 2 * fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [luc_add_two, fib_add_two, fib_add_two]
    omega

private lemma luc_sq_sub_five_fib_sq (n : ℕ) :
    (luc n : ℤ) ^ 2 - 5 * (fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : (luc n : ℤ) + (fib n : ℤ) = 2 * (fib (n + 1) : ℤ) := by
      exact_mod_cast luc_eq_fib n
    have h2 : (luc (n + 1) : ℤ) + (fib (n + 1) : ℤ) = 2 * (fib (n + 2) : ℤ) := by
      exact_mod_cast luc_eq_fib (n + 1)
    have h3 : (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
      exact_mod_cast fib_add_two
    have hluc1 : 2 * (luc (n + 1) : ℤ) = (luc n : ℤ) + 5 * (fib n : ℤ) := by linarith
    have hfib1 : 2 * (fib (n + 1) : ℤ) = (luc n : ℤ) + (fib n : ℤ) := by linarith
    have h4 : 4 * ((luc (n + 1) : ℤ) ^ 2 - 5 * (fib (n + 1) : ℤ) ^ 2) =
        -4 * ((luc n : ℤ) ^ 2 - 5 * (fib n : ℤ) ^ 2) := by
      calc 4 * ((luc (n + 1) : ℤ) ^ 2 - 5 * (fib (n + 1) : ℤ) ^ 2)
          = (2 * (luc (n + 1) : ℤ)) ^ 2 - 5 * (2 * (fib (n + 1) : ℤ)) ^ 2 := by ring
        _ = ((luc n : ℤ) + 5 * (fib n : ℤ)) ^ 2 - 5 * ((luc n : ℤ) + (fib n : ℤ)) ^ 2 := by
            rw [hluc1, hfib1]
        _ = -4 * ((luc n : ℤ) ^ 2 - 5 * (fib n : ℤ) ^ 2) := by ring
    rw [ih] at h4
    have h5 : 4 * ((-1 : ℤ) ^ (n + 1)) = -(4 * (-1 : ℤ) ^ n) := by rw [pow_succ]; ring
    linarith

private lemma two_fib_add_luc (x a : ℕ) :
    2 * fib (x + a) = fib a * luc x + luc a * fib x := by
  induction a using Nat.twoStepInduction with
  | zero => simp [luc]
  | one =>
    have h := luc_eq_fib x
    simp [luc]
    omega
  | more a ih0 ih1 =>
    rw [show x + (a + 2) = (x + a) + 2 by omega, fib_add_two, fib_add_two, luc_add_two]
    rw [show x + a + 1 = x + (a + 1) by omega]
    linarith

private lemma two_fib_sub_luc (x a : ℕ) (hax : a ≤ x) :
    2 * (fib (x - a) : ℤ) = (-1 : ℤ) ^ a * ((luc a : ℤ) * fib x - (fib a : ℤ) * luc x) := by
  induction a using Nat.twoStepInduction with
  | zero => simp [luc]
  | one =>
    have h1 : (luc x : ℤ) + (fib x : ℤ) = 2 * (fib (x + 1) : ℤ) := by
      exact_mod_cast luc_eq_fib x
    have h2 : fib (x + 1) = fib (x - 1) + fib x := by
      have hx : x - 1 + 2 = x + 1 := by omega
      have hx1 : x - 1 + 1 = x := by omega
      rw [← hx, fib_add_two, hx1]
    have h2z : (fib (x + 1) : ℤ) = (fib (x - 1) : ℤ) + (fib x : ℤ) := by exact_mod_cast h2
    simp only [pow_one, luc, fib_one, Nat.cast_one, one_mul]
    linarith
  | more a ih0 ih1 =>
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    have hf : fib (x - a) = fib (x - (a + 2)) + fib (x - (a + 1)) := by
      have he1 : x - (a + 2) + 2 = x - a := by omega
      have he2 : x - (a + 2) + 1 = x - (a + 1) := by omega
      rw [← he1, fib_add_two, he2]
    have hfz : (fib (x - a) : ℤ) = (fib (x - (a + 2)) : ℤ) + (fib (x - (a + 1)) : ℤ) := by
      exact_mod_cast hf
    have hfa : (fib (a + 2) : ℤ) = (fib a : ℤ) + (fib (a + 1) : ℤ) := by
      exact_mod_cast fib_add_two
    have hla : (luc (a + 2) : ℤ) = (luc a : ℤ) + (luc (a + 1) : ℤ) := by
      exact_mod_cast luc_add_two a
    rw [hfa, hla, pow_add, show (-1 : ℤ) ^ 2 = 1 by decide, mul_one]
    rw [pow_succ] at h1
    linarith

private lemma two_luc_add (x y : ℕ) :
    2 * luc (x + y) = luc x * luc y + 5 * fib x * fib y := by
  induction y using Nat.twoStepInduction with
  | zero => simp [luc]; ring
  | one =>
    have h1 : luc x + fib x = 2 * fib (x + 1) := luc_eq_fib x
    have h2 : luc (x + 1) + fib (x + 1) = 2 * fib (x + 2) := luc_eq_fib (x + 1)
    have h3 : fib (x + 2) = fib x + fib (x + 1) := fib_add_two
    simp only [luc, fib_one, mul_one]
    omega
  | more y ih0 ih1 =>
    rw [show x + (y + 2) = (x + y) + 2 by omega, luc_add_two, luc_add_two, fib_add_two]
    rw [show x + y + 1 = x + (y + 1) by omega]
    linarith

private lemma two_luc_sub (x y : ℕ) (hyx : y ≤ x) :
    2 * (luc (x - y) : ℤ) = (-1 : ℤ) ^ y * ((luc x : ℤ) * luc y - 5 * (fib x : ℤ) * fib y) := by
  induction y using Nat.twoStepInduction with
  | zero => simp [luc]; ring
  | one =>
    have hx : x - 1 + 2 = x + 1 := by omega
    have hx1 : x - 1 + 1 = x := by omega
    have hluc2 : (luc (x + 1) : ℤ) = (luc (x - 1) : ℤ) + (luc x : ℤ) := by
      exact_mod_cast (by rw [← hx, luc_add_two, hx1] : luc (x + 1) = luc (x - 1) + luc x)
    have hadd : 2 * (luc (x + 1) : ℤ) = (luc x : ℤ) + 5 * (fib x : ℤ) := by
      have h := two_luc_add x 1
      simp only [luc, fib_one, mul_one] at h
      exact_mod_cast h
    simp only [pow_one, luc, fib_one, Nat.cast_one, mul_one]
    linarith
  | more y ih0 ih1 =>
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    have hl : luc (x - y) = luc (x - (y + 2)) + luc (x - (y + 1)) := by
      have he1 : x - (y + 2) + 2 = x - y := by omega
      have he2 : x - (y + 2) + 1 = x - (y + 1) := by omega
      rw [← he1, luc_add_two, he2]
    have hlz : (luc (x - y) : ℤ) = (luc (x - (y + 2)) : ℤ) + (luc (x - (y + 1)) : ℤ) := by
      exact_mod_cast hl
    have hfy : (fib (y + 2) : ℤ) = (fib y : ℤ) + (fib (y + 1) : ℤ) := by
      exact_mod_cast fib_add_two
    have hly : (luc (y + 2) : ℤ) = (luc y : ℤ) + (luc (y + 1) : ℤ) := by
      exact_mod_cast luc_add_two y
    rw [hfy, hly, pow_add, show (-1 : ℤ) ^ 2 = 1 by decide, mul_one]
    rw [pow_succ] at h1
    linarith

private lemma luc_add_add_luc_sub {x y : ℕ} (hyx : y ≤ x) (hy : Even y) :
    luc (x + y) + luc (x - y) = luc x * luc y := by
  have h1 : 2 * (luc (x + y) : ℤ) = (luc x : ℤ) * luc y + 5 * (fib x : ℤ) * fib y := by
    exact_mod_cast two_luc_add x y
  have h2 := two_luc_sub x y hyx
  rw [hy.neg_one_pow, one_mul] at h2
  have hsum : (luc (x + y) : ℤ) + (luc (x - y) : ℤ) = (luc x : ℤ) * luc y := by linarith
  exact_mod_cast hsum

private lemma luc_two_mul {m : ℕ} (hm : Even m) : luc (2 * m) + 2 = luc m ^ 2 := by
  have h := luc_add_add_luc_sub (x := m) (y := m) le_rfl hm
  rw [Nat.sub_self, show m + m = 2 * m by omega, luc, ← sq] at h
  exact h

private lemma luc_dvd_mul_odd (m j : ℕ) (hm : Even m) : luc m ∣ luc (m * (2 * j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := luc_add_add_luc_sub (x := m * (2 * j + 2)) (y := m)
      (Nat.le_mul_of_pos_right m (by omega)) hm
    have he1 : m * (2 * j + 2) + m = m * (2 * (j + 1) + 1) := by ring
    have he2 : m * (2 * j + 2) - m = m * (2 * j + 1) := by
      have : m * (2 * j + 2) = m * (2 * j + 1) + m := by ring
      omega
    rw [he1, he2] at hstep
    have hd1 : luc m ∣ luc (m * (2 * j + 2)) * luc m := dvd_mul_left _ _
    rw [← hstep] at hd1
    exact (Nat.dvd_add_left ih).mp hd1

private lemma luc_mod_four (n : ℕ) :
    luc n % 4 = ([2, 1, 3, 0, 3, 3] : List ℕ).getD (n % 6) 0 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [luc_add_two, Nat.add_mod, ih0, ih1]
    have h6 : n % 6 < 6 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
    have h2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
    rw [h1, h2]
    generalize n % 6 = r at h6 ⊢
    interval_cases r <;> decide

private lemma luc_even_mod_four {m : ℕ} (hm : Even m) :
    (¬ 3 ∣ m → Odd (luc m)) ∧ (3 ∣ m → Odd (luc m / 2) ∧ 2 * (luc m / 2) = luc m) := by
  have h4 := luc_mod_four m
  obtain ⟨k, rfl⟩ := hm
  have h6 : (k + k) % 6 = 0 ∨ (k + k) % 6 = 2 ∨ (k + k) % 6 = 4 := by omega
  constructor
  · intro h3
    have hne : (k + k) % 6 ≠ 0 := fun h => h3 (by omega)
    rcases h6 with h | h | h
    · exact absurd h hne
    · rw [h] at h4; simp only [List.getD_cons_succ, List.getD_cons_zero] at h4
      exact Nat.odd_iff.mpr (by omega)
    · rw [h] at h4; simp only [List.getD_cons_succ, List.getD_cons_zero] at h4
      exact Nat.odd_iff.mpr (by omega)
  · intro h3
    have hz : (k + k) % 6 = 0 := by omega
    rw [hz] at h4
    simp only [List.getD_cons_zero] at h4
    exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩

-- Part 3: Structurally recursive Jacobi symbol and master contradiction

private def jacobiRec (a : ℤ) (b : ℕ) : ℕ → ℤ
  | 0 => 0
  | fuel + 1 =>
    if b = 1 then 1
    else
      let r := (a % (b : ℤ)).toNat
      if r = 0 then 0
      else if r % 2 = 0 then
        let s : ℤ := if b % 8 = 3 || b % 8 = 5 then -1 else 1
        s * jacobiRec ((r / 2 : ℕ) : ℤ) b fuel
      else
        let s : ℤ := if r % 4 = 3 && b % 4 = 3 then -1 else 1
        s * jacobiRec (b : ℤ) r fuel

private lemma jacobi_at_two_val {b : ℕ} (hb : Odd b) :
    jacobiSym 2 b = if b % 8 = 3 || b % 8 = 5 then -1 else 1 := by
  rw [jacobiSym.at_two hb]
  have hmod : (b : ZMod 8) = ((b % 8 : ℕ) : ZMod 8) := by rw [ZMod.natCast_mod]
  have h8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
    have := Nat.odd_iff.mp hb
    omega
  rw [hmod]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

private lemma jacobiRec_sound :
    ∀ (fuel : ℕ) (a : ℤ) (b : ℕ), Odd b →
      jacobiRec a b fuel ≠ 0 → jacobiRec a b fuel = jacobiSym a b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hne; exact absurd rfl hne
  | succ fuel ih =>
    intro a b hb hne
    have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb; omega
    dsimp only [jacobiRec] at hne ⊢
    by_cases hb1 : b = 1
    · rw [if_pos hb1]; subst hb1; simp
    · rw [if_neg hb1] at hne ⊢
      set r := (a % (b : ℤ)).toNat
      have hr_cast : (r : ℤ) = a % (b : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
      by_cases hr0 : r = 0
      · rw [if_pos hr0] at hne; exact absurd rfl hne
      · rw [if_neg hr0] at hne ⊢
        by_cases hrev : r % 2 = 0
        · rw [if_pos hrev] at hne ⊢
          have hne' : jacobiRec ((r / 2 : ℕ) : ℤ) b fuel ≠ 0 := by
            intro hz; rw [hz, mul_zero] at hne; exact hne rfl
          rw [ih ((r / 2 : ℕ) : ℤ) b hb hne']
          rw [jacobiSym.mod_left a b, ← hr_cast]
          have h2r : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) := by omega
          rw [h2r, jacobiSym.mul_left, jacobi_at_two_val hb]
        · rw [if_neg hrev] at hne ⊢
          have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
          have hne' : jacobiRec (b : ℤ) r fuel ≠ 0 := by
            intro hz; rw [hz, mul_zero] at hne; exact hne rfl
          rw [ih (b : ℤ) r hr_odd hne']
          rw [jacobiSym.mod_left a b, ← hr_cast]
          have hqr := jacobiSym.quadratic_reciprocity hr_odd hb
          have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by have := Nat.odd_iff.mp hr_odd; omega
          have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by have := Nat.odd_iff.mp hb; omega
          have hsign : (if r % 4 = 3 && b % 4 = 3 then (-1 : ℤ) else 1) =
              (-1 : ℤ) ^ (r / 2 * (b / 2)) := by
            rcases hr4 with hr1 | hr3 <;> rcases hb4 with hb1' | hb3'
            · have hev : Even (r / 2 * (b / 2)) := (Nat.even_iff.mpr (by omega)).mul_right _
              simp [hr1, hb1', hev.neg_one_pow]
            · have hev : Even (r / 2 * (b / 2)) := (Nat.even_iff.mpr (by omega)).mul_right _
              simp [hr1, hb3', hev.neg_one_pow]
            · have hev : Even (r / 2 * (b / 2)) := (Nat.even_iff.mpr (by omega)).mul_left _
              simp [hr3, hb1', hev.neg_one_pow]
            · have hodd : Odd (r / 2 * (b / 2)) :=
                (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
              simp [hr3, hb3', hodd.neg_one_pow]
          rw [hsign, hqr]

private lemma jacobi_four_mul (D : ℤ) {d : ℕ} (hd : Odd d) :
    jacobiSym (4 * D) d = jacobiSym D d := by
  have h2 : jacobiSym (2 ^ 2) d = 1 := by
    rw [jacobiSym.pow_left, jacobi_at_two_val hd]
    split_ifs <;> norm_num
  rw [show (4 : ℤ) * D = 2 ^ 2 * D by ring, jacobiSym.mul_left, h2, one_mul]

private lemma master_contradiction {a m j n r d : ℕ}
    (ha : Odd a) (hm : Even m) (hax : a ≤ m * (2 * j + 1))
    (hn : n = m * (2 * j + 1) + a ∨ n + a = m * (2 * j + 1))
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2)
    (hd_odd : Odd d) (hd_dvd : d ∣ luc m)
    (hjac : jacobiSym (-5 * (221 * (luc a : ℤ) ^ 2 + 500)) d = -1) :
    False := by
  set x := m * (2 * j + 1)
  have hx_even : Even x := hm.mul_right _
  have hd_x : d ∣ luc x := dvd_trans hd_dvd (luc_dvd_mul_odd m j hm)
  have hLx0 : (luc x : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (luc x) d).mpr hd_x
  have hfib_sq : (2 * (fib n : ZMod d)) ^ 2 = ((luc a : ZMod d) * (fib x : ZMod d)) ^ 2 := by
    rcases hn with rfl | hsub
    · have h := congrArg (fun u : ℕ => (u : ZMod d)) (two_fib_add_luc x a)
      push_cast at h
      rw [hLx0, mul_zero, zero_add] at h
      rw [h]
    · have hnx : n = x - a := by omega
      rw [hnx]
      have h := congrArg (Int.cast : ℤ → ZMod d) (two_fib_sub_luc x a hax)
      push_cast at h
      rw [ha.neg_one_pow, hLx0, mul_zero, sub_zero] at h
      rw [h]
      ring
  have h5fx : (5 : ZMod d) * (fib x : ZMod d) ^ 2 = -4 := by
    have h := congrArg (Int.cast : ℤ → ZMod d) (luc_sq_sub_five_fib_sq x)
    push_cast at h
    rw [hx_even.neg_one_pow, hLx0] at h
    linear_combination -h
  have hr_zmod : (r : ZMod d) ^ 2 + 100 = 221 * (fib n : ZMod d) ^ 2 := by
    have h := congrArg (fun u : ℕ => (u : ZMod d)) hr
    push_cast at h
    exact h
  have hsq : IsSquare ((4 * (-5 * (221 * (luc a : ℤ) ^ 2 + 500)) : ℤ) : ZMod d) := by
    refine ⟨10 * (r : ZMod d), ?_⟩
    push_cast
    linear_combination -100 * hr_zmod - 5525 * hfib_sq - 1105 * (luc a : ZMod d) ^ 2 * h5fx
  have hjac4 : jacobiSym (4 * (-5 * (221 * (luc a : ℤ) ^ 2 + 500))) d = -1 := by
    rw [jacobi_four_mul _ hd_odd, hjac]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hjac4 hsq

-- Part 4: Computable Lucas doubling orbit checker

private def stepL (mod2 x : ℕ) : ℕ :=
  (x * x + (mod2 - 2)) % mod2

private lemma stepL_add (mod2 a b x : ℕ) :
    (stepL mod2)^[a + b] x = (stepL mod2)^[b] ((stepL mod2)^[a] x) := by
  rw [add_comm, Function.iterate_add_apply]

private def lucStepAux (mod2 L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, v0, _ => v0
  | k + 1, v0, v1 => lucStepAux mod2 L k v1 ((L * v1 + (mod2 - v0)) % mod2)

private lemma stepL_spec {mod2 m : ℕ} (hmod : 2 ≤ mod2) (hm : Even m) :
    stepL mod2 (luc m % mod2) = luc (2 * m) % mod2 := by
  unfold stepL
  have h2 := luc_two_mul hm
  have heq : (luc m % mod2) * (luc m % mod2) + (mod2 - 2) ≡ luc m * luc m + (mod2 - 2) [MOD mod2] :=
    ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).add_right _
  have heq2 : luc m * luc m + (mod2 - 2) = luc (2 * m) + mod2 := by
    rw [sq] at h2
    omega
  rw [Nat.ModEq] at heq
  rw [heq, heq2, Nat.add_mod_right]

private lemma luc_pow2_mod (mod2 : ℕ) (hmod : 2 ≤ mod2) (k : ℕ) :
    luc (2 ^ (k + 3)) % mod2 = (stepL mod2)^[k] (47 % mod2) := by
  induction k with
  | zero =>
    change luc 8 % mod2 = 47 % mod2
    have h8 : luc 8 = 47 := by decide
    rw [h8]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih,
      stepL_spec hmod (Nat.even_pow.mpr ⟨by decide, by omega⟩),
      show 2 * 2 ^ (k + 3) = 2 ^ (k + 1 + 3) by ring]

private lemma lucStepAux_spec {mod2 m : ℕ} (hmod : 2 ≤ mod2) (hm : Even m) (k : ℕ) :
    ∀ j : ℕ, lucStepAux mod2 (luc m % mod2) k (luc (j * m) % mod2) (luc ((j + 1) * m) % mod2) =
      luc ((j + k) * m) % mod2 := by
  induction k with
  | zero => intro j; simp [lucStepAux]
  | succ k ih =>
    intro j
    simp only [lucStepAux]
    have hrec := luc_add_add_luc_sub (x := (j + 1) * m) (y := m)
      (Nat.le_mul_of_pos_left m (by omega)) hm
    have he1 : (j + 1) * m + m = (j + 2) * m := by ring
    have he2 : (j + 1) * m - m = j * m := by
      have : (j + 1) * m = j * m + m := by ring
      omega
    rw [he1, he2] at hrec
    have hv0_lt : luc (j * m) % mod2 < mod2 := Nat.mod_lt _ (by omega)
    have hstep : ((luc m % mod2) * (luc ((j + 1) * m) % mod2) + (mod2 - luc (j * m) % mod2)) % mod2 =
        luc ((j + 2) * m) % mod2 := by
      have h1 : (luc m % mod2) * (luc ((j + 1) * m) % mod2) ≡ luc m * luc ((j + 1) * m) [MOD mod2] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : luc m * luc ((j + 1) * m) = luc ((j + 2) * m) + luc (j * m) := by
        rw [mul_comm]; exact hrec.symm
      have h3 : (luc m % mod2) * (luc ((j + 1) * m) % mod2) + (mod2 - luc (j * m) % mod2) ≡
          (luc ((j + 2) * m) + luc (j * m)) + (mod2 - luc (j * m) % mod2) [MOD mod2] := by
        rw [← h2]; exact h1.add_right _
      have h4 : luc (j * m) + (mod2 - luc (j * m) % mod2) = mod2 * (luc (j * m) / mod2 + 1) := by
        have hdm := Nat.div_add_mod (luc (j * m)) mod2
        have hsub : luc (j * m) % mod2 + (mod2 - luc (j * m) % mod2) = mod2 := by omega
        linarith
      rw [Nat.ModEq] at h3
      rw [h3, add_assoc, h4, Nat.add_mul_mod_self_left]
    rw [hstep, show j + 2 = (j + 1) + 1 by omega, ih (j + 1),
      show j + 1 + k = j + (k + 1) by omega]

private def lucMulMod (mod2 L c : ℕ) : ℕ :=
  lucStepAux mod2 L c (2 % mod2) L

private lemma lucMulMod_spec {mod2 m : ℕ} (hmod : 2 ≤ mod2) (hm : Even m) (c : ℕ) :
    lucMulMod mod2 (luc m % mod2) c = luc (c * m) % mod2 := by
  simpa [lucMulMod, luc] using lucStepAux_spec hmod hm c 0

private def lucMulModFast (mod2 L c : ℕ) : ℕ :=
  if c = 63 then lucMulMod mod2 (lucMulMod mod2 L 9) 7 else lucMulMod mod2 L c

private lemma lucMulModFast_spec {mod2 m : ℕ} (hmod : 2 ≤ mod2) (hm : Even m) (c : ℕ) :
    lucMulModFast mod2 (luc m % mod2) c = luc (c * m) % mod2 := by
  unfold lucMulModFast
  split_ifs with hc
  · subst hc
    rw [lucMulMod_spec hmod hm 9, lucMulMod_spec hmod (hm.mul_left 9) 7]
    congr 1; ring
  · exact lucMulMod_spec hmod hm c

private def oddPartMod (M Lc : ℕ) : ℕ :=
  if Lc % 2 = 0 then (Lc / 2) % M else Lc % M

private lemma orbit_mem {mod2 len cyc x0 : ℕ} (hcyc : cyc < len)
    (hclose : (stepL mod2)^[len] x0 = (stepL mod2)^[cyc] x0) (k : ℕ) :
    ∃ i < len, (stepL mod2)^[k] x0 = (stepL mod2)^[i] x0 := by
  induction k with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi, hki⟩ := ih
    by_cases hlt : i + 1 < len
    · refine ⟨i + 1, hlt, ?_⟩
      rw [Function.iterate_succ_apply', hki, ← Function.iterate_succ_apply' (stepL mod2) i x0]
    · refine ⟨cyc, hcyc, ?_⟩
      have heq : i.succ = len := by omega
      rw [Function.iterate_succ_apply', hki, ← Function.iterate_succ_apply' (stepL mod2) i x0,
        heq, hclose]

private def checkOrbitState (D_sf : ℤ) (cs : List ℕ) (L : ℕ) : Bool :=
  let M := 4 * D_sf.natAbs
  let mod2 := 2 * M
  cs.any fun c =>
    let Lc := lucMulModFast mod2 L c
    let d := oddPartMod M Lc
    d % 2 == 1 && jacobiRec D_sf d 30 == -1

private def checkOrbitGo (D_sf : ℤ) (cs : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, L =>
    checkOrbitState D_sf cs L && checkOrbitGo D_sf cs k (stepL (2 * (4 * D_sf.natAbs)) L)

private lemma checkOrbitGo_extract (D_sf : ℤ) (cs : List ℕ) :
    ∀ (k : ℕ) (L : ℕ),
      checkOrbitGo D_sf cs k L = true →
      ∀ i < k,
        ∃ c ∈ cs,
          let M := 4 * D_sf.natAbs
          let d := oddPartMod M (lucMulModFast (2 * M) ((stepL (2 * M))^[i] L) c)
          d % 2 = 1 ∧ jacobiSym D_sf d = -1 := by
  intro k
  induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro L hgo i hi
    unfold checkOrbitGo at hgo
    simp only [Bool.and_eq_true] at hgo
    rcases hgo with ⟨hok, hrest⟩
    cases i with
    | zero =>
      unfold checkOrbitState at hok
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨c, hc, h1, h2⟩ := hok
      refine ⟨c, hc, h1, ?_⟩
      simp only [Function.iterate_zero_apply]
      have hne : jacobiRec D_sf (oddPartMod (4 * D_sf.natAbs)
          (lucMulModFast (2 * (4 * D_sf.natAbs)) L c)) 30 ≠ 0 := by rw [h2]; decide
      rw [← jacobiRec_sound 30 D_sf _ (Nat.odd_iff.mpr h1) hne, h2]
    | succ i =>
      dsimp only
      rw [Function.iterate_succ_apply]
      exact ih (stepL (2 * (4 * D_sf.natAbs)) L) hrest i (by omega)

private lemma kill_branch {a u0 n r : ℕ} (D_sf : ℤ) (cs : List ℕ) (len cyc : ℕ)
    (ha : Odd a) (hu0_odd : Odd u0) (hau0 : a ≤ 8 * u0)
    (hD_rel : ∀ d : ℕ, Odd d →
      jacobiSym (-5 * (221 * (luc a : ℤ) ^ 2 + 500)) d = jacobiSym D_sf d)
    (hD_ne : D_sf ≠ 0)
    (hcs : ∀ c ∈ cs, c ∣ u0)
    (hcyc : cyc < len)
    (hclose : (stepL (2 * (4 * D_sf.natAbs)))^[len] (47 % (2 * (4 * D_sf.natAbs))) =
      (stepL (2 * (4 * D_sf.natAbs)))^[cyc] (47 % (2 * (4 * D_sf.natAbs))))
    (horb : ∀ i < len,
      ∃ c ∈ cs,
        let M := 4 * D_sf.natAbs
        let d := oddPartMod M (lucMulModFast (2 * M) ((stepL (2 * M))^[i] (47 % (2 * M))) c)
        d % 2 = 1 ∧ jacobiSym D_sf d = -1)
    (hbig : a < n)
    (hmod : (8 * u0) ∣ (n - a) ∨ (8 * u0) ∣ (n + a))
    (hr : r ^ 2 + 100 = 221 * fib n ^ 2) :
    False := by
  have hM_pos : 0 < 4 * D_sf.natAbs := by
    have : 0 < D_sf.natAbs := Int.natAbs_pos.mpr hD_ne
    omega
  have hmod2 : 2 ≤ 2 * (4 * D_sf.natAbs) := by omega
  set M := 4 * D_sf.natAbs
  set mod2 := 2 * M
  have hx_ex : ∃ x : ℕ, 0 < x ∧ (8 * u0) ∣ x ∧ a ≤ x ∧ (n = x + a ∨ n + a = x) := by
    rcases hmod with h | h
    · have hpos : 0 < n - a := by omega
      have hge : 8 * u0 ≤ n - a := Nat.le_of_dvd hpos h
      exact ⟨n - a, hpos, h, le_trans hau0 hge, Or.inl (by omega)⟩
    · exact ⟨n + a, by omega, h, by omega, Or.inr rfl⟩
  obtain ⟨x, hx_pos, hx_dvd, hax, hnx⟩ := hx_ex
  obtain ⟨s, u, hu_odd, hxu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
  have hs3 : 3 ≤ s := by
    have h8x : 2 ^ 3 ∣ 2 ^ s * u := by
      rw [← hxu]
      exact dvd_trans (dvd_mul_right 8 u0) hx_dvd
    have hcop : Nat.Coprime (2 ^ 3) u :=
      (Nat.coprime_two_left.mpr hu_odd).pow_left 3
    have h2 : 2 ^ 3 ∣ 2 ^ s := hcop.dvd_of_dvd_mul_right h8x
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
  have hu0_dvd : u0 ∣ u := by
    have hu0x : u0 ∣ 2 ^ s * u := by
      rw [← hxu]
      exact dvd_trans (dvd_mul_left u0 8) hx_dvd
    have hcop : Nat.Coprime u0 (2 ^ s) :=
      (Nat.coprime_two_right.mpr hu0_odd).pow_right s
    exact hcop.dvd_of_dvd_mul_left hu0x
  set k := s - 3
  have hs_eq : k + 3 = s := by omega
  have hpow2_mod : luc (2 ^ s) % mod2 = (stepL mod2)^[k] (47 % mod2) := by
    rw [← hs_eq]
    exact luc_pow2_mod mod2 hmod2 k
  obtain ⟨i, hi, hki⟩ := orbit_mem hcyc hclose k
  obtain ⟨c, hc_mem, _, hjac_mod⟩ := horb i hi
  have hc_dvd_u : c ∣ u := dvd_trans (hcs c hc_mem) hu0_dvd
  obtain ⟨w, hw⟩ := hc_dvd_u
  have hw_odd : Odd w := by
    rw [hw] at hu_odd
    exact (Nat.odd_mul.mp hu_odd).2
  obtain ⟨j, hj⟩ := hw_odd
  set m := c * 2 ^ s
  have hs_even : Even (2 ^ s) := Nat.even_pow.mpr ⟨by decide, by omega⟩
  have hm_even : Even m := hs_even.mul_left c
  have hxm : x = m * (2 * j + 1) := by
    rw [hxu, hw, hj]
    ring
  have hlm_mod : lucMulModFast mod2 ((stepL mod2)^[i] (47 % mod2)) c = luc m % mod2 := by
    rw [← hki, ← hpow2_mod]
    exact lucMulModFast_spec hmod2 hs_even c
  rw [hlm_mod] at hjac_mod
  by_cases h3m : 3 ∣ m
  · obtain ⟨hd_odd, hd_eq⟩ := (luc_even_mod_four hm_even).2 h3m
    set d := luc m / 2
    have hd_dvd : d ∣ luc m := ⟨2, by rw [mul_comm]; exact hd_eq.symm⟩
    have hlm_even : (luc m % mod2) % 2 = 0 := by
      have h2m : 2 ∣ mod2 := dvd_mul_right 2 M
      rw [Nat.mod_mod_of_dvd (luc m) h2m]
      omega
    have hd_mod : oddPartMod M (luc m % mod2) = d % M := by
      unfold oddPartMod
      rw [if_pos hlm_even]
      have hdiv2 : d = M * (luc m / mod2) + (luc m % mod2) / 2 := by
        have hdm : mod2 * (luc m / mod2) + luc m % mod2 = luc m := Nat.div_add_mod (luc m) mod2
        have h2d : 2 * d = 2 * (M * (luc m / mod2) + (luc m % mod2) / 2) := by
          have hr2 : 2 * ((luc m % mod2) / 2) = luc m % mod2 := by omega
          calc 2 * d = luc m := hd_eq
            _ = mod2 * (luc m / mod2) + luc m % mod2 := hdm.symm
            _ = 2 * M * (luc m / mod2) + 2 * ((luc m % mod2) / 2) := by
                have hq : mod2 * (luc m / mod2) = 2 * M * (luc m / mod2) := rfl
                omega
            _ = 2 * (M * (luc m / mod2) + (luc m % mod2) / 2) := by ring
        omega
      rw [hdiv2, Nat.mul_add_mod]
    have hjac : jacobiSym (-5 * (221 * (luc a : ℤ) ^ 2 + 500)) d = -1 := by
      rw [hD_rel d hd_odd, jacobiSym.mod_right D_sf hd_odd, ← hd_mod]
      exact hjac_mod
    rw [hxm] at hax hnx
    exact master_contradiction ha hm_even hax hnx hr hd_odd hd_dvd hjac
  · have hd_odd : Odd (luc m) := (luc_even_mod_four hm_even).1 h3m
    have hlm_odd : (luc m % mod2) % 2 = 1 := by
      have h2m : 2 ∣ mod2 := dvd_mul_right 2 M
      rw [Nat.mod_mod_of_dvd (luc m) h2m]
      exact Nat.odd_iff.mp hd_odd
    have hd_mod : oddPartMod M (luc m % mod2) = luc m % M := by
      unfold oddPartMod
      rw [if_neg (by omega : (luc m % mod2) % 2 ≠ 0),
        Nat.mod_mod_of_dvd (luc m) (dvd_mul_left M 2)]
    have hjac : jacobiSym (-5 * (221 * (luc a : ℤ) ^ 2 + 500)) (luc m) = -1 := by
      rw [hD_rel (luc m) hd_odd, jacobiSym.mod_right D_sf hd_odd, ← hd_mod]
      exact hjac_mod
    rw [hxm] at hax hnx
    exact master_contradiction ha hm_even hax hnx hr hd_odd (dvd_refl _) hjac

private lemma close1 :
    (stepL (2 * (4 * (-3605 : ℤ).natAbs)))^[7] (47 % (2 * (4 * (-3605 : ℤ).natAbs))) =
    (stepL (2 * (4 * (-3605 : ℤ).natAbs)))^[1] (47 % (2 * (4 * (-3605 : ℤ).natAbs))) := by
  decide

private lemma orb1_ok : checkOrbitGo (-3605) [1, 3] 7 (47 % (2 * (4 * (-3605 : ℤ).natAbs))) = true := by
  decide

private lemma close3 :
    (stepL (2 * (4 * (-5045 : ℤ).natAbs)))^[6] (47 % (2 * (4 * (-5045 : ℤ).natAbs))) =
    (stepL (2 * (4 * (-5045 : ℤ).natAbs)))^[0] (47 % (2 * (4 * (-5045 : ℤ).natAbs))) := by
  decide

private lemma orb3_ok : checkOrbitGo (-5045) [5, 7] 6 (47 % (2 * (4 * (-5045 : ℤ).natAbs))) = true := by
  decide

private abbrev mod7 : ℕ := 2 * (4 * (-931805 : ℤ).natAbs)

private lemma L7_16 : (stepL mod7)^[16] (47 % mod7) = 6183767 := by decide
private lemma L7_32 : (stepL mod7)^[32] (47 % mod7) = 3055047 := by
  rw [show (32 : ℕ) = 16 + 16 by decide, stepL_add, L7_16]; decide
private lemma L7_48 : (stepL mod7)^[48] (47 % mod7) = 2739767 := by
  rw [show (48 : ℕ) = 32 + 16 by decide, stepL_add, L7_32]; decide
private lemma L7_64 : (stepL mod7)^[64] (47 % mod7) = 1804007 := by
  rw [show (64 : ℕ) = 48 + 16 by decide, stepL_add, L7_48]; decide
private lemma L7_80 : (stepL mod7)^[80] (47 % mod7) = 7324207 := by
  rw [show (80 : ℕ) = 64 + 16 by decide, stepL_add, L7_64]; decide
private lemma L7_96 : (stepL mod7)^[96] (47 % mod7) = 5504767 := by
  rw [show (96 : ℕ) = 80 + 16 by decide, stepL_add, L7_80]; decide
private lemma L7_112 : (stepL mod7)^[112] (47 % mod7) = 7068567 := by
  rw [show (112 : ℕ) = 96 + 16 by decide, stepL_add, L7_96]; decide
private lemma L7_128 : (stepL mod7)^[128] (47 % mod7) = 2966567 := by
  rw [show (128 : ℕ) = 112 + 16 by decide, stepL_add, L7_112]; decide
private lemma L7_144 : (stepL mod7)^[144] (47 % mod7) = 1014407 := by
  rw [show (144 : ℕ) = 128 + 16 by decide, stepL_add, L7_128]; decide

private lemma close7 :
    (stepL mod7)^[157] (47 % mod7) = (stepL mod7)^[1] (47 % mod7) := by
  rw [show (157 : ℕ) = 144 + 13 by decide, stepL_add, L7_144]; decide

private lemma orb7_p0 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 (47 % mod7) = true := by decide
private lemma orb7_p1 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 6183767 = true := by decide
private lemma orb7_p2 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 3055047 = true := by decide
private lemma orb7_p3 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 2739767 = true := by decide
private lemma orb7_p4 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 1804007 = true := by decide
private lemma orb7_p5 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 7324207 = true := by decide
private lemma orb7_p6 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 5504767 = true := by decide
private lemma orb7_p7 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 7068567 = true := by decide
private lemma orb7_p8 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 16 2966567 = true := by decide
private lemma orb7_p9 : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] 13 1014407 = true := by decide

private lemma orb7_shift {base len L i : ℕ} (hL : (stepL mod7)^[base] (47 % mod7) = L)
    (hok : checkOrbitGo (-931805) [1, 3, 5, 7, 9, 63] len L = true)
    (hge : base ≤ i) (hlt : i < base + len) :
    ∃ c ∈ ([1, 3, 5, 7, 9, 63] : List ℕ),
      let M := 4 * (-931805 : ℤ).natAbs
      let d := oddPartMod M (lucMulModFast (2 * M) ((stepL (2 * M))^[i] (47 % (2 * M))) c)
      d % 2 = 1 ∧ jacobiSym (-931805) d = -1 := by
  obtain ⟨c, hc, h1, h2⟩ :=
    checkOrbitGo_extract (-931805) [1, 3, 5, 7, 9, 63] len L hok (i - base) (by omega)
  have heq : (stepL mod7)^[i - base] L = (stepL mod7)^[i] (47 % mod7) := by
    rw [← hL, ← stepL_add, show base + (i - base) = i by omega]
  refine ⟨c, hc, ?_, ?_⟩
  · change oddPartMod _ (lucMulModFast mod7 ((stepL mod7)^[i] (47 % mod7)) c) % 2 = 1
    rw [← heq]; exact h1
  · change jacobiSym (-931805)
      (oddPartMod _ (lucMulModFast mod7 ((stepL mod7)^[i] (47 % mod7)) c)) = -1
    rw [← heq]; exact h2

private lemma orb7_all :
    ∀ i < 157,
      ∃ c ∈ ([1, 3, 5, 7, 9, 63] : List ℕ),
        let M := 4 * (-931805 : ℤ).natAbs
        let d := oddPartMod M (lucMulModFast (2 * M) ((stepL (2 * M))^[i] (47 % (2 * M))) c)
        d % 2 = 1 ∧ jacobiSym (-931805) d = -1 := by
  intro i hi
  by_cases h0 : i < 16
  · exact checkOrbitGo_extract (-931805) [1, 3, 5, 7, 9, 63] 16 _ orb7_p0 i h0
  · by_cases h1 : i < 32
    · exact orb7_shift L7_16 orb7_p1 (by omega) h1
    · by_cases h2 : i < 48
      · exact orb7_shift L7_32 orb7_p2 (by omega) h2
      · by_cases h3 : i < 64
        · exact orb7_shift L7_48 orb7_p3 (by omega) h3
        · by_cases h4 : i < 80
          · exact orb7_shift L7_64 orb7_p4 (by omega) h4
          · by_cases h5 : i < 96
            · exact orb7_shift L7_80 orb7_p5 (by omega) h5
            · by_cases h6 : i < 112
              · exact orb7_shift L7_96 orb7_p6 (by omega) h6
              · by_cases h7 : i < 128
                · exact orb7_shift L7_112 orb7_p7 (by omega) h7
                · by_cases h8 : i < 144
                  · exact orb7_shift L7_128 orb7_p8 (by omega) h8
                  · exact orb7_shift L7_144 orb7_p9 (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a305315_R1_H2_R1.H1 := by
  intro k r hk hr
  set n := 2 * k + 1
  have hodd : n % 2 = 1 := by omega
  have h840 := mod840_filter n r hodd hr
  have hD1 : ∀ d : ℕ, Odd d → jacobiSym (-5 * (221 * (luc 1 : ℤ) ^ 2 + 500)) d = jacobiSym (-3605) d := by
    intro d _
    have hl : luc 1 = 1 := rfl
    rw [hl]
    congr 1
  have hD3 : ∀ d : ℕ, Odd d → jacobiSym (-5 * (221 * (luc 3 : ℤ) ^ 2 + 500)) d = jacobiSym (-5045) d := by
    intro d hd
    have hl : luc 3 = 4 := by decide
    have hval : (-5 : ℤ) * (221 * ((luc 3 : ℕ) : ℤ) ^ 2 + 500) = 4 * (-5045 : ℤ) := by
      rw [hl]; norm_num
    rw [hval]
    exact jacobi_four_mul (-5045) hd
  have hD7 : ∀ d : ℕ, Odd d → jacobiSym (-5 * (221 * (luc 7 : ℤ) ^ 2 + 500)) d = jacobiSym (-931805) d := by
    intro d _
    have hl : luc 7 = 29 := by decide
    have hval : (-5 : ℤ) * (221 * ((luc 7 : ℕ) : ℤ) ^ 2 + 500) = -931805 := by
      rw [hl]; norm_num
    rw [hval]
  rcases h840 with h1 | h3 | h7 | h833 | h837 | h839
  · exact kill_branch (a := 1) (u0 := 105) (-3605) [1, 3] 7 1
      (by decide) (by decide) (by decide) hD1
      (by decide) (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide)
      (by decide) close1 (checkOrbitGo_extract (-3605) [1, 3] 7 _ orb1_ok)
      (by omega) (Or.inl (by omega)) hr
  · exact kill_branch (a := 3) (u0 := 105) (-5045) [5, 7] 6 0
      (by decide) (by decide) (by decide) hD3
      (by decide) (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide)
      (by decide) close3 (checkOrbitGo_extract (-5045) [5, 7] 6 _ orb3_ok)
      (by omega) (Or.inl (by omega)) hr
  · have h2520 := mod2520_seven n r (Or.inl h7) hr
    exact kill_branch (a := 7) (u0 := 315) (-931805) [1, 3, 5, 7, 9, 63] 157 1
      (by decide) (by decide) (by decide) hD7
      (by decide)
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide) close7 orb7_all (by omega)
      (h2520.imp (fun h => by omega) (fun h => by omega)) hr
  · have h2520 := mod2520_seven n r (Or.inr h833) hr
    exact kill_branch (a := 7) (u0 := 315) (-931805) [1, 3, 5, 7, 9, 63] 157 1
      (by decide) (by decide) (by decide) hD7
      (by decide)
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide) close7 orb7_all (by omega)
      (h2520.imp (fun h => by omega) (fun h => by omega)) hr
  · exact kill_branch (a := 3) (u0 := 105) (-5045) [5, 7] 6 0
      (by decide) (by decide) (by decide) hD3
      (by decide) (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide)
      (by decide) close3 (checkOrbitGo_extract (-5045) [5, 7] 6 _ orb3_ok)
      (by omega) (Or.inr (by omega)) hr
  · exact kill_branch (a := 1) (u0 := 105) (-3605) [1, 3] 7 1
      (by decide) (by decide) (by decide) hD1
      (by decide) (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide)
      (by decide) close1 (checkOrbitGo_extract (-3605) [1, 3] 7 _ orb1_ok)
      (by omega) (Or.inr (by omega)) hr
