import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1.H1`:
for every odd composite `n` with `2 ≤ n ≤ 302` having at least two distinct prime
factors and satisfying the base-`p` carry-free condition,
`a(n) = binomial(4n, n) / 4` is not congruent to `1 (mod n^3)`.

1. A computable carry-filter checker with `1 ≤ j ≤ 4` reduces the domain to the
   15 survivors `{39, 55, 57, 87, 93, 111, 117, 119, 133, 155, 171, 247, 249, 253, 297}`.
2. For each survivor we exhibit a prime power `p^k ∣ n^3` (`p^k ≤ 125`) and use a
   divide-and-conquer `p`-stripped modular factorial product (`prodVP`) to rule out
   `binomial(4n, n) ≡ 4 (mod p^k)`.
-/

private def stripP (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | fuel + 1, x =>
      if x ≠ 0 ∧ x % p = 0 then
        let r := stripP p fuel (x / p)
        (r.1 + 1, r.2)
      else (0, x)

private lemma stripP_spec (p fuel x : ℕ) :
    x = p ^ (stripP p fuel x).1 * (stripP p fuel x).2 := by
  induction fuel generalizing x with
  | zero => simp [stripP]
  | succ f ih =>
      simp only [stripP]
      split_ifs with h
      · have hdiv : p * (x / p) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
        have ihx := ih (x / p)
        calc x = p * (x / p) := hdiv.symm
          _ = p * (p ^ (stripP p f (x / p)).1 * (stripP p f (x / p)).2) := by rw [← ihx]
          _ = p ^ ((stripP p f (x / p)).1 + 1) * (stripP p f (x / p)).2 := by
                rw [pow_succ', mul_assoc]
      · simp

private def factRange (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | len + 1 => a * factRange (a + 1) len

private lemma factRange_add (a l1 l2 : ℕ) :
    factRange a (l1 + l2) = factRange a l1 * factRange (a + l1) l2 := by
  induction l1 generalizing a with
  | zero => simp [factRange]
  | succ k ih =>
      have h1 : k + 1 + l2 = (k + l2) + 1 := by omega
      have h2 : a + 1 + k = a + (k + 1) := by omega
      rw [h1, factRange, ih (a + 1), h2, factRange, mul_assoc]

private lemma factRange_succ_right (a len : ℕ) :
    factRange a (len + 1) = factRange a len * (a + len) := by
  rw [factRange_add a len 1, factRange, factRange, mul_one]

private lemma factRange_one (m : ℕ) : factRange 1 m = m.factorial := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [factRange_succ_right, ih, Nat.factorial_succ, mul_comm]
      have h : 1 + k = k + 1 := by omega
      rw [h]

private def prodVP (p M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, len => (0, factRange a len % M)
  | d + 1, a, len =>
      if len == 0 then (0, 1 % M)
      else if len == 1 then
        let r := stripP p 7 a
        (r.1, r.2 % M)
      else
        let h := len / 2
        let r1 := prodVP p M d a h
        let r2 := prodVP p M d (a + h) (len - h)
        (r1.1 + r2.1, (r1.2 * r2.2) % M)

private lemma prodVP_spec (p M d a len : ℕ) :
    ∃ w : ℕ, factRange a len = p ^ (prodVP p M d a len).1 * w ∧
      w % M = (prodVP p M d a len).2 := by
  induction d generalizing a len with
  | zero => exact ⟨factRange a len, by simp [prodVP], by simp [prodVP]⟩
  | succ d ih =>
      unfold prodVP
      by_cases h0 : len = 0
      · subst h0
        exact ⟨1, by simp [factRange], by simp⟩
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases h1 : len = 1
        · subst h1
          refine ⟨(stripP p 7 a).2, ?_, rfl⟩
          simpa [factRange] using stripP_spec p 7 a
        · simp only [h1, ↓reduceIte]
          let h := len / 2
          obtain ⟨w1, hw1, hm1⟩ := ih a h
          obtain ⟨w2, hw2, hm2⟩ := ih (a + h) (len - h)
          refine ⟨w1 * w2, ?_, ?_⟩
          · have hsum : h + (len - h) = len := by omega
            calc factRange a len = factRange a (h + (len - h)) := by rw [hsum]
              _ = factRange a h * factRange (a + h) (len - h) := factRange_add a h (len - h)
              _ = (p ^ (prodVP p M d a h).1 * w1) *
                    (p ^ (prodVP p M d (a + h) (len - h)).1 * w2) := by rw [hw1, hw2]
              _ = p ^ ((prodVP p M d a h).1 + (prodVP p M d (a + h) (len - h)).1) *
                    (w1 * w2) := by rw [pow_add]; ring
          · rw [Nat.mul_mod, hm1, hm2]

private lemma four_mul_a (n : ℕ) (hn : 1 ≤ n) :
    4 * OMA.S_oeis_a224274.a n = (4 * n).choose n := by
  unfold OMA.S_oeis_a224274.a
  have h1 : 4 * n = (4 * n - 1) + 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  have hc : (4 * n).choose n * n = 4 * n * (4 * n - 1).choose (n - 1) := by
    have := Nat.add_one_mul_choose_eq (4 * n - 1) (n - 1)
    rw [show 4 * n - 1 + 1 = 4 * n by omega, show n - 1 + 1 = n by omega] at this
    exact this.symm
  have hmul : (4 * n).choose n = 4 * (4 * n - 1).choose (n - 1) := by
    have : (4 * n).choose n * n = (4 * (4 * n - 1).choose (n - 1)) * n := by
      rw [hc]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma not_modEq_of_prodVP (n p k : ℕ) (hp : 2 ≤ p) (hn1 : 1 ≤ n)
    (hdvd : p ^ k ∣ n ^ 3)
    (hv : (prodVP p (p ^ k) 12 1 (4 * n)).1 =
          (prodVP p (p ^ k) 12 1 n).1 + (prodVP p (p ^ k) 12 1 (3 * n)).1)
    (hne : (4 * (prodVP p (p ^ k) 12 1 n).2 * (prodVP p (p ^ k) 12 1 (3 * n)).2) % p ^ k ≠
           (prodVP p (p ^ k) 12 1 (4 * n)).2 % p ^ k) :
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3]) := by
  intro hmod
  set M := p ^ k
  have hmodM : OMA.S_oeis_a224274.a n ≡ 1 [MOD M] := hmod.of_dvd hdvd
  have hchM : (4 * n).choose n ≡ 4 [MOD M] := by
    rw [← four_mul_a n hn1]
    simpa using hmodM.mul_left 4
  have hfac : (4 * n).choose n * (n.factorial * (3 * n).factorial) = (4 * n).factorial := by
    have hsub : 4 * n - n = 3 * n := by omega
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4 * n by omega)
    rw [hsub] at this
    rw [← mul_assoc]
    exact this
  obtain ⟨w4, hw4, hm4⟩ := prodVP_spec p M 12 1 (4 * n)
  obtain ⟨w1, hw1, hm1⟩ := prodVP_spec p M 12 1 n
  obtain ⟨w3, hw3, hm3⟩ := prodVP_spec p M 12 1 (3 * n)
  rw [factRange_one] at hw4 hw1 hw3
  have heq_pow :
      p ^ ((prodVP p M 12 1 n).1 + (prodVP p M 12 1 (3 * n)).1) *
        ((4 * n).choose n * (w1 * w3)) =
      p ^ ((prodVP p M 12 1 n).1 + (prodVP p M 12 1 (3 * n)).1) * w4 := by
    calc p ^ ((prodVP p M 12 1 n).1 + (prodVP p M 12 1 (3 * n)).1) *
            ((4 * n).choose n * (w1 * w3))
        = (4 * n).choose n *
            ((p ^ (prodVP p M 12 1 n).1 * w1) * (p ^ (prodVP p M 12 1 (3 * n)).1 * w3)) := by
              rw [pow_add]; ring
      _ = (4 * n).choose n * (n.factorial * (3 * n).factorial) := by rw [← hw1, ← hw3]
      _ = (4 * n).factorial := hfac
      _ = p ^ (prodVP p M 12 1 (4 * n)).1 * w4 := hw4
      _ = p ^ ((prodVP p M 12 1 n).1 + (prodVP p M 12 1 (3 * n)).1) * w4 := by rw [hv]
  have hcancel : (4 * n).choose n * (w1 * w3) = w4 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) heq_pow
  have hcong : 4 * (w1 * w3) ≡ w4 [MOD M] := by
    rw [← hcancel]
    exact (hchM.symm.mul_right (w1 * w3))
  apply hne
  change (4 * (prodVP p M 12 1 n).2 * (prodVP p M 12 1 (3 * n)).2) % M =
    (prodVP p M 12 1 (4 * n)).2 % M
  rw [← hm1, ← hm3, ← hm4]
  have hL : (4 * (w1 % M) * (w3 % M)) % M = (4 * (w1 * w3)) % M := by
    calc (4 * (w1 % M) * (w3 % M)) % M
        = (4 * ((w1 % M) * (w3 % M))) % M := by rw [mul_assoc]
      _ = (4 % M * (((w1 % M) * (w3 % M)) % M)) % M := Nat.mul_mod _ _ _
      _ = (4 % M * ((w1 * w3) % M)) % M := by rw [← Nat.mul_mod w1 w3 M]
      _ = (4 * (w1 * w3)) % M := (Nat.mul_mod _ _ _).symm
  rw [hL]
  simpa [Nat.ModEq] using hcong

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if n < d * d then true
      else if n % d == 0 then false
      else noDivFrom n fuel (d + 1)

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && noDivFrom n n 2

private lemma noDivFrom_spec (n fuel d : ℕ) (hd : 2 ≤ d) (hf : n ≤ d + fuel)
    (h : noDivFrom n fuel d = true) : ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
      intro k hk hks
      have : n < d * d := by nlinarith
      nlinarith
  | succ f ih =>
      simp only [noDivFrom] at h
      by_cases hlt : n < d * d
      · intro k hk hks; nlinarith
      · simp only [hlt, ↓reduceIte] at h
        by_cases hmod : (n % d == 0) = true
        · simp only [hmod, ↓reduceIte] at h
          exact absurd h Bool.false_ne_true
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
          intro k hk hks hdvd
          by_cases hkd : k = d
          · subst hkd
            exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
          · exact ih (d + 1) (by omega) (by omega) h k (by omega) hks hdvd

private lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.prime_def_lt']
    refine ⟨h.1, ?_⟩
    intro m hm1 hmlt hdvd
    by_cases hms : m * m ≤ n
    · exact noDivFrom_spec n n 2 (by omega) (by omega) h.2 m hm1 hms hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hqge2 : 2 ≤ q := by
        by_contra hqlt
        push Not at hqlt
        interval_cases q <;> nlinarith
      have hqs : q * q ≤ n := by nlinarith
      exact noDivFrom_spec n n 2 (by omega) (by omega) h.2 q hqge2 hqs ⟨m, by rw [hq, mul_comm]⟩
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, ?_⟩
    have aux : ∀ fuel d : ℕ, 2 ≤ d → noDivFrom n fuel d = true := by
      intro fuel
      induction fuel with
      | zero => intro d _; rfl
      | succ f ih =>
          intro d hd
          simp only [noDivFrom]
          split_ifs with hlt hmod
          · rfl
          · simp only [beq_iff_eq] at hmod
            have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
            rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
            · omega
            · nlinarith [hp.two_le]
          · exact ih (d + 1) (by omega)
    exact aux n 2 (by omega)

private def allRangeB (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, len => if len == 0 then true else if len == 1 then f a else false
  | d + 1, a, len =>
      if len == 0 then true
      else if len == 1 then f a
      else
        let h := len / 2
        allRangeB f d a h && allRangeB f d (a + h) (len - h)

private lemma allRangeB_true (f : ℕ → Bool) (d a len : ℕ)
    (h : allRangeB f d a len = true) (x : ℕ) (hlo : a ≤ x) (hhi : x < a + len) :
    f x = true := by
  induction d generalizing a len with
  | zero =>
      unfold allRangeB at h
      by_cases h0 : len = 0
      · omega
      · by_cases h1 : len = 1
        · subst h1
          have hxa : x = a := by omega
          subst hxa
          simpa using h
        · have hb0 : (len == 0) = false := by simp [h0]
          have hb1 : (len == 1) = false := by simp [h1]
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
  | succ d ih =>
      unfold allRangeB at h
      by_cases h0 : len = 0
      · omega
      · by_cases h1 : len = 1
        · subst h1
          have hxa : x = a := by omega
          subst hxa
          simpa using h
        · have hb0 : (len == 0) = false := by simp [h0]
          have hb1 : (len == 1) = false := by simp [h1]
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hx : x < a + len / 2
          · exact ih a (len / 2) h.1 hlo hx
          · exact ih (a + len / 2) (len - len / 2) h.2 (by omega) (by omega)

private def anyRangeB (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, len => if len == 0 then false else if len == 1 then f a else false
  | d + 1, a, len =>
      if len == 0 then false
      else if len == 1 then f a
      else
        let h := len / 2
        anyRangeB f d a h || anyRangeB f d (a + h) (len - h)

private lemma anyRangeB_of_mem (f : ℕ → Bool) (d a len x : ℕ) (hd : len ≤ 2 ^ d)
    (hlo : a ≤ x) (hhi : x < a + len) (hx : f x = true) :
    anyRangeB f d a len = true := by
  induction d generalizing a len with
  | zero =>
      simp only [pow_zero] at hd
      have h1 : len = 1 := by omega
      have hxa : x = a := by omega
      subst h1; subst hxa
      simpa [anyRangeB] using hx
  | succ d ih =>
      unfold anyRangeB
      have hb0 : (len == 0) = false := by simp; omega
      by_cases h1 : len = 1
      · subst h1
        have hxa : x = a := by omega
        subst hxa
        simpa using hx
      · have hb1 : (len == 1) = false := by simp [h1]
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        by_cases hleft : x < a + len / 2
        · left; exact ih a (len / 2) (by omega) hlo hleft
        · right; exact ih (a + len / 2) (len - len / 2) (by omega) (by omega) (by omega)

private def isSurvivorB (n : ℕ) : Bool :=
  n == 39 || n == 55 || n == 57 || n == 87 || n == 93 ||
  n == 111 || n == 117 || n == 119 || n == 133 || n == 155 ||
  n == 171 || n == 247 || n == 249 || n == 253 || n == 297

private def hasTwoPrimeFactorsB (n : ℕ) : Bool :=
  anyRangeB (fun p =>
    isPrimeB p && n % p == 0 &&
      anyRangeB (fun q => isPrimeB q && n % q == 0) 7 (p + 1) 100) 5 3 15

private def isCarryFreeB (n : ℕ) : Bool :=
  allRangeB (fun p =>
    !(isPrimeB p && n % p == 0) ||
      let (_, m) := stripP p 9 n
      allRangeB (fun j =>
        let pj := p ^ j
        (m - 1) % pj + (3 * m) % pj < pj) 2 1 4) 7 3 99

private def allNonSurvivorsKilledB : Bool :=
  allRangeB (fun n =>
    !(n % 2 == 1 && !isPrimeB n && hasTwoPrimeFactorsB n && isCarryFreeB n) || isSurvivorB n) 9 2 301

private lemma allNonSurvivorsKilled_ok : allNonSurvivorsKilledB = true := by
  decide

private lemma stripP_not_dvd (p fuel x : ℕ) (hp : 2 ≤ p) (hx : x ≠ 0) (hf : x ≤ fuel) :
    ¬ p ∣ (stripP p fuel x).2 := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
      simp only [stripP]
      split_ifs with h
      · have hlt : x / p < x := Nat.div_lt_self (by omega) (by omega)
        have hpos : x / p ≠ 0 := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
          intro hz
          rw [hz, mul_zero] at this
          exact hx this.symm
        exact ih (x / p) hpos (by omega)
      · intro hdvd
        exact h ⟨hx, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma stripP_pos_exp (p fuel x : ℕ) (hf : 1 ≤ fuel) (hx : x ≠ 0) (hdvd : p ∣ x) :
    0 < (stripP p fuel x).1 := by
  cases fuel with
  | zero => omega
  | succ f =>
      simp only [stripP]
      have hcond : x ≠ 0 ∧ x % p = 0 := ⟨hx, Nat.mod_eq_zero_of_dvd hdvd⟩
      simp [hcond]

private lemma mem_survivors_of_hyps (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 302)
    (hodd : Odd n) (hnp : ¬ n.Prime)
    (htwo : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n)
    (hcarry : ∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) :
    isSurvivorB n = true := by
  have hall := allRangeB_true _ 9 2 301 allNonSurvivorsKilled_ok n hlo (by omega)
  have hmod2 : (n % 2 == 1) = true := by
    rw [beq_iff_eq]
    exact Nat.odd_iff.mp hodd
  have hnpB : (!isPrimeB n) = true := by
    cases hb : isPrimeB n with
    | false => rfl
    | true => exact absurd ((isPrimeB_iff n).mp hb) hnp
  have htwoB : hasTwoPrimeFactorsB n = true := by
    obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ := htwo
    wlog hlt : p < q generalizing p q
    · exact this q p hq hp hpq.symm hqn hpn (by omega)
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    have hpq_le : p * q ≤ n := Nat.le_of_dvd (by omega) hpq_dvd
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      by_contra h
      have hpe : p = 2 := by omega
      subst hpe
      have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hpn
      have := Nat.odd_iff.mp hodd
      omega
    have hple17 : p ≤ 17 := by nlinarith
    have hqle100 : q ≤ 100 := by nlinarith
    unfold hasTwoPrimeFactorsB
    refine anyRangeB_of_mem _ 5 3 15 p (by decide) hp3 (by omega) ?_
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨(isPrimeB_iff p).mpr hp, Nat.mod_eq_zero_of_dvd hpn⟩, ?_⟩
    refine anyRangeB_of_mem _ 7 (p + 1) 100 q (by decide) (by omega) (by omega) ?_
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨(isPrimeB_iff q).mpr hq, Nat.mod_eq_zero_of_dvd hqn⟩
  have hcarryB : isCarryFreeB n = true := by
    unfold isCarryFreeB
    have haux : ∀ d a len : ℕ, len ≤ 2 ^ d →
        allRangeB (fun p =>
          !(isPrimeB p && n % p == 0) ||
            let (_, m) := stripP p 9 n
            allRangeB (fun j =>
              let pj := p ^ j
              (m - 1) % pj + (3 * m) % pj < pj) 2 1 4) d a len = true := by
      intro d
      induction d with
      | zero =>
          intro a len hd
          simp only [pow_zero] at hd
          unfold allRangeB
          by_cases h0 : len = 0
          · simp [h0]
          · have h1 : len = 1 := by omega
            subst h1
            simp only [beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
            by_cases hcond : isPrimeB a = true ∧ n % a = 0
            · have hp : a.Prime := (isPrimeB_iff a).mp hcond.1
              have hpn : a ∣ n := Nat.dvd_of_mod_eq_zero hcond.2
              simp only [hcond.1, hcond.2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or]
              have hst_eq := stripP_spec a 9 n
              have hst_pos := stripP_pos_exp a 9 n (by omega) (by omega) hpn
              have hst_ndvd : ¬ a ∣ (stripP a 9 n).2 := by
                by_contra hdvd
                have hge : ∀ fuel x : ℕ, a ∣ (stripP a fuel x).2 → x ≠ 0 → a ^ fuel ∣ x := by
                  intro fuel
                  induction fuel with
                  | zero => intro x _ _; simp
                  | succ f ih =>
                      intro x hd hx
                      simp only [stripP] at hd
                      split_ifs at hd with hs
                      · have hdiv : a * (x / a) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs.2)
                        have hpos : x / a ≠ 0 := by
                          intro hz; rw [hz, mul_zero] at hdiv; exact hx hdiv.symm
                        have := ih (x / a) hd hpos
                        rw [pow_succ', ← hdiv]
                        exact mul_dvd_mul_left a this
                      · exact absurd (Nat.mod_eq_zero_of_dvd hd) (fun hm => hs ⟨hx, hm⟩)
                have hpow : a ^ 9 ∣ n := hge 9 n hdvd (by omega)
                have hle : a ^ 9 ≤ n := Nat.le_of_dvd (by omega) hpow
                have h29 : 2 ^ 9 ≤ a ^ 9 := Nat.pow_le_pow_left hp.two_le 9
                omega
              have hc1 := hcarry a (stripP a 9 n).1 (stripP a 9 n).2 1 hp hst_pos hst_ndvd hst_eq (by omega)
              have hc2 := hcarry a (stripP a 9 n).1 (stripP a 9 n).2 2 hp hst_pos hst_ndvd hst_eq (by omega)
              have hc3 := hcarry a (stripP a 9 n).1 (stripP a 9 n).2 3 hp hst_pos hst_ndvd hst_eq (by omega)
              have hc4 := hcarry a (stripP a 9 n).1 (stripP a 9 n).2 4 hp hst_pos hst_ndvd hst_eq (by omega)
              change ((decide (((stripP a 9 n).2 - 1) % a ^ 1 + (3 * (stripP a 9 n).2) % a ^ 1 < a ^ 1) &&
                decide (((stripP a 9 n).2 - 1) % a ^ 2 + (3 * (stripP a 9 n).2) % a ^ 2 < a ^ 2)) &&
                (decide (((stripP a 9 n).2 - 1) % a ^ 3 + (3 * (stripP a 9 n).2) % a ^ 3 < a ^ 3) &&
                decide (((stripP a 9 n).2 - 1) % a ^ 4 + (3 * (stripP a 9 n).2) % a ^ 4 < a ^ 4))) = true
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hc1, hc2⟩, ⟨hc3, hc4⟩⟩
            · have hf : (isPrimeB a && n % a == 0) = false := by
                cases hb : isPrimeB a <;> cases hm : (n % a == 0) <;> simp_all
              simp [hf]
      | succ d ih =>
          intro a len hd
          unfold allRangeB
          by_cases h0 : len = 0
          · simp [h0]
          · by_cases h1 : len = 1
            · subst h1
              have := ih a 1 (Nat.one_le_two_pow)
              cases d <;> simpa [allRangeB] using this
            · have hb0 : (len == 0) = false := by simp [h0]
              have hb1 : (len == 1) = false := by simp [h1]
              have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
              simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
              exact ⟨ih a (len / 2) (by omega), ih (a + len / 2) (len - len / 2) (by omega)⟩
    exact haux 7 3 99 (by decide)
  simpa [hmod2, hnpB, htwoB, hcarryB] using hall

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hnp htwo hcarry
  have hsurv := mem_survivors_of_hyps n hlo hhi hodd hnp htwo hcarry
  simp only [isSurvivorB, Bool.or_eq_true, beq_iff_eq] at hsurv
  rcases hsurv with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact not_modEq_of_prodVP 39 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 55 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 57 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 87 29 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 93 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 111 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 117 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 119 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 133 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 155 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 171 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 247 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 249 83 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 253 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_modEq_of_prodVP 297 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
