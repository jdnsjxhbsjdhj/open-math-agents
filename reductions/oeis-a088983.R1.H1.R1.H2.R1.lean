import OMAReductions.R_oeis_a088983_R1_H1_R1

/-!
# Reduction of the interior step oeis-a088983.R1.H1.R1.H2

The center is C = 36N with N = 2^a * 3^b and the run starts at k = C - t, t < 3. The parent step leaves
the three positions i ≠ t, t+2, t+3. Here:

* N < 33 (13 values, 39 cases): an explicit certificate (`small_N`).
* PP+ (`pp_plus`): for x, y ≥ 1 a prime power 2^x*3^y+1 is prime, or 25, 49 or 289.
  So 18N+1 and 12N+1 are prime once N ≥ 33.
* PP- (`pp_minus`): for x, y ≥ 1 a prime power 2^x*3^y-1 is prime.
* t ≤ 1 and a > 0: k+4-t = C+4 = 4*(9N+1) with 9N+1 odd, so 9N+1 is a prime power, hence prime (PP+).
* t = 2: k = C-2 = 2*(18N-1), so 18N-1 is a prime power, hence prime (PP-).
* N = 64 is the listed run (k = 2302, 2303).

* t ≤ 1 and a = 0 (center 4*3^(b+2)): proved here (`h4_holds`, the statement that was H4 of the
  4-child version). Its hypotheses never hold together once 33 ≤ 3^b: b odd puts 5 into 2*3^(b+2)+1
  or 4*3^(b+1)+1; b = 0 mod 4 forces 3^(b+2)+1 = 2*5^j, excluded modulo 27 and 19; b = 2 mod 4 splits
  4*3^(b+2)+1 by the Sophie Germain identity, and the factor that is a power of 5 is too small for
  its 3-adic order (lifting the exponent).

What is left are three statements about two positions each: H1 (t = 0, a > 0), H2 (t = 1, a > 0)
and H3 (t = 2). Each of them, with its hypotheses, is the absence of a run of six of that shape,
so each follows from the catalogue statement itself.

The lemmas `cycle_pow`, `cyc`, `difference_quotient` and `odd_quotient` are copies of the lemmas of the
same names in reductions/oeis-a088983.R1.H1.R1.H1.R1.lean.
-/

namespace OMA.R_oeis_a088983_R1_H1_R1_H2_R1

theorem cycle_pow {a M v d : ℕ}
    (h : a^(v+d) ≡ a^v [MOD M]) (k : ℕ) :
    a^(v+k) ≡ a^(v+k%d) [MOD M] := by
  have move (r n : ℕ) : a^(v+r+d*n) ≡ a^(v+r) [MOD M] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Nat.mul_succ,show v + r + (d*n + d) = v+d+(r+d*n) by omega, pow_add]
      apply (h.mul_right (a^(r+d*n))).trans
      rw [← pow_add, ← Nat.add_assoc]
      exact ih
  simpa only [Nat.add_assoc,Nat.mod_add_div] using move (k%d) (k/d)

theorem cyc {a M d : ℕ} (h : a^d ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ a^(k%d) [MOD M] := by
  simpa only [Nat.zero_add] using
    (cycle_pow (a:=a) (M:=M) (v:=0) (d:=d) (by simpa using h) k)

theorem difference_quotient {a : ℕ} (ha : 2 ≤ a) (he : a%2=1) (k : ℕ) :
    ∃ w : ℕ, a^k=(a-1)*w+1 ∧ w%2=k%2 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw,hm⟩ := ih
    refine ⟨w*a+1,?_,?_⟩
    · rw [pow_succ,hw]
      nlinarith only [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    · rw [Nat.add_mod, Nat.mul_mod,hm,show a%2=1 by omega]
      omega

theorem odd_quotient {a r : ℕ} (ha : 2 ≤ a) (hr : r%2=1) :
    ∃ w : ℕ, a^r+1=(a+1)*w ∧ w ≡ r [MOD a+1] := by
  obtain ⟨t,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  clear hr
  have s : (t+2)^2 ≡ 1 [MOD t+2+1] := by
    rw [show (t+2)^2=(t+2+1)*(t+1)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have v : (t+2)*(t+1) ≡ 2 [MOD t+2+1] := by
    rw [show (t+2)*(t+1)=(t+2+1)*t+2 by ring]
    exact Nat.ModEq.modulus_mul_add
  induction k with
  | zero => exact ⟨1,by simp,by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨w,hw,hmod⟩ := ih
    refine ⟨w+(t+2)^(2*k+1)*(t+1),?_,?_⟩
    · rw [mul_add (t+2+1) w, ← hw,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
      ring
    · rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_succ, pow_mul, mul_assoc]
      have sp : ((t+2)^2)^k ≡ 1 [MOD t+2+1] := by simpa using s.pow k
      exact hmod.add (by simpa only [one_mul] using sp.mul v)

/-- q^i = (q-1)*u + 1 with u ≡ i modulo m, when q ≡ 1 modulo m. -/
theorem geom_mod {q m : ℕ} (hq : 1 ≤ q) (hm : q ≡ 1 [MOD m]) (i : ℕ) :
    ∃ u, q^i=(q-1)*u+1 ∧ u ≡ i [MOD m] := by
  induction i with
  | zero => exact ⟨0,by simp [Nat.ModEq]⟩
  | succ i ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    refine ⟨u*q+1,?_,?_⟩
    · rw [pow_succ,hu]
      nlinarith only [Nat.sub_add_cancel hq]
    · simpa only [mul_one] using (hu'.mul hm).add_right 1

/-- An odd divisor of 2^x*3^y is a power of 3. -/
theorem odd_dvd_smooth {w x y : ℕ} (hw : w ∣ 2^x*3^y) (ho : w % 2 = 1) : ∃ i, w = 3^i := by
  have cp : Nat.Coprime w (2^x) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).pow_right x
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (cp.dvd_of_dvd_mul_left hw)
  exact ⟨i, hi⟩

/-- A divisor of 2^x*3^y prime to 3 is a power of 2. -/
theorem not3_dvd_smooth {w x y : ℕ} (hw : w ∣ 2^x*3^y) (h3 : ¬ 3 ∣ w) : ∃ m, w = 2^m := by
  have cp : Nat.Coprime w (3^y) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm.pow_right y
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cp.dvd_of_dvd_mul_right hw)
  exact ⟨m, hm⟩

theorem pow3_mod8 (j : ℕ) : 3^j % 8 = 1 ∨ 3^j % 8 = 3 := by
  have h := cyc (a:=3) (M:=8) (d:=2) (by decide) j
  unfold Nat.ModEq at h
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> rw [hj] at h <;> norm_num at h <;> omega

/-- 2^n = 3^j + 1 with j ≥ 1 only for (n, j) = (2, 1). -/
theorem catalan_minus {n j : ℕ} (hj : 1 ≤ j) (h : 2^n = 3^j + 1) : n = 2 ∧ j = 1 := by
  have h8 := pow3_mod8 j
  have hn : n ≤ 2 := by
    by_contra hn
    have h8n : 8 ∣ 2^n := by
      rw [show (8:ℕ) = 2^3 by norm_num]
      exact pow_dvd_pow 2 (by omega)
    omega
  have h4 : 2^n ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) hn
  have e4 : (2:ℕ)^2 = 4 := by norm_num
  have hj1 : j = 1 := by
    by_contra hj1
    have h9 : 3^2 ≤ 3^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e9 : (3:ℕ)^2 = 9 := by norm_num
    omega
  subst hj1
  refine ⟨?_, rfl⟩
  interval_cases n <;> simp_all

/-- 2^n + 1 = 3^j with n ≥ 1 only for (n, j) = (1, 1) and (3, 2). -/
theorem catalan_plus {n j : ℕ} (hn : 1 ≤ n) (h : 2^n + 1 = 3^j) :
    (n = 1 ∧ j = 1) ∨ (n = 3 ∧ j = 2) := by
  have hn3 : n ≤ 3 := by
    by_contra hn3
    have h16 : 16 ∣ 2^n := by
      rw [show (16:ℕ) = 2^4 by norm_num]
      exact pow_dvd_pow 2 (by omega)
    have c16 := cyc (a:=3) (M:=16) (d:=4) (by decide) j
    have c5 := cyc (a:=3) (M:=5) (d:=4) (by decide) j
    unfold Nat.ModEq at c16 c5
    have key : j % 4 = 0 := by
      rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h0 | h0 | h0 | h0 <;>
        rw [h0] at c16 <;> norm_num at c16 <;> omega
    rw [key] at c5
    norm_num at c5
    have h5 : 5 ∣ 2^n := by omega
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
    omega
  have h8 : 2^n ≤ 2^3 := Nat.pow_le_pow_right (by norm_num) hn3
  have e8 : (2:ℕ)^3 = 8 := by norm_num
  have hj2 : j ≤ 2 := by
    by_contra hj2
    have h27 : 3^3 ≤ 3^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e27 : (3:ℕ)^3 = 27 := by norm_num
    omega
  interval_cases n <;> interval_cases j <;> simp_all

/-- PP+: for x, y ≥ 1 a prime power 2^x*3^y+1 is prime, or 25, 49 or 289. -/
theorem pp_plus {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : IsPrimePow (2^x*3^y+1)) :
    (2^x*3^y+1).Prime ∨ 2^x*3^y+1 = 25 ∨ 2^x*3^y+1 = 49 ∨ 2^x*3^y+1 = 289 := by
  obtain ⟨q, k, pq, hk, eq⟩ := (isPrimePow_nat_iff _).mp h
  have h2M : 2 ∣ 2^x*3^y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2^x*3^y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have q2 := pq.two_le
  have oq : q % 2 = 1 := by
    by_contra hq
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have q3 : ¬ 3 ∣ q := by
    intro h3
    have : 3 ∣ q^k := dvd_pow h3 hk.ne'
    omega
  have q5 : 5 ≤ q := by omega
  by_cases hk1 : k = 1
  · left
    rw [← eq, hk1, pow_one]
    exact pq
  right
  rcases Nat.even_or_odd k with ⟨f, hf⟩ | hodd
  · -- even exponent: s = q^f with (s-1)(s+1) = 2^x*3^y
    have hf1 : 1 ≤ f := by omega
    obtain ⟨r, hr⟩ : ∃ r, q^f = r + 1 :=
      ⟨q^f - 1, by have := Nat.one_le_pow f q pq.pos; omega⟩
    have hqf : q ≤ q^f := by simpa using Nat.pow_le_pow_right pq.pos hf1
    have r4 : 4 ≤ r := by omega
    have hsq : (q^f)^2 = 2^x*3^y+1 := by rw [← eq, hf, ← two_mul, pow_mul']
    rw [hr] at hsq
    have hprod : r * (r + 2) = 2^x*3^y := by
      have e1 : (r+1)^2 = r*(r+2) + 1 := by ring
      omega
    have dr : r ∣ 2^x*3^y := ⟨r+2, hprod.symm⟩
    have dr2 : r + 2 ∣ 2^x*3^y := ⟨r, by rw [← hprod]; ring⟩
    by_cases hA : 3 ∣ r
    · -- r + 2 is a power of 2: s = 7
      have hB : ¬ 3 ∣ r + 2 := by omega
      obtain ⟨m, hm⟩ := not3_dvd_smooth dr2 hB
      have hm3 : 3 ≤ m := by
        by_contra hm3
        have h22 : 2^m ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e4 : (2:ℕ)^2 = 4 := by norm_num
        omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, 2^n = w + 1 :=
        ⟨2^n - 1, by have := Nat.one_le_pow n 2 (by norm_num); omega⟩
      have h4 : 4 ∣ 2^n := by
        rw [show (4:ℕ) = 2^2 by norm_num]
        exact pow_dvd_pow 2 (by omega)
      have hr' : r = 2 * w := by rw [pow_succ] at hm; omega
      have hwo : w % 2 = 1 := by omega
      have dw : w ∣ 2^x*3^y := (Dvd.intro 2 (by omega : w * 2 = r)).trans dr
      obtain ⟨j, hj⟩ := odd_dvd_smooth dw hwo
      have hj1 : 1 ≤ j := by
        by_contra hj1
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at hj
        omega
      obtain ⟨hn2, -⟩ := catalan_minus hj1 (by rw [hw, hj])
      subst hn2
      have hw3 : w = 3 := by
        have e4 : (2:ℕ)^2 = 4 := by norm_num
        omega
      have hr6 : r = 6 := by omega
      rw [hr6] at hprod
      omega
    · -- r is a power of 2: s = 5 or s = 17
      obtain ⟨m, hm⟩ := not3_dvd_smooth dr hA
      have hm2 : 2 ≤ m := by
        by_contra hm2
        have h21 : 2^m ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e2 : (2:ℕ)^1 = 2 := by norm_num
        omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h2n : 2 ∣ 2^n := dvd_pow_self 2 (by omega)
      have hr' : r = 2 * 2^n := by rw [pow_succ] at hm; omega
      have dw : 2^n + 1 ∣ 2^x*3^y := (Dvd.intro 2 (by omega : (2^n + 1) * 2 = r + 2)).trans dr2
      obtain ⟨j, hj⟩ := odd_dvd_smooth dw (by omega)
      rcases catalan_plus (by omega : 1 ≤ n) hj with ⟨hn1, -⟩ | ⟨hn3, -⟩
      · subst hn1
        have hr4 : r = 4 := by norm_num at hr'; omega
        rw [hr4] at hprod
        omega
      · subst hn3
        have hr16 : r = 16 := by norm_num at hr'; omega
        rw [hr16] at hprod
        omega
  · -- odd exponent k ≥ 3: impossible
    exfalso
    have hk3 : 3 ≤ k := by obtain ⟨c, hc⟩ := hodd; omega
    have ko : k % 2 = 1 := Nat.odd_iff.mp hodd
    have q1 : q % 3 = 1 := by
      by_contra hq1
      have hq2 : q ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
      have c1 : q^k ≡ 2^k [MOD 3] := Nat.ModEq.pow k hq2
      have c2 : 2^k ≡ 2^(k%2) [MOD 3] := cyc (a:=2) (M:=3) (d:=2) (by decide) k
      rw [ko, pow_one] at c2
      have c3 := c1.trans c2
      unfold Nat.ModEq at c3
      omega
    have modq3 : q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have modq2 : q ≡ 1 [MOD 2] := by unfold Nat.ModEq; omega
    obtain ⟨v, hv, hv3⟩ := geom_mod (by omega : 1 ≤ q) modq3 k
    obtain ⟨v', hv', hv2⟩ := geom_mod (by omega : 1 ≤ q) modq2 k
    have hvv : v = v' := Nat.eq_of_mul_eq_mul_left (show 0 < q-1 by omega) (by omega)
    subst hvv
    unfold Nat.ModEq at hv3 hv2
    have hMv : 2^x*3^y = (q-1)*v := by omega
    have dv : v ∣ 2^x*3^y := ⟨q-1, by rw [hMv]; ring⟩
    obtain ⟨i, hi⟩ := odd_dvd_smooth dv (by omega)
    have hbig : q < q^k := by
      simpa using Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 1 < k)
    have hv1 : 2 ≤ v := by
      by_contra hv1
      have hle : v ≤ 1 := by omega
      have := Nat.mul_le_mul_left (q-1) hle
      omega
    have hi1 : 1 ≤ i := by
      by_contra hi1
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero] at hi
      omega
    have h3v : 3 ∣ v := by rw [hi]; exact dvd_pow_self 3 (by omega)
    have h3k : 3 ∣ k := by omega
    obtain ⟨g, hg⟩ := h3k
    obtain ⟨d, hd⟩ : ∃ d, q = 2*d+1 := ⟨q/2, by omega⟩
    have gt : 2 ≤ q^3 :=
      le_trans q2 (by simpa using Nat.pow_le_pow_right pq.pos (by norm_num : 1 ≤ 3))
    have od : q^3 % 2 = 1 := by rw [Nat.pow_mod, oq]
    obtain ⟨u, hu, _⟩ := difference_quotient gt od g
    rw [← pow_mul, ← hg, eq] at hu
    have hq3 : q^3 = (2*d)*(4*d^2+6*d+3) + 1 := by rw [hd]; ring
    have hM' : 2^x*3^y = (q^3 - 1)*u := by omega
    have hq3' : q^3 - 1 = (2*d)*(4*d^2+6*d+3) := by omega
    have d1 : q^3 - 1 ∣ 2^x*3^y := ⟨u, hM'⟩
    have d2 : 4*d^2+6*d+3 ∣ q^3 - 1 := ⟨2*d, by rw [hq3']; ring⟩
    obtain ⟨i', hi'⟩ := odd_dvd_smooth (d2.trans d1) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hi2 : 2 ≤ i' := by
      by_contra hi2
      have h31 : 3^i' ≤ 3^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : (3:ℕ)^1 = 3 := by norm_num
      omega
    have h9 : 9 ∣ 4*d^2+6*d+3 := by
      rw [hi', show (9:ℕ) = 3^2 by norm_num]
      exact pow_dvd_pow 3 hi2
    have hd3 : d % 3 = 0 := by omega
    obtain ⟨e, he⟩ : ∃ e, d = 3*e := ⟨d/3, by omega⟩
    have hval : 4*d^2+6*d+3 = 9*(4*e^2+2*e)+3 := by rw [he]; ring
    omega

/-- PP−: for x, y ≥ 1 a prime power 2^x*3^y-1 is prime. -/
theorem pp_minus {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : IsPrimePow (2^x*3^y-1)) :
    (2^x*3^y-1).Prime := by
  obtain ⟨q, k, pq, hk, eq⟩ := (isPrimePow_nat_iff _).mp h
  have h2M : 2 ∣ 2^x*3^y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2^x*3^y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hM : 1 ≤ 2^x*3^y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eq' : q^k + 1 = 2^x*3^y := by omega
  have q2 := pq.two_le
  have oq : q % 2 = 1 := by
    by_contra hq
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have q3 : ¬ 3 ∣ q := by
    intro h3
    have : 3 ∣ q^k := dvd_pow h3 hk.ne'
    omega
  have q5 : 5 ≤ q := by omega
  by_cases hk1 : k = 1
  · rw [← eq, hk1, pow_one]
    exact pq
  exfalso
  rcases Nat.even_or_odd k with ⟨f, hf⟩ | hodd
  · -- even exponent: a square is not 2 modulo 3
    have hsq : (q^f)^2 = q^k := by rw [hf, ← two_mul, pow_mul']
    have tab : ∀ i : Fin 3, i.val^2 % 3 ≠ 2 := by decide
    have hm := tab ⟨q^f % 3, by omega⟩
    change (q^f % 3)^2 % 3 ≠ 2 at hm
    rw [← Nat.pow_mod, hsq] at hm
    omega
  · -- odd exponent k ≥ 3: (q^k+1)/(q+1) is an odd power of 3
    have hk3 : 3 ≤ k := by obtain ⟨c, hc⟩ := hodd; omega
    have ko : k % 2 = 1 := Nat.odd_iff.mp hodd
    obtain ⟨w, hw, hwm⟩ := odd_quotient q2 ko
    have hMw : 2^x*3^y = (q+1)*w := by omega
    have hwo : w % 2 = 1 := by
      have h2 := hwm.of_dvd (by omega : 2 ∣ q+1)
      unfold Nat.ModEq at h2
      omega
    have dw : w ∣ 2^x*3^y := ⟨q+1, by rw [hMw]; ring⟩
    obtain ⟨i, hi⟩ := odd_dvd_smooth dw hwo
    have hbig : q < q^k := by
      simpa using Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 1 < k)
    have hw2 : 2 ≤ w := by
      by_contra hw2
      have hle : w ≤ 1 := by omega
      have := Nat.mul_le_mul_left (q+1) hle
      omega
    have hi1 : 1 ≤ i := by
      by_contra hi1
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero] at hi
      omega
    have h3w : 3 ∣ w := by rw [hi]; exact dvd_pow_self 3 (by omega)
    have q2m : q % 3 = 2 := by
      by_contra hq
      have hq1 : q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
      have c1 : q^k ≡ 1^k [MOD 3] := Nat.ModEq.pow k hq1
      rw [one_pow] at c1
      unfold Nat.ModEq at c1
      omega
    have h3k : 3 ∣ k := by
      have h3 := hwm.of_dvd (by omega : 3 ∣ q+1)
      unfold Nat.ModEq at h3
      omega
    obtain ⟨g, hg⟩ := h3k
    have go : g % 2 = 1 := by omega
    have gt : 2 ≤ q^3 :=
      le_trans q2 (by simpa using Nat.pow_le_pow_right pq.pos (by norm_num : 1 ≤ 3))
    obtain ⟨u, hu, _⟩ := odd_quotient gt go
    rw [← pow_mul, ← hg] at hu
    obtain ⟨d, hd⟩ : ∃ d, q = 2*d+1 := ⟨q/2, by omega⟩
    have hq3 : q^3 + 1 = (2*d+2)*(4*d^2+2*d+1) := by rw [hd]; ring
    have d1 : q^3 + 1 ∣ 2^x*3^y := ⟨u, by omega⟩
    have d2 : 4*d^2+2*d+1 ∣ q^3 + 1 := ⟨2*d+2, by rw [hq3]; ring⟩
    obtain ⟨i', hi'⟩ := odd_dvd_smooth (d2.trans d1) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hi2 : 2 ≤ i' := by
      by_contra hi2
      have h31 : 3^i' ≤ 3^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : (3:ℕ)^1 = 3 := by norm_num
      omega
    have h9 : 9 ∣ 4*d^2+2*d+1 := by
      rw [hi', show (9:ℕ) = 3^2 by norm_num]
      exact pow_dvd_pow 3 hi2
    have hd3 : d % 3 = 2 := by omega
    obtain ⟨e, he⟩ : ∃ e, d = 3*e+2 := ⟨d/3, by omega⟩
    have hval : 4*d^2+2*d+1 = 9*(4*e^2+6*e+2)+3 := by rw [he]; ring
    omega

/-- The values of 2^a * 3^b below 33. -/
theorem small_values {a b : ℕ} (h : 2^a*3^b < 33) :
    2^a*3^b ∈ ({1,2,3,4,6,8,9,12,16,18,24,27,32} : Finset ℕ) := by
  have ha : a < 6 := by
    by_contra ha
    have h1 : 2^6 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 3^b := Nat.one_le_pow _ _ (by norm_num)
    have h3 := Nat.mul_le_mul_left (2^a) h2
    norm_num at h1
    omega
  have hb : b < 4 := by
    by_contra hb
    have h1 : 3^4 ≤ 3^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2^a := Nat.one_le_pow _ _ (by norm_num)
    have h3 := Nat.mul_le_mul_right (3^b) h2
    norm_num at h1
    omega
  interval_cases a <;> interval_cases b <;> simp_all

/-- The certificate: 13 values of N times 3 offsets. -/
theorem small_N {N t : ℕ} (hN : N ∈ ({1,2,3,4,6,8,9,12,16,18,24,27,32} : Finset ℕ)) (ht : t < 3)
    (absent : 36*N - t ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ)) :
    ∃ i < 6, i ≠ t ∧ i ≠ t+2 ∧ i ≠ t+3 ∧ (36*N - t + i).primeFactors.card ≠ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases t
  -- N = 1
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  · exact ⟨3, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  -- N = 2
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 73 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 71 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 70 = 2*5*7
  -- N = 3
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 109 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 107 prime
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 107 prime
  -- N = 4
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 149 prime
  · exact absurd (by decide +kernel) absent -- k = 143 is listed
  · exact absurd (by decide +kernel) absent -- k = 142 is listed
  -- N = 6
  · exact ⟨4, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 220 = 2^2*5*11
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 220 = 2^2*5*11
  · exact absurd (by decide +kernel) absent -- k = 214 is listed
  -- N = 8
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 289 = 17^2
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 289 = 17^2
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 286 = 2*11*13
  -- N = 9
  · exact absurd (by decide +kernel) absent -- k = 324 is listed
  · exact absurd (by decide +kernel) absent -- k = 323 is listed
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 322 = 2*7*23
  -- N = 12
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 433 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 431 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 430 = 2*5*43
  -- N = 16
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 577 prime
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 577 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 574 = 2*7*41
  -- N = 18
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 653 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 647 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 646 = 2*17*19
  -- N = 24
  · exact ⟨4, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 868 = 2^2*7*31
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 863 prime
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 863 prime
  -- N = 27
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 977 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 971 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 970 = 2*5*97
  -- N = 32
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1153 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1151 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1150 = 2*5^2*23

theorem h4_cycle_pow {a M v d : ℕ}
    (h : a^(v+d) ≡ a^v [MOD M]) (k : ℕ) :
    a^(v+k) ≡ a^(v+k%d) [MOD M] := by
  have move (r n : ℕ) : a^(v+r+d*n) ≡ a^(v+r) [MOD M] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Nat.mul_succ,show v + r + (d*n + d) = v+d+(r+d*n) by omega, pow_add]
      apply (h.mul_right (a^(r+d*n))).trans
      rw [← pow_add, ← Nat.add_assoc]
      exact ih
  simpa only [Nat.add_assoc,Nat.mod_add_div] using move (k%d) (k/d)

theorem h4_cyc {a M d : ℕ} (h : a^d ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ a^(k%d) [MOD M] := by
  simpa only [Nat.zero_add] using
    (h4_cycle_pow (a:=a) (M:=M) (v:=0) (d:=d) (by simpa using h) k)

/-- A prime divisible by 5 and larger than 5 does not exist. -/
theorem h4_no_prime {P : ℕ} (hP : P.Prime) (h5 : P % 5 = 0) (hbig : 5 < P) : False := by
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hP).mp (Nat.dvd_of_mod_eq_zero h5)
  omega

/-- b = 1 mod 4, so k = b + 2 = 3 mod 4: 3^k = 3^3 = 2 mod 5 and 5 divides 2*3^k + 1. -/
theorem h4_caseA1 {b : ℕ} (hb : b % 4 = 1) : (2 * 3 ^ (b + 2) + 1) % 5 = 0 := by
  have h := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
  rw [show (b + 2) % 4 = 3 by omega] at h
  unfold Nat.ModEq at h
  norm_num at h
  omega

/-- b = 3 mod 4, so k - 1 = b + 1 = 0 mod 4: 3^(k-1) = 1 mod 5 and 5 divides 4*3^(k-1) + 1. -/
theorem h4_caseA3 {b : ℕ} (hb : b % 4 = 3) : (4 * 3 ^ (b + 1) + 1) % 5 = 0 := by
  have h := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 1)
  rw [show (b + 1) % 4 = 0 by omega] at h
  unfold Nat.ModEq at h
  norm_num at h
  omega

/-- From ω(p^j*w) = 2 with p prime, j ≠ 0 and p ∤ w, the cofactor w is a prime power
(the lemma `cofactor` of the reduction). -/
theorem h4_cofactor {p j w : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hw : ¬ p ∣ w)
    (h : (p^j*w).primeFactors.card = 2) : IsPrimePow w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (dvd_zero p)
  have hnot : p ∉ w.primeFactors := fun hm => hw (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.primeFactors_mul (pow_ne_zero j hp.ne_zero) hw0, Nat.primeFactors_prime_pow hj hp,
    Finset.singleton_union, Finset.card_insert_of_notMem hnot] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

/-- A prime power divisible by 5 is a power of 5. -/
theorem h4_pow_five {M : ℕ} (hpp : IsPrimePow M) (h5 : 5 ∣ M) : ∃ j, M = 5 ^ j := by
  obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : 5 = p :=
    (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  exact ⟨j, by rw [e]⟩

/-- Modulo 27 (5 has order 18): 2*5^j = 1 mod 27 only for j = 7 mod 18. -/
theorem h4_mod27 {j : ℕ} (h : 2 * 5 ^ j % 27 = 1) : j % 18 = 7 := by
  have c := h4_cyc (a := 5) (M := 27) (d := 18) (by decide) j
  unfold Nat.ModEq at c
  have hr : j % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r, r < 18 → 2 * (5 ^ r % 27) % 27 = 1 → r = 7 := by decide
  apply key _ hr
  rw [← c]
  omega

/-- Modulo 19 (5 has order 9 and 3 has order 18): if j = 7 mod 18 and 3^k + 1 = 2*5^j,
then 5^j = 5^7 = 16, 3^k = 31 = 12, and 3^k = 12 mod 19 only for k = 15 mod 18. -/
theorem h4_mod19 {j k : ℕ} (hj : j % 18 = 7) (h : 3 ^ k + 1 = 2 * 5 ^ j) : k % 18 = 15 := by
  have c5 := h4_cyc (a := 5) (M := 19) (d := 18) (by decide) j
  have c3 := h4_cyc (a := 3) (M := 19) (d := 18) (by decide) k
  unfold Nat.ModEq at c5 c3
  rw [hj] at c5
  norm_num at c5
  have h3 : 3 ^ k % 19 = 12 := by omega
  have hr : k % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r, r < 18 → 3 ^ r % 19 = 12 → r = 15 := by decide
  apply key _ hr
  rw [← c3]
  exact h3

/-- b = 0 mod 4, so k = b + 2 = 2 mod 4: 5 divides 3^k + 1 and 3^k + 1 = 2 mod 8, so Q4 forces
3^k + 1 = 2*5^j; then `h4_mod27` and `h4_mod19` make k odd. -/
theorem h4_caseB {b : ℕ} (hb : b % 4 = 0) (hb1 : 1 ≤ b)
    (hC4 : (4 * 3 ^ (b + 2) + 4).primeFactors.card = 2) : False := by
  have h8 : 3 ^ (b + 2) % 8 = 1 := by
    have c := h4_cyc (a := 3) (M := 8) (d := 2) (by decide) (b + 2)
    rw [show (b + 2) % 2 = 0 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    exact c
  have h5 : 3 ^ (b + 2) % 5 = 4 := by
    have c := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
    rw [show (b + 2) % 4 = 2 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    exact c
  obtain ⟨M, hM⟩ : ∃ M, 3 ^ (b + 2) + 1 = 2 * M := ⟨(3 ^ (b + 2) + 1) / 2, by omega⟩
  have hModd : ¬ 2 ∣ M := by omega
  have e8 : (2:ℕ) ^ 3 * M = 4 * 3 ^ (b + 2) + 4 := by
    rw [show (2:ℕ) ^ 3 = 8 by norm_num]
    omega
  have hpp : IsPrimePow M :=
    h4_cofactor (p := 2) (j := 3) Nat.prime_two (by norm_num) hModd (by rw [e8]; exact hC4)
  have h5M : 5 ∣ M := by omega
  obtain ⟨j, hj⟩ := h4_pow_five hpp h5M
  have e : 3 ^ (b + 2) + 1 = 2 * 5 ^ j := by rw [hM, hj]
  have h27 : 2 * 5 ^ j % 27 = 1 := by
    have : 3 ^ (b + 2) = 27 * 3 ^ (b - 1) := by
      rw [show b + 2 = 3 + (b - 1) by omega, pow_add]
      norm_num
    omega
  have := h4_mod19 (h4_mod27 h27) e
  omega

/-- Sophie Germain: 4s^4 + 1 = (2s(s+1)+1)(2s(s-1)+1). -/
theorem h4_sophie (s : ℕ) (hs : 1 ≤ s) :
    4 * s ^ 4 + 1 = (2 * (s * (s + 1)) + 1) * (2 * (s * (s - 1)) + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- The two Sophie Germain factors are coprime: a common prime divides their difference 4s,
so it is 2 (but the factors are odd) or divides s (but the factors are 1 mod s). -/
theorem h4_coprime (s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (2 * (s * (s + 1)) + 1) (2 * (s * (s - 1)) + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hdiff : 2 * (s * (s + 1)) + 1 = (2 * (s * (s - 1)) + 1) + 4 * s := by
    obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1' : p ∣ (2 * (s * (s - 1)) + 1) + 4 * s := by
    rw [← hdiff]
    exact h1
  have h4s : p ∣ 4 * s := (Nat.dvd_add_right h2).mp h1'
  rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | hsd
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst hp2
    omega
  · have hm : p ∣ 2 * (s * (s + 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsd (s + 1)) 2
    have h1'' : p ∣ 1 := (Nat.dvd_add_right hm).mp h1
    exact hp.ne_one (Nat.dvd_one.mp h1'')

/-- ω(u*v) = 2 with u, v ≥ 2 coprime: both u and v are prime powers. -/
theorem h4_split {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hc : Nat.Coprime u v)
    (h : (u * v).primeFactors.card = 2) : IsPrimePow u ∧ IsPrimePow v := by
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
  have hu1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < u)).card_pos
  have hv1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < v)).card_pos
  exact ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega),
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)⟩

/-- Lifting the exponent at 3: v_3(25^c - 1) = v_3(24) + v_3(c) = 1 + v_3(c), so if 3^m divides
25^c - 1 (c ≠ 0), then 3^(m-1) divides c. -/
theorem h4_lte {m c : ℕ} (hc : c ≠ 0) (h : 3 ^ m ∣ 25 ^ c - 1) : 3 ^ (m - 1) ∣ c := by
  have hne : 25 ^ c - 1 ≠ 0 := by
    have : 1 < 25 ^ c := Nat.one_lt_pow hc (by norm_num)
    omega
  have hmul : padicValNat 3 (3 * 8) = padicValNat 3 3 + padicValNat 3 8 :=
    padicValNat.mul (by norm_num) (by norm_num)
  have h33 : padicValNat 3 3 = 1 := padicValNat_self
  have h38 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have h24 : padicValNat 3 (25 - 1) = 1 := by
    rw [show (25:ℕ) - 1 = 3 * 8 by norm_num, hmul, h33, h38]
  have hv : padicValNat 3 (25 ^ c - 1) = 1 + padicValNat 3 c := by
    have := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) ⟨1, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) hc
    rw [one_pow] at this
    rw [this, h24]
  have hm : m ≤ padicValNat 3 (25 ^ c - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hc).mpr (by omega)

/-- A power 5^a (a ≠ 0) that is 1 modulo 3^(n+2) is at least 25^(3^(n+1)): a is even since
5^a = 1 mod 3, and with a = 2c, `h4_lte` gives 3^(n+1) ∣ c. -/
theorem h4_five_pow_big {n a : ℕ} (ha : a ≠ 0) (h : 5 ^ a % 3 ^ (n + 2) = 1) :
    25 ^ (3 ^ (n + 1)) ≤ 5 ^ a := by
  have h3 : 5 ^ a % 3 = 1 := by
    have hd : 3 ∣ 3 ^ (n + 2) := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hd, h]
  have ha2 : a % 2 = 0 := by
    have c := h4_cyc (a := 5) (M := 3) (d := 2) (by decide) a
    unfold Nat.ModEq at c
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · exact e
    · rw [e] at c
      norm_num at c
      omega
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have hc : c ≠ 0 := by omega
  have e25 : (5:ℕ) ^ (2 * c) = 25 ^ c := by
    rw [pow_mul]
    norm_num
  rw [e25] at h ⊢
  have hdvd : 3 ^ (n + 2) ∣ 25 ^ c - 1 := by
    have hdm := Nat.div_add_mod (25 ^ c) (3 ^ (n + 2))
    rw [h] at hdm
    exact ⟨25 ^ c / 3 ^ (n + 2), by omega⟩
  have hl := h4_lte hc hdvd
  rw [show n + 2 - 1 = n + 1 by omega] at hl
  have hle : 3 ^ (n + 1) ≤ c := Nat.le_of_dvd (by omega) hl
  exact Nat.pow_le_pow_right (by norm_num) hle

/-- 2*9^(n+2) + 2*3^(n+2) + 1 < 25^(3^(n+1)): 181 < 15625 at n = 0; from n to n + 1 the left side
grows at most 9 times and the right side is cubed. -/
theorem h4_size (n : ℕ) : 2 * 9 ^ (n + 2) + 2 * 3 ^ (n + 2) + 1 < 25 ^ (3 ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : (25:ℕ) ^ (3 ^ (n + 1 + 1)) = (25 ^ (3 ^ (n + 1))) ^ 3 := by
      rw [pow_succ 3 (n + 1), pow_mul]
    have e9 : (9:ℕ) ^ (n + 1 + 2) = 9 * 9 ^ (n + 2) := by ring
    have e3 : (3:ℕ) ^ (n + 1 + 2) = 3 * 3 ^ (n + 2) := by ring
    rw [e, e9, e3]
    have hx : 1 ≤ 9 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
    have hA3 : 3 ≤ 25 ^ (3 ^ (n + 1)) := by omega
    have h9 : 3 * 3 ≤ 25 ^ (3 ^ (n + 1)) * 25 ^ (3 ^ (n + 1)) := Nat.mul_le_mul hA3 hA3
    have hcube : 9 * 25 ^ (3 ^ (n + 1)) ≤ (25 ^ (3 ^ (n + 1))) ^ 3 := by
      calc 9 * 25 ^ (3 ^ (n + 1))
          ≤ (25 ^ (3 ^ (n + 1)) * 25 ^ (3 ^ (n + 1))) * 25 ^ (3 ^ (n + 1)) :=
            Nat.mul_le_mul (by omega) (le_refl _)
        _ = (25 ^ (3 ^ (n + 1))) ^ 3 := by ring
    omega

/-- A Sophie Germain factor F with F a prime power, 5 ∣ F, F = 1 mod 3^(n+2) and
F ≤ 2*9^(n+2) + 2*3^(n+2) + 1 does not exist. -/
theorem h4_factor {n F : ℕ} (hpp : IsPrimePow F) (h5 : 5 ∣ F) (hmod : F % 3 ^ (n + 2) = 1)
    (hle : F ≤ 2 * 9 ^ (n + 2) + 2 * 3 ^ (n + 2) + 1) : False := by
  obtain ⟨a, rfl⟩ := h4_pow_five hpp h5
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at h5
  have h1 := h4_five_pow_big ha hmod
  have h2 := h4_size n
  omega

/-- (2*(s*t) + 1) mod s = 1 for s ≥ 2. -/
theorem h4_mod_s {s t : ℕ} (hs : 2 ≤ s) : (2 * (s * t) + 1) % s = 1 := by
  rw [show 2 * (s * t) + 1 = 1 + s * (2 * t) by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- b = 2 mod 4, b ≥ 6, so k = b + 2 = 4(n+2): Q1 fails, by `h4_sophie`, `h4_coprime`,
`h4_split` and `h4_factor`. -/
theorem h4_caseC {b : ℕ} (hb : b % 4 = 2) (hb6 : 6 ≤ b)
    (hC1 : (4 * 3 ^ (b + 2) + 1).primeFactors.card = 2) : False := by
  obtain ⟨n, hn⟩ : ∃ n, b + 2 = 4 * (n + 2) := ⟨(b + 2) / 4 - 2, by omega⟩
  have hs9 : 9 ≤ 3 ^ (n + 2) := by
    calc (9:ℕ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h9 : (9:ℕ) ^ (n + 2) = 3 ^ (n + 2) * 3 ^ (n + 2) := by
    rw [show (9:ℕ) = 3 * 3 by norm_num, mul_pow]
  have h5 : 5 ∣ 4 * 3 ^ (b + 2) + 1 := by
    have c := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
    rw [show (b + 2) % 4 = 0 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    omega
  have hC : 4 * 3 ^ (b + 2) + 1 = (2 * (3 ^ (n + 2) * (3 ^ (n + 2) + 1)) + 1) *
      (2 * (3 ^ (n + 2) * (3 ^ (n + 2) - 1)) + 1) := by
    rw [← h4_sophie (3 ^ (n + 2)) (by omega), hn]
    ring
  rw [hC] at hC1 h5
  have hpos1 : 0 < 3 ^ (n + 2) * (3 ^ (n + 2) + 1) := Nat.mul_pos (by omega) (by omega)
  have hpos2 : 0 < 3 ^ (n + 2) * (3 ^ (n + 2) - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hpp1, hpp2⟩ := h4_split (by omega) (by omega) (h4_coprime (3 ^ (n + 2)) (by omega)) hC1
  have eplus : 2 * (3 ^ (n + 2) * (3 ^ (n + 2) + 1)) + 1 =
      2 * (3 ^ (n + 2) * 3 ^ (n + 2)) + 2 * 3 ^ (n + 2) + 1 := by ring
  have hminus : 3 ^ (n + 2) * (3 ^ (n + 2) - 1) ≤ 3 ^ (n + 2) * 3 ^ (n + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with hF | hF
  · exact h4_factor (n := n) hpp1 hF (h4_mod_s (by omega)) (by omega)
  · exact h4_factor (n := n) hpp2 hF (h4_mod_s (by omega)) (by omega)

/-- The hypotheses of H4 never hold together once 33 ≤ 3^b. -/
theorem h4_absurd {b : ℕ} (big : 33 ≤ 3 ^ b)
    (p1 : (2 * 3 ^ (b + 2) + 1).Prime) (p2 : (4 * 3 ^ (b + 1) + 1).Prime)
    (c1 : (4 * 3 ^ (b + 2) + 1).primeFactors.card = 2)
    (c4 : (4 * 3 ^ (b + 2) + 4).primeFactors.card = 2) : False := by
  have hb3 : 3 ≤ b := by
    rcases Nat.lt_or_ge b 3 with hlt | hge
    · interval_cases b <;> norm_num at big
    · exact hge
  have e1 : 3 ^ (b + 2) = 9 * 3 ^ b := by ring
  have e2 : 3 ^ (b + 1) = 3 * 3 ^ b := by ring
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with h | h | h | h
  · exact h4_caseB h (by omega) c4
  · exact h4_no_prime p1 (h4_caseA1 h) (by omega)
  · exact h4_caseC h (by omega) c1
  · exact h4_no_prime p2 (h4_caseA3 h) (by omega)

/-- The statement that was H4 in the 4-child version of the reduction, proved. -/
theorem h4_holds : ∀ b : ℕ, 33 ≤ 3^b →
    (2*3^(b+2)+1).Prime → (4*3^(b+1)+1).Prime →
    (4*3^(b+2)+1).primeFactors.card = 2 → (4*3^(b+2)+4).primeFactors.card = 2 →
    (4*3^(b+2)-1).primeFactors.card ≠ 2 ∧ (4*3^(b+2)+5).primeFactors.card ≠ 2 :=
  fun _ big p1 p2 c1 c4 => (h4_absurd big p1 p2 c1 c4).elim

/-- From ω(p^j*w) = 2 with p prime, j ≠ 0 and p ∤ w, the cofactor w is a prime power. -/
theorem cofactor {p j w : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hw : ¬ p ∣ w)
    (h : (p^j*w).primeFactors.card = 2) : IsPrimePow w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (dvd_zero p)
  have hnot : p ∉ w.primeFactors := fun hm => hw (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.primeFactors_mul (pow_ne_zero j hp.ne_zero) hw0, Nat.primeFactors_prime_pow hj hp,
    Finset.singleton_union, Finset.card_insert_of_notMem hnot] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

theorem card_eq {m n : ℕ} (h : m = n) (hm : m.primeFactors.card = 2) :
    n.primeFactors.card = 2 := by
  subst h
  exact hm

theorem clash {m n : ℕ} (h : m = n) (hm : m.primeFactors.card = 2)
    (hn : n.primeFactors.card ≠ 2) : False :=
  hn (card_eq h hm)

/-- a > 0 and N = 2^a*3^b ≥ 33: ω(36N+4) = 2 forces 9N+1 to be prime. -/
theorem nine_prime {a b : ℕ} (ha : 0 < a) (big : 33 ≤ 2^a*3^b)
    (h : (36*(2^a*3^b)+4).primeFactors.card = 2) : (9*(2^a*3^b)+1).Prime := by
  have h2 : 2 ∣ 2^a*3^b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hpp := cofactor (p := 2) (j := 2) (w := 9*(2^a*3^b)+1) Nat.prime_two (by norm_num)
    (by omega) (by rw [show 2^2*(9*(2^a*3^b)+1) = 36*(2^a*3^b)+4 by ring]; exact h)
  have e : 9*(2^a*3^b)+1 = 2^a*3^(b+2)+1 := by ring
  rw [e] at hpp ⊢
  rcases pp_plus (by omega) (by omega) hpp with q | q | q | q
  · exact q
  all_goals omega

/-- N = 2^a*3^b ≥ 33: ω(36N-2) = 2 forces 18N-1 to be prime. -/
theorem seventeen_prime {a b : ℕ} (big : 33 ≤ 2^a*3^b)
    (h : (36*(2^a*3^b)-2).primeFactors.card = 2) : (18*(2^a*3^b)-1).Prime := by
  have hpp := cofactor (p := 2) (j := 1) (w := 18*(2^a*3^b)-1) Nat.prime_two (by norm_num)
    (by omega) (by rw [show 2^1*(18*(2^a*3^b)-1) = 36*(2^a*3^b)-2 by omega]; exact h)
  have e : 2^(a+1)*3^(b+2) = 18*(2^a*3^b) := by ring
  rw [← e] at hpp ⊢
  exact pp_minus (by omega) (by omega) hpp

/-- Offset 0, a > 0: with 9N+1, 12N+1 and 18N+1 prime, k+1 or k+5 fails. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 33 ≤ 2^a*3^b →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)+1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+5).primeFactors.card ≠ 2

/-- Offset 1, a > 0 (N = 64 gives the listed run at 2303): k or k+2 fails. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 33 ≤ 2^a*3^b → 2^a*3^b ≠ 64 →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

/-- Offset 2 (N = 64 gives the listed run at 2302): with 18N-1, 12N+1 and 18N+1 prime, k+1 or k+3 fails. -/
def H3 : Prop := ∀ a b : ℕ, 33 ≤ 2^a*3^b → 2^a*3^b ≠ 64 →
    (18*(2^a*3^b)-1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088983_R1_H1_R1.H2 := by
  intro h1 h2 h3 k t a b ht hc p18 p12 _ absent
  by_cases hsmall : 2^a*3^b < 33
  · have hk : k = 36*(2^a*3^b) - t := by omega
    subst hk
    exact small_N (small_values hsmall) ht absent
  have big : 33 ≤ 2^a*3^b := by omega
  by_contra hno
  have run : ∀ i < 6, i ≠ t → i ≠ t+2 → i ≠ t+3 → (k+i).primeFactors.card = 2 := by
    intro i hi e1 e2 e3
    by_contra hne
    exact hno ⟨i, hi, e1, e2, e3, hne⟩
  have q18 : (18*(2^a*3^b)+1).Prime := by
    have e : 18*(2^a*3^b)+1 = 2^(a+1)*3^(b+2)+1 := by ring
    rw [e] at p18 ⊢
    rcases pp_plus (by omega) (by omega) p18 with q | q | q | q
    · exact q
    all_goals omega
  have q12 : (12*(2^a*3^b)+1).Prime := by
    have e : 12*(2^a*3^b)+1 = 2^(a+2)*3^(b+1)+1 := by ring
    rw [e] at p12 ⊢
    rcases pp_plus (by omega) (by omega) p12 with q | q | q | q
    · exact q
    all_goals omega
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · -- t = 0: the center is k, the free positions are k+1, k+4, k+5
    have w1 := run 1 (by omega) (by omega) (by omega) (by omega)
    have w4 := run 4 (by omega) (by omega) (by omega) (by omega)
    have w5 := run 5 (by omega) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have eC : 36*(2^0*3^b) = 4*3^(b+2) := by ring
      rw [eC] at hc
      obtain ⟨_, n5⟩ := h4_holds b (by simpa using big)
        (by rw [show 2*3^(b+2)+1 = 18*(2^0*3^b)+1 by ring]; exact q18)
        (by rw [show 4*3^(b+1)+1 = 12*(2^0*3^b)+1 by ring]; exact q12)
        (card_eq (by omega) w1) (card_eq (by omega) w4)
      exact clash (by omega) w5 n5
    · have q9 := nine_prime ha big (card_eq (by omega) w4)
      rcases h1 a b ha big q9 q12 q18 with n | n
      · exact clash (by omega) w1 n
      · exact clash (by omega) w5 n
  · -- t = 1: the center is k+1, the free positions are k, k+2, k+5
    have w0 := run 0 (by omega) (by omega) (by omega) (by omega)
    have w2 := run 2 (by omega) (by omega) (by omega) (by omega)
    have w5 := run 5 (by omega) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have eC : 36*(2^0*3^b) = 4*3^(b+2) := by ring
      rw [eC] at hc
      obtain ⟨n0, _⟩ := h4_holds b (by simpa using big)
        (by rw [show 2*3^(b+2)+1 = 18*(2^0*3^b)+1 by ring]; exact q18)
        (by rw [show 4*3^(b+1)+1 = 12*(2^0*3^b)+1 by ring]; exact q12)
        (card_eq (by omega) w2) (card_eq (by omega) w5)
      exact clash (by omega) w0 n0
    · have q9 := nine_prime ha big (card_eq (by omega) w5)
      have h64 : 2^a*3^b ≠ 64 := by
        intro h64
        apply absent
        rw [show k = 2303 by omega]
        decide +kernel
      rcases h2 a b ha big h64 q9 q12 q18 with n | n
      · exact clash (by omega) w0 n
      · exact clash (by omega) w2 n
  · -- t = 2: the center is k+2, the free positions are k, k+1, k+3
    have w0 := run 0 (by omega) (by omega) (by omega) (by omega)
    have w1 := run 1 (by omega) (by omega) (by omega) (by omega)
    have w3 := run 3 (by omega) (by omega) (by omega) (by omega)
    have q17 := seventeen_prime big (card_eq (by omega) w0)
    have h64 : 2^a*3^b ≠ 64 := by
      intro h64
      apply absent
      rw [show k = 2302 by omega]
      decide +kernel
    rcases h3 a b big h64 q17 q12 q18 with n | n
    · exact clash (by omega) w1 n
    · exact clash (by omega) w3 n

end OMA.R_oeis_a088983_R1_H1_R1_H2_R1
