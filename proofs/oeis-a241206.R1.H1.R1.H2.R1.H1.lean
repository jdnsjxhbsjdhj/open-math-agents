-- Source: https://oeis.org/A241206
-- Credit: @mradon1337

import OMAReductions.R_oeis_a241206_R1_H1_R1_H2_R1

/-!
Proof of `oeis-a241206.R1.H1.R1.H2.R1.H1`: for all `2 ≤ k ≤ 300` and `a ∈ {1, 7}`,
if `N = 9aa...a` (`k` copies of `a` below leading `9`) is prime, then there exist `j < k`
and `1 ≤ d ≤ 8` such that `M = 10^(k + 1) - (1 + d * 10^j)` is prime and `N < M`.

Out of the 598 pairs `(k, a)`:
- 502 are composite with an explicit prime factor `p < 100000` (verified via `repNumMod`).
- 80 are composite by Fermat base-2 (`2^(N - 1) % N ≠ 1`).
- 2 have `k = 2` (`911`, `977`), witnessed by `(j, d) = (0, 2)` giving prime `M = 997`.
- 14 have `k ≥ 4` (`k ∈ {4, 5, 19, 20, 28, 41, 47, 73, 92, 161, 203, 220, 274, 292}`),
  each witnessed by `(j, d)` with `2 * j ≥ k + 2` so `10^j = 2^j * 5^j > √M` divides
  `M + 1 = (10^(k + 1 - j) - d) * 10^j` automatically, certified prime via a uniform
  `(N + 1)` Lucas certificate in `Q (ap^2 - 1) r = ZMod r[√(ap^2 - 1)]`.
-/

namespace OeisA241206H1

/-! ### Repunit-style numbers `repNum k a = 9aa...a` -/

private def repNum : ℕ → ℕ → ℕ
  | 0, _ => 9
  | k + 1, a => a + 10 * repNum k a

private lemma ofDigits_rep (k a : ℕ) :
    Nat.ofDigits 10 (List.replicate k a ++ [9]) = repNum k a := by
  induction k with
  | zero => simp [repNum]
  | succ k ih => simp [List.replicate_succ, Nat.ofDigits, repNum, ih]

private def repNumMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 9 % m
  | k + 1, a => (a + 10 * repNumMod m k a) % m

private lemma repNumMod_eq (m k a : ℕ) : repNumMod m k a = repNum k a % m := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repNumMod, repNum, ih, Nat.add_mod, Nat.mul_mod]

private lemma nine_mul_pow_le_repNum (k a : ℕ) : 9 * 10 ^ k ≤ repNum k a := by
  induction k with
  | zero => simp [repNum]
  | succ k ih =>
    simp only [repNum, pow_succ]
    omega

private lemma repNum_lt_pow (k a : ℕ) (ha : a ≤ 9) : repNum k a < 10 ^ (k + 1) := by
  induction k with
  | zero => simp [repNum]
  | succ k ih =>
    simp only [repNum, pow_succ]
    omega

/-! ### Modular exponentiation and Fermat base-2 compositeness -/

private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod b m fuel (e / 2)
      let s := (h * h) % m
      if e % 2 = 0 then s else (s * b) % m

private lemma powMod_eq (b m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powMod b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]
      · simp only [hev, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private lemma not_prime_of_fermat2 {n : ℕ} (hn2 : 2 < n)
    (hne : 2 ^ (n - 1) % n ≠ 1) : ¬ n.Prime := by
  intro hp
  have : Fact n.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod n) ≠ 0 := by
    intro h0
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h1 : ((2 : ZMod n) ^ (n - 1)) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2 : ((2 ^ (n - 1) % n : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1]
  have h3 : 2 ^ (n - 1) % n = 1 % n := by
    have hv := congrArg ZMod.val h2
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod] at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at h3
  exact hne h3

/-! ### Quadratic ring `Q D r = ZMod r[√D]` -/

private structure Q (D r : ℕ) where
  re : ZMod r
  im : ZMod r
  deriving DecidableEq

namespace Q

variable {D r : ℕ}

private lemma ext {u v : Q D r} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp_all

private instance : Zero (Q D r) := ⟨⟨0, 0⟩⟩
private instance : One (Q D r) := ⟨⟨1, 0⟩⟩
private instance : Add (Q D r) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private instance : Neg (Q D r) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
private instance : Sub (Q D r) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
private instance : Mul (Q D r) :=
  ⟨fun u v => ⟨u.re * v.re + (D : ZMod r) * u.im * v.im, u.re * v.im + u.im * v.re⟩⟩
private instance : NatCast (Q D r) := ⟨fun n => ⟨(n : ZMod r), 0⟩⟩
private instance : IntCast (Q D r) := ⟨fun z => ⟨(z : ZMod r), 0⟩⟩

@[simp] private lemma zero_re : (0 : Q D r).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Q D r).im = 0 := rfl
@[simp] private lemma one_re : (1 : Q D r).re = 1 := rfl
@[simp] private lemma one_im : (1 : Q D r).im = 0 := rfl
@[simp] private lemma add_re (u v : Q D r) : (u + v).re = u.re + v.re := rfl
@[simp] private lemma add_im (u v : Q D r) : (u + v).im = u.im + v.im := rfl
@[simp] private lemma neg_re (u : Q D r) : (-u).re = -u.re := rfl
@[simp] private lemma neg_im (u : Q D r) : (-u).im = -u.im := rfl
@[simp] private lemma sub_re (u v : Q D r) : (u - v).re = u.re - v.re := rfl
@[simp] private lemma sub_im (u v : Q D r) : (u - v).im = u.im - v.im := rfl
@[simp] private lemma mul_re (u v : Q D r) :
    (u * v).re = u.re * v.re + (D : ZMod r) * u.im * v.im := rfl
@[simp] private lemma mul_im (u v : Q D r) :
    (u * v).im = u.re * v.im + u.im * v.re := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : Q D r).re = (n : ZMod r) := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : Q D r).im = 0 := rfl
@[simp] private lemma intCast_re (z : ℤ) : (z : Q D r).re = (z : ZMod r) := rfl
@[simp] private lemma intCast_im (z : ℤ) : (z : Q D r).im = 0 := rfl

private instance : CommRing (Q D r) where
  add_assoc a b c := by apply Q.ext <;> simp <;> ring
  zero_add a := by apply Q.ext <;> simp
  add_zero a := by apply Q.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply Q.ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Q.ext <;> simp
  sub_eq_add_neg a b := by apply Q.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp
  left_distrib a b c := by apply Q.ext <;> simp <;> ring
  right_distrib a b c := by apply Q.ext <;> simp <;> ring
  zero_mul a := by apply Q.ext <;> simp
  mul_zero a := by apply Q.ext <;> simp
  mul_comm a b := by apply Q.ext <;> simp <;> ring
  natCast_zero := by apply Q.ext <;> simp
  natCast_succ n := by apply Q.ext <;> simp
  intCast_ofNat n := by apply Q.ext <;> simp
  intCast_negSucc n := by apply Q.ext <;> simp [Int.cast_negSucc]

private instance : CharP (Q D r) r where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod r) = 0 := congrArg Q.re h
      exact (ZMod.natCast_eq_zero_iff n r).mp hre
    · intro h
      apply Q.ext
      · exact (ZMod.natCast_eq_zero_iff n r).mpr h
      · simp

private def conj (u : Q D r) : Q D r := ⟨u.re, -u.im⟩

@[simp] private lemma conj_one : conj (1 : Q D r) = 1 := by apply Q.ext <;> simp [conj]

private lemma conj_mul (u v : Q D r) : conj (u * v) = conj u * conj v := by
  apply Q.ext
  · simp [conj]
  · simp [conj]; ring

private lemma conj_pow (u : Q D r) (k : ℕ) : conj (u ^ k) = (conj u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]

private lemma real_pow (x : ZMod r) (k : ℕ) : (⟨x, 0⟩ : Q D r) ^ k = ⟨x ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Q.ext <;> simp [pow_succ]

private lemma imag_pow_two_mul (y : ZMod r) (k : ℕ) :
    (⟨0, y⟩ : Q D r) ^ (2 * k) = ⟨((D : ZMod r) * y ^ 2) ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, sq]
    apply Q.ext
    · simp [pow_succ]; ring
    · simp [pow_succ]

private lemma frobenius [Fact r.Prime] (hr2 : r ≠ 2) (hDne : (D : ZMod r) ≠ 0)
    (u : Q D r) : u ^ r = u ∨ u ^ r = conj u := by
  have hr : r.Prime := Fact.out
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with rfl | h
    · exact absurd rfl hr2
    · exact h
  have hsplit : u = ⟨u.re, 0⟩ + ⟨0, u.im⟩ := by apply Q.ext <;> simp
  have hfrob : u ^ r = ⟨u.re, (D : ZMod r) ^ ((r - 1) / 2) * u.im⟩ := by
    conv_lhs => rw [hsplit]
    rw [add_pow_char, real_pow, ZMod.pow_card]
    have hr_eq : r = 2 * ((r - 1) / 2) + 1 := by omega
    have him : (⟨0, u.im⟩ : Q D r) ^ r = ⟨0, (D : ZMod r) ^ ((r - 1) / 2) * u.im⟩ := by
      conv_lhs => arg 2; rw [hr_eq]
      rw [pow_succ, imag_pow_two_mul]
      apply Q.ext
      · simp
      · simp only [mul_im, mul_zero, add_zero]
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ, ← hr_eq, ZMod.pow_card]
    rw [him]
    apply Q.ext <;> simp
  set s : ZMod r := (D : ZMod r) ^ ((r - 1) / 2)
  have hs2 : s ^ 2 = 1 := by
    rw [← pow_mul, show (r - 1) / 2 * 2 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne
  have hs_cases : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hs_cases with hs1 | hsneg
  · left; rw [hfrob, hs1, one_mul]
  · right; rw [hfrob, hsneg, neg_one_mul]; rfl

private lemma eq_one_of_trace_two [Fact r.Prime] (hr2 : r ≠ 2) (hDne : (D : ZMod r) ≠ 0)
    {x : Q D r} (hnorm : x * conj x = 1) (htr : x + conj x = 2) : x = 1 := by
  set u : Q D r := x - 1
  have hu2 : u ^ 2 = 0 := by
    have h1 : x * (x + conj x - 2) = 0 := by rw [htr, sub_self, mul_zero]
    have h2 : u ^ 2 = x * (x + conj x - 2) + (1 - x * conj x) := by
      simp only [u]; ring
    rw [h2, h1, hnorm, sub_self, add_zero]
  have hre : u.re * u.re + (D : ZMod r) * u.im * u.im = 0 := by
    have := congrArg Q.re hu2
    simpa [sq] using this
  have him : u.re * u.im + u.im * u.re = 0 := by
    have := congrArg Q.im hu2
    simpa [sq] using this
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have hr : r.Prime := Fact.out
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hprod : (2 : ZMod r) * (u.re * u.im) = 0 := by linear_combination him
  have hst : u.re * u.im = 0 := (mul_eq_zero.mp hprod).resolve_left h2ne
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp hst with hs | ht
    · rw [hs, zero_mul, zero_add] at hre
      have hdt : (D : ZMod r) * (u.im * u.im) = 0 := by linear_combination hre
      have ht2 : u.im * u.im = 0 := (mul_eq_zero.mp hdt).resolve_left hDne
      have ht0 : u.im = 0 := mul_self_eq_zero.mp ht2
      apply Q.ext <;> simp [hs, ht0]
    · rw [ht, mul_zero, add_zero] at hre
      have hs0 : u.re = 0 := mul_self_eq_zero.mp hre
      apply Q.ext <;> simp [hs0, ht]
  exact sub_eq_zero.mp hu0

end Q

/-! ### Binary Lucas ladder and `(N + 1)` primality certificate -/

private def lucasPair (q P : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2 % q, P % q)
  | fuel + 1, n =>
    if n = 0 then (2 % q, P % q)
    else
      let res := lucasPair q P fuel (n / 2)
      let a := res.1
      let b := res.2
      if n % 2 = 0 then
        ((a * a + q - 2) % q, (a * b + q - P) % q)
      else
        ((a * b + q - P) % q, (b * b + q - 2) % q)

private def lucasIter (q p : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u => lucasIter q p k (lucasPair q u 4 p).1

private lemma mod_sub_cast {r q m c : ℕ} (hrq : r ∣ q) (hcq : c ≤ q) :
    (((m + q - c) % q : ℕ) : ZMod r) = (m : ZMod r) - (c : ZMod r) := by
  have hsub : ((m + q - c : ℕ) : ZMod r) = ((m + q : ℕ) : ZMod r) - (c : ZMod r) := by
    rw [Nat.cast_sub (by omega : c ≤ m + q)]
  have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
  have hdiv := Nat.div_add_mod (m + q - c) q
  have hcast : ((m + q - c : ℕ) : ZMod r) =
      ((q * ((m + q - c) / q) + (m + q - c) % q : ℕ) : ZMod r) := by
    rw [hdiv]
  rw [Nat.cast_add, Nat.cast_mul, hq0, zero_mul, zero_add] at hcast
  rw [← hcast, hsub, Nat.cast_add, hq0, add_zero]

private lemma natCast_sub_eq {D r m c q : ℕ} (hrq : r ∣ q) (hcq : c ≤ q) :
    (((m + q - c) % q : ℕ) : Q D r) = (m : Q D r) - (c : Q D r) := by
  apply Q.ext
  · simp [mod_sub_cast hrq hcq]
  · simp

private lemma trace_two_mul {D r : ℕ} {x : Q D r} (hnorm : x * Q.conj x = 1) (k : ℕ) :
    x ^ (2 * k) + Q.conj (x ^ (2 * k)) = (x ^ k + Q.conj (x ^ k)) ^ 2 - 2 := by
  have hnk : x ^ k * Q.conj (x ^ k) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
  have h2k : x ^ (2 * k) = (x ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2k, Q.conj_pow]
  have h2 : 2 * (x ^ k * Q.conj (x ^ k)) = 2 := by rw [hnk, mul_one]
  linear_combination -h2

private lemma trace_two_mul_add_one {D r : ℕ} {x : Q D r} (hnorm : x * Q.conj x = 1) (k : ℕ) :
    x ^ (2 * k + 1) + Q.conj (x ^ (2 * k + 1)) =
      (x ^ k + Q.conj (x ^ k)) * (x ^ (k + 1) + Q.conj (x ^ (k + 1))) - (x + Q.conj x) := by
  have hnk : x ^ k * Q.conj (x ^ k) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
  have h1 : x ^ k * Q.conj (x ^ (k + 1)) = Q.conj x := by
    rw [Q.conj_pow, pow_succ, ← mul_assoc, ← Q.conj_pow, hnk, one_mul]
  have h2 : Q.conj (x ^ k) * x ^ (k + 1) = x := by
    rw [pow_succ, ← mul_assoc, mul_comm (Q.conj (x ^ k)), hnk, one_mul]
  have h2k1 : x ^ (2 * k + 1) = x ^ k * x ^ (k + 1) := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
  rw [h2k1, Q.conj_mul]
  linear_combination -(h1 + h2)

private lemma lucasPair_spec {D r q P : ℕ} (hrq : r ∣ q) (hq2 : 2 ≤ q) (hPq : P < q)
    {x : Q D r} (hnorm : x * Q.conj x = 1) (htr : x + Q.conj x = (P : Q D r)) :
    ∀ fuel n, n < 2 ^ fuel →
      let res := lucasPair q P fuel n
      res.1 < q ∧ res.2 < q ∧
      x ^ n + Q.conj (x ^ n) = (res.1 : Q D r) ∧
      x ^ (n + 1) + Q.conj (x ^ (n + 1)) = (res.2 : Q D r) := by
  have h11 : (1 : Q D r) + 1 = ((2 % q : ℕ) : Q D r) := by
    have h2 : (((2 + q - 0) % q : ℕ) : Q D r) = ((2 : ℕ) : Q D r) - ((0 : ℕ) : Q D r) :=
      natCast_sub_eq hrq (Nat.zero_le q)
    simp only [Nat.sub_zero, Nat.add_mod_right, Nat.cast_zero, sub_zero] at h2
    rw [h2]
    apply Q.ext
    · simp only [Q.add_re, Q.one_re, Q.natCast_re]; norm_num
    · simp only [Q.add_im, Q.one_im, Q.natCast_im, add_zero]
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp only [lucasPair, pow_zero, Q.conj_one, Nat.mod_lt _ (by omega : 0 < q), true_and]
    exact ⟨h11, by rw [Nat.mod_eq_of_lt hPq]; simpa using htr⟩
  | succ fuel ih =>
    intro n hn
    unfold lucasPair
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, pow_zero, Q.conj_one, Nat.mod_lt _ (by omega : 0 < q), true_and]
      exact ⟨h11, by rw [Nat.mod_eq_of_lt hPq]; simpa using htr⟩
    · simp only [hn0, ↓reduceIte]
      have hklt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      obtain ⟨haq, hbq, ha, hb⟩ := ih (n / 2) hklt
      set a := (lucasPair q P fuel (n / 2)).1
      set b := (lucasPair q P fuel (n / 2)).2
      have haa : x ^ (2 * (n / 2)) + Q.conj (x ^ (2 * (n / 2))) =
          (((a * a + q - 2) % q : ℕ) : Q D r) := by
        rw [trace_two_mul hnorm, ha, natCast_sub_eq hrq hq2, Nat.cast_mul, sq]
        simp
      have hab : x ^ (2 * (n / 2) + 1) + Q.conj (x ^ (2 * (n / 2) + 1)) =
          (((a * b + q - P) % q : ℕ) : Q D r) := by
        rw [trace_two_mul_add_one hnorm, ha, hb, htr, natCast_sub_eq hrq (by omega), Nat.cast_mul]
      have hbb : x ^ (2 * (n / 2 + 1)) + Q.conj (x ^ (2 * (n / 2 + 1))) =
          (((b * b + q - 2) % q : ℕ) : Q D r) := by
        rw [trace_two_mul hnorm, hb, natCast_sub_eq hrq hq2, Nat.cast_mul, sq]
        simp
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, Nat.mod_lt _ (by omega : 0 < q), true_and]
        rw [show n = 2 * (n / 2) by omega]
        exact ⟨haa, hab⟩
      · simp only [hev, ↓reduceIte, Nat.mod_lt _ (by omega : 0 < q), true_and]
        have hn1 : 2 * (n / 2) + 1 = n := by omega
        have hn2 : 2 * (n / 2 + 1) = n + 1 := by omega
        exact ⟨by rwa [hn1] at hab, by rwa [hn2] at hbb⟩

private lemma lucasIter_spec {D r q p : ℕ} (hrq : r ∣ q) (hq2 : 2 ≤ q) (hp4 : p < 2 ^ 4) :
    ∀ t u (x : Q D r), u < q → x * Q.conj x = 1 → x + Q.conj x = (u : Q D r) →
      lucasIter q p t u < q ∧
      x ^ (p ^ t) + Q.conj (x ^ (p ^ t)) = (lucasIter q p t u : Q D r) := by
  intro t
  induction t with
  | zero =>
    intro u x hu _ htr
    simpa [lucasIter] using ⟨hu, htr⟩
  | succ t ih =>
    intro u x hu hnorm htr
    obtain ⟨hu1q, _, hu1, _⟩ := lucasPair_spec hrq hq2 hu hnorm htr 4 p hp4
    have hnorm1 : x ^ p * Q.conj (x ^ p) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
    obtain ⟨hfinq, hfin⟩ := ih (lucasPair q u 4 p).1 (x ^ p) hu1q hnorm1 hu1
    refine ⟨hfinq, ?_⟩
    rw [show p ^ (t + 1) = p * p ^ t by rw [pow_succ, mul_comm], pow_mul]
    exact hfin

private lemma pow_gcd_eq_one {M : Type*} [Monoid M] {u : M} {a b : ℕ}
    (ha : u ^ a = 1) (hb : u ^ b = 1) : u ^ Nat.gcd a b = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv := Nat.div_add_mod b a
    have h1 : u ^ (a * (b / a) + b % a) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, ha, one_pow, one_mul] at h1
    exact h1

private lemma prime_pow_dvd_of_pow_eq_one {M : Type*} [Monoid M] {p e m : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) {y : M}
    (h1 : y ^ (p ^ e) = 1) (hne : y ^ (p ^ (e - 1)) ≠ 1) (hm : y ^ m = 1) :
    p ^ e ∣ m := by
  set d := Nat.gcd m (p ^ e)
  have hd_one : y ^ d = 1 := pow_gcd_eq_one hm h1
  obtain ⟨k, hkle, hdeq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (p ^ e))
  by_cases hke : k = e
  · rw [← hke, ← hdeq]; exact Nat.gcd_dvd_left m (p ^ e)
  · exfalso
    have hkle1 : k ≤ e - 1 := by omega
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hkle1
    rw [hc, pow_mul, ← hdeq, hd_one, one_pow] at hne
    exact hne rfl

private lemma prime_of_min_dvd {n B : ℕ} (hn : 2 ≤ n) (hB : n < B ^ 2)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → B ≤ r) : n.Prime := by
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hge : B ≤ n.minFac := hmin n.minFac hp hdvd
  have hge2 : B ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
  omega

private def lucasCertOk (k j d ap : ℕ) : Bool :=
  let M := 10 ^ (k + 1) - (1 + d * 10 ^ j)
  let R := 10 ^ (k + 1 - j) - d
  let D := ap * ap - 1
  let u0 := (lucasPair M (2 * ap) 600 R).1
  let u2prev := lucasIter M 5 j (lucasIter M 2 (j - 1) u0)
  let uFin := (lucasPair M u2prev 4 2).1
  let u5prev := lucasIter M 2 j (lucasIter M 5 (j - 1) u0)
  (3 ≤ j) && (j < k) && (k + 2 ≤ 2 * j) && (k ≤ 300) &&
  (1 ≤ d) && (d ≤ 8) && (2 ≤ ap) && (2 * ap < M) &&
  (M % 2 == 1) && (Nat.gcd D M == 1) &&
  (uFin == 2) &&
  (Nat.gcd ((u2prev + M - 2) % M) M == 1) &&
  (Nat.gcd ((u5prev + M - 2) % M) M == 1)

private lemma prime_of_lucasCert {k j d ap : ℕ} (hc : lucasCertOk k j d ap = true) :
    (10 ^ (k + 1) - (1 + d * 10 ^ j)).Prime := by
  set M := 10 ^ (k + 1) - (1 + d * 10 ^ j)
  set R := 10 ^ (k + 1 - j) - d
  set D := ap * ap - 1
  set u0 := (lucasPair M (2 * ap) 600 R).1
  set u2prev := lucasIter M 5 j (lucasIter M 2 (j - 1) u0)
  set uFin := (lucasPair M u2prev 4 2).1
  set u5prev := lucasIter M 2 j (lucasIter M 5 (j - 1) u0)
  simp only [lucasCertOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj3, hjk⟩, h2j⟩, hk300⟩, hd1⟩, hd8⟩, hap2⟩, h2apM⟩, hModd⟩, hgcdD⟩,
    huFin⟩, hgcd2⟩, hgcd5⟩ := hc
  have hM2 : 2 ≤ M := by omega
  have h10j_ge : 1000 ≤ 10 ^ j := by
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) hj3
  have hM_lt_pow : M < 10 ^ (k + 1) := by
    have hpos : 0 < 1 + d * 10 ^ j := by omega
    have hpow : 10 ^ (k + 1) > 0 := Nat.pow_pos (by decide)
    exact Nat.sub_lt hpow hpos
  have hB2 : M < (10 ^ j - 1) ^ 2 := by
    set T := 10 ^ j
    have hT2 : 10 ^ (k + 2) ≤ T * T := by
      rw [show T * T = 10 ^ (2 * j) by rw [← pow_add, two_mul]]
      exact Nat.pow_le_pow_right (by decide) h2j
    have h10k2 : 10 ^ (k + 2) = 10 * 10 ^ (k + 1) := by rw [pow_succ, mul_comm]
    have hsq : (T - 1) ^ 2 + 2 * T = T * T + 1 := by
      have : T ≥ 1 := by omega
      zify [this]; ring
    nlinarith
  have hR_lt : R < 2 ^ 600 := by
    have hdiff : k + 1 - j ≤ 150 := by omega
    have hRle : R ≤ 10 ^ (k + 1 - j) := Nat.sub_le _ _
    have h10_150 : 10 ^ (k + 1 - j) ≤ 10 ^ 150 := Nat.pow_le_pow_right (by decide) hdiff
    have h10_16 : 10 ^ 150 < 16 ^ 150 := Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero 149)
    have h16 : 16 ^ 150 = 2 ^ 600 := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [h16] at h10_16
    exact lt_of_le_of_lt (le_trans hRle h10_150) h10_16
  apply prime_of_min_dvd hM2 hB2
  intro r hr hrM
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hrM
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hDne : (D : ZMod r) ≠ 0 := by
    intro h0
    have hrD : r ∣ D := (ZMod.natCast_eq_zero_iff D r).mp h0
    have hrd : r ∣ Nat.gcd D M := Nat.dvd_gcd hrD hrM
    rw [hgcdD] at hrd
    have := Nat.le_of_dvd (by decide) hrd
    omega
  let α : Q D r := ⟨(ap : ZMod r), 1⟩
  have hα_norm : α * Q.conj α = 1 := by
    apply Q.ext
    · simp only [α, Q.conj, Q.mul_re, Q.one_re, mul_neg, mul_one]
      have hDcast : (D : ZMod r) = (ap : ZMod r) * (ap : ZMod r) - 1 := by
        have h1 : 1 ≤ ap * ap := by nlinarith
        simp only [D, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
      rw [hDcast]; ring
    · simp only [α, Q.conj, Q.mul_im, Q.one_im, mul_neg, mul_one, one_mul]; ring
  have hα_tr : α + Q.conj α = ((2 * ap : ℕ) : Q D r) := by
    apply Q.ext
    · simp only [α, Q.conj, Q.add_re, Q.natCast_re]; push_cast; ring
    · simp only [α, Q.conj, Q.add_im, Q.natCast_im, add_neg_cancel]
  obtain ⟨hu0M, _, hu0_tr, _⟩ := lucasPair_spec hrM hM2 h2apM hα_norm hα_tr 600 R hR_lt
  set y : Q D r := α ^ R
  have hy_norm : y * Q.conj y = 1 := by
    rw [Q.conj_pow, ← mul_pow, hα_norm, one_pow]
  -- 2^(j-1) * 5^j
  obtain ⟨hu2aM, hu2a_tr⟩ :=
    lucasIter_spec hrM hM2 (by decide : 2 < 2 ^ 4) (j - 1) u0 y hu0M hy_norm hu0_tr
  have hy2a_norm : y ^ (2 ^ (j - 1)) * Q.conj (y ^ (2 ^ (j - 1))) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hy_norm, one_pow]
  obtain ⟨hu2pM, hu2p_tr⟩ :=
    lucasIter_spec hrM hM2 (by decide : 5 < 2 ^ 4) j _ (y ^ (2 ^ (j - 1))) hu2aM hy2a_norm hu2a_tr
  have hu2p_tr' : y ^ (2 ^ (j - 1) * 5 ^ j) + Q.conj (y ^ (2 ^ (j - 1) * 5 ^ j)) = (u2prev : Q D r) := by
    rw [pow_mul]; exact hu2p_tr
  have hy2p_norm : y ^ (2 ^ (j - 1) * 5 ^ j) * Q.conj (y ^ (2 ^ (j - 1) * 5 ^ j)) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hy_norm, one_pow]
  obtain ⟨_, _, huFin_tr, _⟩ :=
    lucasPair_spec hrM hM2 hu2pM hy2p_norm hu2p_tr' 4 2 (by decide : 2 < 2 ^ 4)
  -- Final trace = 2 => y^(2^j * 5^j) = 1
  have h2j_eq : 2 ^ (j - 1) * 5 ^ j * 2 = 2 ^ j * 5 ^ j := by
    have hpow : 2 ^ (j - 1) * 2 = 2 ^ j := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    calc 2 ^ (j - 1) * 5 ^ j * 2 = 2 ^ (j - 1) * 2 * 5 ^ j := by ring
      _ = 2 ^ j * 5 ^ j := by rw [hpow]
  have hy_fin : y ^ (2 ^ j * 5 ^ j) = 1 := by
    have htr2 : y ^ (2 ^ j * 5 ^ j) + Q.conj (y ^ (2 ^ j * 5 ^ j)) = 2 := by
      rw [← h2j_eq, pow_mul, huFin_tr, huFin]
      exact Nat.cast_ofNat
    have hn : y ^ (2 ^ j * 5 ^ j) * Q.conj (y ^ (2 ^ j * 5 ^ j)) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hy_norm, one_pow]
    exact Q.eq_one_of_trace_two hr2 hDne hn htr2
  -- y^(2^(j-1) * 5^j) ≠ 1
  have hy_ne2 : y ^ (2 ^ (j - 1) * 5 ^ j) ≠ 1 := by
    intro heq
    have htr : (u2prev : Q D r) = ((2 : ℕ) : Q D r) := by
      rw [← hu2p_tr', heq, Q.conj_one]
      apply Q.ext
      · simp only [Q.add_re, Q.one_re, Q.natCast_re]; norm_num
      · simp only [Q.add_im, Q.one_im, Q.natCast_im, add_zero]
    have hsub : (((u2prev + M - 2) % M : ℕ) : ZMod r) = 0 := by
      rw [mod_sub_cast hrM hM2]
      have hre : (u2prev : ZMod r) = ((2 : ℕ) : ZMod r) := by
        have := congrArg Q.re htr
        simpa only [Q.natCast_re] using this
      rw [hre, sub_self]
    have hrd : r ∣ Nat.gcd ((u2prev + M - 2) % M) M :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ r).mp hsub) hrM
    rw [hgcd2] at hrd
    have := Nat.le_of_dvd (by decide) hrd
    omega
  -- 2^j * 5^(j-1)
  obtain ⟨hu5aM, hu5a_tr⟩ :=
    lucasIter_spec hrM hM2 (by decide : 5 < 2 ^ 4) (j - 1) u0 y hu0M hy_norm hu0_tr
  have hy5a_norm : y ^ (5 ^ (j - 1)) * Q.conj (y ^ (5 ^ (j - 1))) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hy_norm, one_pow]
  obtain ⟨_, hu5p_tr⟩ :=
    lucasIter_spec hrM hM2 (by decide : 2 < 2 ^ 4) j _ (y ^ (5 ^ (j - 1))) hu5aM hy5a_norm hu5a_tr
  have hu5p_tr' : y ^ (2 ^ j * 5 ^ (j - 1)) + Q.conj (y ^ (2 ^ j * 5 ^ (j - 1))) = (u5prev : Q D r) := by
    rw [mul_comm, pow_mul]; exact hu5p_tr
  have hy_ne5 : y ^ (2 ^ j * 5 ^ (j - 1)) ≠ 1 := by
    intro heq
    have htr : (u5prev : Q D r) = ((2 : ℕ) : Q D r) := by
      rw [← hu5p_tr', heq, Q.conj_one]
      apply Q.ext
      · simp only [Q.add_re, Q.one_re, Q.natCast_re]; norm_num
      · simp only [Q.add_im, Q.one_im, Q.natCast_im, add_zero]
    have hsub : (((u5prev + M - 2) % M : ℕ) : ZMod r) = 0 := by
      rw [mod_sub_cast hrM hM2]
      have hre : (u5prev : ZMod r) = ((2 : ℕ) : ZMod r) := by
        have := congrArg Q.re htr
        simpa only [Q.natCast_re] using this
      rw [hre, sub_self]
    have hrd : r ∣ Nat.gcd ((u5prev + M - 2) % M) M :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ r).mp hsub) hrM
    rw [hgcd5] at hrd
    have := Nat.le_of_dvd (by decide) hrd
    omega
  -- Frobenius: α^(r - 1) = 1 ∨ α^(r + 1) = 1
  have hα_frob : α ^ (r - 1) = 1 ∨ α ^ (r + 1) = 1 := by
    rcases Q.frobenius hr2 hDne α with h1 | h2
    · left
      have hmul : α ^ (r - 1) * (α * Q.conj α) = α * Q.conj α := by
        rw [← mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega, h1]
      rwa [hα_norm, mul_one] at hmul
    · right
      rw [pow_succ, h2, mul_comm, hα_norm]
  have hy_frob : ∃ m : ℕ, 0 < m ∧ m ≤ r + 1 ∧ y ^ m = 1 := by
    rcases hα_frob with h1 | h2
    · refine ⟨r - 1, by omega, by omega, ?_⟩
      simp only [y]; rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
    · refine ⟨r + 1, by omega, le_rfl, ?_⟩
      simp only [y]; rw [← pow_mul, mul_comm, pow_mul, h2, one_pow]
  obtain ⟨m, hmpos, hmle, hym⟩ := hy_frob
  have h2dvd : 2 ^ j ∣ m := by
    apply prime_pow_dvd_of_pow_eq_one Nat.prime_two (by omega : 1 ≤ j) (y := y ^ (5 ^ j))
    · rw [← pow_mul, mul_comm]; exact hy_fin
    · rw [← pow_mul, mul_comm]; exact hy_ne2
    · rw [← pow_mul, mul_comm, pow_mul, hym, one_pow]
  have h5dvd : 5 ^ j ∣ m := by
    apply prime_pow_dvd_of_pow_eq_one (by norm_num : Nat.Prime 5) (by omega : 1 ≤ j) (y := y ^ (2 ^ j))
    · rw [← pow_mul]; exact hy_fin
    · rw [← pow_mul]; exact hy_ne5
    · rw [← pow_mul, mul_comm, pow_mul, hym, one_pow]
  have hcop : Nat.Coprime (2 ^ j) (5 ^ j) := (by decide : Nat.Coprime 2 5).pow j j
  have h10dvd : 10 ^ j ∣ m := by
    rw [show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; rfl]
    exact hcop.mul_dvd_of_dvd_of_dvd h2dvd h5dvd
  have h10le : 10 ^ j ≤ m := Nat.le_of_dvd hmpos h10dvd
  omega

/-! ### Certificate tables and kernel verification -/

private def smallFactors : List (ℕ × ℕ × ℕ) :=
[
  (3, 1, 3), (3, 7, 3), (4, 1, 179), (5, 7, 43), (6, 1, 3), (6, 7, 3),
  (7, 1, 7), (7, 7, 107), (8, 1, 31), (8, 7, 12497), (9, 1, 3), (9, 7, 3),
  (10, 1, 23), (10, 7, 181), (11, 1, 1229), (12, 1, 3), (12, 7, 3), (13, 1, 7),
  (13, 7, 47), (14, 1, 19), (14, 7, 17), (15, 1, 3), (15, 7, 3), (16, 7, 23),
  (17, 7, 61), (18, 1, 3), (18, 7, 3), (19, 1, 7), (20, 7, 29), (21, 1, 3),
  (21, 7, 3), (22, 7, 229), (23, 1, 31), (23, 7, 103), (24, 1, 3), (24, 7, 3),
  (25, 1, 7), (25, 7, 1117), (26, 1, 113), (26, 7, 43), (27, 1, 3), (27, 7, 3),
  (28, 1, 293), (29, 1, 17), (30, 1, 3), (30, 7, 3), (31, 1, 7), (32, 1, 19),
  (32, 7, 35851), (33, 1, 3), (33, 7, 3), (34, 1, 1627), (34, 7, 16427), (35, 1, 97),
  (35, 7, 401), (36, 1, 3), (36, 7, 3), (37, 1, 7), (38, 1, 31), (38, 7, 23),
  (39, 1, 3), (39, 7, 3), (40, 1, 659), (40, 7, 59), (41, 7, 39317), (42, 1, 3),
  (42, 7, 3), (43, 1, 7), (44, 1, 2273), (44, 7, 157), (45, 1, 3), (45, 7, 3),
  (46, 1, 4349), (46, 7, 17), (47, 7, 43), (48, 1, 3), (48, 7, 3), (49, 1, 7),
  (50, 1, 19), (51, 1, 3), (51, 7, 3), (52, 1, 29), (53, 1, 31), (54, 1, 3),
  (54, 7, 3), (55, 1, 7), (56, 7, 9613), (57, 1, 3), (57, 7, 3), (58, 1, 33053),
  (58, 7, 797), (59, 1, 257), (59, 7, 47), (60, 1, 3), (60, 7, 3), (61, 1, 7),
  (61, 7, 587), (62, 1, 4241), (62, 7, 17), (63, 1, 3), (63, 7, 3), (64, 7, 503),
  (65, 1, 463), (65, 7, 2657), (66, 1, 3), (66, 7, 3), (67, 1, 7), (68, 1, 19),
  (68, 7, 43), (69, 1, 3), (69, 7, 3), (70, 7, 7561), (71, 1, 139), (71, 7, 223),
  (72, 1, 3), (72, 7, 3), (73, 1, 7), (74, 1, 3947), (75, 1, 3), (75, 7, 3),
  (76, 1, 23), (76, 7, 29), (77, 1, 17), (77, 7, 61), (78, 1, 3), (78, 7, 3),
  (79, 1, 7), (80, 1, 29), (81, 1, 3), (81, 7, 3), (82, 7, 23), (83, 1, 31),
  (83, 7, 71), (84, 1, 3), (84, 7, 3), (85, 1, 7), (86, 1, 19), (86, 7, 67957),
  (87, 1, 3), (87, 7, 3), (89, 1, 59), (89, 7, 43), (90, 1, 3), (90, 7, 3),
  (91, 1, 7), (91, 7, 103), (93, 1, 3), (93, 7, 3), (94, 7, 17), (95, 1, 1931),
  (95, 7, 941), (96, 1, 3), (96, 7, 3), (97, 1, 7), (97, 7, 97), (98, 1, 23),
  (98, 7, 59), (99, 1, 3), (99, 7, 3), (100, 1, 2833), (100, 7, 823), (101, 7, 233),
  (102, 1, 3), (102, 7, 3), (103, 1, 7), (104, 1, 19), (104, 7, 23), (105, 1, 3),
  (105, 7, 3), (106, 7, 149), (107, 1, 1013), (107, 7, 2053), (108, 1, 3), (108, 7, 3),
  (109, 1, 7), (109, 7, 5087), (110, 1, 2851), (110, 7, 17), (111, 1, 3), (111, 7, 3),
  (112, 7, 439), (113, 1, 31), (113, 7, 107), (114, 1, 3), (114, 7, 3), (115, 1, 7),
  (116, 1, 5021), (117, 1, 3), (117, 7, 3), (118, 1, 149), (118, 7, 71), (119, 1, 131),
  (120, 1, 3), (120, 7, 3), (121, 1, 7), (121, 7, 193), (122, 1, 19), (122, 7, 157),
  (123, 1, 3), (123, 7, 3), (124, 7, 8951), (125, 1, 17), (125, 7, 103), (126, 1, 3),
  (126, 7, 3), (127, 1, 7), (127, 7, 347), (128, 1, 31), (128, 7, 4159), (129, 1, 3),
  (129, 7, 3), (130, 1, 25343), (130, 7, 2267), (131, 1, 97), (131, 7, 43), (132, 1, 3),
  (132, 7, 3), (133, 1, 7), (133, 7, 179), (134, 7, 109), (135, 1, 3), (135, 7, 3),
  (136, 1, 29), (136, 7, 2393), (137, 7, 61), (138, 1, 3), (138, 7, 3), (139, 1, 7),
  (140, 1, 19), (140, 7, 2851), (141, 1, 3), (141, 7, 3), (142, 1, 23), (142, 7, 17),
  (143, 1, 31), (144, 1, 3), (144, 7, 3), (145, 1, 7), (145, 7, 197), (146, 1, 29167),
  (146, 7, 21611), (147, 1, 3), (147, 7, 3), (148, 1, 337), (148, 7, 23), (149, 1, 43789),
  (150, 1, 3), (150, 7, 3), (151, 1, 7), (151, 7, 47), (152, 1, 62011), (152, 7, 43),
  (153, 1, 3), (153, 7, 3), (154, 1, 607), (154, 7, 739), (156, 1, 3), (156, 7, 3),
  (157, 1, 7), (157, 7, 389), (158, 1, 19), (158, 7, 17), (159, 1, 3), (159, 7, 3),
  (160, 7, 29), (162, 1, 3), (162, 7, 3), (163, 1, 7), (163, 7, 461), (164, 1, 23),
  (164, 7, 26713), (165, 1, 3), (165, 7, 3), (166, 1, 3637), (166, 7, 107), (167, 7, 547),
  (168, 1, 3), (168, 7, 3), (169, 1, 7), (169, 7, 379), (170, 1, 397), (170, 7, 23),
  (171, 1, 3), (171, 7, 3), (173, 1, 17), (173, 7, 43), (174, 1, 3), (174, 7, 3),
  (175, 1, 7), (175, 7, 433), (176, 1, 19), (176, 7, 409), (177, 1, 3), (177, 7, 3),
  (178, 1, 431), (179, 1, 401), (179, 7, 263), (180, 1, 3), (180, 7, 3), (181, 1, 7),
  (182, 1, 179), (183, 1, 3), (183, 7, 3), (184, 1, 4057), (185, 1, 773), (186, 1, 3),
  (186, 7, 3), (187, 1, 7), (188, 1, 31), (188, 7, 29), (189, 1, 3), (189, 7, 3),
  (190, 1, 3677), (190, 7, 17), (191, 1, 167), (191, 7, 1319), (192, 1, 3), (192, 7, 3),
  (193, 1, 7), (193, 7, 97), (194, 1, 19), (194, 7, 43), (195, 1, 3), (195, 7, 3),
  (196, 1, 6529), (197, 7, 47), (198, 1, 3), (198, 7, 3), (199, 1, 7), (199, 7, 4519),
  (200, 7, 157), (201, 1, 3), (201, 7, 3), (202, 1, 1783), (203, 1, 31), (204, 1, 3),
  (204, 7, 3), (205, 1, 7), (206, 7, 17), (207, 1, 3), (207, 7, 3), (208, 1, 23),
  (208, 7, 4523), (209, 1, 139), (209, 7, 9587), (210, 1, 3), (210, 7, 3), (211, 1, 7),
  (211, 7, 131), (212, 1, 19), (212, 7, 4421), (213, 1, 3), (213, 7, 3), (214, 1, 2521),
  (214, 7, 23), (215, 1, 227), (215, 7, 43), (216, 1, 3), (216, 7, 3), (217, 1, 7),
  (218, 1, 31), (218, 7, 1409), (219, 1, 3), (219, 7, 3), (220, 1, 29), (221, 1, 17),
  (221, 7, 499), (222, 1, 3), (222, 7, 3), (223, 1, 7), (223, 7, 71), (224, 1, 1759),
  (224, 7, 4357), (225, 1, 3), (225, 7, 3), (226, 1, 1163), (226, 7, 167), (227, 1, 97),
  (227, 7, 103), (228, 1, 3), (228, 7, 3), (229, 1, 7), (230, 1, 19), (230, 7, 113),
  (231, 1, 3), (231, 7, 3), (232, 1, 359), (232, 7, 37357), (233, 1, 31), (233, 7, 1193),
  (234, 1, 3), (234, 7, 3), (235, 1, 7), (235, 7, 401), (236, 7, 23), (237, 1, 3),
  (237, 7, 3), (238, 7, 17), (240, 1, 3), (240, 7, 3), (241, 1, 7), (241, 7, 3251),
  (242, 1, 26953), (242, 7, 109), (243, 1, 3), (243, 7, 3), (244, 1, 2243), (244, 7, 29),
  (245, 1, 389), (245, 7, 367), (246, 1, 3), (246, 7, 3), (247, 1, 7), (247, 7, 577),
  (248, 1, 19), (248, 7, 659), (249, 1, 3), (249, 7, 3), (250, 1, 113), (250, 7, 229),
  (251, 1, 7793), (252, 1, 3), (252, 7, 3), (253, 1, 7), (253, 7, 827), (254, 1, 24499),
  (254, 7, 17), (255, 1, 3), (255, 7, 3), (256, 1, 653), (256, 7, 9859), (257, 7, 43),
  (258, 1, 3), (258, 7, 3), (259, 1, 7), (260, 1, 487), (261, 1, 3), (261, 7, 3),
  (262, 1, 30557), (262, 7, 829), (263, 1, 31), (264, 1, 3), (264, 7, 3), (265, 1, 7),
  (266, 1, 19), (266, 7, 4517), (267, 1, 3), (267, 7, 3), (269, 1, 17), (269, 7, 1621),
  (270, 1, 3), (270, 7, 3), (271, 1, 7), (272, 7, 29), (273, 1, 3), (273, 7, 3),
  (274, 1, 23), (275, 7, 2153), (276, 1, 3), (276, 7, 3), (277, 1, 7), (277, 7, 32573),
  (278, 1, 31), (278, 7, 43), (279, 1, 3), (279, 7, 3), (280, 1, 1303), (280, 7, 23),
  (282, 1, 3), (282, 7, 3), (283, 1, 7), (284, 1, 19), (284, 7, 2837), (285, 1, 3),
  (285, 7, 3), (286, 1, 367), (286, 7, 17), (287, 1, 18713), (287, 7, 991), (288, 1, 3),
  (288, 7, 3), (289, 1, 7), (289, 7, 47), (290, 1, 10529), (290, 7, 6421), (291, 1, 3),
  (291, 7, 3), (292, 1, 2633), (293, 1, 31), (293, 7, 71), (294, 1, 3), (294, 7, 3),
  (295, 1, 7), (295, 7, 103), (296, 1, 23), (297, 1, 3), (297, 7, 3), (298, 7, 769),
  (299, 1, 1483), (299, 7, 43), (300, 1, 3), (300, 7, 3)
]

private def fermatCases : List (ℕ × ℕ) :=
[
  (11, 7), (16, 1), (17, 1), (22, 1), (29, 7), (31, 7), (37, 7), (43, 7),
  (49, 7), (50, 7), (52, 7), (53, 7), (55, 7), (56, 1), (64, 1), (67, 7),
  (70, 1), (74, 7), (79, 7), (80, 7), (82, 1), (85, 7), (88, 1), (88, 7),
  (92, 7), (94, 1), (101, 1), (103, 7), (106, 1), (112, 1), (115, 7), (116, 7),
  (119, 7), (124, 1), (134, 1), (137, 1), (139, 7), (143, 7), (149, 7), (155, 1),
  (155, 7), (160, 1), (161, 7), (167, 1), (172, 1), (172, 7), (178, 7), (181, 7),
  (182, 7), (184, 7), (185, 7), (187, 7), (196, 7), (197, 1), (200, 1), (202, 7),
  (205, 7), (206, 1), (217, 7), (229, 7), (236, 1), (238, 1), (239, 1), (239, 7),
  (251, 7), (257, 1), (259, 7), (260, 7), (263, 7), (265, 7), (268, 1), (268, 7),
  (271, 7), (272, 1), (275, 1), (281, 1), (281, 7), (283, 7), (296, 7), (298, 1)
]

private def lucasCases : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4, 7, 3, 1, 18), (5, 1, 4, 1, 28), (19, 7, 12, 5, 2), (20, 1, 11, 7, 10),
  (28, 7, 18, 7, 6), (41, 1, 27, 8, 2), (47, 1, 26, 1, 42), (73, 7, 42, 5, 2),
  (92, 1, 47, 7, 10), (161, 1, 84, 1, 16), (203, 7, 117, 1, 6), (220, 7, 117, 8, 2),
  (274, 7, 157, 7, 6), (292, 7, 201, 4, 6)
]

private def checkSmall : ℕ × ℕ × ℕ → Bool
  | (k, a, p) => 1 < p && p < 9 * 10 ^ min k 6 && repNumMod p k a == 0

private def checkFermat : ℕ × ℕ → Bool
  | (k, a) =>
    let n := repNum k a
    k ≤ 300 && (a == 1 || a == 7) && 2 < n && powMod 2 n 1205 (n - 1) != 1

private def checkLucas : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | (k, a, j, d, ap) =>
    lucasCertOk k j d ap && repNum k a < 10 ^ (k + 1) - (1 + d * 10 ^ j)

private def isCovered (k a : ℕ) : Bool :=
  (k == 2 && (a == 1 || a == 7)) ||
  smallFactors.any (fun e => e.1 == k && e.2.1 == a) ||
  fermatCases.any (fun e => e.1 == k && e.2 == a) ||
  lucasCases.any (fun e => e.1 == k && e.2.1 == a)

private lemma all_small_ok : smallFactors.all checkSmall = true := by
  decide +kernel

private lemma all_fermat_ok : fermatCases.all checkFermat = true := by
  decide +kernel

private lemma all_lucas_ok : lucasCases.all checkLucas = true := by
  decide +kernel

private lemma all_covered_ok :
    (List.range 301).all (fun k => k < 2 || (isCovered k 1 && isCovered k 7)) = true := by
  decide +kernel

private lemma repNum_sub_one_lt_pow2 {k a f : ℕ} (ha : a ≤ 9) (hf : 4 * (k + 1) ≤ f) :
    repNum k a - 1 < 2 ^ f := by
  have hsub : repNum k a - 1 ≤ repNum k a := Nat.sub_le _ _
  have h1 : repNum k a < 10 ^ (k + 1) := repNum_lt_pow k a ha
  have h2 : 10 ^ (k + 1) < (2 ^ 4) ^ (k + 1) :=
    Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero k)
  rw [← pow_mul] at h2
  have h3 : 2 ^ (4 * (k + 1)) ≤ 2 ^ f := Nat.pow_le_pow_right (Nat.succ_pos 1) hf
  exact lt_of_le_of_lt hsub (lt_of_lt_of_le (lt_trans h1 h2) h3)

end OeisA241206H1

open OeisA241206H1

theorem OMA.solution : OMA.R_oeis_a241206_R1_H1_R1_H2_R1.H1 := by
  intro k a hk300 hk2 ha hprime
  rw [ofDigits_rep] at hprime ⊢
  have hcov : isCovered k a = true := by
    have hrow := List.all_eq_true.mp all_covered_ok k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hrow
    have h17 : isCovered k 1 = true ∧ isCovered k 7 = true := by
      rcases hrow with hlt | hboth
      · omega
      · exact hboth
    rcases ha with rfl | rfl
    · exact h17.1
    · exact h17.2
  simp only [isCovered, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hcov
  rcases hcov with ((hk2eq | hsm) | hfm) | hlu
  · rcases hk2eq with ⟨rfl, ha17⟩
    refine ⟨0, 2, by decide, by decide, by decide, by norm_num, ?_⟩
    rcases ha17 with rfl | rfl <;> decide
  · exfalso
    rcases hsm with ⟨⟨k', a', p⟩, hmem, hk'eq, ha'eq⟩
    dsimp only at hk'eq ha'eq
    subst hk'eq; subst ha'eq
    have hok := List.all_eq_true.mp all_small_ok (k', a', p) hmem
    simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hp1, hpbound⟩, hmod⟩ := hok
    rw [repNumMod_eq] at hmod
    have hle : 9 * 10 ^ min k' 6 ≤ repNum k' a' := by
      calc 9 * 10 ^ min k' 6 ≤ 9 * 10 ^ k' :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
        _ ≤ repNum k' a' := nine_mul_pow_le_repNum k' a'
    have hdvd : p ∣ repNum k' a' := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hprime).mp hdvd with h1 | h2 <;> omega
  · exfalso
    rcases hfm with ⟨⟨k', a'⟩, hmem, hk'eq, ha'eq⟩
    dsimp only at hk'eq ha'eq
    subst hk'eq; subst ha'eq
    have hok := List.all_eq_true.mp all_fermat_ok (k', a') hmem
    simp only [checkFermat, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne] at hok
    obtain ⟨⟨⟨hk', ha'⟩, hn2⟩, hpm⟩ := hok
    have ha9 : a' ≤ 9 := by rcases ha' with rfl | rfl <;> omega
    rw [powMod_eq 2 (repNum k' a') 1205 (repNum k' a' - 1) (repNum_sub_one_lt_pow2 ha9 (by omega))] at hpm
    exact not_prime_of_fermat2 hn2 hpm hprime
  · rcases hlu with ⟨⟨k', a', j, d, ap⟩, hmem, hk'eq, ha'eq⟩
    dsimp only at hk'eq ha'eq
    subst hk'eq; subst ha'eq
    have hok := List.all_eq_true.mp all_lucas_ok (k', a', j, d, ap) hmem
    simp only [checkLucas, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hcert, hltM⟩ := hok
    have hcert' := hcert
    simp only [lucasCertOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hjk⟩, _⟩, _⟩, hd1⟩, hd8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcert'
    exact ⟨j, d, hjk, hd1, hd8, prime_of_lucasCert hcert, hltM⟩
