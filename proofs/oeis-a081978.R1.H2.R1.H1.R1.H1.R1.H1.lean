import OMAReductions.R_oeis_a081978_R1_H2_R1_H1_R1_H1_R1

/-!
Proof of `oeis-a081978.R1.H2.R1.H1.R1.H1.R1.H1`: for every prime `j` with `22 < j ≤ 322`
not of the form `2^k + 1`, there exist primes `p` and `q` such that `2 * p ^ (j - 1) = q + 1`.

There are 57 such primes `j` (all primes in `[23, 322]` except the Fermat prime `257 = 2^8 + 1`).
For each `j`, we exhibit a prime `p ≤ 9137` and Pell parameter `a ≤ 42` (`D = a^2 - 1`)
certifying the primality of `q = 2 * p^(j - 1) - 1` via a uniform `(N + 1)` Lucas certificate
in the quadratic ring `Q D r = ZMod r[√D]`:
1. `α = a + √D` satisfies `α * conj α = 1`, so `β = α^2` has norm 1 and trace `4*a^2 - 2`.
2. Iterating the binary Lucas ladder `lucasPair` for exponent `p` (`j - 2` steps to `uPrev`,
   then one final step to `uFin`) verifies `uFin = 2` and `Nat.gcd ((uPrev + q - 2) % q) q = 1`
   in `decide +kernel`.
3. For every prime `r ∣ q`, since `Q D r` has no nonzero nilpotents (`r ≠ 2`, `r ∤ D`),
   `α^(2 * p^(j - 1)) = 1` and `α^(2 * p^(j - 2)) ≠ 1`. The Frobenius endomorphism `u ↦ u^r`
   forces `α^(r - 1) = 1 ∨ α^(r + 1) = 1`, hence `p^(j - 1) ∣ (r ± 1)` and
   `r ≥ p^(j - 1) - 1 > √q`, proving `q.Prime`.
-/

namespace OeisA081978H1

/-! ### Small prime checker up to 15128 -/

private def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > n then false
    else if n % d = 0 then true
    else hasDivFrom n fuel (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else !hasDivFrom n 60 3

private lemma hasDivFrom_true {n : ℕ} :
    ∀ fuel d, 2 ≤ d → hasDivFrom n fuel d = true →
      ∃ k, 2 ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [hasDivFrom] at h
  | succ fuel ih =>
    intro d hd h
    unfold hasDivFrom at h
    by_cases hgt : d * d > n
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d = 0
      · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
      · simp only [hdvd, ↓reduceIte] at h
        exact ih (d + 2) (by omega) h

private lemma hasDivFrom_false {n : ℕ} :
    ∀ fuel d, d % 2 = 1 → hasDivFrom n fuel d = false →
      ∀ k, k % 2 = 1 → d ≤ k → k < d + 2 * fuel → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ k _ _ _ _; omega
  | succ fuel ih =>
    intro d hd h k hk hdk hklt hksq
    unfold hasDivFrom at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d = 0
      · simp [hdvd] at h
      · simp only [hdvd, ↓reduceIte] at h
        by_cases heq : k = d
        · subst heq
          intro hdvd'
          exact hdvd (Nat.mod_eq_zero_of_dvd hdvd')
        · exact ih (d + 2) (by omega) h k hk (by omega) (by omega) hksq

private lemma isPrimeSmall_of_prime {n : ℕ} (hp : n.Prime) : isPrimeSmall n = true := by
  unfold isPrimeSmall
  have hge2 : 2 ≤ n := hp.two_le
  simp only [show ¬ n < 2 by omega, ↓reduceIte]
  by_cases h2 : n = 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have hodd : n % 2 ≠ 0 := by
      rcases hp.eq_two_or_odd with rfl | ho
      · exact absurd rfl h2
      · omega
    simp only [hodd, ↓reduceIte, Bool.not_eq_true']
    cases h : hasDivFrom n 60 3 with
    | false => rfl
    | true =>
      obtain ⟨k, hk2, hksq, hkdvd⟩ := hasDivFrom_true 60 3 (by decide) h
      rcases (Nat.dvd_prime hp).mp hkdvd with rfl | rfl
      · omega
      · nlinarith

private lemma prime_of_isPrimeSmall {n : ℕ} (hn : n < 15129) (h : isPrimeSmall n = true) :
    n.Prime := by
  unfold isPrimeSmall at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  simp only [hlt2, ↓reduceIte] at h
  by_cases h2 : n = 2
  · subst h2; exact Nat.prime_two
  simp only [h2, ↓reduceIte] at h
  by_cases hev : n % 2 = 0
  · simp [hev] at h
  simp only [hev, ↓reduceIte, Bool.not_eq_true'] at h
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hodd : n.minFac % 2 = 1 := by
    rcases hp.eq_two_or_odd with hmf2 | ho
    · rw [hmf2] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hev
    · exact ho
  have hlt123 : n.minFac < 123 := by
    by_contra hge
    have h1 : 123 ≤ n.minFac := by omega
    have h2' : 123 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  exact hasDivFrom_false 60 3 (by decide) h n.minFac hodd (by have := hp.two_le; omega)
    (by omega) (by rw [← sq]; exact hsq) hdvd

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

/-! ### Binary Lucas ladder and invariant -/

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
  | k + 1, u => lucasIter q p k (lucasPair q u 14 p).1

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

private lemma natCast_sub_eq {D r m c : ℕ} {q : ℕ} (hrq : r ∣ q) (hcq : c ≤ q) :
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
    simp only [lucasPair, pow_zero, Q.conj_one, Nat.mod_lt _ (by omega : 0 < q),
      true_and]
    exact ⟨h11, by rw [Nat.mod_eq_of_lt hPq]; simpa using htr⟩
  | succ fuel ih =>
    intro n hn
    unfold lucasPair
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, pow_zero, Q.conj_one,
        Nat.mod_lt _ (by omega : 0 < q), true_and]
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

private lemma lucasIter_spec {D r q p : ℕ} (hrq : r ∣ q) (hq2 : 2 ≤ q) (hp14 : p < 2 ^ 14) :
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
    obtain ⟨hu1q, _, hu1, _⟩ := lucasPair_spec hrq hq2 hu hnorm htr 14 p hp14
    have hnorm1 : x ^ p * Q.conj (x ^ p) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
    obtain ⟨hfinq, hfin⟩ := ih (lucasPair q u 14 p).1 (x ^ p) hu1q hnorm1 hu1
    refine ⟨hfinq, ?_⟩
    rw [show p ^ (t + 1) = p * p ^ t by rw [pow_succ, mul_comm], pow_mul]
    exact hfin

/-! ### Order divisibility and `(N + 1)` primality certificate -/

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
    (h1 : y ^ (2 * p ^ e) = 1) (hne : y ^ (2 * p ^ (e - 1)) ≠ 1) (hm : y ^ m = 1) :
    p ^ e ∣ m := by
  set d := Nat.gcd m (2 * p ^ e)
  have hd_one : y ^ d = 1 := pow_gcd_eq_one hm h1
  have hd_dvd : d ∣ 2 * p ^ e := Nat.gcd_dvd_right _ _
  have hpe_dvd_d : p ^ e ∣ d := by
    by_contra hnd
    have hd_small : d ∣ 2 * p ^ (e - 1) := by
      obtain ⟨a, b, ha, hb, hdeq⟩ := Nat.dvd_mul.mp hd_dvd
      obtain ⟨k, hkle, hbeq⟩ := (Nat.dvd_prime_pow hp).mp hb
      have hke : k ≤ e - 1 := by
        by_contra hgt
        have hke' : k = e := by omega
        exact hnd ⟨a, by rw [← hdeq, hbeq, hke', mul_comm]⟩
      rw [← hdeq, hbeq]
      exact mul_dvd_mul ha (Nat.pow_dvd_pow p hke)
    obtain ⟨c, hc⟩ := hd_small
    have hbad : y ^ (2 * p ^ (e - 1)) = 1 := by rw [hc, pow_mul, hd_one, one_pow]
    exact hne hbad
  exact hpe_dvd_d.trans (Nat.gcd_dvd_left _ _)

private lemma sq_gt_two_mul {T : ℕ} (hT : 5 ≤ T) : 2 * T - 1 < (T - 1) ^ 2 := by
  zify [show 1 ≤ T by omega, show 1 ≤ 2 * T by omega]
  nlinarith

private lemma prime_of_min_dvd {n B : ℕ} (hn : 2 ≤ n) (hsqB : n < B ^ 2)
    (hge : ∀ r, r.Prime → r ∣ n → B ≤ r) : n.Prime := by
  by_contra hnp
  have hr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hr_ge : B ≤ n.minFac := hge _ hr (Nat.minFac_dvd n)
  have hle2 : B ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hr_ge 2
  omega

private def checkEntry (e : ℕ × ℕ × ℕ) : Bool :=
  let j := e.1
  let p := e.2.1
  let a := e.2.2
  decide (23 ≤ j) && decide (j ≤ 322) &&
  decide (p < 15129) && isPrimeSmall p &&
  decide (2 ≤ a) &&
  (let q := 2 * p ^ (j - 1) - 1
   let D := a * a - 1
   decide (2 * a < q) &&
   (Nat.gcd D q == 1) &&
   (let u0 := (4 * a * a + q - 2) % q
    let uPrev := lucasIter q p (j - 2) u0
    let uFin := (lucasPair q uPrev 14 p).1
    (uFin == 2) && (Nat.gcd ((uPrev + q - 2) % q) q == 1)))

private lemma entry_ok {e : ℕ × ℕ × ℕ} (hc : checkEntry e = true) :
    e.2.1.Prime ∧ (2 * e.2.1 ^ (e.1 - 1) - 1).Prime := by
  rcases e with ⟨j, p, a⟩
  dsimp only
  unfold checkEntry at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hjlo, _⟩, hp_lt⟩, hp_sm⟩, ha2⟩, ⟨h2aq, hgcdD⟩, hfin, hgcdPrev⟩ := hc
  have hp : p.Prime := prime_of_isPrimeSmall hp_lt hp_sm
  refine ⟨hp, ?_⟩
  set T : ℕ := p ^ (j - 1)
  have hT_ge : 5 ≤ T := by
    have h1 : 2 ^ 22 ≤ p ^ (j - 1) :=
      le_trans (Nat.pow_le_pow_left hp.two_le 22)
        (Nat.pow_le_pow_right hp.pos (by omega : 22 ≤ j - 1))
    exact (by norm_num : 5 ≤ 2 ^ 22).trans h1
  set q : ℕ := 2 * T - 1
  set D : ℕ := a * a - 1
  have hq_ge2 : 2 ≤ q := by omega
  have hq_odd : q % 2 = 1 := by omega
  apply prime_of_min_dvd hq_ge2 (sq_gt_two_mul hT_ge)
  intro r hr hrq
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrq
    omega
  have hDne : (D : ZMod r) ≠ 0 := by
    intro h0
    have hdvdD : r ∣ D := (ZMod.natCast_eq_zero_iff D r).mp h0
    have hdvd1 : r ∣ 1 := hgcdD ▸ Nat.dvd_gcd hdvdD hrq
    have := Nat.le_of_dvd (by decide) hdvd1
    have := hr.two_le
    omega
  let α : Q D r := ⟨(a : ZMod r), 1⟩
  have ha_pell : a * a = D + 1 := by
    have : 4 ≤ a * a := Nat.mul_le_mul ha2 ha2
    omega
  have hnorm_a : α * Q.conj α = 1 := by
    apply Q.ext
    · simp only [α, Q.conj, Q.mul_re, Q.one_re, mul_one, mul_neg]
      have hcast : ((a * a : ℕ) : ZMod r) = ((D + 1 : ℕ) : ZMod r) :=
        congrArg Nat.cast ha_pell
      push_cast at hcast
      linear_combination hcast
    · simp [α, Q.conj]
  have htr_a : α + Q.conj α = ((2 * a : ℕ) : Q D r) := by
    apply Q.ext
    · simp only [α, Q.conj, Q.add_re, Q.natCast_re]
      push_cast; ring
    · simp only [α, Q.conj, Q.add_im, Q.natCast_im, add_neg_cancel]
  set u0 : ℕ := (4 * a * a + q - 2) % q
  have hu0q : u0 < q := Nat.mod_lt _ (by omega)
  have hnorm_b : α ^ 2 * Q.conj (α ^ 2) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm_a, one_pow]
  have htr_b : α ^ 2 + Q.conj (α ^ 2) = (u0 : Q D r) := by
    have h1 := trace_two_mul hnorm_a 1
    simp only [mul_one, pow_one] at h1
    rw [h1, htr_a, natCast_sub_eq hrq hq_ge2]
    have hsq : ((2 * a : ℕ) : Q D r) ^ 2 = ((4 * a * a : ℕ) : Q D r) := by
      apply Q.ext
      · simp only [sq, Q.mul_re, Q.natCast_re, Q.natCast_im, mul_zero, add_zero]
        push_cast; ring
      · simp only [sq, Q.mul_im, Q.natCast_re, Q.natCast_im, mul_zero, zero_mul, add_zero]
    rw [hsq]
    simp
  have hp14 : p < 2 ^ 14 := by omega
  obtain ⟨huPq, huP⟩ := lucasIter_spec hrq hq_ge2 hp14 (j - 2) u0 (α ^ 2) hu0q hnorm_b htr_b
  set uPrev := lucasIter q p (j - 2) u0
  have hpowPrev : (α ^ 2) ^ (p ^ (j - 2)) = α ^ (2 * p ^ (j - 2)) := by rw [← pow_mul]
  rw [hpowPrev] at huP
  have hnePrev : α ^ (2 * p ^ (j - 2)) ≠ 1 := by
    intro h1
    rw [h1, Q.conj_one] at huP
    have hre : (uPrev : ZMod r) = 2 := by
      have hre1 := congrArg Q.re huP.symm
      simp only [Q.natCast_re, Q.add_re, Q.one_re] at hre1
      linear_combination hre1
    have hmod0 : (((uPrev + q - 2) % q : ℕ) : ZMod r) = 0 := by
      rw [mod_sub_cast hrq hq_ge2, hre]
      norm_num
    have hdvdM : r ∣ (uPrev + q - 2) % q := (ZMod.natCast_eq_zero_iff _ r).mp hmod0
    have hdvd1 : r ∣ 1 := hgcdPrev ▸ Nat.dvd_gcd hdvdM hrq
    have := Nat.le_of_dvd (by decide) hdvd1
    have := hr.two_le
    omega
  have hnormPrev : α ^ (2 * p ^ (j - 2)) * Q.conj (α ^ (2 * p ^ (j - 2))) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm_a, one_pow]
  obtain ⟨_, _, huF, _⟩ := lucasPair_spec hrq hq_ge2 huPq hnormPrev huP 14 p hp14
  have hpowFin : (α ^ (2 * p ^ (j - 2))) ^ p = α ^ (2 * p ^ (j - 1)) := by
    rw [← pow_mul, mul_assoc, ← pow_succ, show j - 2 + 1 = j - 1 by omega]
  rw [hpowFin, hfin] at huF
  have hnormFin : α ^ (2 * p ^ (j - 1)) * Q.conj (α ^ (2 * p ^ (j - 1))) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm_a, one_pow]
  have h2eq : ((2 : ℕ) : Q D r) = 2 := by apply Q.ext <;> simp
  rw [h2eq] at huF
  have hFinOne : α ^ (2 * p ^ (j - 1)) = 1 := Q.eq_one_of_trace_two hr2 hDne hnormFin huF
  have hnePrev' : α ^ (2 * p ^ (j - 1 - 1)) ≠ 1 := by
    rwa [show j - 1 - 1 = j - 2 by omega]
  rcases Q.frobenius hr2 hDne α with hfp | hfp
  · have hrm1 : α ^ (r - 1) = 1 := by
      have hpos : 1 ≤ r := hr.one_le
      calc
        α ^ (r - 1) = α ^ (r - 1) * (α * Q.conj α) := by rw [hnorm_a, mul_one]
        _ = (α ^ (r - 1) * α) * Q.conj α := by ring
        _ = α ^ r * Q.conj α := by rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = α * Q.conj α := by rw [hfp]
        _ = 1 := hnorm_a
    have hdvd : T ∣ r - 1 :=
      prime_pow_dvd_of_pow_eq_one hp (by omega) hFinOne hnePrev' hrm1
    have hle := Nat.le_of_dvd (by have := hr.two_le; omega) hdvd
    omega
  · have hrp1 : α ^ (r + 1) = 1 := by
      rw [pow_succ, hfp, mul_comm, hnorm_a]
    have hdvd : T ∣ r + 1 :=
      prime_pow_dvd_of_pow_eq_one hp (by omega) hFinOne hnePrev' hrp1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ### Certified witness table for all 57 non-Fermat primes `22 < j ≤ 322` -/

private def chunk0 : List (ℕ × ℕ × ℕ) :=
  [(23, 79, 6), (29, 1427, 12), (31, 2, 2), (37, 7, 6), (41, 139, 16), (43, 23, 6), (47, 7, 4), (53, 71, 18), (59, 463, 4), (61, 2, 2), (67, 281, 18), (71, 281, 16), (73, 59, 22), (79, 1399, 16), (83, 61, 6), (89, 2, 2)]

private lemma chunk0_ok : chunk0.all checkEntry = true := by decide +kernel

private def chunk1 : List (ℕ × ℕ × ℕ) :=
  [(97, 5, 18), (101, 421, 18), (103, 457, 4), (107, 2, 2), (109, 43, 16), (113, 349, 10), (127, 2, 2), (131, 911, 16), (137, 29, 10), (139, 19, 16), (149, 1049, 10), (151, 2267, 4), (157, 61, 20), (163, 19, 10)]

private lemma chunk1_ok : chunk1.all checkEntry = true := by decide +kernel

private def chunk2 : List (ℕ × ℕ × ℕ) :=
  [(167, 491, 10), (173, 1153, 6), (179, 5, 6), (181, 53, 16), (191, 1493, 4), (193, 331, 22), (197, 859, 6), (199, 521, 10), (211, 41, 16), (223, 3, 5)]

private lemma chunk2_ok : chunk2.all checkEntry = true := by decide +kernel

private def chunk3 : List (ℕ × ℕ × ℕ) :=
  [(227, 1583, 4), (229, 193, 10), (233, 2371, 6), (239, 1021, 12), (241, 269, 18), (251, 2221, 6), (263, 6257, 4)]

private lemma chunk3_ok : chunk3.all checkEntry = true := by decide +kernel

private def chunk4 : List (ℕ × ℕ × ℕ) :=
  [(269, 4451, 10), (271, 1549, 28), (277, 859, 16), (281, 1777, 42), (283, 9067, 4)]

private lemma chunk4_ok : chunk4.all checkEntry = true := by decide +kernel

private def chunk5 : List (ℕ × ℕ × ℕ) :=
  [(293, 2729, 16), (307, 1657, 4), (311, 677, 4), (313, 139, 16), (317, 9137, 6)]

private lemma chunk5_ok : chunk5.all checkEntry = true := by decide +kernel

private def allEntries : List (ℕ × ℕ × ℕ) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5

private lemma allEntries_ok : ∀ e ∈ allEntries, checkEntry e = true := by
  intro e he
  simp only [allEntries, List.mem_append] at he
  rcases he with ((((h | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp chunk0_ok e h
  · exact List.all_eq_true.mp chunk1_ok e h
  · exact List.all_eq_true.mp chunk2_ok e h
  · exact List.all_eq_true.mp chunk3_ok e h
  · exact List.all_eq_true.mp chunk4_ok e h
  · exact List.all_eq_true.mp chunk5_ok e h

private lemma cover_ok :
    (List.range' 23 300).all (fun j =>
      !isPrimeSmall j || decide (j = 257) || allEntries.any (fun e => e.1 == j)) = true := by
  decide +kernel

theorem solution : OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro j hjlo hjhi hjp hnf
  have hmem : j ∈ List.range' 23 300 := List.mem_range'.mpr ⟨j - 23, by omega, by omega⟩
  have hcov := List.all_eq_true.mp cover_ok j hmem
  have hsm : isPrimeSmall j = true := isPrimeSmall_of_prime hjp
  have hne257 : j ≠ 257 := by
    rintro rfl
    exact hnf ⟨8, by decide⟩
  simp only [hsm, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    hne257, false_or] at hcov
  obtain ⟨e, hemem, heq⟩ := List.any_eq_true.mp hcov
  have he1 : e.1 = j := beq_iff_eq.mp heq
  obtain ⟨hp, hq⟩ := entry_ok (allEntries_ok e hemem)
  rw [he1] at hq
  refine ⟨e.2.1, 2 * e.2.1 ^ (j - 1) - 1, hp, hq, Or.inl ?_⟩
  have hpos : 1 ≤ 2 * e.2.1 ^ (j - 1) := by
    have : 1 ≤ e.2.1 ^ (j - 1) := Nat.one_le_pow _ _ hp.pos
    omega
  omega

end OeisA081978H1

theorem OMA.solution : OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OeisA081978H1.solution
