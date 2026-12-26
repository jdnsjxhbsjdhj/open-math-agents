import OMAReductions.R_mse_1416221_R1_H2_R2

/-!
# The non-squarefree case: only a double Wieferich prime can escape

The parent step asks, for a prime exponent q > 127 with M = 2^q - 1 not squarefree, for a
prime power p^h dividing M such that, with P = 3^(M+1) in ZMod (p^h), the product
(P - 9)(9 P - 1) is nonzero.

Take a prime p with p^2 dividing M, and let h be the exact exponent of p in M, so h is at
least 2. Then p is not 2, 3 or 5, since M is odd, M = 1 mod 3 and M is 1 or 2 mod 5 for
odd q. Put A = 3^(M+1) - 9 and B = 9 * 3^(M+1) - 1. Then B - 9 A = 80, so p divides at
most one of A and B, and p^h divides A B only if p^h divides A or p^h divides B. As 3 is
a unit modulo p^h, this says 3^(M-1) = 1 or 3^(M+3) = 1 modulo p^h. Euler gives
3^(p^(h-1) (p-1)) = 1, and p is prime to M - 1 and to M + 3 because p divides M, so
3^g = 1 modulo p^h for g = gcd(p-1, M-1) or g = gcd(p-1, M+3). In particular
3^(p-1) = 1 modulo p^2: p is a Wieferich prime to base 3.

Also 2 has order q modulo p, so 2 q divides p - 1, and then 2^(p-1) = 1 modulo p^h
because p^h divides 2^q - 1: p is a Wieferich prime to base 2 as well.

The two hypotheses exclude such a prime, one for each factor. They only concern primes
that are Wieferich primes to both bases 2 and 3, a condition no prime is known to meet
together with p^2 dividing a Mersenne number of prime exponent.
-/

namespace OMA.R_mse_1416221_R1_H2_R2_H2_R1

/-- For a prime p dividing a Mersenne number M of prime exponent above 127 exactly h ≥ 2
times, 3 does not have order dividing gcd(p - 1, M - 1) modulo p^h. -/
def H1 : Prop := ∀ exponent prime height : ℕ, 127 < exponent → exponent.Prime → prime.Prime →
  2 ≤ height → prime ^ height ∣ mersenne exponent → ¬ prime ^ (height + 1) ∣ mersenne exponent →
  2 * exponent ∣ prime - 1 → 2 ^ (prime - 1) ≡ 1 [MOD prime ^ height] →
  3 ^ Nat.gcd (prime - 1) (mersenne exponent - 1) ≡ 1 [MOD prime ^ height] → False

/-- The same with gcd(p - 1, M + 3), the second factor. -/
def H2 : Prop := ∀ exponent prime height : ℕ, 127 < exponent → exponent.Prime → prime.Prime →
  2 ≤ height → prime ^ height ∣ mersenne exponent → ¬ prime ^ (height + 1) ∣ mersenne exponent →
  2 * exponent ∣ prime - 1 → 2 ^ (prime - 1) ≡ 1 [MOD prime ^ height] →
  3 ^ Nat.gcd (prime - 1) (mersenne exponent + 3) ≡ 1 [MOD prime ^ height] → False

theorem prime_dvd_eighty {p : ℕ} (hp : p.Prime) (h : p ∣ 80) : p = 2 ∨ p = 5 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h5
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)

theorem modEq_of_zmod_pow_eq_one {n g : ℕ} (b : ℕ) (h : (b : ZMod n) ^ g = 1) :
    b ^ g ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact h

/-- Euler's theorem modulo p^e and the gcd of exponents. -/
theorem gcd_power_one {p N e : ℕ} (hp : p.Prime) (he : 0 < e) (h3 : p ≠ 3) (hN : Nat.Coprime p N)
    (h : (3 : ZMod (p ^ e)) ^ N = 1) : 3 ^ Nat.gcd (p - 1) N ≡ 1 [MOD p ^ e] := by
  have cop3 : Nat.Coprime 3 (p ^ e) :=
    ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm h3)).pow_right e
  have euler : (3 : ZMod (p ^ e)) ^ (p ^ (e - 1) * (p - 1)) = 1 := by
    have eu := Nat.ModEq.pow_totient cop3
    rw [Nat.totient_prime_pow hp he] at eu
    rw [← ZMod.natCast_eq_natCast_iff] at eu
    push_cast at eu
    exact eu
  have g := (pow_gcd_eq_one (a := (3 : ZMod (p ^ e)))).mpr ⟨euler, h⟩
  rw [Nat.Coprime.gcd_mul_left_cancel (p - 1) (hN.pow_left (e - 1))] at g
  exact modEq_of_zmod_pow_eq_one 3 (by exact_mod_cast g)

/-- The arithmetic core: a vanishing product modulo p^e forces a small order of 3. -/
theorem core {M p e : ℕ} (hp : p.Prime) (he : 0 < e) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (hdvd : p ∣ M)
    (hM : 1 ≤ M)
    (hzero : ((3 : ZMod (p ^ e)) ^ (M + 1) - 9) * (9 * (3 : ZMod (p ^ e)) ^ (M + 1) - 1) = 0) :
    3 ^ Nat.gcd (p - 1) (M - 1) ≡ 1 [MOD p ^ e] ∨ 3 ^ Nat.gcd (p - 1) (M + 3) ≡ 1 [MOD p ^ e] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set A : ℤ := 3 ^ (M + 1) - 9 with hA
  set B : ℤ := 9 * 3 ^ (M + 1) - 1 with hB
  have hint : ((p : ℤ) ^ e) ∣ A * B := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A * B) (p ^ e)).mp (by
      rw [hA, hB]; push_cast; exact hzero)
    exact_mod_cast this
  have notboth : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := by
    rintro ⟨da, db⟩
    have d80 : (p : ℤ) ∣ 80 := by
      have := Dvd.dvd.sub db (Dvd.dvd.mul_left da 9)
      rw [show B - 9 * A = 80 by rw [hA, hB]; ring] at this
      exact this
    have : p ∣ 80 := by exact_mod_cast d80
    rcases prime_dvd_eighty hp this with h | h
    · exact h2 h
    · exact h5 h
  have unit3 : IsUnit (3 : ZMod (p ^ e)) := by
    have cop3 : Nat.Coprime 3 (p ^ e) :=
      ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm h3)).pow_right e
    simpa using (ZMod.isUnit_iff_coprime 3 (p ^ e)).mpr cop3
  by_cases da : (p : ℤ) ∣ A
  · have ndb : ¬ (p : ℤ) ∣ B := fun db => notboth ⟨da, db⟩
    have cop : IsCoprime ((p : ℤ) ^ e) B :=
      ((Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr ndb).pow_left
    have hA2 : ((p : ℤ) ^ e) ∣ A := cop.dvd_of_dvd_mul_right hint
    have zA : ((A : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd A (p ^ e)).mpr (by exact_mod_cast hA2)
    rw [hA] at zA
    push_cast at zA
    left
    have hcop : Nat.Coprime p (M - 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have : p ∣ M - (M - 1) := Nat.dvd_sub hdvd h
      rw [show M - (M - 1) = 1 by omega] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    apply gcd_power_one hp he h3 hcop
    have e : (3 : ZMod (p ^ e)) ^ (M - 1) * 3 ^ 2 = 1 * 3 ^ 2 := by
      rw [← pow_add, show M - 1 + 2 = M + 1 by omega, one_mul]
      linear_combination zA
    exact (unit3.pow 2).mul_right_cancel e
  · have cop : IsCoprime ((p : ℤ) ^ e) A :=
      ((Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr da).pow_left
    have hB2 : ((p : ℤ) ^ e) ∣ B := cop.dvd_of_dvd_mul_left hint
    have zB : ((B : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd B (p ^ e)).mpr (by exact_mod_cast hB2)
    rw [hB] at zB
    push_cast at zB
    right
    have hcop : Nat.Coprime p (M + 3) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have : p ∣ M + 3 - M := Nat.dvd_sub h hdvd
      rw [show M + 3 - M = 3 by omega] at this
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
    apply gcd_power_one hp he h3 hcop
    rw [pow_add]
    linear_combination zB

/-- 5 does not divide 2^q - 1 for odd q. -/
theorem five_not_dvd {q : ℕ} (hq : Odd q) : ¬ 5 ∣ mersenne q := by
  obtain ⟨k, rfl⟩ := hq
  intro h
  have h1 : ((2 ^ (2 * k + 1) : ℕ) : ZMod 5) = 1 := by
    have e : ((mersenne (2 * k + 1) : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    unfold mersenne at e
    rw [Nat.cast_sub (Nat.one_le_two_pow), sub_eq_zero] at e
    simpa using e
  push_cast at h1
  rw [pow_succ, pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide] at h1
  rcases neg_one_pow_eq_or (ZMod 5) k with e | e <;> rw [e] at h1 <;> revert h1 <;> decide

/-- Arithmetic of a prime whose square divides a Mersenne number of odd prime exponent. -/
theorem order_facts {q p e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : p.Prime) (he : e ≠ 0)
    (hsq : p ^ e ∣ mersenne q) : 2 * q ∣ p - 1 ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ e] := by
  have hpM : p ∣ mersenne q := (dvd_pow_self p he).trans hsq
  have hodd : Odd (mersenne q) := mersenne_odd.mpr hq.ne_zero
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpM)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have two_pow : (2 : ZMod p) ^ q = 1 := by
    have e : ((mersenne q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpM
    unfold mersenne at e
    rw [Nat.cast_sub (Nat.one_le_two_pow), sub_eq_zero] at e
    simpa using e
  have two_ne : (2 : ZMod p) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff] at this
    have hd := (Nat.modEq_iff_dvd' (by norm_num)).mp this.symm
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using hd))
  have hord : orderOf (2 : ZMod p) = q := orderOf_eq_prime two_pow two_ne
  have two_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at two_pow
    exact zero_ne_one two_pow
  have hqp : q ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one two_ne0
  have h2p : 2 ∣ p - 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).mp he) hp2
    · obtain ⟨t, ht⟩ := ho
      exact ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  refine ⟨hcop.mul_dvd_of_dvd_of_dvd h2p hqp, ?_⟩
  obtain ⟨t, ht⟩ := hqp
  have base : 2 ^ q ≡ 1 [MOD p ^ e] := by
    have := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr hsq
    exact this.symm
  rw [ht, pow_mul]
  simpa using base.pow t

theorem main : H1 → H2 → OMA.R_mse_1416221_R1_H2_R2.H2 := by
  intro first second exponent large prime notFree
  have odd : Odd exponent := prime.odd_of_ne_two (by omega)
  have ⟨p, hp, hsq⟩ : ∃ p, p.Prime ∧ p * p ∣ mersenne exponent := by
    by_contra none
    refine notFree (Nat.squarefree_iff_prime_squarefree.mpr fun x hx hxx => none ⟨x, hx, hxx⟩)
  rw [← sq] at hsq
  have hpM : p ∣ mersenne exponent := (dvd_pow_self p two_ne_zero).trans hsq
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (mersenne_odd.mpr prime.ne_zero)) (even_iff_two_dvd.mpr hpM)
  have hp3 : p ≠ 3 := by
    rintro rfl
    have three : Nat.Coprime 3 (mersenne exponent) :=
      (OMA.R_mse_1416221_R1_H2_R2.seed_coprime odd).coprime_dvd_left (by decide : 3 ∣ 9)
    exact Nat.prime_three.coprime_iff_not_dvd.mp three hpM
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact five_not_dvd odd hpM
  have hM : 1 ≤ mersenne exponent := mersenne_pos.mpr prime.pos
  set e := (mersenne exponent).factorization p with he_def
  have hpe : p ^ e ∣ mersenne exponent := Nat.ordProj_dvd _ _
  have hnot : ¬ p ^ (e + 1) ∣ mersenne exponent := Nat.pow_succ_factorization_not_dvd (by omega) hp
  have he2 : 2 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp hsq
  obtain ⟨hdiv, wief⟩ := order_facts prime (by omega) hp (by omega) hpe
  refine ⟨p, e, hp, by omega, hpe, ?_⟩
  intro power hzero
  rcases core hp (by omega) hp2 hp3 hp5 hpM hM hzero with h | h
  · exact first exponent p e large prime hp he2 hpe hnot hdiv wief h
  · exact second exponent p e large prime hp he2 hpe hnot hdiv wief h

end OMA.R_mse_1416221_R1_H2_R2_H2_R1
