import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# The cubic summand with a power-of-two output

The cube-root certificate excludes all heights below 48. At larger heights,
the output is a square or twice a square and exceeds the square of the radical.
The output exponent is a multiple of three if the other base is divisible by three
or by a prime at which two is a noncube.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

open UniqueFactorizationMonoid

private theorem radical_power_lt {a b p q k u v m n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hup : u ≤ p) (hvq : v ≤ q)
    (hcoeff : (u * v + k * (v + u)) * m ≤ k * n * (u * v))
    (heq : a ^ p + b ^ q = 2 ^ k) :
    radical (2 * a * b) ^ m < (2 ^ k) ^ n := by
  have hau : a ^ u < 2 ^ k := by
    have hle := Nat.pow_le_pow_right ha hup
    have hpos := pow_pos hb q
    omega
  have hbv : b ^ v < 2 ^ k := by
    have hle := Nat.pow_le_pow_right hb hvq
    have hpos := pow_pos ha p
    omega
  let R := radical (2 * a * b)
  have hR : R ≤ 2 * a * b :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hprod : R ^ (u * v) < 2 ^ (u * v + k * (v + u)) := by
    calc
      R ^ (u * v) ≤ (2 * a * b) ^ (u * v) := Nat.pow_le_pow_left hR _
      _ = 2 ^ (u * v) * ((a ^ u) ^ v * (b ^ v) ^ u) := by
        rw [mul_pow, mul_pow, pow_mul a u v, ← pow_mul b v u, Nat.mul_comm v u]
        ring
      _ < 2 ^ (u * v) * ((2 ^ k) ^ v * (2 ^ k) ^ u) := by
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hau hv.ne')
            (Nat.pow_lt_pow_left hbv hu.ne')) (by positivity)
      _ = 2 ^ (u * v + k * (v + u)) := by rw [← pow_add, ← pow_mul, ← pow_add]
  have hraised : (R ^ m) ^ (u * v) < ((2 ^ k) ^ n) ^ (u * v) := by
    calc
      (R ^ m) ^ (u * v) = (R ^ (u * v)) ^ m := pow_right_comm _ _ _
      _ < (2 ^ (u * v + k * (v + u))) ^ m := Nat.pow_lt_pow_left hprod hm.ne'
      _ = 2 ^ ((u * v + k * (v + u)) * m) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k * n * (u * v)) := Nat.pow_le_pow_right (by decide) hcoeff
      _ = ((2 ^ k) ^ n) ^ (u * v) := by simp only [← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hu.ne' hv.ne')).mp hraised

private def cubicPrimeAt (i : Fin 6) : ℕ :=
  (![11, 13, 17, 19, 23, 29] : Fin 6 → ℕ) i

private theorem cubic_prime_index {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (h31 : q < 31) :
    ∃ i, cubicPrimeAt i = q := by
  interval_cases q <;> first | decide | norm_num at hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Kernel evaluation traverses the table of base, prime, and height combinations.
private theorem cubic_short_table :
    ∀ (i : Fin 6) (b : Fin 9) (k : Fin 48),
      let d := 2 ^ k.val - (2 * b.val + 3) ^ cubicPrimeAt i
      0 < d → (Nat.nthRoot 3 d) ^ 3 ≠ d := by decide

/-- Verify all odd-base cubic sums with prime exponent at least 11 and output below 2⁴⁸. -/
private theorem no_short_cubic_output {a b q k : ℕ} (ha : 0 < a) (hb : 3 ≤ b)
    (hbo : b % 2 = 1) (hq : q.Prime) (hq11 : 11 ≤ q)
    (hk : k < 48) : a ^ 3 + b ^ q ≠ 2 ^ k := by
  intro he
  have ha3 : 0 < a ^ 3 := pow_pos ha _
  have hbq : b ^ q < 2 ^ k := by omega
  have hheight : (2 : ℕ) ^ k < 2 ^ 48 := Nat.pow_lt_pow_right (by decide) hk
  have hb21 : b < 21 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 11
    have h2 := Nat.pow_le_pow_right (by omega : 0 < b) hq11
    norm_num at h1 hheight
    omega
  have hq31 : q < 31 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h
    have h2 := Nat.pow_le_pow_left hb q
    norm_num at h1 hheight
    omega
  obtain ⟨i, hi⟩ := cubic_prime_index hq hq11 hq31
  let j : Fin 9 := ⟨(b - 3) / 2, by omega⟩
  have hj : 2 * j.val + 3 = b := by dsimp [j]; omega
  have hd : (2 : ℕ) ^ k - b ^ q = a ^ 3 := by omega
  have htable := cubic_short_table i j ⟨k, hk⟩
  dsimp only at htable
  rw [hj, hi, hd, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at htable
  exact htable ha3 rfl

/-- If the noncubic base is divisible by 3, the power-of-two exponent is a multiple of 3. -/
private theorem three_dvd_dyadic_cube_height {a b q k : ℕ} (hq : 2 ≤ q) (hb : 3 ∣ b)
    (he : a ^ 3 + b ^ q = 2 ^ k) : 3 ∣ k := by
  have hb2 : 9 ∣ b ^ 2 := by
    obtain ⟨t, rfl⟩ := hb
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ (3 : ℕ) ^ 2) _
  have hbq : 9 ∣ b ^ q := by
    rw [show q = 2 + (q - 2) by omega, pow_add]
    exact dvd_mul_of_dvd_left hb2 _
  have hc := congrArg (fun n : ℕ => (n : ZMod 9)) he
  push_cast at hc
  have hb0 : (b : ZMod 9) ^ q = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hbq
  have hperiod : (2 : ZMod 9) ^ k = (2 : ZMod 9) ^ (k % 6) := by
    conv_lhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul,
      show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, mul_one]
  rw [hb0, add_zero, hperiod] at hc
  have table : ∀ (x : ZMod 9) (i : Fin 6), x ^ 3 = (2 : ZMod 9) ^ i.val →
      i.val % 3 = 0 := by decide
  have hmod := table (a : ZMod 9) ⟨k % 6, Nat.mod_lt _ (by decide)⟩ hc
  change k % 6 % 3 = 0 at hmod
  omega

private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

/-- The remaining even exponent makes the output a square. -/
def H1 : Prop :=
  ∀ a b q m : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → q.Prime → 11 ≤ q → 24 ≤ m →
    (a + b) % 3 = 1 → (3 ∣ b → 3 ∣ m) →
    (∀ ℓ : ℕ, ℓ.Prime → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) ≠ 1 →
      ℓ ∣ b → 3 ∣ m) →
    (a ^ 3 + b ^ q) % 16 = 0 → a ^ 3 % 16 + b ^ q % 16 = 16 →
    262144 ∣ a ^ 3 + b ^ q → radical (2 * a * b) ^ 2 < (2 ^ m) ^ 2 →
    (¬ q ∣ (2 * m) → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a →
      q ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1) →
    a ^ 3 + b ^ q ≠ (2 ^ m) ^ 2

/-- The remaining odd exponent makes the output twice a square. -/
def H2 : Prop :=
  ∀ a b q m : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → q.Prime → 11 ≤ q → 24 ≤ m →
    (a + b) % 3 = 2 → (3 ∣ b → m % 3 = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) ≠ 1 →
      ℓ ∣ b → m % 3 = 1) →
    (a ^ 3 + b ^ q) % 16 = 0 → a ^ 3 % 16 + b ^ q % 16 = 16 →
    262144 ∣ a ^ 3 + b ^ q → radical (2 * a * b) ^ 2 < 2 * (2 ^ m) ^ 2 →
    (¬ q ∣ (2 * m + 1) → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a →
      q ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1) →
    a ^ 3 + b ^ q ≠ 2 * (2 ^ m) ^ 2

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b q k ha hb hao hbo hab h8 hq hq11 hk h3 h16 hres hd heq
  by_cases hshort : k < 48
  · exact no_short_cubic_output (by omega) hb hbo hq hq11 hshort heq
  have hthree (hb3 : 3 ∣ b) : 3 ∣ k :=
    three_dvd_dyadic_cube_height (by omega) hb3 heq
  have hnoncube (ℓ : ℕ) (hℓ : ℓ.Prime) (hdiv : 3 ∣ ℓ - 1)
      (hℓtwo : (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) ≠ 1) (hbℓ : ℓ ∣ b) : 3 ∣ k :=
    prime_dvd_dyadic_height_of_nonpower (by decide : Nat.Prime 3) hℓ hdiv hℓtwo hq.pos hbℓ heq
  have residue_a (hqk : ¬ q ∣ k) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓa : ℓ ∣ a)
      (hℓq : q ∣ ℓ - 1) : (2 : ZMod ℓ) ^ ((ℓ - 1) / q) = 1 := by
    by_contra hn
    exact hqk (prime_dvd_dyadic_height_of_nonpower hq hℓ hℓq hn (by decide : 0 < 3) hℓa
      ((Nat.add_comm _ _).trans heq))
  have hrad : radical (2 * a * b) ^ 2 < 2 ^ k := by
    simpa using radical_power_lt (u := 3) (v := 11) (m := 2) (n := 1)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hq11 (by omega) heq
  rcases h3 with ⟨hpar, hmod⟩ | ⟨hpar, hmod⟩
  · have hpow : (2 : ℕ) ^ k = (2 ^ (k / 2)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hpow] at heq hrad
    exact h1 a b q (k / 2) ha hb hao hbo hab h8 hq hq11 (by omega)
      hmod (fun hb3 => by have hk3 := hthree hb3; omega)
      (fun ℓ hℓ hdiv hn hbℓ => by have hk3 := hnoncube ℓ hℓ hdiv hn hbℓ; omega)
      h16 hres hd hrad (fun hnd => residue_a (by rwa [show k = 2 * (k / 2) by omega])) heq
  · have hpow : (2 : ℕ) ^ k = 2 * (2 ^ (k / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [hpow] at heq hrad
    exact h2 a b q (k / 2) ha hb hao hbo hab h8 hq hq11 (by omega)
      hmod (fun hb3 => by have hk3 := hthree hb3; omega)
      (fun ℓ hℓ hdiv hn hbℓ => by have hk3 := hnoncube ℓ hℓ hdiv hn hbℓ; omega)
      h16 hres hd hrad (fun hnd => residue_a (by rwa [show k = 2 * (k / 2) + 1 by omega])) heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
