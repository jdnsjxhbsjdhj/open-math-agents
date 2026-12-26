import OMAReductions.R_mo_239499_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Admissible odd half-gcd and Aurifeuillean reduction for MO 239499 semiprimes

For any passing semiprime candidate N = 4 + n^2 = p * q (n odd, 73 < p <= q),
both primes are 1 mod 4 and lie in opposite residue classes mod 8, so p < q
and m = gcd((p - 1) / 4, (q - 1) / 4) is odd. Moreover p * q divides 4^m + 1,
4 * m divides n^2 + 3, so 9 does not divide m and every prime divisor of m is
3 or 1 mod 3. The Aurifeuillean factorization 4^m + 1 = L(m) * M(m) splits
the prime divisors into half-width factors, and the cofactor (4^m + 1) / (p * q)
is at least 13 and 5 mod 8.
-/

namespace OMA.R_mo_239499_R2_H1_R2

private theorem candidate_mod_eight {n : ℕ} (hn : n % 2 = 1) : (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem factor_mod_four {n r : ℕ} (hn : n % 2 = 1) (hr : r.Prime)
    (hd : r ∣ 4 + n ^ 2) : r % 4 = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hmod8 := candidate_mod_eight hn
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have h2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hr.two_le
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(n : ZMod r) / 2, ?_⟩
    field_simp [htwo]
    linear_combination -hz
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

private theorem mod_eight_split {n p q : ℕ} (hn : n % 2 = 1) (hN : 4 + n ^ 2 = p * q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) :
    (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1) := by
  have h8 : (p * q) % 8 = 5 := by rw [← hN]; exact candidate_mod_eight hn
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  rw [Nat.mul_mod] at h8
  rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8 <;> simp_all

private theorem factor_test {p q a b : ℕ} (hp : p.Prime) (hbig : 2 < p)
    (ep : p = 2 * a + 1) (eq : q = 2 * b + 1) (hcross : p ∣ 2 ^ q - 2)
    (hneg : p ∣ 2 ^ ((p * q - 1) / 2) + 1) : p ∣ 2 ^ (Nat.gcd a b) + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hbig) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have h1 := ZMod.pow_card_sub_one_eq_one hn
  rw [show p - 1 = 2 * a by omega] at h1
  have h2 : (2 : ZMod p) ^ (2 * b) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr hcross
    have hb : 2 ≤ (2 : ℕ) ^ q := by
      rw [eq, pow_succ]
      have := Nat.two_pow_pos (2 * b)
      omega
    rw [Nat.cast_sub hb] at hh
    push_cast at hh
    rw [eq, pow_succ] at hh
    apply mul_right_cancel₀ hn
    rw [one_mul]
    exact sub_eq_zero.mp hh
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [Nat.gcd_mul_left] at hd
  obtain ⟨u, hu⟩ := hd
  have htwo : ((2 : ZMod p) ^ Nat.gcd a b) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (Nat.gcd a b) 2, hu, pow_mul, pow_orderOf_eq_one, one_pow]
  have hv := (ZMod.natCast_eq_zero_iff _ p).mpr hneg
  push_cast at hv
  have hExp : (p * q - 1) / 2 = a * q + b := by rw [ep, eq]; ring_nf; omega
  obtain ⟨i, hi⟩ := Nat.gcd_dvd_left a b
  obtain ⟨j, hj⟩ := Nat.gcd_dvd_right a b
  have he : (p * q - 1) / 2 = Nat.gcd a b * (i * q + j) := by
    rw [hExp]
    linear_combination hi * q + hj
  have hne1 : (2 : ZMod p) ^ Nat.gcd a b ≠ 1 := by
    intro h
    rw [he, pow_mul, h, one_pow] at hv
    exact hn (by norm_num at hv ⊢; simpa [one_add_one_eq_two] using hv)
  have hh := (sq_eq_one_iff.mp htwo).resolve_left hne1
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [hh, neg_add_cancel]

private theorem aurifeuillean_mul {m : ℕ} (hm : m % 2 = 1) :
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) * (2 ^ m + 2 ^ ((m + 1) / 2) + 1) = 4 ^ m + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hdiv : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have hle : 2 ^ (t + 1) ≤ 2 ^ (2 * t + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [hdiv]
  zify [hle]
  have h1 : (4 : ℤ) ^ (2 * t + 1) = ((2 : ℤ) ^ (2 * t + 1)) ^ 2 := by
    rw [← pow_mul, show (2 * t + 1) * 2 = 2 * (2 * t + 1) by ring, pow_mul]
    norm_num
  have h2 : ((2 : ℤ) ^ (t + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * t + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    ring
  rw [h1]
  linear_combination -h2

private theorem not_nine_dvd_m {n p q m : ℕ} (hN : 4 + n ^ 2 = p * q)
    (hmp : 4 * m ∣ p - 1) (hmq : 4 * m ∣ q - 1) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) : ¬ (9 ∣ m) := by
  intro h9
  have h9p : 9 ∣ p - 1 := h9.trans ((dvd_mul_left m 4).trans hmp)
  have h9q : 9 ∣ q - 1 := h9.trans ((dvd_mul_left m 4).trans hmq)
  obtain ⟨a, ha⟩ := h9p
  obtain ⟨b, hb⟩ := h9q
  have hp9 : p % 9 = 1 := by omega
  have hq9 : q % 9 = 1 := by omega
  have hprod : (4 + n ^ 2) % 9 = 1 := by
    rw [hN, Nat.mul_mod, hp9, hq9]
  have hn2 : n ^ 2 % 9 = 6 := by omega
  rw [Nat.pow_mod] at hn2
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  interval_cases (n % 9) <;> norm_num at hn2

private theorem prime_dvd_m_mod_three {n p q m r : ℕ} (hm : m % 2 = 1)
    (hN : 4 + n ^ 2 = p * q) (hmp : 4 * m ∣ p - 1) (hmq : 4 * m ∣ q - 1)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr : r.Prime) (hrm : r ∣ m) : r = 3 ∨ r % 3 = 1 := by
  by_cases hr3 : r = 3
  · exact Or.inl hr3
  right
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrm
    omega
  let _ : Fact r.Prime := ⟨hr⟩
  have hrp : r ∣ p - 1 := hrm.trans ((dvd_mul_left m 4).trans hmp)
  have hrq : r ∣ q - 1 := hrm.trans ((dvd_mul_left m 4).trans hmq)
  have hpz : (p : ZMod r) = 1 := by
    obtain ⟨a, ha⟩ := hrp
    have hpeq : p = r * a + 1 := by omega
    rw [hpeq]
    push_cast
    simp
  have hqz : (q : ZMod r) = 1 := by
    obtain ⟨b, hb⟩ := hrq
    have hqeq : q = r * b + 1 := by omega
    rw [hqeq]
    push_cast
    simp
  have hsq : (n : ZMod r) ^ 2 + 3 = 0 := by
    have hcast : ((4 + n ^ 2 : ℕ) : ZMod r) = ((p * q : ℕ) : ZMod r) := congrArg Nat.cast hN
    push_cast at hcast
    rw [hpz, hqz, mul_one] at hcast
    linear_combination hcast
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have h3ne : (3 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    have := hr.two_le
    omega
  let w : ZMod r := (-1 + (n : ZMod r)) / 2
  have hw3 : w ^ 3 = 1 := by
    dsimp [w]
    field_simp [h2ne]
    linear_combination ((n : ZMod r) - 3) * hsq
  have hwne1 : w ≠ 1 := by
    intro h
    have h1 : (-1 + (n : ZMod r)) = 2 := by
      dsimp [w] at h
      simpa using (div_eq_iff h2ne).mp h
    have hn3 : (n : ZMod r) = 3 := by linear_combination h1
    rw [hn3] at hsq
    have h12 : (2 : ZMod r) * (2 : ZMod r) * (3 : ZMod r) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h12 with h4 | h3
    · rcases mul_eq_zero.mp h4 with h2 | h2 <;> exact h2ne h2
    · exact h3ne h3
  have hwne0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hw3
    exact zero_ne_one hw3
  have hd3 : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hw3
  have hord_ne1 : orderOf w ≠ 1 := by
    intro h
    exact hwne1 (by simpa [h] using pow_orderOf_eq_one w)
  have hord3 : orderOf w = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h | h
    · exact (hord_ne1 h).elim
    · exact h
  have hferm : w ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hwne0
  have hd_rm1 : 3 ∣ r - 1 := hord3 ▸ orderOf_dvd_of_pow_eq_one hferm
  have := hr.two_le
  omega

private theorem four_pow_mod_nine (m : ℕ) :
    (m % 3 = 0 → 4 ^ m % 9 = 1) ∧ (m % 3 = 1 → 4 ^ m % 9 = 4) ∧ (m % 3 = 2 → 4 ^ m % 9 = 7) := by
  have h : 4 ^ m % 9 = 4 ^ (m % 3) % 9 := by
    have hsplit : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    conv_lhs => rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h]
  refine ⟨fun hm => by rw [hm]; decide, fun hm => by rw [hm]; decide, fun hm => by rw [hm]; decide⟩

private theorem cofactor_ge_13 {n p q m : ℕ} (hn : n % 2 = 1) (hp : p.Prime) (hq : q.Prime)
    (h73 : 73 < p) (hlt : p < q) (hN : 4 + n ^ 2 = p * q)
    (hm7 : 7 ≤ m) (hmodd : m % 2 = 1) (hdvd : p * q ∣ 4 ^ m + 1) :
    (4 ^ m + 1) / (p * q) % 8 = 5 ∧ 13 ≤ (4 ^ m + 1) / (p * q) := by
  set c := (4 ^ m + 1) / (p * q)
  have hc_mul : p * q * c = 4 ^ m + 1 := Nat.mul_div_cancel' hdvd
  have h4m8 : (4 ^ m + 1) % 8 = 1 := by
    have hsplit : m = 2 + (m - 2) := by omega
    rw [hsplit, pow_add]
    norm_num [Nat.add_mod, Nat.mul_mod]
  have hpq8 : (p * q) % 8 = 5 := by rw [← hN]; exact candidate_mod_eight hn
  have hc8 : c % 8 = 5 := by
    have hmod : (p * q * c) % 8 = 1 := by rw [hc_mul]; exact h4m8
    rw [Nat.mul_mod, hpq8] at hmod
    have hcases : c % 8 = 0 ∨ c % 8 = 1 ∨ c % 8 = 2 ∨ c % 8 = 3 ∨
        c % 8 = 4 ∨ c % 8 = 5 ∨ c % 8 = 6 ∨ c % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [h] at hmod; norm_num at hmod
    · rw [h] at hmod; norm_num at hmod
    · rw [h] at hmod; norm_num at hmod
    · rw [h] at hmod; norm_num at hmod
    · rw [h] at hmod; norm_num at hmod
    · exact h
    · rw [h] at hmod; norm_num at hmod
    · rw [h] at hmod; norm_num at hmod
  refine ⟨hc8, ?_⟩
  change 13 ≤ c
  by_contra hlt13
  have hc5 : c = 5 := by
    have hdm := Nat.div_add_mod c 8
    have hq0 : c / 8 = 0 := by
      by_contra hne
      have h1 : 1 ≤ c / 8 := Nat.pos_of_ne_zero hne
      omega
    omega
  rw [hc5, ← hN] at hc_mul
  have heq : 5 * n ^ 2 + 19 = 4 ^ m := by omega
  have h3m : 3 ∣ m := by
    have h9 : (5 * n ^ 2 + 19) % 9 = 4 ^ m % 9 := congrArg (· % 9) heq
    have hn9 : n % 9 < 9 := Nat.mod_lt n (by decide)
    have hLHS : (5 * n ^ 2 + 19) % 9 = 0 ∨ (5 * n ^ 2 + 19) % 9 = 1 ∨
        (5 * n ^ 2 + 19) % 9 = 3 ∨ (5 * n ^ 2 + 19) % 9 = 6 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      interval_cases (n % 9) <;> decide
    have ⟨h0, h1, h2⟩ := four_pow_mod_nine m
    have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm3 with hm3 | hm3 | hm3
    · exact Nat.dvd_of_mod_eq_zero hm3
    · rw [h1 hm3] at h9; omega
    · rw [h2 hm3] at h9; omega
  obtain ⟨s, hs⟩ := h3m
  have hsodd : Odd s := by
    rw [Nat.odd_iff]
    omega
  have h65 : 4 ^ 3 + 1 ∣ 4 ^ m + 1 := by
    rw [hs, pow_mul]
    simpa only [one_pow] using hsodd.nat_add_dvd_pow_add_pow (4 ^ 3) 1
  have h13 : 13 ∣ (4 + n ^ 2) * 5 := by
    rw [hc_mul]
    exact (by decide : 13 ∣ 4 ^ 3 + 1).trans h65
  rw [hN] at h13
  have h13p : Nat.Prime 13 := by decide
  rcases h13p.dvd_mul.mp h13 with h13pq | h135
  · rcases h13p.dvd_mul.mp h13pq with h13a | h13b
    · have := (Nat.prime_dvd_prime_iff_eq h13p hp).mp h13a; omega
    · have := (Nat.prime_dvd_prime_iff_eq h13p hq).mp h13b; omega
  · exact (by decide : ¬ 13 ∣ 5) h135

/-- Finite range of admissible odd half-gcds m <= 150 (25 values: 7 through 147). -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m ≤ 150 → m % 2 = 1 → ¬ (9 ∣ m) →
    (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      (p ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      (q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Remaining admissible odd half-gcds m > 150 with full structural constraints. -/
def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m % 2 = 1 → ¬ (9 ∣ m) →
    (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      Nat.gcd ((p - 1) / 4) ((q - 1) / 4) = m →
      p * q ∣ 4 ^ m + 1 →
      (4 ^ m + 1) / (p * q) % 8 = 5 →
      13 ≤ (4 ^ m + 1) / (p * q) →
      (p ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      (q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → OMA.R_mo_239499_R2.H1 := by
  intro hsmall hlarge n p q hn hp hq h73 hle hN hqtest hptest hpass
  have hp4 : p % 4 = 1 := factor_mod_four hn hp (hN ▸ dvd_mul_right p q)
  have hq4 : q % 4 = 1 := factor_mod_four hn hq (hN ▸ dvd_mul_left q p)
  have hmod8 := mod_eight_split hn hN hp4 hq4
  have hlt : p < q := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact h
    · omega
  let a := (p - 1) / 2
  let b := (q - 1) / 2
  let u := (p - 1) / 4
  let v := (q - 1) / 4
  let m := Nat.gcd u v
  have ha : a = 2 * u := by dsimp [a, u]; omega
  have hb : b = 2 * v := by dsimp [b, v]; omega
  have ep : p = 2 * a + 1 := by dsimp [a]; omega
  have eq : q = 2 * b + 1 := by dsimp [b]; omega
  have hgcd_eq : Nat.gcd a b = 2 * m := by
    rw [ha, hb, Nat.gcd_mul_left]
  have hmodd : m % 2 = 1 := by
    rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
    · have hvodd : v % 2 = 1 := by dsimp [v]; omega
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_right u v
      have hmt : (m * t) % 2 = 1 := by rw [← ht]; exact hvodd
      rw [Nat.mul_mod] at hmt
      by_contra hne
      have hm0 : m % 2 = 0 := by omega
      simp [hm0] at hmt
    · have huodd : u % 2 = 1 := by dsimp [u]; omega
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_left u v
      have hmt : (m * t) % 2 = 1 := by rw [← ht]; exact huodd
      rw [Nat.mul_mod] at hmt
      by_contra hne
      have hm0 : m % 2 = 0 := by omega
      simp [hm0] at hmt
  have dp2 : p ∣ 2 ^ (2 * m) + 1 := by
    rw [← hgcd_eq]
    exact factor_test hp (by omega) ep eq hptest ((dvd_mul_right p q).trans hpass)
  have dq2 : q ∣ 2 ^ (2 * m) + 1 := by
    rw [← hgcd_eq, Nat.gcd_comm]
    apply factor_test hq (by omega) eq ep hqtest
    rw [mul_comm q p]
    exact (dvd_mul_left q p).trans hpass
  have hpow4 : 2 ^ (2 * m) + 1 = 4 ^ m + 1 := by
    rw [pow_mul]
    norm_num
  have dp : p ∣ 4 ^ m + 1 := hpow4 ▸ dp2
  have dq : q ∣ 4 ^ m + 1 := hpow4 ▸ dq2
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    omega
  have dpq : p * q ∣ 4 ^ m + 1 := hcop.mul_dvd_of_dvd_of_dvd dp dq
  have hmp : 4 * m ∣ p - 1 := by
    have h1 : 4 * m ∣ 4 * u := Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_left u v)
    rwa [show 4 * u = p - 1 by dsimp [u]; omega] at h1
  have hmq : 4 * m ∣ q - 1 := by
    have h1 : 4 * m ∣ 4 * v := Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_right u v)
    rwa [show 4 * v = q - 1 by dsimp [v]; omega] at h1
  have hnot9 : ¬ (9 ∣ m) := not_nine_dvd_m hN hmp hmq (by omega) (by omega)
  have hprim3 : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1 :=
    fun r hr hrm => prime_dvd_m_mod_three hmodd hN hmp hmq (by omega) (by omega) hr hrm
  have hm7 : 7 ≤ m := by
    by_contra hlt7
    have hm_cases : m = 1 ∨ m = 3 ∨ m = 5 := by omega
    rcases hm_cases with hm1 | hm3 | hm5
    · rw [hm1] at dp
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 1 + 1) dp
      omega
    · rw [hm3] at dp
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 3 + 1) dp
      omega
    · have h5 := hprim3 5 (by decide) (by rw [hm5])
      omega
  have haur := aurifeuillean_mul hmodd
  have hp_aur : p ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 :=
    hp.dvd_mul.mp (haur.symm ▸ dp)
  have hq_aur : q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 :=
    hq.dvd_mul.mp (haur.symm ▸ dq)
  have ⟨hc8, hc13⟩ := cofactor_ge_13 hn hp hq h73 hlt hN hm7 hmodd dpq
  rcases le_or_gt m 150 with hle150 | hgt150
  · exact hsmall m hm7 hle150 hmodd hnot9 hprim3 p q n hp hq h73 hlt hmod8 hmp hmq hp_aur hq_aur hn hN.symm
  · exact hlarge m hgt150 hmodd hnot9 hprim3 p q n hp hq h73 hlt hmod8 rfl dpq hc8 hc13 hp_aur hq_aur hn hN.symm

end OMA.R_mo_239499_R2_H1_R2
