import OMAReductions.R_OeisA76495_conjecture_R1

/-!
Write an even candidate as n = Pm with P a positive power of two and m odd.
Writing s = σ(m), q = 2P - 1 and k for the quotient gives qs = kPm + 5.
Oddness forces m to be a square. For k = 2 the equation reduces to a
proper-divisor sum with a prime factor bound. For k ≥ 3 use the positive
difference d = 2s - km, so Pd = s + 5. This eliminates the even candidate
and leaves only finitely many divisor tests for each odd square.
-/

-- Reduction OeisA76495.conjecture.R1.H2.R1 of step OeisA76495.conjecture.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_OeisA76495_conjecture_R1_H2_R1

open Finset ArithmeticFunction

/-- Quotient two. All prime factors of the odd square must exceed
the Mersenne multiplier, and the proper divisor sum is 2 modulo 8. -/
def H1 : Prop :=
  ∀ m q : ℕ, Odd m → IsSquare m → 2 ≤ m.primeFactors.card →
    m % 8 = 1 → sigma 1 m % 8 = 3 →
    3 ≤ q → q % 4 = 3 → ¬ 5 ∣ q → (∃ b : ℕ, q + 1 = 2 ^ b) →
    (∀ p : ℕ, p.Prime → p ∣ m → q < p) →
    q * (sigma 1 m - m) ≠ m + 5

/-- Larger quotients. For each odd square it suffices to test the small
divisors d of the shifted sum whose complementary divisor is a power of two. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 2 ≤ m.primeFactors.card →
    m % 8 = 1 → Nat.gcd m (sigma 1 m) ∣ 5 →
    (3 ∣ m → sigma 1 m % 3 = 2 ∧ sigma 1 m % 4 = 3) →
    ∀ d : ℕ, 0 < d → 3 * m + d ≤ 2 * sigma 1 m →
    (∃ a : ℕ, 0 < a ∧ 2 ^ a * d = sigma 1 m + 5) →
    ¬ m ∣ 2 * sigma 1 m - d

lemma odd_square_residue {m : ℕ} (hm : Odd m) (hs : IsSquare m) : m % 8 = 1 := by
  obtain ⟨x, rfl⟩ := hs
  have hx := Nat.odd_iff.mp (Nat.odd_mul.mp hm).1
  rw [Nat.mul_mod]
  have he : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases he with h | h | h | h <;> rw [h]

/-- Counting just 1, m/p and m already excludes every p ≤ q. -/
lemma large_prime {m q : ℕ} (hm : Odd m) (hc : 2 ≤ m.primeFactors.card)
    (hq : 3 ≤ q) (hr : q % 4 = 3) (eq : q * (sigma 1 m - m) = m + 5)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : q < p := by
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have hn : p ≠ 2 := by
      intro e
      rw [e] at hd
      exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hd)
    omega
  obtain ⟨y, hy⟩ := hd
  have hy1 : 1 < y := by
    by_contra! h
    have hy' : y = 1 := by
      have : y ≠ 0 := by intro e; simp [e] at hy; contradiction
      omega
    rw [hy, hy', mul_one, hp.primeFactors, card_singleton] at hc
    omega
  have hym : y < m := by
    rw [hy]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < y by omega)
  have sub : ({1, y, m} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hm0⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact one_dvd _
    · rw [hy]
      exact dvd_mul_left _ _
    · exact dvd_refl _
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub
    (fun i _ _ => Nat.zero_le i)
  have lo : 1 + (y + m) ≤ sigma 1 m := by
    rw [sigma_one_apply]
    simpa [hy1.ne, hym.ne, (hy1.trans hym).ne] using hsum
  by_contra! h
  have hu := Nat.mul_le_mul_left q (show y + 1 ≤ sigma 1 m - m by omega)
  rw [eq, mul_add, mul_one] at hu
  have hi := Nat.mul_le_mul_right y h
  have h3 : q = 3 := by omega
  have h3' : p = 3 := by omega
  rw [h3] at eq
  rw [h3'] at hy
  omega

lemma odd_sum_residue {m q s : ℕ} (hm : m % 8 = 1) (hr : q % 4 = 3)
    (eq : q * (s - m) = m + 5) : s % 8 = 3 := by
  have h := congrArg (fun x : ℕ => x % 8) eq
  change q * (s - m) % 8 = (m + 5) % 8 at h
  rw [Nat.mul_mod] at h
  have hq : q % 8 = 3 ∨ q % 8 = 7 := by omega
  rcases hq with hq | hq <;> rw [hq] at h <;> omega

/-- When 3 divides m, the power of two cannot be -1 modulo 3.
This also forces the power to be at least 4. -/
lemma three_filter {a m k q s : ℕ} (ha : a ≠ 0) (hq : q + 1 = 2 * 2 ^ a)
    (eq : q * s = 5 + 2 ^ a * m * k) (hm : 3 ∣ m) :
    s % 3 = 2 ∧ s % 4 = 3 := by
  have h0 : 2 ^ a % 3 ≠ 0 := by
    intro h
    have hb := (by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    exact (by decide : ¬ 3 ∣ 2) hb
  have dv : 3 ∣ 2 ^ a * m * k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _
  have hr : q * s % 3 = 2 := by rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd dv]
  rw [Nat.mul_mod] at hr
  have hq1 : q % 3 = 1 := by
    have hne : q % 3 ≠ 0 := by intro e; rw [e] at hr; simp at hr
    omega
  rw [hq1, one_mul, Nat.mod_mod] at hr
  refine ⟨hr, ?_⟩
  have ha2 : 2 ≤ a := by
    by_contra! h
    have : a = 1 := by omega
    rw [this] at hq
    omega
  have h4 : 4 ∣ 2 ^ a := pow_dvd_pow 2 ha2
  have d4 : 4 ∣ 2 ^ a * m * k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _
  have hr4 : q * s % 4 = 1 := by rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd d4]
  have hq4 : q % 4 = 3 := by omega
  rw [Nat.mul_mod, hq4] at hr4
  omega

lemma quotient_bound {m q P s k : ℕ} (hm : 9 ≤ m) (hs : m ≤ s)
    (hp : 2 ≤ P) (hq : q + 1 = 2 * P) (eq : q * s = 5 + P * m * k) :
    2 ≤ k := by
  by_contra! h
  have lo := Nat.mul_le_mul (show P + 1 ≤ q by omega) hs
  have hi := Nat.mul_le_mul_left (P * m) (show k ≤ 1 by omega)
  nlinarith only [lo, hi, eq, hm]

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1.H2 := by
  intro htwo hlarge n he hcard ho hmod
  have hn : n ≠ 0 := by intro e; simp [e] at hcard
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha : a ≠ 0 := by
    intro e
    exact Nat.not_even_iff_odd.mpr hm (by simpa [e] using he)
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hc : 2 ≤ m.primeFactors.card := by
    rw [Nat.primeFactors_mul (by positivity) hm0,
      Nat.primeFactors_prime_pow ha Nat.prime_two] at hcard
    have h := card_union_le ({2} : Finset ℕ) m.primeFactors
    rw [card_singleton] at h
    omega
  let P : ℕ := 2 ^ a
  let q := 2 * P - 1
  let s := sigma 1 m
  have hp : 2 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
  have hq : q + 1 = 2 * P := by dsimp [q]; omega
  have hq3 : 3 ≤ q := by omega
  have hq4 : q % 4 = 3 := by
    have h : 2 ∣ P := dvd_pow_self 2 ha
    omega
  have hpow : (∑ i ∈ range (a + 1), (2 : ℕ) ^ i) = q := by
    have h := geom_sum_mul_add (1 : ℕ) (a + 1)
    norm_num [pow_succ, q, P] at h ⊢
    omega
  have heq : sigma 1 (2 ^ a * m) = q * s := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left a),
      sigma_one_apply_prime_pow Nat.prime_two, hpow]
  rw [heq] at ho hmod
  have hsodd : Odd s := (Nat.odd_mul.mp ho).2
  have sq : IsSquare m := by
    by_contra h
    exact Nat.not_even_iff_odd.mpr hsodd (SigmaFive.even_sigma_of_odd_nonsquare hm0 hm h)
  have hm8 := odd_square_residue hm sq
  have hm9 : 9 ≤ m := by
    have h : m ≠ 1 := by intro e; simp [e] at hc
    omega
  have hs : m ≤ s := by
    dsimp [s]
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hm0⟩)
  let k := q * s / (P * m)
  have eq : q * s = 5 + P * m * k := by
    have h := Nat.mod_add_div (q * s) (P * m)
    rw [show q * s % (P * m) = 5 from hmod] at h
    exact h.symm
  have hk := quotient_bound hm9 hs hp hq eq
  rcases hk.eq_or_lt with h | h
  · have eu : s - m + m = s := Nat.sub_add_cancel hs
    have small : q * (s - m) = m + 5 := by
      rw [← h] at eq
      have h1 := congrArg (fun z : ℕ => q * z) eu
      have h2 := congrArg (fun z : ℕ => z * m) hq
      nlinarith only [eq, h1, h2]
    have big : ∀ p : ℕ, p.Prime → p ∣ m → q < p :=
      fun _ hp' hd => large_prime hm hc hq3 hq4 small hp' hd
    have hn5 : ¬ 5 ∣ q := by
      intro hd
      have h5 : 5 ∣ m + 5 := small ▸ dvd_mul_of_dvd_left hd (s - m)
      have hlt := big 5 (by decide) ((Nat.dvd_add_iff_left (dvd_refl 5)).mpr h5)
      omega
    have hmer : q + 1 = 2 ^ (a + 1) := by rw [hq, pow_succ, mul_comm]
    exact htwo m q hm sq hc hm8 (odd_sum_residue hm8 hq4 small) hq3 hq4 hn5
      ⟨a + 1, hmer⟩ big small
  · have hg : Nat.gcd m s ∣ 5 := by
      have h1 : Nat.gcd m s ∣ P * m * k :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) _
      apply (Nat.dvd_add_iff_left h1).mpr
      rw [← eq]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hf := three_filter ha hq eq
    have link : s + 5 + P * (m * k) = P * (2 * s) := by
      have h1 := congrArg (fun z : ℕ => z * s) hq
      nlinarith only [eq, h1]
    have lt : m * k < 2 * s := by
      by_contra! ge
      have := Nat.mul_le_mul_left P ge
      omega
    let d := 2 * s - m * k
    have ed : d + m * k = 2 * s := Nat.sub_add_cancel lt.le
    have shift : P * d = s + 5 := by
      rw [← ed, mul_add] at link
      omega
    have lob : 3 * m + d ≤ 2 * s := by
      have h3 := Nat.mul_le_mul_left m (show 3 ≤ k from h)
      rw [mul_comm 3]
      omega
    exact hlarge m hm sq hc hm8 hg hf d (by omega) lob ⟨a, by omega, shift⟩
      ⟨k, by omega⟩

end OMA.R_OeisA76495_conjecture_R1_H2_R1
