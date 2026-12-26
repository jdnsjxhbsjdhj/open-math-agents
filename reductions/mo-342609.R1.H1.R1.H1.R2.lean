import OMAReductions.R_mo_342609_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2 of step mo-342609.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no odd square u > 1, prime to 3 and not a prime power, satisfies
-- sigma(u) = u + phi(u). Write a = prod p, b = prod (p - 1), T = prod (p^2 + p + 1) over the
-- prime factors of u, so phi(u)/u = b/a.
-- Upper bound (proved): sigma(n) phi(n) < n^2 for n > 1, so a solution needs b (a + b) < a^2.
-- Lower bound (proved): every exponent of a square is at least 2, so
-- sigma(u) prod p^2 >= u T, and a solution needs T <= a (a + b).
-- Two or three prime factors violate the upper bound (all primes are at least 5).
-- Left: four prime factors inside the window (H1; exactly 16 prime supports survive,
-- 5 7 11 p with 61 <= p <= 113, 5 7 13 37, 5 7 13 41, 5 7 17 23), and five or more (H2).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2

open ArithmeticFunction Finset

/-- Odd squares prime to 3 with exactly four prime factors inside the window. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → u.primeFactors.card = 4 →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Odd squares prime to 3 with at least five prime factors inside the window. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma geom (q : ℕ) : ∀ n : ℕ, (∑ k ∈ range n, (q + 1) ^ k) * q + 1 = (q + 1) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, add_mul, pow_succ, add_right_comm, geom q n]
    ring

lemma pp_bound {p : ℕ} (hp : p.Prime) (c : ℕ) :
    sigma 1 (p ^ (c + 1)) * (p ^ (c + 1)).totient < p ^ (c + 1) * p ^ (c + 1) := by
  rw [Nat.totient_prime_pow_succ hp, sigma_one_apply_prime_pow hp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  have g := geom q (c + 1 + 1)
  generalize ∑ k ∈ range (c + 1 + 1), (q + 1) ^ k = S at g ⊢
  have hP : 0 < (q + 1) ^ c := by positivity
  have e : S * ((q + 1) ^ c * q) = (q + 1) ^ c * (S * q) := by ring
  have e2 : (q + 1) ^ (c + 1) * (q + 1) ^ (c + 1) = (q + 1) ^ c * (q + 1) ^ (c + 1 + 1) := by ring
  rw [e, e2, ← g]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hP

lemma sig_tot_le : ∀ n : ℕ, sigma 1 n * n.totient ≤ n * n ∧ (1 < n → sigma 1 n * n.totient < n * n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    have := pp_bound hp c
    exact ⟨this.le, fun _ => this⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    have s := iha.2 ha
    have t := ihb.2 hb
    have key : sigma 1 (a * b) * (a * b).totient < a * b * (a * b) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
      have e1 : sigma 1 a * sigma 1 b * (a.totient * b.totient) =
          (sigma 1 a * a.totient) * (sigma 1 b * b.totient) := by ring
      have e2 : a * b * (a * b) = (a * a) * (b * b) := by ring
      rw [e1, e2]
      exact Nat.mul_lt_mul'' s t
    exact ⟨key.le, fun _ => key⟩

lemma final {u P Q : ℕ} (_hu : 0 < u) (_hP : 0 < P) (hid : u.totient * P = u * Q)
    (hs : sigma 1 u * u.totient < u * u) (hPQ : P * P ≤ (P + Q) * Q) :
    sigma 1 u ≠ u + u.totient := by
  intro h
  rw [h] at hs
  have m := Nat.mul_lt_mul_of_pos_right hs (show 0 < P * P by positivity)
  have e1 : (u + u.totient) * u.totient * (P * P) = (u * P + u.totient * P) * (u.totient * P) := by ring
  rw [e1, hid] at m
  have e2 : (u * P + u * Q) * (u * Q) = (u * u) * ((P + Q) * Q) := by ring
  have e3 : u * u * (P * P) = (u * u) * (P * P) := rfl
  rw [e2] at m
  have := Nat.lt_of_mul_lt_mul_left m
  omega

lemma comb3 {a b c n1 d1 n2 d2 n3 d3 : ℕ} (h1 : n1 * (a + 1) ≤ d1 * a) (h2 : n2 * (b + 1) ≤ d2 * b)
    (h3 : n3 * (c + 1) ≤ d3 * c) (hc : 240 * (d1 * d2 * d3) ≤ 385 * (n1 * n2 * n3))
    (hn : 0 < n1 * n2 * n3) :
    240 * ((a + 1) * (b + 1) * (c + 1)) ≤ 385 * (a * b * c) := by
  have m := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have : (n1 * n2 * n3) * (240 * ((a + 1) * (b + 1) * (c + 1))) ≤
      (n1 * n2 * n3) * (385 * (a * b * c)) := by
    calc (n1 * n2 * n3) * (240 * ((a + 1) * (b + 1) * (c + 1)))
        = 240 * (n1 * (a + 1) * (n2 * (b + 1)) * (n3 * (c + 1))) := by ring
      _ ≤ 240 * (d1 * a * (d2 * b) * (d3 * c)) := Nat.mul_le_mul_left _ m
      _ = (240 * (d1 * d2 * d3)) * (a * b * c) := by ring
      _ ≤ (385 * (n1 * n2 * n3)) * (a * b * c) := Nat.mul_le_mul_right _ hc
      _ = (n1 * n2 * n3) * (385 * (a * b * c)) := by ring
  exact Nat.le_of_mul_le_mul_left this hn

lemma sorted3 {a b c : ℕ} (ha : 4 ≤ a) (hb : 6 ≤ b) (hc : 10 ≤ c) :
    240 * ((a + 1) * (b + 1) * (c + 1)) ≤ 385 * (a * b * c) :=
  comb3 (n1 := 4) (d1 := 5) (n2 := 6) (d2 := 7) (n3 := 10) (d3 := 11)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

lemma tri {a b c : ℕ} (ha : a = 4 ∨ a = 6 ∨ 10 ≤ a) (hb : b = 4 ∨ b = 6 ∨ 10 ≤ b)
    (hc : c = 4 ∨ c = 6 ∨ 10 ≤ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    240 * ((a + 1) * (b + 1) * (c + 1)) ≤ 385 * (a * b * c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact sorted3 (by omega) (by omega) (by omega)
  · calc _ = 240 * ((a + 1) * (c + 1) * (b + 1)) := by ring
      _ ≤ 385 * (a * c * b) := sorted3 (by omega) (by omega) (by omega)
      _ = _ := by ring
  · omega
  · calc _ = 240 * ((c + 1) * (a + 1) * (b + 1)) := by ring
      _ ≤ 385 * (c * a * b) := sorted3 (by omega) (by omega) (by omega)
      _ = _ := by ring
  · calc _ = 240 * ((b + 1) * (a + 1) * (c + 1)) := by ring
      _ ≤ 385 * (b * a * c) := sorted3 (by omega) (by omega) (by omega)
      _ = _ := by ring
  · omega
  · calc _ = 240 * ((b + 1) * (c + 1) * (a + 1)) := by ring
      _ ≤ 385 * (b * c * a) := sorted3 (by omega) (by omega) (by omega)
      _ = _ := by ring
  · calc _ = 240 * ((c + 1) * (b + 1) * (a + 1)) := by ring
      _ ≤ 385 * (c * b * a) := sorted3 (by omega) (by omega) (by omega)
      _ = _ := by ring

lemma five_le {p u : ℕ} (hp : p.Prime) (hu : Odd u) (h3 : ¬ 3 ∣ u) (hd : p ∣ u) : 5 ≤ p := by
  have h2 := hp.two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hd
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
  omega

lemma shape {p u : ℕ} (hp : p.Prime) (hu : Odd u) (h3 : ¬ 3 ∣ u) (hd : p ∣ u) :
    ∃ a, p = a + 1 ∧ (a = 4 ∨ a = 6 ∨ 10 ≤ a) := by
  have h5 := five_le hp hu h3 hd
  refine ⟨p - 1, by omega, ?_⟩
  have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by norm_num)
  have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by norm_num)
  have h9 : p ≠ 9 := by rintro rfl; exact absurd hp (by norm_num)
  have h10 : p ≠ 10 := by rintro rfl; exact absurd hp (by norm_num)
  omega

lemma case2 {u : ℕ} (hu1 : 1 < u) (hu : Odd u) (h3 : ¬ 3 ∣ u) (hc : u.primeFactors.card = 2) :
    sigma 1 u ≠ u + u.totient := by
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hc
  have hid := Nat.totient_mul_prod_primeFactors u
  have mx : x ∈ u.primeFactors := by rw [hS]; simp
  have my : y ∈ u.primeFactors := by rw [hS]; simp
  obtain ⟨a, rfl, ha⟩ := shape (Nat.prime_of_mem_primeFactors mx) hu h3 (Nat.dvd_of_mem_primeFactors mx)
  obtain ⟨b, rfl, hb⟩ := shape (Nat.prime_of_mem_primeFactors my) hu h3 (Nat.dvd_of_mem_primeFactors my)
  rw [hS, Finset.prod_pair hxy, Finset.prod_pair hxy] at hid
  simp only [Nat.add_sub_cancel] at hid
  refine final (by omega) (by positivity) hid ((sig_tot_le u).2 hu1) ?_
  have h1 : 4 * (a + 1) ≤ 5 * a := by omega
  have h2 : 4 * (b + 1) ≤ 5 * b := by omega
  have m := Nat.mul_le_mul h1 h2
  nlinarith [m]

lemma case3 {u : ℕ} (hu1 : 1 < u) (hu : Odd u) (h3 : ¬ 3 ∣ u) (hc : u.primeFactors.card = 3) :
    sigma 1 u ≠ u + u.totient := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hc
  have hid := Nat.totient_mul_prod_primeFactors u
  have mx : x ∈ u.primeFactors := by rw [hS]; simp
  have my : y ∈ u.primeFactors := by rw [hS]; simp
  have mz : z ∈ u.primeFactors := by rw [hS]; simp
  obtain ⟨a, rfl, ha⟩ := shape (Nat.prime_of_mem_primeFactors mx) hu h3 (Nat.dvd_of_mem_primeFactors mx)
  obtain ⟨b, rfl, hb⟩ := shape (Nat.prime_of_mem_primeFactors my) hu h3 (Nat.dvd_of_mem_primeFactors my)
  obtain ⟨c, rfl, hc'⟩ := shape (Nat.prime_of_mem_primeFactors mz) hu h3 (Nat.dvd_of_mem_primeFactors mz)
  have hnot : a + 1 ∉ ({b + 1, c + 1} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hS, Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.prod_pair hyz,
    Finset.prod_pair hyz] at hid
  simp only [Nat.add_sub_cancel] at hid
  refine final (by omega) (by positivity) hid ((sig_tot_le u).2 hu1) ?_
  have t := tri ha hb hc' (by omega) (by omega) (by omega)
  have e1 : (a + 1) * ((b + 1) * (c + 1)) = (a + 1) * (b + 1) * (c + 1) := by ring
  have e2 : a * (b * c) = a * b * c := by ring
  rw [e1, e2]
  generalize (a + 1) * (b + 1) * (c + 1) = P at t ⊢
  generalize a * b * c = Q at t ⊢
  nlinarith [Nat.mul_le_mul t t, Nat.mul_le_mul_left (385 * P) t]

lemma pp_lower {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    p ^ k * (p * p + p + 1) ≤ sigma 1 (p ^ k) * (p * p) := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + 1 := ⟨k - 2, by omega⟩
  have h := OMA.R_mo_342609_R1_H1_R1.sig_ge2 hp c
  calc p ^ (c + 1 + 1) * (p * p + p + 1) = (p ^ c * (p * p + p + 1)) * (p * p) := by ring
    _ ≤ sigma 1 (p ^ (c + 1 + 1)) * (p * p) := Nat.mul_le_mul_right _ h

lemma sigma_lower {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) :
    u * ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤ sigma 1 u * ∏ p ∈ u.primeFactors, (p * p) := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hu' := Nat.prod_primeFactors_pow_factorization hu
  calc u * ∏ p ∈ u.primeFactors, (p * p + p + 1)
      = (∏ p ∈ u.primeFactors, p ^ u.factorization p) * ∏ p ∈ u.primeFactors, (p * p + p + 1) := by
        rw [← hu']
    _ = ∏ p ∈ u.primeFactors, (p ^ u.factorization p * (p * p + p + 1)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) * (p * p)) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h2 : p * p ∣ u :=
          OMA.R_mo_342609_R1_H1_R1.sq_dvd hpr hsq (Nat.dvd_of_mem_primeFactors hp)
        have hk : 2 ≤ u.factorization p := by
          rw [← pow_two] at h2
          exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
        exact pp_lower hpr hk
    _ = sigma 1 u * ∏ p ∈ u.primeFactors, (p * p) := by
        rw [Finset.prod_mul_distrib, hs]

lemma lower_final {u a b T : ℕ} (hu : 0 < u) (ha : 0 < a) (hid : u.totient * a = u * b)
    (hs : u * T ≤ sigma 1 u * (a * a)) (hT : a * (a + b) < T) :
    sigma 1 u ≠ u + u.totient := by
  intro h
  rw [h] at hs
  have m := Nat.mul_le_mul_right a hs
  have e1 : (u + u.totient) * (a * a) * a = (u * a + u.totient * a) * (a * a) := by ring
  rw [e1, hid] at m
  have e2 : (u * a + u * b) * (a * a) = (u * a) * (a * (a + b)) := by ring
  have e3 : u * T * a = (u * a) * T := by ring
  rw [e2, e3] at m
  have := Nat.le_of_mul_le_mul_left m (Nat.mul_pos hu ha)
  omega

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1.H1 := by
  intro h1 h2 u hu1 hodd hsq h3 hpp
  have hu0 : u ≠ 0 := by omega
  have hc1 : u.primeFactors.card ≠ 1 := fun h =>
    hpp (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  have hc0 : u.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  by_cases hc4 : 4 ≤ u.primeFactors.card
  · have hid := Nat.totient_mul_prod_primeFactors u
    have ha : 0 < ∏ p ∈ u.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    by_cases hup : (∏ p ∈ u.primeFactors, (p - 1)) *
        (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
        (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p)
    · by_cases hlow : ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
          (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1))
      · by_cases hc5 : 5 ≤ u.primeFactors.card
        · exact h2 u hodd hsq h3 hc5 hup hlow
        · exact h1 u hodd hsq h3 (by omega) hup hlow
      · have hs := sigma_lower hu0 hsq
        rw [Finset.prod_mul_distrib] at hs
        exact lower_final (by omega) ha hid hs (not_le.mp hlow)
    · exact final (by omega) ha hid ((sig_tot_le u).2 hu1) (by
        have h := not_lt.mp hup
        rw [Nat.mul_comm (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1))]
        exact h)
  by_cases hc2 : u.primeFactors.card = 2
  · exact case2 hu1 hodd h3 hc2
  exact case3 hu1 hodd h3 (by omega)

end OMA.R_mo_342609_R1_H1_R1_H1_R2
