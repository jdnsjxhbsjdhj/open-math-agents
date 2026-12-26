import OMAReductions.R_OeisA245212_conjecture_R2_H2_R3

/-!
Multiplicative separation of the dyadic factor for OeisA245212.a (2^a * m) = σ₁(2^a * m).
-/

-- Credit: @GusEllerm

namespace OeisA245212R2H2R3H1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def T (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * d.divisors.card

lemma sum_two_pow (a : ℕ) : ∑ j ∈ range (a + 1), 2 ^ j = 2 ^ (a + 1) - 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega

lemma sum_two_pow_mul (a : ℕ) : ∑ j ∈ range (a + 1), 2 ^ j * (j + 1) = a * 2 ^ (a + 1) + 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ (2 : ℕ) (k + 1)]
    ring

lemma card_divisors_two_pow (k : ℕ) : (2 ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]

lemma sigma_one_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [sigma_apply, Nat.divisors_prime_pow Nat.prime_two, sum_map]
  simp only [pow_one, Function.Embedding.coeFn_mk]
  exact sum_two_pow a

lemma T_two_pow (a : ℕ) : T (2 ^ a) = a * 2 ^ (a + 1) + 1 := by
  unfold T
  rw [Nat.divisors_prime_pow Nat.prime_two, sum_map]
  simp only [Function.Embedding.coeFn_mk, card_divisors_two_pow]
  exact sum_two_pow_mul a

lemma card_divisors_mul_of_coprime {x y : ℕ} (hcop : x.Coprime y) :
    (x * y).divisors.card = x.divisors.card * y.divisors.card := by
  have h0 : ∀ n : ℕ, n.divisors.card = σ 0 n := fun n => by
    rw [sigma_zero_apply]
  rw [h0, h0, h0]
  exact isMultiplicative_sigma.map_mul_of_coprime hcop

lemma T_mul_of_coprime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y) :
    T (x * y) = T x * T y := by
  unfold T
  have hbij : (x * y).divisors = (x.divisors ×ˢ y.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, mem_image, mem_product]
    constructor
    · rintro ⟨hd, hxy0⟩
      let d1 := Nat.gcd d x
      let d2 := Nat.gcd d y
      have hd1 : d1 ∣ x := Nat.gcd_dvd_right d x
      have hd2 : d2 ∣ y := Nat.gcd_dvd_right d y
      have hcop12 : d1.Coprime d2 := hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
      have hmul_dvd : d1 * d2 ∣ d := hcop12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d x) (Nat.gcd_dvd_left d y)
      have hd_dvd : d ∣ d1 * d2 := by
        have h1 : d ∣ d * d := dvd_mul_right d d
        have h2 : d ∣ d * y := dvd_mul_right d y
        have h3 : d ∣ x * d := dvd_mul_left d x
        have h4 : d ∣ x * y := hd
        have h5 : d ∣ Nat.gcd (d * d) (d * y) := Nat.dvd_gcd h1 h2
        have h6 : d ∣ Nat.gcd (x * d) (x * y) := Nat.dvd_gcd h3 h4
        have h7 : d ∣ Nat.gcd (Nat.gcd (d * d) (d * y)) (Nat.gcd (x * d) (x * y)) := Nat.dvd_gcd h5 h6
        have hg : Nat.gcd (Nat.gcd (d * d) (d * y)) (Nat.gcd (x * d) (x * y)) = d1 * d2 := by
          rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_right]
        rwa [hg] at h7
      have heq : d1 * d2 = d := Nat.dvd_antisymm hmul_dvd hd_dvd
      exact ⟨(d1, d2), ⟨⟨hd1, hx.ne'⟩, ⟨hd2, hy.ne'⟩⟩, heq⟩
    · rintro ⟨⟨d1, d2⟩, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hd1 hd2, (Nat.mul_pos hx hy).ne'⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((x.divisors ×ˢ y.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨d1, e1⟩ h1 ⟨d2, e2⟩ h2 heq
    simp only [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
    have hc12 : d1.Coprime e2 := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
    have hc21 : d2.Coprime e1 := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
    have hd12 : d1 ∣ d2 := hc12.dvd_of_dvd_mul_right ⟨e1, by linarith⟩
    have hd21 : d2 ∣ d1 := hc21.dvd_of_dvd_mul_right ⟨e2, by linarith⟩
    have hdeq : d1 = d2 := Nat.dvd_antisymm hd12 hd21
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos h1.1.1 hx
    have heeq : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos (by rw [← hdeq] at heq; exact heq)
    exact Prod.ext hdeq heeq
  rw [hbij, sum_image hinj, sum_product, sum_mul_sum]
  refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
  have hd1x : d1 ∣ x := (Nat.mem_divisors.mp hd1).1
  have hd2y : d2 ∣ y := (Nat.mem_divisors.mp hd2).1
  have hc : d1.Coprime d2 := (hcop.coprime_dvd_left hd1x).coprime_dvd_right hd2y
  rw [card_divisors_mul_of_coprime hc]
  ring

lemma T_eq_proper_add {n : ℕ} (hn : 0 < n) :
    T n = (∑ d ∈ n.properDivisors, d * d.divisors.card) + n * n.divisors.card := by
  unfold T
  have hnot : n ∉ n.properDivisors := by simp
  conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne', sum_insert hnot, add_comm]

lemma sigma_one_le_mul_sigma_zero (m : ℕ) : σ 1 m ≤ m * σ 0 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [sigma_apply, sigma_zero_apply]
    calc ∑ d ∈ m.divisors, d ^ 1
        = ∑ d ∈ m.divisors, d := by simp
      _ ≤ ∑ _d ∈ m.divisors, m := sum_le_sum fun d hd => Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1
      _ = m.divisors.card * m := by rw [sum_const, smul_eq_mul]
      _ = m * m.divisors.card := mul_comm _ _

end OeisA245212R2H2R3H1

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R3.H1 := by
  open Finset ArithmeticFunction OeisA245212R2H2R3H1 in
  open scoped ArithmeticFunction.sigma in
  intro a m hodd hm ha
  dsimp only
  let B := m * σ 0 m - σ 1 m
  let C := ∑ d ∈ m.properDivisors, d * d.divisors.card
  let P : ℕ := 2 ^ (a + 1)
  change B + C + P * (a * C) = P * B
  have hmpos : 0 < m := by omega
  have hpowpos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hPpos : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  have hcop : (2 ^ a).Coprime m := (Nat.coprime_two_left.mpr hodd).pow_left a
  have hcard_m : m.divisors.card = σ 0 m := (sigma_zero_apply m).symm
  have hcard_mul : (2 ^ a * m).divisors.card = (a + 1) * σ 0 m := by
    rw [card_divisors_mul_of_coprime hcop, card_divisors_two_pow, hcard_m]
  have hsigma_mul : σ 1 (2 ^ a * m) = (P - 1) * σ 1 m := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow]
  have hT_mul : T (2 ^ a * m) = (a * P + 1) * (C + m * σ 0 m) := by
    rw [T_mul_of_coprime hpowpos hmpos hcop, T_two_pow, T_eq_proper_add hmpos, hcard_m]
  have ha_eq : OeisA245212.a (2 ^ a * m) =
      2 * ((2 ^ a * m : ℕ) : ℤ) * ((2 ^ a * m).divisors.card : ℤ) - (T (2 ^ a * m) : ℤ) := by
    unfold OeisA245212.a
    have hsplit := T_eq_proper_add (Nat.mul_pos hpowpos hmpos)
    have hsplitZ : (T (2 ^ a * m) : ℤ) =
        (∑ d ∈ (2 ^ a * m).properDivisors, (d : ℤ) * (d.divisors.card : ℤ)) +
        ((2 ^ a * m : ℕ) : ℤ) * ((2 ^ a * m).divisors.card : ℤ) := by
      exact_mod_cast hsplit
    linarith
  rw [ha_eq, hsigma_mul, hT_mul, hcard_mul] at ha
  have h2pow : 2 * (2 ^ a : ℤ) = (P : ℤ) := by
    dsimp [P]
    rw [pow_succ]
    ring
  have hPsub : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := Nat.cast_sub hPpos
  have hBsub : (B : ℤ) = (m : ℤ) * (σ 0 m : ℤ) - (σ 1 m : ℤ) := by
    dsimp [B]
    rw [Nat.cast_sub (sigma_one_le_mul_sigma_zero m), Nat.cast_mul]
  push_cast at ha
  rw [hPsub] at ha
  have hZ : ((B + C + P * (a * C) : ℕ) : ℤ) = ((P * B : ℕ) : ℤ) := by
    push_cast
    rw [hBsub]
    linear_combination -ha + ((m : ℤ) * ((a : ℤ) + 1) * (σ 0 m : ℤ)) * h2pow
  exact Nat.cast_injective hZ
