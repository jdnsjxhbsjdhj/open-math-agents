import OMAReductions.R_OeisA245211_conjecture_R1
import Mathlib.Tactic

/-! Split OeisA245211.conjecture.R1.H2 into squarefree cofactors with at least three
prime factors, prime-power cofactors with exponent at least eight, and mixed
non-squarefree cofactors, while proving prime lower bounds, 2-adic and 3-adic
congruence restrictions, and eliminating prime, semiprime, and fourth-power cofactors. -/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1

private lemma full_eq {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) = a m + m * m.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hm, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

private lemma full_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
    (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card)]
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private lemma full_prime_pow {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) =
    ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
  rw [Nat.divisors_prime_pow hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (r ^ j).divisors.card = j + 1 := by
    rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
  simp [hc, mul_comm]

private lemma full_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
    ∏ r ∈ m.primeFactors, ∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j := by
  have hprod : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    simpa [Finsupp.prod, Nat.support_factorization] using this
  have hrec : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) →
      (∑ d ∈ (∏ r ∈ s, r ^ m.factorization r).divisors, d * d.divisors.card) =
      ∏ r ∈ s, ∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hrs ih =>
      rw [Finset.prod_insert hrs, Finset.prod_insert hrs]
      have hr : r.Prime := hs r (Finset.mem_insert_self r s)
      have hs' : ∀ x ∈ s, x.Prime := fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hcop : (r ^ m.factorization r).Coprime (∏ x ∈ s, x ^ m.factorization x) := by
        apply Nat.Coprime.prod_right
        intro x hx
        have hx' : x.Prime := hs' x hx
        have hne : r ≠ x := fun h => hrs (h ▸ hx)
        exact ((Nat.coprime_primes hr hx').mpr hne).pow _ _
      rw [full_mul hcop, full_prime_pow hr, ih hs']
  simpa [hprod] using hrec m.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)

private lemma full_squarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
    ∏ r ∈ m.primeFactors, (2 * r + 1) := by
  rw [full_eq_prod_primeFactors hm]
  apply Finset.prod_congr rfl
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hdvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have h1 : m.factorization r = 1 := by
    have hpos : 0 < m.factorization r := Nat.Prime.factorization_pos_of_dvd hrp hm hdvd
    have hle : m.factorization r ≤ 1 := by
      by_contra h
      push_neg at h
      have h2 : r * r ∣ m := by
        have := Nat.pow_dvd_of_le_of_pow_dvd h (Nat.ordProj_dvd m r)
        simpa [sq] using this
      exact hrp.not_isUnit (hsq r h2)
    omega
  rw [h1]
  simp [Finset.sum_range_succ]
  ring

private lemma card_divisors_squarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  have hprod : ∏ r ∈ m.primeFactors, r = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    have heq : ∏ r ∈ m.primeFactors, r ^ m.factorization r = ∏ r ∈ m.primeFactors, r := by
      apply Finset.prod_congr rfl
      intro r hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hdvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      have h1 : m.factorization r = 1 := by
        have hpos : 0 < m.factorization r := Nat.Prime.factorization_pos_of_dvd hrp hm hdvd
        have hle : m.factorization r ≤ 1 := by
          by_contra h
          push_neg at h
          have h2 : r * r ∣ m := by
            have := Nat.pow_dvd_of_le_of_pow_dvd h (Nat.ordProj_dvd m r)
            simpa [sq] using this
          exact hrp.not_isUnit (hsq r h2)
        omega
      simp [h1]
    rw [← heq]
    simpa [Finsupp.prod, Nat.support_factorization] using this
  have hrec : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) →
      (∏ r ∈ s, r).divisors.card = 2 ^ s.card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hrs ih =>
      rw [Finset.prod_insert hrs, Finset.card_insert_of_notMem hrs, pow_succ']
      have hr : r.Prime := hs r (Finset.mem_insert_self r s)
      have hs' : ∀ x ∈ s, x.Prime := fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hcop : r.Coprime (∏ x ∈ s, x) := by
        apply Nat.Coprime.prod_right
        intro x hx
        exact (Nat.coprime_primes hr (hs' x hx)).mpr (fun h => hrs (h ▸ hx))
      rw [hcop.card_divisors_mul, ih hs']
      have : r.divisors.card = 2 := by simp [hr.divisors, Ne.symm hr.ne_one]
      rw [this]
  simpa [hprod] using hrec m.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)

private lemma a_lower_bound {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime) (hdvd : r ∣ m) :
    (m / r) * m.divisors.card ≤ 2 * a m := by
  have hrpos : 0 < r := hr.pos
  have hmem : m / r ∈ m.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.div_dvd_of_dvd hdvd, Nat.div_lt_self (Nat.pos_of_ne_zero hm) hr.one_lt⟩
  have hsum : (m / r) * (m / r).divisors.card ≤ a m := by
    unfold a
    exact Finset.single_le_sum (f := fun d => d * d.divisors.card)
      (fun x _ => Nat.zero_le _) hmem
  have htau : m.divisors.card ≤ 2 * (m / r).divisors.card := by
    set e := m.factorization r with he_def
    have hm_eq : r ^ e * (m / r ^ e) = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m r)
    have hcop : (r ^ e).Coprime (m / r ^ e) := (Nat.coprime_ordCompl hr hm).pow_left _
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hr hm hdvd
    set s := m / r ^ e with hs_def
    have hs_pos : r ^ (e - 1) * s = m / r := by
      have : r * (r ^ (e - 1) * s) = r * (m / r) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he, hm_eq, Nat.mul_div_cancel' hdvd]
      exact Nat.eq_of_mul_eq_mul_left hrpos this
    have hcop' : (r ^ (e - 1)).Coprime s :=
      hcop.coprime_dvd_left (Nat.pow_dvd_pow r (Nat.sub_le e 1))
    have hc1 : (r ^ e).divisors.card = e + 1 := by
      rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
    have hc2 : (r ^ (e - 1)).divisors.card = e := by
      rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range, Nat.sub_add_cancel he]
    have hL : m.divisors.card = (e + 1) * s.divisors.card := by
      conv_lhs => rw [← hm_eq]
      rw [hcop.card_divisors_mul, hc1]
    have hR : (m / r).divisors.card = e * s.divisors.card := by
      rw [← hs_pos, hcop'.card_divisors_mul, hc2]
    rw [hL, hR]
    nlinarith
  calc (m / r) * m.divisors.card ≤ (m / r) * (2 * (m / r).divisors.card) :=
        Nat.mul_le_mul_left _ htau
    _ = 2 * ((m / r) * (m / r).divisors.card) := by ring
    _ ≤ 2 * a m := Nat.mul_le_mul_left 2 hsum

private lemma prime_dvd_gt {m r : ℕ} (hm : m ≠ 0) (hsmall : 4 * a m < m)
    (hr : r.Prime) (hdvd : r ∣ m) : 2 * m.divisors.card < r := by
  have h1 := a_lower_bound hm hr hdvd
  have h2 : r * (m / r) = m := Nat.mul_div_cancel' hdvd
  have h3 : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hr.pos
  nlinarith

private lemma fpow_mod2 {r : ℕ} (hr : r % 2 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) % 2 =
      (if e % 4 = 0 ∨ e % 4 = 1 then 1 else 0) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : ((e + 1 + 1) * r ^ (e + 1)) % 2 = (e + 1 + 1) % 2 := by
      have : (e + 1 + 1) * r ^ (e + 1) ≡ (e + 1 + 1) * 1 ^ (e + 1) [MOD 2] :=
        ((show r ≡ 1 [MOD 2] from hr).pow (e + 1)).mul_left _
      rw [one_pow, mul_one] at this
      exact this
    rw [Finset.sum_range_succ]
    split_ifs at ih ⊢ <;> omega

private lemma exp_mod4_of_fpow_odd {r e : ℕ} (hr : r % 2 = 1)
    (hodd : (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) % 2 = 1) :
    e % 4 = 0 ∨ e % 4 = 1 := by
  rw [fpow_mod2 hr] at hodd
  split_ifs at hodd with h
  all_goals first | exact h | omega

private lemma fpow_mod3_eq_five {r e : ℕ} (hr : r % 3 ≠ 0) (he : e % 6 = 5) :
    (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) % 3 = 0 := by
  have hr6 : r ^ 6 ≡ 1 [MOD 3] := by
    have h6 : r ^ 6 ≡ (r % 3) ^ 6 [MOD 3] := ((Nat.mod_modEq r 3).symm).pow 6
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] at h6 <;> exact h6
  have hterm : ∀ j, ((j + 1) * r ^ j) % 3 = ((j % 6 + 1) * (r % 3) ^ (j % 6)) % 3 := by
    intro j
    have h1 : j + 1 ≡ j % 6 + 1 [MOD 3] := by unfold Nat.ModEq; omega
    have h2 : r ^ j ≡ r ^ (j % 6) [MOD 3] := by
      have hp : (r ^ 6) ^ (j / 6) ≡ 1 [MOD 3] := by simpa using hr6.pow (j / 6)
      have := hp.mul_right (r ^ (j % 6))
      rw [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
      exact this
    have h3 : r ^ (j % 6) ≡ (r % 3) ^ (j % 6) [MOD 3] := ((Nat.mod_modEq r 3).symm).pow _
    exact h1.mul (h2.trans h3)
  have hper : ∀ n, (∑ j ∈ Finset.range (6 * n), ((j % 6 + 1) * (r % 3) ^ (j % 6)) % 3) =
      n * ∑ t ∈ Finset.range 6, ((t + 1) * (r % 3) ^ t) % 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 6 * (n + 1) = 6 * n + 6 by ring, Finset.sum_range_add, ih, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have ht6 : t < 6 := Finset.mem_range.mp ht
      have : (6 * n + t) % 6 = t := by omega
      rw [this]
  have hbase : (∑ t ∈ Finset.range 6, ((t + 1) * (r % 3) ^ t) % 3) % 3 = 0 := by
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> first | decide | simp [Finset.sum_range_succ]
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun j _ => hterm j),
    show e + 1 = 6 * (e / 6 + 1) by omega, hper, Nat.mul_mod, hbase, mul_zero, Nat.zero_mod]

private lemma coprime_fpow {r e : ℕ} (hr : r.Prime) :
    r.Coprime (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) := by
  rw [hr.coprime_iff_not_dvd]
  intro hdvd
  rw [Finset.sum_range_succ'] at hdvd
  simp only [zero_add, pow_zero, mul_one, one_mul] at hdvd
  have hsum_dvd : r ∣ ∑ j ∈ Finset.range e, (j + 1 + 1) * r ^ (j + 1) := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (dvd_pow_self r (Nat.succ_ne_zero j)) _
  have h1 : r ∣ 1 := (Nat.dvd_add_right hsum_dvd).mp hdvd
  exact hr.not_dvd_one h1

private lemma pair_eq_no_sol {A B p q : ℕ} (hA : 0 < A)
    (h : A * (2 * p + 1) * (2 * q + 1) = B * p * q)
    (hndvd : ¬ ((B * p - 4 * A * p - 2 * A) ∣ A * (2 * p + 1))) : False := by
  have h1 : (4 * A * p + 2 * A) * q + A * (2 * p + 1) = B * p * q := by linarith only [h]
  have hpos : 0 < A * (2 * p + 1) := by positivity
  have hsub : (B * p - 4 * A * p - 2 * A) * q = A * (2 * p + 1) := by
    have hle : 4 * A * p + 2 * A ≤ B * p := by
      by_contra hc
      push_neg at hc
      have : B * p * q ≤ (4 * A * p + 2 * A) * q := Nat.mul_le_mul_right q hc.le
      omega
    have : (B * p - 4 * A * p - 2 * A) * q + (4 * A * p + 2 * A) * q = B * p * q := by
      calc (B * p - 4 * A * p - 2 * A) * q + (4 * A * p + 2 * A) * q
          = (B * p - 4 * A * p - 2 * A + (4 * A * p + 2 * A)) * q := by ring
        _ = B * p * q := by
          rw [show B * p - 4 * A * p - 2 * A + (4 * A * p + 2 * A) = B * p by omega]
    omega
  exact hndvd ⟨q, hsub.symm⟩

private lemma pair_eq_bounds {A B p q : ℕ} (hA : 0 < A) (hpq : p < q)
    (h : A * (2 * p + 1) * (2 * q + 1) = B * p * q) :
    4 * A * p + 2 * A < B * p ∧ B * p ^ 2 ≤ A * (2 * p + 1) ^ 2 := by
  have h1 : (4 * A * p + 2 * A) * q + A * (2 * p + 1) = B * p * q := by linarith only [h]
  have hpos : 0 < A * (2 * p + 1) := by positivity
  constructor
  · by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_right q hc
    omega
  · have hle : 2 * q + 1 ≤ 2 * p + 1 + 2 * (q - p) := by omega
    have h2 : B * p * q ≤ A * (2 * p + 1) * (2 * q + 1) := h.symm.le
    have h3 : A * (2 * p + 1) * (2 * q + 1) * p ≤ A * (2 * p + 1) ^ 2 * q := by
      have : (2 * q + 1) * p ≤ (2 * p + 1) * q := by nlinarith
      calc A * (2 * p + 1) * (2 * q + 1) * p
          = A * (2 * p + 1) * ((2 * q + 1) * p) := by ring
        _ ≤ A * (2 * p + 1) * ((2 * p + 1) * q) := Nat.mul_le_mul_left _ this
        _ = A * (2 * p + 1) ^ 2 * q := by ring
    have h4 : B * p ^ 2 * q ≤ A * (2 * p + 1) ^ 2 * q := by
      calc B * p ^ 2 * q = B * p * q * p := by ring
        _ ≤ A * (2 * p + 1) * (2 * q + 1) * p := Nat.mul_le_mul_right _ h2
        _ ≤ A * (2 * p + 1) ^ 2 * q := h3
    have hq : 0 < q := by omega
    exact Nat.le_of_mul_le_mul_right h4 hq

private lemma no_three_primes_sorted {x y z : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hx5 : 5 ≤ x) (hxy : x < y) (hyz : y < z)
    (h : (2 * x + 1) * (2 * y + 1) * (2 * z + 1) = 9 * x * y * z) : False := by
  have hx_le : x ≤ 12 := by
    by_contra hc
    push_neg at hc
    have hu1 : (2 * y + 1) * x ≤ (2 * x + 1) * y := by nlinarith
    have hu2 : (2 * z + 1) * x ≤ (2 * x + 1) * z := by nlinarith
    have hup : 9 * x ^ 3 * (y * z) ≤ (2 * x + 1) ^ 3 * (y * z) := by
      have hmul : (2 * x + 1) * ((2 * y + 1) * x) * ((2 * z + 1) * x) ≤
          (2 * x + 1) * ((2 * x + 1) * y) * ((2 * x + 1) * z) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hu1) hu2
      have hEq : (2 * x + 1) * ((2 * y + 1) * x) * ((2 * z + 1) * x) = 9 * x ^ 3 * (y * z) := by
        calc (2 * x + 1) * ((2 * y + 1) * x) * ((2 * z + 1) * x)
            = (2 * x + 1) * (2 * y + 1) * (2 * z + 1) * x ^ 2 := by ring
          _ = 9 * x * y * z * x ^ 2 := by rw [h]
          _ = 9 * x ^ 3 * (y * z) := by ring
      rw [hEq] at hmul
      calc 9 * x ^ 3 * (y * z) ≤ (2 * x + 1) * ((2 * x + 1) * y) * ((2 * x + 1) * z) := hmul
        _ = (2 * x + 1) ^ 3 * (y * z) := by ring
    have hyz_pos : 0 < y * z := Nat.mul_pos hy.pos hz.pos
    have h9 : 9 * x ^ 3 ≤ (2 * x + 1) ^ 3 := Nat.le_of_mul_le_mul_right hup hyz_pos
    have h13 : 13 ≤ x := hc
    nlinarith [Nat.mul_le_mul h13 h13]
  interval_cases x
  · have hb := pair_eq_bounds (by norm_num : 0 < 11) hyz
      (by linarith only [h] : 11 * (2 * y + 1) * (2 * z + 1) = 45 * y * z)
    have hy_lo : 23 ≤ y := by omega
    have hy_hi : y ≤ 44 := by nlinarith [hb.2]
    interval_cases y <;> try (norm_num at hy; done)
    all_goals first
      | omega
      | (rcases (by omega : z = 517 ∨ z = 77 ∨ z = 55) with rfl | rfl | rfl <;> norm_num at hz)
  · norm_num at hx
  · have hb := pair_eq_bounds (by norm_num : 0 < 5) hyz
      (by linarith only [h] : 5 * (2 * y + 1) * (2 * z + 1) = 21 * y * z)
    have hy_lo : 11 ≤ y := by omega
    have hy_hi : y ≤ 20 := by nlinarith [hb.2]
    interval_cases y <;> try (norm_num at hy; done)
    all_goals first
      | omega
      | (rcases (by omega : z = 115 ∨ z = 45 ∨ z = 25) with rfl | rfl | rfl <;> norm_num at hz)
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · have hb := pair_eq_bounds (by norm_num : 0 < 23) hyz
      (by linarith only [h] : 23 * (2 * y + 1) * (2 * z + 1) = 99 * y * z)
    have hy_lo : 12 ≤ y := by omega
    have hy_hi : y ≤ 14 := by nlinarith [hb.2]
    interval_cases y <;> try (norm_num at hy; done)
    all_goals omega
  · norm_num at hx

private lemma no_three_primes {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ha5 : 5 ≤ a) (hb5 : 5 ≤ b) (hc5 : 5 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) = 9 * a * b * c) : False := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact no_three_primes_sorted ha hb hc ha5 h1 h2 h
  · omega
  · exact no_three_primes_sorted ha hc hb ha5 h3 h2 (by linarith only [h])
  · exact no_three_primes_sorted hc ha hb hc5 h3 h1 (by linarith only [h])
  · exact no_three_primes_sorted hb ha hc hb5 h1 h3 (by linarith only [h])
  · exact no_three_primes_sorted hb hc ha hb5 h2 h3 (by linarith only [h])
  · omega
  · exact no_three_primes_sorted hc hb ha hc5 h2 h1 (by linarith only [h])

private lemma range_no_pair_sol (A B lo hi : ℕ) (hA : 0 < A)
    (hchk : ∀ c ∈ Finset.Icc lo hi, c % 3 = 2 →
      ¬ ((B * c - 4 * A * c - 2 * A) ∣ A * (2 * c + 1))) :
    ∀ c d : ℕ, lo ≤ c → c ≤ hi → c % 3 = 2 →
      A * (2 * c + 1) * (2 * d + 1) ≠ B * c * d := by
  intro c d hlo hhi hmod heq
  exact pair_eq_no_sol hA heq (hchk c (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) hmod)

private lemma pair_check (A B hi p q : ℕ) (hA : 0 < A) (hpq : p < q) (hp3 : p % 3 = 2)
    (h : A * (2 * p + 1) * (2 * q + 1) = B * p * q)
    (hhi : ∀ x : ℕ, B * x ^ 2 ≤ A * (2 * x + 1) ^ 2 → x ≤ hi)
    (hchk : ∀ x ∈ Finset.range (hi + 1), 4 * A * x + 2 * A < B * x → x % 3 = 2 →
      ¬ ((B * x - 4 * A * x - 2 * A) ∣ A * (2 * x + 1))) : False := by
  have hb := pair_eq_bounds hA hpq h
  exact pair_eq_no_sol hA h
    (hchk p (Finset.mem_range.mpr (Nat.lt_succ_of_le (hhi p hb.2))) hb.1 hp3)

private lemma four_check (a b hi c d : ℕ) (hcd : c < d) (hc3 : c % 3 = 2)
    (h : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) = 17 * a * b * c * d)
    (hhi : ∀ x : ℕ, (17 * a * b) * x ^ 2 ≤ ((2 * a + 1) * (2 * b + 1)) * (2 * x + 1) ^ 2 → x ≤ hi)
    (hchk : ∀ x ∈ Finset.range (hi + 1),
      4 * ((2 * a + 1) * (2 * b + 1)) * x + 2 * ((2 * a + 1) * (2 * b + 1)) < (17 * a * b) * x →
      x % 3 = 2 →
      ¬ (((17 * a * b) * x - 4 * ((2 * a + 1) * (2 * b + 1)) * x - 2 * ((2 * a + 1) * (2 * b + 1))) ∣
        ((2 * a + 1) * (2 * b + 1)) * (2 * x + 1))) : False := by
  have hA : 0 < (2 * a + 1) * (2 * b + 1) := by positivity
  have hb := pair_eq_bounds hA hcd h
  exact pair_eq_no_sol hA h
    (hchk c (Finset.mem_range.mpr (Nat.lt_succ_of_le (hhi c hb.2))) hb.1 hc3)

private lemma no_four_primes_sorted {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha11 : 11 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) (hc3 : c % 3 = 2)
    (h : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) = 17 * a * b * c * d) : False := by
  have hu : ∀ x y : ℕ, x ≤ y → (2 * y + 1) * x ≤ (2 * x + 1) * y := by
    intro x y hxy; nlinarith
  have ha_le : a ≤ 34 := by
    by_contra hx
    push_neg at hx
    have h1 := hu a b hab.le
    have h2 := hu a c (by omega)
    have h3 := hu a d (by omega)
    have hup : 17 * a ^ 4 * (b * c * d) ≤ (2 * a + 1) ^ 4 * (b * c * d) := by
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 * a + 1) h1) (Nat.mul_le_mul h2 h3)
      have hEq : (2 * a + 1) * ((2 * b + 1) * a) * (((2 * c + 1) * a) * ((2 * d + 1) * a)) =
          17 * a ^ 4 * (b * c * d) := by
        calc (2 * a + 1) * ((2 * b + 1) * a) * (((2 * c + 1) * a) * ((2 * d + 1) * a))
            = (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) * a ^ 3 := by ring
          _ = 17 * a * b * c * d * a ^ 3 := by rw [h]
          _ = 17 * a ^ 4 * (b * c * d) := by ring
      rw [hEq] at hm1
      linarith only [hm1]
    have hbcd : 0 < b * c * d := Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos
    have h17 : 17 * a ^ 4 ≤ (2 * a + 1) ^ 4 := Nat.le_of_mul_le_mul_right hup hbcd
    have ht : 17 * a ^ 4 > (2 * a + 1) ^ 4 := by
      have hd1 : a = (a - 35) + 35 := by omega
      rw [hd1]
      set t := a - 35
      have : (2 * (t + 35) + 1) ^ 4 = (2 * t + 71) ^ 4 := by ring
      rw [this]
      ring_nf
      nlinarith [pow_nonneg (Nat.zero_le t) 2, pow_nonneg (Nat.zero_le t) 3]
    omega
  have ha_cases : a = 11 ∨ a = 17 ∨ a = 23 ∨ a = 29 := by
    interval_cases a <;> first | (simp; done) | (omega) | (norm_num at ha; done)
  have hcd_pos : 0 < c * d := Nat.mul_pos hc.pos hd.pos
  have hb_bds : ∀ A B : ℕ, 0 < A →
      A * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) = B * b * c * d →
      4 * A * (2 * b + 1) < B * b ∧ B * b ^ 3 ≤ A * (2 * b + 1) ^ 3 := by
    intro A B hA hAB
    have hX : 0 < A * (2 * b + 1) := Nat.mul_pos hA (by omega)
    constructor
    · have k1 : 4 * (c * d) < (2 * c + 1) * (2 * d + 1) := by nlinarith
      have : 4 * A * (2 * b + 1) * (c * d) < B * b * (c * d) := by
        calc 4 * A * (2 * b + 1) * (c * d) = (A * (2 * b + 1)) * (4 * (c * d)) := by ring
          _ < (A * (2 * b + 1)) * ((2 * c + 1) * (2 * d + 1)) := mul_lt_mul_of_pos_left k1 hX
          _ = A * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) := by ring
          _ = B * b * (c * d) := by rw [hAB]; ring
      exact Nat.lt_of_mul_lt_mul_right this
    · have h1 := hu b c hbc.le
      have h2 := hu b d (by omega)
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left (A * (2 * b + 1)) h1) h2
      have hEq : A * (2 * b + 1) * ((2 * c + 1) * b) * ((2 * d + 1) * b) = B * b ^ 3 * (c * d) := by
        calc A * (2 * b + 1) * ((2 * c + 1) * b) * ((2 * d + 1) * b)
            = A * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) * b ^ 2 := by ring
          _ = B * b * c * d * b ^ 2 := by rw [hAB]
          _ = B * b ^ 3 * (c * d) := by ring
      rw [hEq] at hm1
      have : B * b ^ 3 * (c * d) ≤ A * (2 * b + 1) ^ 3 * (c * d) := by
        calc B * b ^ 3 * (c * d) ≤ A * (2 * b + 1) * ((2 * b + 1) * c) * ((2 * b + 1) * d) := hm1
          _ = A * (2 * b + 1) ^ 3 * (c * d) := by ring
      exact Nat.le_of_mul_le_mul_right this hcd_pos
  rcases ha_cases with rfl | rfl | rfl | rfl
  · have hbds := hb_bds 23 187 (by norm_num) (by linarith only [h])
    have hb_lo : 31 ≤ b := by omega
    have hb_hi : b ≤ 92 := by
      by_contra hx
      push_neg at hx
      have e1 := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt hx)
      have e2 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
      nlinarith [hbds.2]
    interval_cases b <;> (try (norm_num at hb; done)) <;> (try omega)
    all_goals
      exact four_check _ _ 246 c d hcd hc3 h
        (fun x hx => by
          by_contra h1
          push_neg at h1
          nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
        (by decide +kernel)
  · have hbds := hb_bds 35 289 (by norm_num) (by linarith only [h])
    have hb_lo : 18 ≤ b := by omega
    have hb_hi : b ≤ 47 := by
      by_contra hx
      push_neg at hx
      have e1 := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt hx)
      have e2 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
      nlinarith [hbds.2]
    interval_cases b <;> (try (norm_num at hb; done)) <;> (try omega)
    all_goals
      exact four_check _ _ 98 c d hcd hc3 h
        (fun x hx => by
          by_contra h1
          push_neg at h1
          nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
        (by decide +kernel)
  · have hbds := hb_bds 47 391 (by norm_num) (by linarith only [h])
    have hb_lo : 24 ≤ b := by omega
    have hb_hi : b ≤ 38 := by
      by_contra hx
      push_neg at hx
      have e1 := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt hx)
      have e2 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
      nlinarith [hbds.2]
    interval_cases b <;> (try (norm_num at hb; done)) <;> (try omega)
    all_goals
      exact four_check _ _ 45 c d hcd hc3 h
        (fun x hx => by
          by_contra h1
          push_neg at h1
          nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
        (by decide +kernel)
  · have hbds := hb_bds 59 493 (by norm_num) (by linarith only [h])
    have hb_hi : b ≤ 34 := by
      by_contra hx
      push_neg at hx
      have e1 := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt hx)
      have e2 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
      nlinarith [hbds.2]
    interval_cases b <;> (try (norm_num at hb; done)) <;> omega

private lemma no_four_primes {r1 r2 p q : ℕ}
    (h1 : r1.Prime) (h2 : r2.Prime) (h3 : p.Prime) (h4 : q.Prime)
    (hl1 : 11 ≤ r1) (hl2 : 11 ≤ r2) (hl3 : 11 ≤ p) (hl4 : 11 ≤ q)
    (hn12 : r1 ≠ r2) (hn13 : r1 ≠ p) (hn14 : r1 ≠ q)
    (hn23 : r2 ≠ p) (hn24 : r2 ≠ q) (hn34 : p ≠ q)
    (hm1 : r1 % 3 = 2) (hm2 : r2 % 3 = 2) (hm3 : p % 3 = 2) (hm4 : q % 3 = 2)
    (h : (2 * r1 + 1) * (2 * r2 + 1) * (2 * p + 1) * (2 * q + 1) = 17 * r1 * r2 * p * q) : False := by
  -- Sort the four distinct numbers using a simple nested case split on order
  have sort2 : ∀ a b : ℕ, a.Prime → b.Prime → 11 ≤ a → 11 ≤ b → a ≠ b → a % 3 = 2 → b % 3 = 2 →
      (a < b → (2 * a + 1) * (2 * b + 1) * (2 * p + 1) * (2 * q + 1) = 17 * a * b * p * q → False) →
      (b < a → (2 * b + 1) * (2 * a + 1) * (2 * p + 1) * (2 * q + 1) = 17 * b * a * p * q → False) →
      (2 * a + 1) * (2 * b + 1) * (2 * p + 1) * (2 * q + 1) = 17 * a * b * p * q → False := by
    intro a b _ _ _ _ hab _ _ f1 f2 heq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact f1 hlt heq
    · exact f2 hgt (by linarith only [heq])
  -- Helper: insert into sorted triple
  have ins : ∀ a b c d : ℕ, a.Prime → b.Prime → c.Prime → d.Prime →
      11 ≤ a → 11 ≤ b → 11 ≤ c → 11 ≤ d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a % 3 = 2 → b % 3 = 2 → c % 3 = 2 → d % 3 = 2 →
      (2 * a + 1) * (2 * b + 1) * (2 * c + 1) * (2 * d + 1) = 17 * a * b * c * d → False := by
    intro a b c d pa pb pc pd la lb lc ld nab nac nad nbc nbd ncd ma mb mc md heq
    -- Sort (a, b) and (c, d) then merge
    suffices ∀ x y z w : ℕ, x.Prime → y.Prime → z.Prime → w.Prime →
        11 ≤ x → 11 ≤ z → x < y → z < w → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
        x % 3 = 2 → y % 3 = 2 → z % 3 = 2 → w % 3 = 2 →
        (2 * x + 1) * (2 * y + 1) * (2 * z + 1) * (2 * w + 1) = 17 * x * y * z * w → False by
      rcases lt_or_gt_of_ne nab with hxy | hxy <;> rcases lt_or_gt_of_ne ncd with hzw | hzw
      · exact this a b c d pa pb pc pd la lc hxy hzw nac nad nbc nbd ma mb mc md heq
      · exact this a b d c pa pb pd pc la ld hxy hzw nad nac nbd nbc ma mb md mc (by linarith only [heq])
      · exact this b a c d pb pa pc pd lb lc hxy hzw nbc nbd nac nad mb ma mc md (by linarith only [heq])
      · exact this b a d c pb pa pd pc lb ld hxy hzw nbd nbc nad nac mb ma md mc (by linarith only [heq])
    intro x y z w px py pz pw lx lz hxy hzw nxz nxw nyz nyw mx my mz mw heq2
    rcases lt_or_gt_of_ne nxz with hxz | hxz
    · rcases lt_or_gt_of_ne nyz with hyz | hyz
      · exact no_four_primes_sorted px py pz pw lx hxy hyz hzw mx my mz heq2
      · rcases lt_or_gt_of_ne nyw with hyw | hyw
        · exact no_four_primes_sorted px pz py pw lx hxz hyz hyw mx mz my (by linarith only [heq2])
        · exact no_four_primes_sorted px pz pw py lx hxz hzw hyw mx mz mw (by linarith only [heq2])
    · rcases lt_or_gt_of_ne nxw with hxw | hxw
      · rcases lt_or_gt_of_ne nyw with hyw | hyw
        · exact no_four_primes_sorted pz px py pw lz hxz hxy hyw mz mx my (by linarith only [heq2])
        · exact no_four_primes_sorted pz px pw py lz hxz hxw hyw mz mx mw (by linarith only [heq2])
      · exact no_four_primes_sorted pz pw px py lz hzw hxw hxy mz mw mx (by linarith only [heq2])
  exact ins r1 r2 p q h1 h2 h3 h4 hl1 hl2 hl3 hl4 hn12 hn13 hn14 hn23 hn24 hn34 hm1 hm2 hm3 hm4 h

private lemma no_r_pow_four_sorted {r p q : ℕ}
    (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr17 : 17 ≤ r) (hp11 : 11 ≤ p) (hpq : p < q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hp3 : p % 3 = 2) (hr9 : r % 9 ≠ 4)
    (h : (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1) =
      21 * r ^ 4 * p * q) : False := by
  have hcop : r.Coprime (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) := by
    rw [hr.coprime_iff_not_dvd]
    intro hdvd
    have hrest : r ∣ 5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r := by
      refine ⟨5 * r ^ 3 + 4 * r ^ 2 + 3 * r + 2, by ring⟩
    exact hr.not_dvd_one ((Nat.dvd_add_right hrest).mp hdvd)
  have hr4_dvd : r ^ 4 ∣ (2 * p + 1) * (2 * q + 1) := by
    have hd : r ^ 4 ∣ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * ((2 * p + 1) * (2 * q + 1)) :=
      ⟨21 * p * q, by linarith only [h]⟩
    exact (hcop.pow_left 4).dvd_of_dvd_mul_left hd
  by_cases hp_eq : p = 11
  · subst hp_eq
    have heq : 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * q + 1) = 231 * r ^ 4 * q := by
      linarith only [h]
    by_cases hrl : r ≤ 184
    · have hr4 : r ^ 4 ≤ 184 * r ^ 3 :=
        calc r ^ 4 = r * r ^ 3 := by ring
          _ ≤ 184 * r ^ 3 := Nat.mul_le_mul_right (r ^ 3) hrl
      have hge : 231 * r ^ 4 ≤ 2 * 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) := by
        omega
      have hq' := Nat.mul_le_mul_right q hge
      have hf1 : 1 ≤ 5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1 := by omega
      have hexp : 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * q + 1) =
          2 * 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * q +
            23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) := by ring
      first | omega | linarith
    · push_neg at hrl
      have hrl' : 185 ≤ r := hrl
      have hcop23 : r.Coprime 23 := (Nat.coprime_primes hr (by norm_num)).mpr (by omega)
      have hq_dvd : r ^ 4 ∣ 2 * q + 1 := (hcop23.pow_left 4).dvd_of_dvd_mul_left hr4_dvd
      have hq_lb : r ^ 4 ≤ 2 * q + 1 := Nat.le_of_dvd (by omega) hq_dvd
      have hr4pos : 0 < r ^ 4 := by positivity
      have hqpos : 0 < q := by omega
      obtain ⟨S, hS⟩ : ∃ S, r ^ 4 = S + 1 := ⟨r ^ 4 - 1, by omega⟩
      have hyb : (2 * q + 1) * S ≤ 2 * r ^ 4 * q := by
        have e1 : (2 * q + 1) * S = 2 * (q * S) + S := by ring
        have e2 : 2 * (S + 1) * q = 2 * (q * S) + 2 * q := by ring
        have e3 : 2 * r ^ 4 * q = 2 * (S + 1) * q := by rw [hS]
        omega
      have hbig : 231 * S * (r ^ 4 * q) ≤
          46 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 4 * q) := by
        have h1 := Nat.mul_le_mul_left (23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1)) hyb
        calc 231 * S * (r ^ 4 * q) = S * (231 * r ^ 4 * q) := by ring
          _ = S * (23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * q + 1)) := by
            rw [heq]
          _ = 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * ((2 * q + 1) * S) := by ring
          _ ≤ 23 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * r ^ 4 * q) := h1
          _ = 46 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 4 * q) := by ring
      have hcore : 231 * S ≤ 46 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) :=
        Nat.le_of_mul_le_mul_right hbig (Nat.mul_pos hr4pos hqpos)
      have c2 : 185 * r ≤ r ^ 2 :=
        calc 185 * r ≤ r * r := Nat.mul_le_mul_right r hrl'
          _ = r ^ 2 := by ring
      have c3 : 185 * r ^ 2 ≤ r ^ 3 :=
        calc 185 * r ^ 2 ≤ r * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) hrl'
          _ = r ^ 3 := by ring
      have c4 : 185 * r ^ 3 ≤ r ^ 4 :=
        calc 185 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right (r ^ 3) hrl'
          _ = r ^ 4 := by ring
      omega
  · have hp17 : 17 ≤ p := by
      by_contra hc
      push_neg at hc
      have : 11 < p := by omega
      interval_cases p <;> first | omega | (norm_num at hp; done)
    by_cases hrl : 41 ≤ r
    · have hchain2 : 41 * r ≤ r ^ 2 :=
        calc 41 * r ≤ r * r := Nat.mul_le_mul_right r hrl
          _ = r ^ 2 := by ring
      have hchain3 : 41 * r ^ 2 ≤ r ^ 3 :=
        calc 41 * r ^ 2 ≤ r * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) hrl
          _ = r ^ 3 := by ring
      have hchain4 : 41 * r ^ 3 ≤ r ^ 4 :=
        calc 41 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right (r ^ 3) hrl
          _ = r ^ 4 := by ring
      have hr2pos : 0 < r ^ 2 := by positivity
      have hr4pos : 0 < r ^ 4 := by positivity
      have hppos : 0 < p := by omega
      have hqpos : 0 < q := by omega
      -- one-divisor case: 2q+1 is at least r^4
      have key4 : r ^ 4 ≤ 2 * q + 1 → False := by
        intro hy
        obtain ⟨S, hS⟩ : ∃ S, r ^ 4 = S + 1 := ⟨r ^ 4 - 1, by omega⟩
        have hyS : S ≤ 2 * q := by omega
        have hxb : (2 * p + 1) * 17 ≤ 35 * p := by omega
        have hyb : (2 * q + 1) * S ≤ 2 * r ^ 4 * q := by
          have e1 : (2 * q + 1) * S = 2 * (q * S) + S := by ring
          have e2 : 2 * (S + 1) * q = 2 * (q * S) + 2 * q := by ring
          have e3 : 2 * r ^ 4 * q = 2 * (S + 1) * q := by rw [hS]
          omega
        have hcomb : 17 * S * ((2 * p + 1) * (2 * q + 1)) ≤ 70 * r ^ 4 * (p * q) := by
          calc 17 * S * ((2 * p + 1) * (2 * q + 1))
              = ((2 * p + 1) * 17) * ((2 * q + 1) * S) := by ring
            _ ≤ (35 * p) * (2 * r ^ 4 * q) := Nat.mul_le_mul hxb hyb
            _ = 70 * r ^ 4 * (p * q) := by ring
        have hbig : 357 * S * (r ^ 4 * (p * q)) ≤
            70 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 4 * (p * q)) := by
          have h1 := Nat.mul_le_mul_left (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) hcomb
          have h2 : (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) *
                (17 * S * ((2 * p + 1) * (2 * q + 1))) =
              17 * S * ((5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1)) := by
            ring
          rw [h2, h] at h1
          calc 357 * S * (r ^ 4 * (p * q)) = 17 * S * (21 * r ^ 4 * p * q) := by ring
            _ ≤ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (70 * r ^ 4 * (p * q)) := h1
            _ = 70 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 4 * (p * q)) := by ring
        have hcore : 357 * S ≤ 70 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) :=
          Nat.le_of_mul_le_mul_right hbig (Nat.mul_pos hr4pos (Nat.mul_pos hppos hqpos))
        omega
      by_cases hdp : r ∣ 2 * p + 1
      · by_cases hdq : r ∣ 2 * q + 1
        · -- both divisible by r: 2p+1 ≥ r and 2q+1 ≥ r^2
          have hp_r : r ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) hdp
          have hq_r2 : r ^ 2 ≤ 2 * q + 1 := by
            by_contra hc
            push_neg at hc
            have hnp : ¬ r ^ 2 ∣ 2 * p + 1 := fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega
            have hnq : ¬ r ^ 2 ∣ 2 * q + 1 := fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega
            haveI : Fact r.Prime := ⟨hr⟩
            have hvp : padicValNat r (2 * p + 1) ≤ 1 := by
              by_contra hgt
              push_neg at hgt
              exact hnp ((padicValNat_dvd_iff_le (by omega)).mpr hgt)
            have hvq : padicValNat r (2 * q + 1) ≤ 1 := by
              by_contra hgt
              push_neg at hgt
              exact hnq ((padicValNat_dvd_iff_le (by omega)).mpr hgt)
            have h4le : 4 ≤ padicValNat r ((2 * p + 1) * (2 * q + 1)) :=
              (padicValNat_dvd_iff_le (by positivity)).mp hr4_dvd
            rw [padicValNat.mul (by omega) (by omega)] at h4le
            omega
          obtain ⟨S, hS⟩ : ∃ S, r ^ 2 = S + 1 := ⟨r ^ 2 - 1, by omega⟩
          have hp20 : 20 ≤ p := by omega
          have hxb : (2 * p + 1) * 20 ≤ 41 * p := by omega
          have hyb : (2 * q + 1) * S ≤ 2 * r ^ 2 * q := by
            have e1 : (2 * q + 1) * S = 2 * (q * S) + S := by ring
            have e2 : 2 * (S + 1) * q = 2 * (q * S) + 2 * q := by ring
            have e3 : 2 * r ^ 2 * q = 2 * (S + 1) * q := by rw [hS]
            omega
          have hcomb : 20 * S * ((2 * p + 1) * (2 * q + 1)) ≤ 82 * r ^ 2 * (p * q) := by
            calc 20 * S * ((2 * p + 1) * (2 * q + 1))
                = ((2 * p + 1) * 20) * ((2 * q + 1) * S) := by ring
              _ ≤ (41 * p) * (2 * r ^ 2 * q) := Nat.mul_le_mul hxb hyb
              _ = 82 * r ^ 2 * (p * q) := by ring
          have hbig : 420 * (S * r ^ 2) * (r ^ 2 * (p * q)) ≤
              82 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 2 * (p * q)) := by
            have h1 := Nat.mul_le_mul_left (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) hcomb
            have h2 : (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) *
                  (20 * S * ((2 * p + 1) * (2 * q + 1))) =
                20 * S * ((5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1)) := by
              ring
            rw [h2, h] at h1
            calc 420 * (S * r ^ 2) * (r ^ 2 * (p * q)) = 20 * S * (21 * r ^ 4 * p * q) := by ring
              _ ≤ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (82 * r ^ 2 * (p * q)) := h1
              _ = 82 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (r ^ 2 * (p * q)) := by ring
          have hcore : 420 * (S * r ^ 2) ≤ 82 * (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) :=
            Nat.le_of_mul_le_mul_right hbig (Nat.mul_pos hr2pos (Nat.mul_pos hppos hqpos))
          have hSr : S * r ^ 2 + r ^ 2 = r ^ 4 := by
            have e : (S + 1) * r ^ 2 = S * r ^ 2 + r ^ 2 := by ring
            have e2 : r ^ 2 * r ^ 2 = r ^ 4 := by ring
            rw [← hS] at e
            omega
          omega
        · have hcopq : r.Coprime (2 * q + 1) := hr.coprime_iff_not_dvd.mpr hdq
          have hp4 : r ^ 4 ∣ 2 * p + 1 := (hcopq.pow_left 4).dvd_of_dvd_mul_right hr4_dvd
          have hp_lb : r ^ 4 ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) hp4
          exact key4 (by omega)
      · have hcopp : r.Coprime (2 * p + 1) := hr.coprime_iff_not_dvd.mpr hdp
        have hq4 : r ^ 4 ∣ 2 * q + 1 := (hcopp.pow_left 4).dvd_of_dvd_mul_left hr4_dvd
        exact key4 (Nat.le_of_dvd (by omega) hq4)
    · push_neg at hrl
      have hr_cases : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 37 := by
        interval_cases r <;> first | (simp; done) | omega | (norm_num at hr; done)
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl
      · exact pair_check 438159 1753941 1343 p q (by norm_num) hpq hp3
          (by norm_num at h; linarith only [h])
          (fun x hx => by
            by_contra h1
            push_neg at h1
            nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
          (by decide +kernel)
      · exact pair_check 680163 2736741 169 p q (by norm_num) hpq hp3
          (by norm_num at h; linarith only [h])
          (fun x hx => by
            by_contra h1
            push_neg at h1
            nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
          (by decide +kernel)
      · exact pair_check 1449507 5876661 73 p q (by norm_num) hpq hp3
          (by norm_num at h; linarith only [h])
          (fun x hx => by
            by_contra h1
            push_neg at h1
            nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
          (by decide +kernel)
      · exact pair_check 3636543 14852901 47 p q (by norm_num) hpq hp3
          (by norm_num at h; linarith only [h])
          (fun x hx => by
            by_contra h1
            push_neg at h1
            nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
          (by decide +kernel)
      · exact pair_check 9577599 39357381 36 p q (by norm_num) hpq hp3
          (by norm_num at h; linarith only [h])
          (fun x hx => by
            by_contra h1
            push_neg at h1
            nlinarith [Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)])
          (by decide +kernel)

private lemma fpow4_mod3 {r : ℕ} (hr : r % 3 ≠ 0) :
    (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) % 3 = 0 := by
  have : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h | h <;>
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

private lemma fpow4_mod9_ne4 {r : ℕ} (h : (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) % 9 ≠ 0) :
    r % 9 ≠ 4 := by
  intro hr4
  apply h
  simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hr4]

private lemma card_primeFactors_eq_one {m : ℕ} (hm : 1 < m) (h : m.primeFactors.card = 1) :
    ∃ r e : ℕ, r.Prime ∧ 1 ≤ e ∧ m = r ^ e := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h
  have hrm : r ∈ m.primeFactors := hr ▸ Finset.mem_singleton_self r
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
  have he : 1 ≤ m.factorization r :=
    Nat.Prime.factorization_pos_of_dvd hrp (by omega) (Nat.dvd_of_mem_primeFactors hrm)
  have hprod : ∏ x ∈ m.primeFactors, x ^ m.factorization x = m := by
    have := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    simpa [Finsupp.prod, Nat.support_factorization] using this
  rw [hr, Finset.prod_singleton] at hprod
  exact ⟨r, m.factorization r, hrp, he, hprod.symm⟩

private lemma card_primeFactors_eq_two_sqf {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m)
    (h : m.primeFactors.card = 2) :
    ∃ r1 r2 : ℕ, r1.Prime ∧ r2.Prime ∧ r1 ≠ r2 ∧ m = r1 * r2 := by
  obtain ⟨r1, r2, hne, hr⟩ := Finset.card_eq_two.mp h
  have hm1 : r1 ∈ m.primeFactors := hr ▸ Finset.mem_insert_self r1 {r2}
  have hm2 : r2 ∈ m.primeFactors := hr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r2)
  have hp1 : r1.Prime := Nat.prime_of_mem_primeFactors hm1
  have hp2 : r2.Prime := Nat.prime_of_mem_primeFactors hm2
  have hfac : ∀ r ∈ m.primeFactors, m.factorization r = 1 := by
    intro r hrm
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hpos : 0 < m.factorization r :=
      Nat.Prime.factorization_pos_of_dvd hrp hm (Nat.dvd_of_mem_primeFactors hrm)
    have hle : m.factorization r ≤ 1 := by
      by_contra hc; push_neg at hc
      have h2 : r * r ∣ m := by
        have := Nat.pow_dvd_of_le_of_pow_dvd hc (Nat.ordProj_dvd m r)
        simpa [sq] using this
      exact hrp.not_isUnit (hsq r h2)
    omega
  have hprod : ∏ x ∈ m.primeFactors, x ^ m.factorization x = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    simpa [Finsupp.prod, Nat.support_factorization] using this
  rw [hr, Finset.prod_pair hne, hfac r1 hm1, hfac r2 hm2, pow_one, pow_one] at hprod
  exact ⟨r1, r2, hp1, hp2, hne, hprod.symm⟩

/-- Odd squarefree cofactors with at least three prime factors cannot yield a fixed point
when multiplied by two distinct primes coprime to the cofactor. -/
def H1 : Prop := ∀ m p q : ℕ, Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * 2 ^ m.primeFactors.card + 1) * m * p * q

/-- Prime-power cofactors with exponent at least eight congruent to 0 or 1 mod 4
(and not 5 mod 6) cannot yield a fixed point with two distinct primes. -/
def H2 : Prop := ∀ r e p q : ℕ, r.Prime → 8 ≤ e → (e % 4 = 0 ∨ e % 4 = 1) →
  e % 6 ≠ 5 → 4 * e < r → p.Prime → q.Prime → p ≠ r → q ≠ r → p ≠ q →
  2 * (e + 1) < p → 2 * (e + 1) < q →
  (e % 3 ≠ 1 → p % 3 = 2 ∧ q % 3 = 2) →
  r ^ e ∣ (2 * p + 1) * (2 * q + 1) →
  (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * (e + 1) + 1) * r ^ e * p * q

/-- Mixed non-squarefree cofactors with at least two prime factors and every
exponent congruent to 0 or 1 mod 4 cannot yield a fixed point with two distinct primes. -/
def H3 : Prop := ∀ m p q : ℕ, ¬ Squarefree m → 2 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * m.divisors.card + 1) * m * p * q

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R1.H2 := by
  intro h1 h2 h3 m hm hsmall
  dsimp only
  intro u hu_mem hdu hdv hp hq hmp hmpq
  have hm0 : m ≠ 0 := by omega
  set F := a m + m * m.divisors.card with hF_def
  set D := m - 4 * a m with hD_def
  set C := F * m * (4 * m.divisors.card + 1) with hC_def
  set v := C / u with hv_def
  set p := (u + 2 * F) / D with hp_def
  set q := (v + 2 * F) / D with hq_def
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hsmall
  have hD_add : D + 4 * a m = m := Nat.sub_add_cancel hsmall.le
  have hF_sum : F = ∑ d ∈ m.divisors, d * d.divisors.card := (full_eq hm0).symm
  have htau_pos : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨m, Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩⟩
  have htau_ge2 : 2 ≤ m.divisors.card := by
    have h1m : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
    have hmm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    exact Finset.one_lt_card.mpr ⟨1, h1m, m, hmm, by omega⟩
  have hu_dvd : u ∣ C := Nat.dvd_of_mem_divisors hu_mem
  have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu_mem
  have huv : u * v = C := Nat.mul_div_cancel' hu_dvd
  have hDp : D * p = u + 2 * F := Nat.mul_div_cancel' hdu
  have hDq : D * q = v + 2 * F := Nat.mul_div_cancel' hdv
  have hmq : m.Coprime q := (Nat.coprime_mul_iff_left.mp hmpq).1
  have hpq_cop : p.Coprime q := (Nat.coprime_mul_iff_left.mp hmpq).2
  have hpq_ne : p ≠ q := by
    intro heq
    rw [heq] at hpq_cop
    exact hq.ne_one ((Nat.coprime_self q).mp hpq_cop)
  -- Key algebraic identity: F * (2p+1) * (2q+1) = (4*tau(m)+1) * m * p * q
  have h4F : 4 * F + D = m * (4 * m.divisors.card + 1) := by
    rw [hF_def]; linarith only [hD_add]
  have hrel : D * p * q = F * (2 * p + 2 * q + 1) := by
    have hprod : (u + 2 * F) * (v + 2 * F) = D * (D * p * q) := by
      rw [← hDp, ← hDq]; ring
    have hCeq : u * v = F * (4 * F + D) := by
      rw [huv, hC_def, h4F]; ring
    have hexp : (u + 2 * F) * (v + 2 * F) + 4 * F * F =
        u * v + 2 * F * (u + 2 * F) + 2 * F * (v + 2 * F) := by ring
    rw [hprod, hCeq, ← hDp, ← hDq] at hexp
    have hmul : D * (D * p * q) = D * (F * (2 * p + 2 * q + 1)) := by linarith [hexp]
    exact Nat.eq_of_mul_eq_mul_left hD_pos hmul
  have hkey : F * (2 * p + 1) * (2 * q + 1) = (4 * m.divisors.card + 1) * m * p * q := by
    have e1 : F * (2 * p + 1) * (2 * q + 1) = 4 * F * (p * q) + F * (2 * p + 2 * q + 1) := by
      ring
    have e2 : (4 * F + D) * (p * q) = (4 * m.divisors.card + 1) * m * p * q := by
      rw [h4F]; ring
    rw [e1, ← hrel]
    linarith [e2]
  -- Lower bounds on all primes dividing m, and on p and q
  have hr_gt : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r := fun r hr =>
    prime_dvd_gt hm0 hsmall (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have ham_pos : 0 < a m := by
    have h1mem : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd m, hm⟩
    have hle : 1 * (1 : ℕ).divisors.card ≤ a m :=
      Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun x _ => Nat.zero_le _) h1mem
    have h1 : 1 * (1 : ℕ).divisors.card = 1 := by simp
    omega
  have hF_gt : m * m.divisors.card < F := by omega
  have hF_pos : 0 < F := by omega
  have hD_lt : D < m := by omega
  have hp_gt : 2 * m.divisors.card < p := by
    have h0 : 0 < F * (2 * p + 1) := Nat.mul_pos hF_pos (by omega)
    have h1 : 2 * F * q < D * p * q := by linarith [hrel, h0]
    have h2 : 2 * F < D * p := Nat.lt_of_mul_lt_mul_right h1
    have h4 : D * p ≤ m * p := Nat.mul_le_mul_right p hD_lt.le
    have h5 : m * (2 * m.divisors.card) < m * p := by linarith [hF_gt]
    exact Nat.lt_of_mul_lt_mul_left h5
  have hq_gt : 2 * m.divisors.card < q := by
    have h0 : 0 < F * (2 * q + 1) := Nat.mul_pos hF_pos (by omega)
    have h1 : 2 * F * p < D * q * p := by linarith [hrel, h0]
    have h2 : 2 * F < D * q := Nat.lt_of_mul_lt_mul_right h1
    have h4 : D * q ≤ m * q := Nat.mul_le_mul_right q hD_lt.le
    have h5 : m * (2 * m.divisors.card) < m * q := by linarith [hF_gt]
    exact Nat.lt_of_mul_lt_mul_left h5
  have hm_odd : m % 2 = 1 := by
    by_contra hc
    have h2dvd : 2 ∣ m := by omega
    have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h2dvd, hm0⟩
    have := hr_gt 2 h2mem
    omega
  have hF_odd : F % 2 = 1 := by
    have hp2 : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
    have hq2 : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
    have hodd : Odd (F * (2 * p + 1) * (2 * q + 1)) := by
      rw [hkey]
      exact Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr (by omega),
        Nat.odd_iff.mpr hm_odd⟩, Nat.odd_iff.mpr hp2⟩, Nat.odd_iff.mpr hq2⟩
    exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hodd).1).1
  -- 2-adic constraint: every exponent of m is 0 or 1 mod 4
  have hexp_mod4 : ∀ r ∈ m.primeFactors,
      m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1 := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrodd : r % 2 = 1 := by
      have := hr_gt r hr
      rcases hrp.eq_two_or_odd with rfl | h <;> omega
    have hfodd : (∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j) % 2 = 1 := by
      have hdvd : (∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j) ∣ F := by
        rw [hF_sum, full_eq_prod_primeFactors hm0]
        exact Finset.dvd_prod_of_mem _ hr
      obtain ⟨k, hk⟩ := hdvd
      have hoF : Odd F := Nat.odd_iff.mpr hF_odd
      rw [hk] at hoF
      exact Nat.odd_iff.mp (Nat.odd_mul.mp hoF).1
    exact exp_mod4_of_fpow_odd hrodd hfodd
  -- 3-adic constraint when tau(m) % 3 ≠ 2
  have hmod3 : m.divisors.card % 3 ≠ 2 →
      p % 3 = 2 ∧ q % 3 = 2 ∧
      ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
        (m.factorization r = 1 → r % 3 = 2) := by
    intro htau3
    have h3_ndvd_rhs : ¬ 3 ∣ (4 * m.divisors.card + 1) * m * p * q := by
      intro hd
      have h3p : Nat.Prime 3 := by norm_num
      have hd1 : 3 ∣ 4 * m.divisors.card + 1 ∨ 3 ∣ m ∨ 3 ∣ p ∨ 3 ∣ q := by
        rcases h3p.dvd_mul.mp hd with h123 | h4
        · rcases h3p.dvd_mul.mp h123 with h12 | h3
          · rcases h3p.dvd_mul.mp h12 with h1' | h2'
            · exact Or.inl h1'
            · exact Or.inr (Or.inl h2')
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      rcases hd1 with h1' | h2' | h3' | h4'
      · omega
      · have h3m : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨h3p, h2', hm0⟩
        have := hr_gt 3 h3m; omega
      · have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq h3p hp).mp h3'; omega
      · have h3eq : 3 = q := (Nat.prime_dvd_prime_iff_eq h3p hq).mp h4'; omega
    have h3_ndvd_lhs : ¬ 3 ∣ F * (2 * p + 1) * (2 * q + 1) := by
      rw [hkey]; exact h3_ndvd_rhs
    have h3_nf : ¬ 3 ∣ F := fun hd => h3_ndvd_lhs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    have h3_np : ¬ 3 ∣ 2 * p + 1 := fun hd => h3_ndvd_lhs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have h3_nq : ¬ 3 ∣ 2 * q + 1 := fun hd => h3_ndvd_lhs (dvd_mul_of_dvd_right hd _)
    have hp3 : p % 3 = 2 := by
      have hp_ne : p ≠ 3 := by omega
      have : p % 3 ≠ 0 := fun hz => hp_ne ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
      omega
    have hq3 : q % 3 = 2 := by
      have hq_ne : q ≠ 3 := by omega
      have : q % 3 ≠ 0 := fun hz => hq_ne ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero hz)).symm
      omega
    refine ⟨hp3, hq3, ?_⟩
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr5 : 5 ≤ r := by have := hr_gt r hr; omega
    have hr3_ne : r % 3 ≠ 0 := fun hz => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hndvd_f : ¬ 3 ∣ ∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j := by
      intro hd
      apply h3_nf
      rw [hF_sum, full_eq_prod_primeFactors hm0]
      exact dvd_trans hd (Finset.dvd_prod_of_mem _ hr)
    constructor
    · intro he5
      exact hndvd_f (Nat.dvd_of_mod_eq_zero (fpow_mod3_eq_five hr3_ne he5))
    · intro he1
      rw [he1] at hndvd_f
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one] at hndvd_f
      omega
  -- Split into squarefree vs non-squarefree, and prime factors count
  by_cases hsq : Squarefree m
  · have htau_eq : m.divisors.card = 2 ^ m.primeFactors.card := card_divisors_squarefree hm0 hsq
    have hF_sq : F = ∏ r ∈ m.primeFactors, (2 * r + 1) := by
      rw [hF_sum, full_squarefree hm0 hsq]
    have hcard_pos : 1 ≤ m.primeFactors.card := by
      have hne : m.primeFactors.Nonempty := by
        obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, hm0⟩⟩
      exact Finset.card_pos.mpr hne
    by_cases hc1 : m.primeFactors.card = 1
    · obtain ⟨r, e, hrp, he, hmeq⟩ := card_primeFactors_eq_one hm hc1
      have he1 : e = 1 := by
        by_contra hc; have h2e : 2 ≤ e := by omega
        have : r * r ∣ m := by
          rw [hmeq]
          exact dvd_trans (by simpa [sq] using Nat.pow_dvd_pow r h2e) (dvd_refl _)
        exact hrp.not_isUnit (hsq r this)
      rw [he1, pow_one] at hmeq
      subst m
      have htau2 : r.divisors.card = 2 := by simp [hrp.divisors, Ne.symm hrp.ne_one]
      have hF2 : F = 2 * r + 1 := by
        rw [hF_sq, hrp.primeFactors, Finset.prod_singleton]
      have hr5 : 5 ≤ r := by
        have := hr_gt r (by simp [hrp.primeFactors]); omega
      have hp5 : 5 ≤ p := by omega
      have hq5 : 5 ≤ q := by omega
      have hrp_ne : r ≠ p := fun heq => by
        rw [heq] at hmp
        exact hp.ne_one ((Nat.coprime_self p).mp hmp)
      have hrq_ne : r ≠ q := fun heq => by
        rw [heq] at hmq
        exact hq.ne_one ((Nat.coprime_self q).mp hmq)
      rw [hF2, htau2] at hkey
      exact no_three_primes hrp hp hq hr5 hp5 hq5 hrp_ne hrq_ne hpq_ne (by linarith only [hkey])
    · by_cases hc2 : m.primeFactors.card = 2
      · obtain ⟨r1, r2, hr1, hr2, hr12, hmeq⟩ := card_primeFactors_eq_two_sqf hm0 hsq hc2
        have htau4 : m.divisors.card = 4 := by rw [htau_eq, hc2]; norm_num
        have h3 := hmod3 (by rw [htau4]; norm_num)
        have hm1_mem : r1 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr1, ⟨r2, hmeq⟩, hm0⟩
        have hm2_mem : r2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr2, ⟨r1, by linarith only [hmeq]⟩, hm0⟩
        have hfac1 : m.factorization r1 = 1 := by
          have h0 : r2.factorization r1 = 0 := Nat.factorization_eq_zero_of_not_dvd
            (fun hd => hr12 ((Nat.prime_dvd_prime_iff_eq hr1 hr2).mp hd))
          have hs := hr1.factorization_self
          rw [hmeq, Nat.factorization_mul hr1.ne_zero hr2.ne_zero, Finsupp.add_apply]
          omega
        have hfac2 : m.factorization r2 = 1 := by
          have h0 : r1.factorization r2 = 0 := Nat.factorization_eq_zero_of_not_dvd
            (fun hd => hr12 ((Nat.prime_dvd_prime_iff_eq hr2 hr1).mp hd).symm)
          have hs := hr2.factorization_self
          rw [hmeq, Nat.factorization_mul hr1.ne_zero hr2.ne_zero, Finsupp.add_apply]
          omega
        have hr1_3 : r1 % 3 = 2 := (h3.2.2 r1 hm1_mem).2 hfac1
        have hr2_3 : r2 % 3 = 2 := (h3.2.2 r2 hm2_mem).2 hfac2
        have hF2 : F = (2 * r1 + 1) * (2 * r2 + 1) := by
          rw [hF_sq]
          have hs : m.primeFactors = {r1, r2} := by
            rw [hmeq, Nat.primeFactors_mul hr1.ne_zero hr2.ne_zero, hr1.primeFactors, hr2.primeFactors]
            first | rfl | (ext x; simp)
          rw [hs, Finset.prod_pair hr12]
        have hl1 : 11 ≤ r1 := by have := hr_gt r1 hm1_mem; omega
        have hl2 : 11 ≤ r2 := by have := hr_gt r2 hm2_mem; omega
        have hl3 : 11 ≤ p := by have := h3.1; omega
        have hl4 : 11 ≤ q := by have := h3.2.1; omega
        have hr1p : r1 ≠ p := fun heq => by
          have hd : p ∣ m := by rw [← heq]; exact ⟨r2, hmeq⟩
          exact hp.ne_one (Nat.Coprime.eq_one_of_dvd hmp.symm hd)
        have hr1q : r1 ≠ q := fun heq => by
          have hd : q ∣ m := by rw [← heq]; exact ⟨r2, hmeq⟩
          exact hq.ne_one (Nat.Coprime.eq_one_of_dvd hmq.symm hd)
        have hr2p : r2 ≠ p := fun heq => by
          have hd : p ∣ m := by rw [← heq]; exact ⟨r1, by rw [hmeq]; ring⟩
          exact hp.ne_one (Nat.Coprime.eq_one_of_dvd hmp.symm hd)
        have hr2q : r2 ≠ q := fun heq => by
          have hd : q ∣ m := by rw [← heq]; exact ⟨r1, by rw [hmeq]; ring⟩
          exact hq.ne_one (Nat.Coprime.eq_one_of_dvd hmq.symm hd)
        rw [hF2, htau4, hmeq] at hkey
        exact no_four_primes hr1 hr2 hp hq hl1 hl2 hl3 hl4 hr12 hr1p hr1q hr2p hr2q hpq_ne
          hr1_3 hr2_3 h3.1 h3.2.1 (by linarith only [hkey])
      · have hc3 : 3 ≤ m.primeFactors.card := by omega
        have heven3 : Even m.primeFactors.card →
            p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2 := by
          intro ⟨k, hk⟩
          have h2mod : (2 ^ m.primeFactors.card) % 3 = 1 := by
            rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
            norm_num
          have h3 := hmod3 (by rw [htau_eq, h2mod]; norm_num)
          refine ⟨h3.1, h3.2.1, ?_⟩
          intro r hr
          have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
          have h1 : m.factorization r = 1 := by
            have hpos : 0 < m.factorization r :=
              Nat.Prime.factorization_pos_of_dvd hrp hm0 (Nat.dvd_of_mem_primeFactors hr)
            have hle : m.factorization r ≤ 1 := by
              by_contra hc; push_neg at hc
              have h2d : r * r ∣ m := by
                have := Nat.pow_dvd_of_le_of_pow_dvd hc (Nat.ordProj_dvd m r)
                simpa [sq] using this
              exact hrp.not_isUnit (hsq r h2d)
            omega
          exact (h3.2.2 r hr).2 h1
        rw [hF_sq, htau_eq] at hkey
        exact h1 m p q hsq hc3 (fun r hr => htau_eq ▸ hr_gt r hr) hp hq hmp hmq hpq_ne
          (htau_eq ▸ hp_gt) (htau_eq ▸ hq_gt) heven3 hkey
  · have hcard_pos : 1 ≤ m.primeFactors.card := by
      have hne : m.primeFactors.Nonempty := by
        obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, hm0⟩⟩
      exact Finset.card_pos.mpr hne
    by_cases hc1 : m.primeFactors.card = 1
    · obtain ⟨r, e, hrp, he, hmeq⟩ := card_primeFactors_eq_one hm hc1
      have hfac_r : m.factorization r = e := by
        rw [hmeq, Nat.Prime.factorization_pow hrp, Finsupp.single_eq_same]
      have hrm : r ∈ m.primeFactors := by
        rw [hmeq, Nat.primeFactors_pow r (by omega), hrp.primeFactors]
        exact Finset.mem_singleton_self r
      have hmod4_e : e % 4 = 0 ∨ e % 4 = 1 := hfac_r ▸ hexp_mod4 r hrm
      have htau_e : m.divisors.card = e + 1 := by
        rw [hmeq, Nat.divisors_prime_pow hrp, Finset.card_map, Finset.card_range]
      have hF_e : F = ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
        rw [hF_sum, hmeq, full_prime_pow hrp]
      have hr4e : 4 * e < r := by
        have hlow : e * r ^ (e - 1) ≤ a (r ^ e) := by
          have hmem : r ^ (e - 1) ∈ (r ^ e).properDivisors := by
            rw [Nat.mem_properDivisors]
            exact ⟨Nat.pow_dvd_pow r (Nat.sub_le e 1), Nat.pow_lt_pow_right hrp.one_lt (by omega)⟩
          have hcard : (r ^ (e - 1)).divisors.card = e := by
            rw [Nat.divisors_prime_pow hrp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel he]
          have := Finset.single_le_sum (f := fun d => d * d.divisors.card)
            (fun x _ => Nat.zero_le _) hmem
          simp only [hcard] at this
          rw [mul_comm]
          exact this
        have hs : 4 * a (r ^ e) < r ^ e := hmeq ▸ hsmall
        have hmul : 4 * e * r ^ (e - 1) < r * r ^ (e - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel he]; linarith
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hre_dvd : r ^ e ∣ (2 * p + 1) * (2 * q + 1) := by
        rw [hF_e, htau_e, hmeq] at hkey
        have hd : r ^ e ∣ (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * ((2 * p + 1) * (2 * q + 1)) :=
          ⟨(4 * (e + 1) + 1) * p * q, by linarith only [hkey]⟩
        exact ((coprime_fpow hrp).pow_left e).dvd_of_dvd_mul_left hd
      have he_ne1 : e ≠ 1 := by
        intro he1; rw [he1, pow_one] at hmeq; apply hsq; rw [hmeq]; exact hrp.squarefree
      have he_ne5 : e % 6 ≠ 5 := by
        intro he5
        have h3 := hmod3 (by rw [htau_e]; omega)
        exact (h3.2.2 r hrm).1 (hfac_r ▸ he5)
      have hpr : p ≠ r := fun heq => by
        have hd : p ∣ m := by rw [heq, hmeq]; exact dvd_pow_self r (by omega)
        exact hp.ne_one (Nat.Coprime.eq_one_of_dvd hmp.symm hd)
      have hqr : q ≠ r := fun heq => by
        have hd : q ∣ m := by rw [heq, hmeq]; exact dvd_pow_self r (by omega)
        exact hq.ne_one (Nat.Coprime.eq_one_of_dvd hmq.symm hd)
      have hmod3_e : e % 3 ≠ 1 → p % 3 = 2 ∧ q % 3 = 2 := by
        intro he3
        have h3 := hmod3 (by rw [htau_e]; omega)
        exact ⟨h3.1, h3.2.1⟩
      by_cases he4 : e = 4
      · subst he4
        have hF4 : F = 5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1 := by
          rw [hF_e]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
        have hr17 : 17 ≤ r := by omega
        have hr3_ne : r % 3 ≠ 0 := fun hz => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero hz)
          omega
        have hp11 : 11 ≤ p := by have := htau_e ▸ hp_gt; omega
        have hq11 : 11 ≤ q := by have := htau_e ▸ hq_gt; omega
        rw [hF4, htau_e, hmeq] at hkey
        have hkey' : (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1) = 21 * r ^ 4 * p * q := by
          linarith only [hkey]
        -- 3 divides F(r) exactly once and does not divide r, p, q: so 3 ∤ (2p+1)(2q+1)
        have hcop9 : Nat.Coprime 9 (r ^ 4 * p * q) := by
          have h3p : Nat.Prime 3 := by norm_num
          have h3r : Nat.Coprime 3 r := (Nat.coprime_primes h3p hrp).mpr (by omega)
          have h3p' : Nat.Coprime 3 p := (Nat.coprime_primes h3p hp).mpr (by omega)
          have h3q' : Nat.Coprime 3 q := (Nat.coprime_primes h3p hq).mpr (by omega)
          have : Nat.Coprime 3 (r ^ 4 * p * q) := ((h3r.pow_right 4).mul_right h3p').mul_right h3q'
          simpa using this.pow_left 2
        have hno9 : ¬ 9 ∣ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1) := by
          intro h9
          rw [hkey'] at h9
          have h9_21 : 9 ∣ 21 := hcop9.dvd_of_dvd_mul_right (by simpa [mul_assoc] using h9)
          norm_num at h9_21
        have hf3 : 3 ∣ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) := Nat.dvd_of_mod_eq_zero (fpow4_mod3 hr3_ne)
        have hr9 : r % 9 ≠ 4 := by
          apply fpow4_mod9_ne4
          intro hd9
          exact hno9 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd9) _) _)
        have hp3 : p % 3 = 2 := by
          have hp0 : p % 3 ≠ 0 := fun hz => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero hz)
            omega
          have hnd : ¬ 3 ∣ 2 * p + 1 := fun hd => hno9 (by
            have h9 : 9 ∣ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) := by simpa using Nat.mul_dvd_mul hf3 hd
            exact dvd_mul_of_dvd_left h9 _)
          omega
        have hq3 : q % 3 = 2 := by
          have hq0 : q % 3 ≠ 0 := fun hz => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero hz)
            omega
          have hnd : ¬ 3 ∣ 2 * q + 1 := fun hd => hno9 (by
            have h9 : 9 ∣ (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * q + 1) := by simpa using Nat.mul_dvd_mul hf3 hd
            rw [show (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * p + 1) * (2 * q + 1) = (5 * r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 + 2 * r + 1) * (2 * q + 1) * (2 * p + 1) by ring]
            exact dvd_mul_of_dvd_left h9 _)
          omega
        rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
        · exact no_r_pow_four_sorted hrp hp hq hr17 hp11 hlt hpr hqr hp3 hr9 (by linarith only [hkey])
        · exact no_r_pow_four_sorted hrp hq hp hr17 hq11 hgt hqr hpr hq3 hr9 (by linarith only [hkey])
      · have he8 : 8 ≤ e := by omega
        rw [hF_e, htau_e, hmeq] at hkey
        exact h2 r e p q hrp he8 hmod4_e he_ne5 hr4e hp hq hpr hqr hpq_ne
          (htau_e ▸ hp_gt) (htau_e ▸ hq_gt) hmod3_e hre_dvd hkey
    · have hc2 : 2 ≤ m.primeFactors.card := by omega
      rw [hF_sum] at hkey
      exact h3 m p q hsq hc2 (fun r hr => ⟨hr_gt r hr, hexp_mod4 r hr⟩)
        hp hq hmp hmq hpq_ne hp_gt hq_gt hmod3 hkey

end OMA.R_OeisA245211_conjecture_R1_H2_R1
