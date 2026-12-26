import OMAReductions.R_mo_239499_R1_H2_R2
import Mathlib

-- Reduction mo-239499.R1.H2.R2.H2.R1 of step mo-239499.R1.H2.R2.H2
-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1

private theorem mod_three_eq_one_of_primes {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r % 3 = 1) : k % 3 = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; rfl
    · have hk2 : 2 ≤ k := by omega
      set r := k.minFac
      have hrp : r.Prime := Nat.minFac_prime (by omega)
      have hrd : r ∣ k := Nat.minFac_dvd k
      have hr3 : r ≠ 3 := by
        intro h
        exact h3 (h ▸ hrd)
      have hrmod : r % 3 = 1 := (hpr r hrp hrd).resolve_left hr3
      set k' := k / r
      have hmul : r * k' = k := Nat.mul_div_cancel' hrd
      have hk'_pos : 0 < k' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hk'_lt : k' < k := by
        have hr2 : 2 ≤ r := hrp.two_le
        nlinarith
      have hk'_not3 : ¬ 3 ∣ k' := by
        intro h
        exact h3 (hmul ▸ dvd_mul_of_dvd_right h r)
      have hk'_pr : ∀ q : ℕ, q.Prime → q ∣ k' → q = 3 ∨ q % 3 = 1 := by
        intro q hqp hqd
        exact hpr q hqp (hmul ▸ dvd_mul_of_dvd_right hqd r)
      have ih' := ih k' hk'_lt hk'_pos hk'_not3 hk'_pr
      rw [← hmul, Nat.mul_mod, hrmod, ih']

private theorem m_mod_nine {m : ℕ} (hm : 0 < m) (hm9 : ¬ 9 ∣ m)
    (hmr3 : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) :
    m % 3 = 1 ∨ m % 9 = 3 := by
  by_cases h3 : 3 ∣ m
  · right
    set k := m / 3
    have hmul : 3 * k = m := Nat.mul_div_cancel' h3
    have hk_pos : 0 < k := by omega
    have hk_not3 : ¬ 3 ∣ k := by
      intro h
      obtain ⟨t, ht⟩ := h
      exact hm9 ⟨t, by omega⟩
    have hk_pr : ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r % 3 = 1 := by
      intro r hrp hrd
      exact hmr3 r hrp (hmul ▸ dvd_mul_of_dvd_right hrd 3)
    have hk1 := mod_three_eq_one_of_primes hk_pos hk_not3 hk_pr
    omega
  · exact Or.inl (mod_three_eq_one_of_primes hm h3 hmr3)

private theorem quotient_dioph_and_pell {m p q n a b : ℕ}
    (hp : p = 4 * m * a + 1) (hq : q = 4 * m * b + 1) (hmul : p * q = 4 + n ^ 2) :
    16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 ∧
    (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b := by
  have h1 : 16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 := by
    have heq : (4 * m * a + 1) * (4 * m * b + 1) = 4 + n ^ 2 := by rw [← hp, ← hq, hmul]
    linarith [show (4 * m * a + 1) * (4 * m * b + 1) =
      16 * m ^ 2 * a * b + 4 * m * (a + b) + 1 by ring]
  refine ⟨h1, ?_⟩
  have h1z : (16 * (m : ℤ) ^ 2 * a * b + 4 * m * (a + b) : ℤ) = (n : ℤ) ^ 2 + 3 := by
    exact_mod_cast h1
  have h2z : ((8 * (a : ℤ) * b * m + a + b) ^ 2 : ℤ) =
      (a : ℤ) * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b := by
    linear_combination 4 * (a : ℤ) * b * h1z
  exact_mod_cast h2z

private theorem mod_three_of_params {m p q n a b : ℕ}
    (hm : 79 < m) (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hab : a < b)
    (hpeq : p = 4 * m * a + 1) (hqeq : q = 4 * m * b + 1) (hmul : p * q = 4 + n ^ 2) :
    (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) ∧
    (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) := by
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hpe : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    nlinarith
  have hq3 : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hqe : 3 = q := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp hd
    nlinarith
  refine ⟨?_, ?_⟩
  · intro hm1
    have hpmod : p % 3 = (a + 1) % 3 := by
      rw [hpeq]
      have h4m : (4 * m) % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4m, one_mul, Nat.mod_mod]
      omega
    have hqmod : q % 3 = (b + 1) % 3 := by
      rw [hqeq]
      have h4m : (4 * m) % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4m, one_mul, Nat.mod_mod]
      omega
    omega
  · intro hm9
    have hpmod3 : p % 3 = 1 := by
      rw [hpeq]
      have h4m : (4 * m) % 3 = 0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4m, zero_mul]
      norm_num
    have hqmod3 : q % 3 = 1 := by
      rw [hqeq]
      have h4m : (4 * m) % 3 = 0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4m, zero_mul]
      norm_num
    have hprod3 : (4 + n ^ 2) % 3 = 1 := by
      rw [← hmul, Nat.mul_mod, hpmod3, hqmod3]
    have hn3 : n % 3 = 0 := by
      rw [Nat.add_mod, Nat.pow_mod] at hprod3
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcases with h | h | h
      · exact h
      · rw [h] at hprod3; norm_num at hprod3
      · rw [h] at hprod3; norm_num at hprod3
    have h3n : 3 ∣ n := Nat.dvd_of_mod_eq_zero hn3
    refine ⟨h3n, ?_⟩
    obtain ⟨t, rfl⟩ := h3n
    have hprod9 : (p * q) % 9 = 4 := by
      rw [hmul, show 4 + (3 * t) ^ 2 = 4 + 9 * t ^ 2 by ring]
      omega
    have h4m9 : (4 * m) % 9 = 3 := by omega
    have hp9 : p % 9 = (3 * (a % 9) + 1) % 9 := by
      rw [hpeq, Nat.add_mod, Nat.mul_mod, h4m9]
      omega
    have hq9 : q % 9 = (3 * (b % 9) + 1) % 9 := by
      rw [hqeq, Nat.add_mod, Nat.mul_mod, h4m9]
      omega
    have hmul9 : (p * q) % 9 = (3 * (a % 9 + b % 9) + 1) % 9 := by
      rw [Nat.mul_mod, hp9, hq9]
      have h1 : (3 * (a % 9) + 1) * (3 * (b % 9) + 1) =
          9 * ((a % 9) * (b % 9)) + (3 * (a % 9 + b % 9) + 1) := by ring
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, h1]
      omega
    rw [hmul9] at hprod9
    omega

private theorem square_product_lower_bound {m a b n s : ℕ}
    (hm : 79 < m) (hn : n % 2 = 1) (ha : 1 ≤ a) (hab : a < b)
    (hsq : a * b = s ^ 2) (hdioph : 16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3) :
    (16 * m - 15) * a < b := by
  have h1 : (4 * m * s) ^ 2 + 4 * m * (a + b) = n ^ 2 + 3 := by
    have : (4 * m * s) ^ 2 = 16 * m ^ 2 * s ^ 2 := by ring
    rw [this, ← hsq, ← mul_assoc]
    exact hdioph
  have hns : 4 * m * s < n := by
    have hpos : 3 < 4 * m * (a + b) := by nlinarith
    nlinarith
  set k := n - 4 * m * s
  have hnk : n = 4 * m * s + k := by omega
  have hk_pos : 1 ≤ k := by omega
  have hsub : 4 * m * (a + b) = 8 * m * s * k + k ^ 2 + 3 := by
    rw [hnk] at h1
    have hsq_exp : (4 * m * s + k) ^ 2 = (4 * m * s) ^ 2 + 8 * m * s * k + k ^ 2 := by ring
    omega
  have h2sk_lt : 2 * s * k < a + b := by nlinarith
  have hdiff_eq : 4 * m * (a + b - 2 * s * k) = k ^ 2 + 3 := by
    have : 4 * m * (a + b - 2 * s * k) + 8 * m * s * k = 4 * m * (a + b) := by
      have hle : 2 * s * k ≤ a + b := le_of_lt h2sk_lt
      zify [hle]
      ring
    omega
  have h4m_le : 4 * m ≤ k ^ 2 + 3 := by
    have h1le : 1 ≤ a + b - 2 * s * k := by omega
    nlinarith
  have hsq_lt : (2 * s * k) ^ 2 < (a + b) ^ 2 := Nat.pow_lt_pow_left h2sk_lt (by decide)
  have hsq_id : (2 * s * k) ^ 2 = 4 * a * b * k ^ 2 := by
    calc (2 * s * k) ^ 2 = 4 * s ^ 2 * k ^ 2 := by ring
      _ = 4 * (a * b) * k ^ 2 := by rw [← hsq]
      _ = 4 * a * b * k ^ 2 := by ring
  rw [hsq_id] at hsq_lt
  have h4m_sub : 4 * a * b * (4 * m - 3) ≤ 4 * a * b * k ^ 2 :=
    Nat.mul_le_mul_left (4 * a * b) (by omega)
  have hlt_ab : 4 * a * b * (4 * m - 3) < (a + b) ^ 2 := lt_of_le_of_lt h4m_sub hsq_lt
  have ha2 : a ^ 2 < a * b := by nlinarith
  have hcomb : (16 * m - 15) * a * b < b * b := by
    have h16 : 4 * a * b * (4 * m - 3) = (16 * m - 15) * a * b + 3 * a * b := by
      zify [show 3 ≤ 4 * m by omega, show 15 ≤ 16 * m by omega]
      ring
    have hexp : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b * b := by ring
    nlinarith
  nlinarith

private theorem aurifeuillean_id {m : ℕ} (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m) :
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) * (2 ^ m + 2 ^ ((m + 1) / 2) + 1) = 2 ^ (2 * m) + 1 ∧
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) % 8 = 1 ∧
    (2 ^ m + 2 ^ ((m + 1) / 2) + 1) % 8 = 1 ∧
    Nat.Coprime (2 ^ m - 2 ^ ((m + 1) / 2) + 1) (2 ^ m + 2 ^ ((m + 1) / 2) + 1) := by
  set t := (m + 1) / 2
  have h2t : 2 * t = m + 1 := by omega
  have ht3 : 3 ≤ t := by omega
  have htm : t < m := by omega
  have hpow_le : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt htm)
  have hprod : (2 ^ m - 2 ^ t + 1) * (2 ^ m + 2 ^ t + 1) = 2 ^ (2 * m) + 1 := by
    zify [hpow_le]
    have hpow2m : ((2 : ℤ) ^ (2 * m)) = ((2 : ℤ) ^ m) ^ 2 := by rw [← pow_mul]; ring_nf
    have hpow2t : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ m := by
      rw [← pow_mul, show t * 2 = m + 1 by omega, pow_succ]
      ring
    nlinarith
  have h8t : 8 ∣ 2 ^ t := by
    rw [show 2 ^ t = 8 * 2 ^ (t - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (t - 3) = t by omega]]
    exact dvd_mul_right 8 _
  have h8m : 8 ∣ 2 ^ m := by
    rw [show 2 ^ m = 8 * 2 ^ (m - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (m - 3) = m by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨ut, hut⟩ := h8t
  obtain ⟨um, hum⟩ := h8m
  have hL8 : (2 ^ m - 2 ^ t + 1) % 8 = 1 := by omega
  have hM8 : (2 ^ m + 2 ^ t + 1) % 8 = 1 := by omega
  have hcop : Nat.Coprime (2 ^ m - 2 ^ t + 1) (2 ^ m + 2 ^ t + 1) := by
    set g := Nat.gcd (2 ^ m - 2 ^ t + 1) (2 ^ m + 2 ^ t + 1)
    have hgL : g ∣ 2 ^ m - 2 ^ t + 1 := Nat.gcd_dvd_left _ _
    have hgM : g ∣ 2 ^ m + 2 ^ t + 1 := Nat.gcd_dvd_right _ _
    have hgdiff : g ∣ (2 ^ m + 2 ^ t + 1) - (2 ^ m - 2 ^ t + 1) := Nat.dvd_sub hgM hgL
    have hdiff_eq : (2 ^ m + 2 ^ t + 1) - (2 ^ m - 2 ^ t + 1) = 2 ^ (t + 1) := by
      rw [pow_succ]; omega
    rw [hdiff_eq] at hgdiff
    have hg_odd : ¬ 2 ∣ g := by
      intro h2g
      have := Nat.mod_eq_zero_of_dvd (h2g.trans hgL)
      omega
    have hcop2 : Nat.Coprime g 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hg_odd).symm
    have hcop_pow : Nat.Coprime g (2 ^ (t + 1)) := hcop2.pow_right (t + 1)
    have hg1 : g ∣ 1 := hcop_pow.dvd_of_dvd_mul_right (by simpa using hgdiff)
    exact Nat.dvd_one.mp hg1
  exact ⟨hprod, hL8, hM8, hcop⟩

private theorem cofactor_five_bound {X N : ℕ} (hX8 : X % 8 = 1) (hN8 : N % 8 = 5)
    (hd : N ∣ X) : 5 * N ≤ X := by
  obtain ⟨c, hc⟩ := hd
  have hc8 : c % 8 = 5 := by
    have h1 := congrArg (fun x => x % 8) hc
    rw [hX8, Nat.mul_mod, hN8] at h1
    omega
  have hc5 : 5 ≤ c := by omega
  calc 5 * N = N * 5 := mul_comm 5 N
    _ ≤ N * c := Nat.mul_le_mul_left N hc5
    _ = X := hc.symm

private theorem sign_split_of_dvd {m p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hmul : p * q = 4 + n ^ 2)
    (hp2m : p ∣ 2 ^ (2 * m) + 1) (hq2m : q ∣ 2 ^ (2 * m) + 1) (hnlt : n < 2 ^ m) :
    (p ∣ 2 ^ (m + 1) - n ∨ p ∣ 2 ^ (m + 1) + n) ∧
    (q ∣ 2 ^ (m + 1) - n ∨ q ∣ 2 ^ (m + 1) + n) := by
  have hle : n ≤ 2 ^ (m + 1) := by
    have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hid : (2 ^ (m + 1) - n) * (2 ^ (m + 1) + n) + p * q = 4 * (2 ^ (2 * m) + 1) := by
    rw [hmul]
    zify [hle]
    have hpow : ((2 : ℤ) ^ (m + 1)) ^ 2 = 4 * (2 : ℤ) ^ (2 * m) := by
      rw [← pow_mul, show (m + 1) * 2 = 2 + 2 * m by omega, pow_add]
      norm_num
    nlinarith
  have hdvd_prod : ∀ r : ℕ, r.Prime → r ∣ p * q → r ∣ 2 ^ (2 * m) + 1 →
      r ∣ 2 ^ (m + 1) - n ∨ r ∣ 2 ^ (m + 1) + n := by
    intro r hr hrpq hr2m
    have hr4 : r ∣ 4 * (2 ^ (2 * m) + 1) := dvd_mul_of_dvd_right hr2m 4
    have hr_sub : r ∣ 4 * (2 ^ (2 * m) + 1) - p * q := Nat.dvd_sub hr4 hrpq
    have heq : 4 * (2 ^ (2 * m) + 1) - p * q = (2 ^ (m + 1) - n) * (2 ^ (m + 1) + n) := by omega
    rw [heq] at hr_sub
    exact hr.dvd_mul.mp hr_sub
  exact ⟨hdvd_prod p hp (dvd_mul_right p q) hp2m, hdvd_prod q hq (dvd_mul_left q p) hq2m⟩

/-- Semiprimes `p * q = 4 + n ^ 2` with medium order-lcm odd part `79 < m` and `m ≤ 163`. -/
def H1 : Prop := ∀ m p q n : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  79 < m → m ≤ 163 →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  p ∣ 2 ^ (2 * m) + 1 → q ∣ 2 ^ (2 * m) + 1 →
  p * q ≠ 4 + n ^ 2

/-- Large order-lcm (`163 < m`) semiprimes whose factors lie in the same Aurifeuillean branch
of `2 ^ (2 * m) + 1`, carrying quotient, Pell, mod-3, square-product, cofactor, and sign invariants. -/
def H2 : Prop := ∀ m p q n a b : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 163 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  5 * (4 + n ^ 2) ≤ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 →
  (p ∣ 2 ^ (m + 1) - n ∨ p ∣ 2 ^ (m + 1) + n) →
  (q ∣ 2 ^ (m + 1) - n ∨ q ∣ 2 ^ (m + 1) + n) →
  p * q ≠ 4 + n ^ 2

/-- Large order-lcm (`163 < m`) semiprimes whose factors split across opposite Aurifeuillean
branches of `2 ^ (2 * m) + 1`, carrying quotient, Pell, mod-3, square-product, cofactor, and sign invariants. -/
def H3 : Prop := ∀ m p q n a b : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 163 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  ((p ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∧ q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) ∨
   (p ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 ∧ q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1)) →
  5 * (4 + n ^ 2) ≤ 2 ^ (2 * m) + 1 → n < 2 ^ m →
  (p ∣ 2 ^ (m + 1) - n ∨ p ∣ 2 ^ (m + 1) + n) →
  (q ∣ 2 ^ (m + 1) - n ∨ q ∣ 2 ^ (m + 1) + n) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R2.H2 := by
  intro hmed hsame hcross m p q n hn hm_odd hm9 hmr3 hm79 hp hq hp4 hq4 hdp8 hdq8
    hpltq hmod8 h4p h4q hp2m hq2m hmul
  rcases le_or_gt m 163 with hmle | hmgt
  · exact hmed m p q n hn hm_odd hm9 hmr3 hm79 hmle hp hq hpltq hmod8 h4p h4q hp2m hq2m hmul
  · have hm_mod9 := m_mod_nine (by omega) hm9 hmr3
    obtain ⟨a, ha_eq⟩ := h4p
    obtain ⟨b, hb_eq⟩ := h4q
    have hpeq : p = 4 * m * a + 1 := by
      have := hp.two_le
      omega
    have hqeq : q = 4 * m * b + 1 := by
      have := hq.two_le
      omega
    have ha1 : 1 ≤ a := by
      by_contra! h
      have ha0 : a = 0 := by omega
      rw [ha0, mul_zero] at hpeq
      have := hp.two_le
      omega
    have hab : a < b := by nlinarith
    have hpar : a % 2 ≠ b % 2 := by
      intro heq
      have hp8 : p % 8 = (4 * (a % 2) + 1) % 8 := by
        rw [hpeq, Nat.add_mod, Nat.mul_mod, show (4 * m) % 8 = 4 by omega]
        omega
      have hq8 : q % 8 = (4 * (b % 2) + 1) % 8 := by
        rw [hqeq, Nat.add_mod, Nat.mul_mod, show (4 * m) % 8 = 4 by omega]
        omega
      rw [hp8, hq8, heq] at hmod8
      exact hmod8 rfl
    obtain ⟨hdioph, hpell⟩ := quotient_dioph_and_pell hpeq hqeq hmul
    obtain ⟨hmod3_1, hmod3_9⟩ := mod_three_of_params hm79 hp hq ha1 hab hpeq hqeq hmul
    have hsq_lb : ∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b := fun s hs =>
      square_product_lower_bound hm79 hn ha1 hab hs hdioph
    obtain ⟨hauri_prod, hL8, hM8, _⟩ := aurifeuillean_id hm_odd (by omega)
    set L := 2 ^ m - 2 ^ ((m + 1) / 2) + 1
    set M := 2 ^ m + 2 ^ ((m + 1) / 2) + 1
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpltq)
    have hpq2m : p * q ∣ 2 ^ (2 * m) + 1 := hcop_pq.mul_dvd_of_dvd_of_dvd hp2m hq2m
    have hN8 : (4 + n ^ 2) % 8 = 5 := by
      have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rw [Nat.add_mod, Nat.pow_mod]
      rcases h with h | h | h | h <;> norm_num [h]
    have h2m8 : (2 ^ (2 * m) + 1) % 8 = 1 := by
      rw [← hauri_prod, Nat.mul_mod, hL8, hM8]
    have hcof_all : 5 * (4 + n ^ 2) ≤ 2 ^ (2 * m) + 1 :=
      cofactor_five_bound h2m8 hN8 (hmul ▸ hpq2m)
    have hnlt : n < 2 ^ m := by
      by_contra! hle
      have hpow2m : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [← pow_mul]; ring_nf
      have hsqle : (2 ^ m) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
      rw [hpow2m] at hcof_all
      omega
    obtain ⟨hsp, hsq⟩ := sign_split_of_dvd hp hq hmul hp2m hq2m hnlt
    have hp_branch : p ∣ L ∨ p ∣ M := hp.dvd_mul.mp (hauri_prod.symm ▸ hp2m)
    have hq_branch : q ∣ L ∨ q ∣ M := hq.dvd_mul.mp (hauri_prod.symm ▸ hq2m)
    have hLleM : L ≤ M :=
      Nat.add_le_add_right (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) 1
    rcases hp_branch with hpL | hpM
    · rcases hq_branch with hqL | hqM
      · have hpqL : p * q ∣ L := hcop_pq.mul_dvd_of_dvd_of_dvd hpL hqL
        have hcofL : 5 * (4 + n ^ 2) ≤ L := cofactor_five_bound hL8 hN8 (hmul ▸ hpqL)
        exact hsame m p q n a b hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
          hpltq hmod8 ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
          (Or.inl hpqL) (le_trans hcofL hLleM) hsp hsq hmul
      · exact hcross m p q n a b hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
          hpltq hmod8 ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
          (Or.inl ⟨hpL, hqM⟩) hcof_all hnlt hsp hsq hmul
    · rcases hq_branch with hqL | hqM
      · exact hcross m p q n a b hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
          hpltq hmod8 ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
          (Or.inr ⟨hpM, hqL⟩) hcof_all hnlt hsp hsq hmul
      · have hpqM : p * q ∣ M := hcop_pq.mul_dvd_of_dvd_of_dvd hpM hqM
        have hcofM : 5 * (4 + n ^ 2) ≤ M := cofactor_five_bound hM8 hN8 (hmul ▸ hpqM)
        exact hsame m p q n a b hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
          hpltq hmod8 ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
          (Or.inr hpqM) hcofM hsp hsq hmul

end OMA.R_mo_239499_R1_H2_R2_H2_R1
