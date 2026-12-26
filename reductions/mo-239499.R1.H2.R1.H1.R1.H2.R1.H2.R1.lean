import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Same-branch tail d > 150 of the semiprime case. Every hypothesis of the
sibling node mo-239499.R1.H2.R2.H2 holds with m = d. The range m <= 163
is the medium case (H1). For 163 < m the factors share an Aurifeuillean
branch, and the quotient, Pell, mod-3, square-product, cofactor and sign
invariants hold (H2).
-/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem candidate_mod_eight {n : ℕ} (hn : n % 2 = 1) : (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem mod_eight_split {n p q : ℕ} (hn : n % 2 = 1) (hN : 4 + n ^ 2 = p * q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) :
    (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1) := by
  have h8 : (p * q) % 8 = 5 := by rw [← hN]; exact candidate_mod_eight hn
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  rw [Nat.mul_mod] at h8
  rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8 <;> simp_all

private theorem two_ne_zero {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : (2 : ZMod r) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hz)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hr.two_le
  omega

private theorem euler_two_five {r : ℕ} (hr : r.Prime) (hr8 : r % 8 = 5) :
    (2 : ZMod r) ^ ((r - 1) / 2) = -1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have htwo := two_ne_zero hr hr2
  have hns : ¬ IsSquare (2 : ZMod r) := by
    intro hs
    have h := (ZMod.exists_sq_eq_two_iff hr2).mp hs
    omega
  have hneg : (2 : ZMod r) ^ (r / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one r htwo with h | h
    · exact (hns ((ZMod.euler_criterion r htwo).mpr h)).elim
    · exact h
  rwa [show (r - 1) / 2 = r / 2 by omega]

private theorem order_from_neg_pow {r k : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hk : k % 2 = 1) (hneg : (2 : ZMod r) ^ (2 * k) = -1) :
    4 ∣ orderOf (2 : ZMod r) ∧
      orderOf (2 : ZMod r) / 4 ∣ k ∧
      r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have htwo := two_ne_zero hr (by omega)
  have h4k : (2 : ZMod r) ^ (4 * k) = 1 := by
    rw [show 4 * k = 2 * k * 2 by ring, pow_mul, hneg, neg_one_sq]
  set o := orderOf (2 : ZMod r)
  have ho_dvd : o ∣ 4 * k := orderOf_dvd_of_pow_eq_one h4k
  have ho_not : ¬ (o ∣ 2 * k) := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg] at h1
    exact htwo (by linear_combination -h1)
  have h4o : 4 ∣ o := by
    by_contra hnot4
    have hmod : o % 4 = 1 ∨ o % 4 = 2 ∨ o % 4 = 3 := by omega
    rcases hmod with h1 | h2 | h3
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd))
    · obtain ⟨u, hu⟩ : 2 ∣ o := Nat.dvd_of_mod_eq_zero (by omega)
      have huodd : u % 2 = 1 := by omega
      have hcop : Nat.Coprime u 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hu2k : u ∣ 2 * k := by
        have : 2 * u ∣ 2 * (2 * k) := by
          rw [← hu]
          rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) this
      have huk : u ∣ k := hcop.dvd_of_dvd_mul_left hu2k
      exact ho_not (hu ▸ Nat.mul_dvd_mul_left 2 huk)
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd))
  have ho_eq : o = 4 * (o / 4) := by omega
  have hdk : o / 4 ∣ k := by
    have : 4 * (o / 4) ∣ 4 * k := by rwa [← ho_eq]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
  have hpos : 0 < o := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0] at ho_dvd
    have hk0 : 4 * k = 0 := zero_dvd_iff.mp ho_dvd
    omega
  have hsq : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one _
  have hne1 : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * (o / 4)) hd
    omega
  have hneg_o : (2 : ZMod r) ^ (2 * (o / 4)) = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hdvd4 : r ∣ 4 ^ (o / 4) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have h4 : (4 : ZMod r) ^ (o / 4) = (2 : ZMod r) ^ (2 * (o / 4)) := by
      rw [pow_mul]
      norm_num
    rw [h4, hneg_o, neg_add_cancel]
  exact ⟨h4o, hdk, hdvd4⟩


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

private theorem order_mod_eight {r d : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hd : d % 2 = 1)
    (hdvd : r ∣ 2 ^ (2 * d) + 1) : orderOf (2 : ZMod r) % 8 = 4 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  have hneg : (2 : ZMod r) ^ (2 * d) = -1 := by linear_combination hz
  obtain ⟨h4o, hdk, _⟩ := order_from_neg_pow hr hr2 hd hneg
  have hodd : Odd (orderOf (2 : ZMod r) / 4) := (Nat.odd_iff.mpr hd).of_dvd_nat hdk
  have h1 := Nat.odd_iff.mp hodd
  omega

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hmed hsame d hd150 hdodd hnot9 hpr3 p q n hp hq hp100 hpq _ _ hmod8 _ h4p h4q _
    hpq4 hbranch _ _ _ _ _ hn _ hmul
  have hp4 : p % 4 = 1 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hmod8' : p % 8 ≠ q % 8 := by omega
  have h4eq : (4 : ℕ) ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
  have hpq2m : p * q ∣ 2 ^ (2 * d) + 1 := by rw [← h4eq]; exact hpq4
  have hp2m : p ∣ 2 ^ (2 * d) + 1 := (dvd_mul_right p q).trans hpq2m
  have hq2m : q ∣ 2 ^ (2 * d) + 1 := (dvd_mul_left q p).trans hpq2m
  have hdp8 := order_mod_eight hp (by omega) hdodd hp2m
  have hdq8 := order_mod_eight hq (by omega) hdodd hq2m
  rcases le_or_gt d 163 with hle | hmgt
  · exact hmed d p q n hn hdodd hnot9 hpr3 (by omega) hle hp hq hpq hmod8' h4p h4q hp2m hq2m hmul
  · have hm79 : 79 < d := by omega
    have hm_mod9 := m_mod_nine (by omega) hnot9 hpr3
    obtain ⟨a, ha_eq⟩ := h4p
    obtain ⟨b, hb_eq⟩ := h4q
    have hpeq : p = 4 * d * a + 1 := by
      have := hp.two_le
      omega
    have hqeq : q = 4 * d * b + 1 := by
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
        rw [hpeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 8 = 4 by omega]
        omega
      have hq8 : q % 8 = (4 * (b % 2) + 1) % 8 := by
        rw [hqeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 8 = 4 by omega]
        omega
      rw [hp8, hq8, heq] at hmod8'
      exact hmod8' rfl
    obtain ⟨hdioph, hpell⟩ := quotient_dioph_and_pell hpeq hqeq hmul
    obtain ⟨hmod3_1, hmod3_9⟩ := mod_three_of_params hm79 hp hq ha1 hab hpeq hqeq hmul
    have hsq_lb : ∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b := fun s hs =>
      square_product_lower_bound hm79 hn ha1 hab hs hdioph
    obtain ⟨hauri_prod, hL8, hM8, _⟩ := aurifeuillean_id hdodd (by omega)
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
    have hN8 : (4 + n ^ 2) % 8 = 5 := candidate_mod_eight hn
    have h2m8 : (2 ^ (2 * d) + 1) % 8 = 1 := by
      rw [← hauri_prod, Nat.mul_mod, hL8, hM8]
    have hcof_all : 5 * (4 + n ^ 2) ≤ 2 ^ (2 * d) + 1 :=
      cofactor_five_bound h2m8 hN8 (hmul ▸ hpq2m)
    have hnlt : n < 2 ^ d := by
      by_contra! hle
      have hpow2m : 2 ^ (2 * d) = (2 ^ d) ^ 2 := by rw [← pow_mul]; ring_nf
      have hsqle : (2 ^ d) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
      rw [hpow2m] at hcof_all
      omega
    obtain ⟨hsp, hsq⟩ := sign_split_of_dvd hp hq hmul hp2m hq2m hnlt
    have hLleM : 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ≤ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 :=
      Nat.add_le_add_right (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) 1
    rcases hbranch with ⟨hpL, hqL⟩ | ⟨hpM, hqM⟩
    · have hpqL := hcop_pq.mul_dvd_of_dvd_of_dvd hpL hqL
      have hcofL := cofactor_five_bound hL8 hN8 (hmul ▸ hpqL)
      exact hsame d p q n a b hn hdodd hnot9 hpr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
        hpq hmod8' ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
        (Or.inl hpqL) (le_trans hcofL hLleM) hsp hsq hmul
    · have hpqM := hcop_pq.mul_dvd_of_dvd_of_dvd hpM hqM
      have hcofM := cofactor_five_bound hM8 hN8 (hmul ▸ hpqM)
      exact hsame d p q n a b hn hdodd hnot9 hpr3 hm_mod9 hmgt hp hq hp4 hq4 hdp8 hdq8
        hpq hmod8' ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
        (Or.inr hpqM) hcofM hsp hsq hmul

end OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1
