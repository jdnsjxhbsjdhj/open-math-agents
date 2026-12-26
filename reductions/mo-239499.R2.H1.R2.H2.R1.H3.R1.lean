import OMAReductions.R_mo_239499_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Strengthened structural, cofactor, and branch reduction for MO 239499 semiprimes
with least-common-exponent d > 192.

For any putative passing semiprime p * q = 4 + n ^ 2 with d = lcm(ord_p(2)/4, ord_q(2)/4) > 192,
we split into the finite range 192 < d <= 240 (H1) and the tail d > 240 split by whether p and q
lie in the same Aurifeuillean branch (H2) or opposite branches (H3) of 4 ^ d + 1.
For d > 240 we derive quotient, mod-3, Diophantine, Pell, square-product, sign-split, order,
mod-9 cofactor laws, an exponential cofactor bound 2 ^ (d + 2) <= c in the same-branch case,
and the sharp 27x cofactor lower bound 26965 <= c (hence 164 * n < 2 ^ d) in general.
-/

namespace OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1

private def powMod (a e m : ℕ) : ℕ :=
  if _ : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by omega

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with h0 hev
    · simp [h0]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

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
      have hr3 : r ≠ 3 := fun h => h3 (h ▸ hrd)
      have hrmod : r % 3 = 1 := (hpr r hrp hrd).resolve_left hr3
      set k' := k / r
      have hmul : r * k' = k := Nat.mul_div_cancel' hrd
      have hk'_pos : 0 < k' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hk'_lt : k' < k := by
        have hr2 : 2 ≤ r := hrp.two_le
        nlinarith
      have hk'_not3 : ¬ 3 ∣ k' := fun h => h3 (hmul ▸ dvd_mul_of_dvd_right h r)
      have hk'_pr : ∀ q : ℕ, q.Prime → q ∣ k' → q = 3 ∨ q % 3 = 1 :=
        fun q hqp hqd => hpr q hqp (hmul ▸ dvd_mul_of_dvd_right hqd r)
      have ih' := ih k' hk'_lt hk'_pos hk'_not3 hk'_pr
      rw [← hmul, Nat.mul_mod, hrmod, ih']

private theorem d_mod_nine {d : ℕ} (hd : 0 < d) (hd9 : ¬ 9 ∣ d)
    (hdr3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) :
    d % 3 = 1 ∨ d % 9 = 3 := by
  by_cases h3 : 3 ∣ d
  · right
    set k := d / 3
    have hmul : 3 * k = d := Nat.mul_div_cancel' h3
    have hk_pos : 0 < k := by omega
    have hk_not3 : ¬ 3 ∣ k := by
      intro ⟨t, ht⟩
      exact hd9 ⟨t, by omega⟩
    have hk_pr : ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r % 3 = 1 :=
      fun r hrp hrd => hdr3 r hrp (hmul ▸ dvd_mul_of_dvd_right hrd 3)
    have hk1 := mod_three_eq_one_of_primes hk_pos hk_not3 hk_pr
    omega
  · exact Or.inl (mod_three_eq_one_of_primes hd h3 hdr3)

private theorem quotient_dioph_and_pell {d p q n a b : ℕ}
    (hp : p = 4 * d * a + 1) (hq : q = 4 * d * b + 1) (hmul : p * q = 4 + n ^ 2) :
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 ∧
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b := by
  have h1 : 16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 := by
    have heq : (4 * d * a + 1) * (4 * d * b + 1) = 4 + n ^ 2 := by rw [← hp, ← hq, hmul]
    linarith [show (4 * d * a + 1) * (4 * d * b + 1) =
      16 * d ^ 2 * a * b + 4 * d * (a + b) + 1 by ring]
  refine ⟨h1, ?_⟩
  have h1z : (16 * (d : ℤ) ^ 2 * a * b + 4 * d * (a + b) : ℤ) = (n : ℤ) ^ 2 + 3 := by
    exact_mod_cast h1
  have h2z : ((8 * (a : ℤ) * b * d + a + b) ^ 2 : ℤ) =
      (a : ℤ) * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b := by
    linear_combination 4 * (a : ℤ) * b * h1z
  exact_mod_cast h2z

private theorem mod_three_of_params {d p q n a b : ℕ}
    (hd : 192 < d) (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hab : a < b)
    (hpeq : p = 4 * d * a + 1) (hqeq : q = 4 * d * b + 1) (hmul : p * q = 4 + n ^ 2) :
    (d % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) ∧
    (d % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) := by
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have hpe : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h0)
    nlinarith
  have hq3 : q % 3 ≠ 0 := by
    intro h0
    have hqe : 3 = q := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp
      (Nat.dvd_of_mod_eq_zero h0)
    nlinarith
  refine ⟨?_, ?_⟩
  · intro hd1
    have hpmod : p % 3 = (a + 1) % 3 := by
      rw [hpeq]
      have h4d : (4 * d) % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4d, one_mul, Nat.mod_mod]
      omega
    have hqmod : q % 3 = (b + 1) % 3 := by
      rw [hqeq]
      have h4d : (4 * d) % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h4d, one_mul, Nat.mod_mod]
      omega
    omega
  · intro hd9
    have hpmod3 : p % 3 = 1 := by
      rw [hpeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 3 = 0 by omega, zero_mul]
      norm_num
    have hqmod3 : q % 3 = 1 := by
      rw [hqeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 3 = 0 by omega, zero_mul]
      norm_num
    have hprod3 : (4 + n ^ 2) % 3 = 1 := by rw [← hmul, Nat.mul_mod, hpmod3, hqmod3]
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
    have h4d9 : (4 * d) % 9 = 3 := by omega
    have hp9 : p % 9 = (3 * (a % 9) + 1) % 9 := by
      rw [hpeq, Nat.add_mod, Nat.mul_mod, h4d9]; omega
    have hq9 : q % 9 = (3 * (b % 9) + 1) % 9 := by
      rw [hqeq, Nat.add_mod, Nat.mul_mod, h4d9]; omega
    have hmul9 : (p * q) % 9 = (3 * (a % 9 + b % 9) + 1) % 9 := by
      rw [Nat.mul_mod, hp9, hq9]
      have h1 : (3 * (a % 9) + 1) * (3 * (b % 9) + 1) =
          9 * ((a % 9) * (b % 9)) + (3 * (a % 9 + b % 9) + 1) := by ring
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, h1]
      omega
    rw [hmul9] at hprod9
    omega

private theorem square_product_lower_bound {d a b n s : ℕ}
    (hd : 192 < d) (ha : 1 ≤ a) (hab : a < b)
    (hsq : a * b = s ^ 2) (hdioph : 16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3) :
    (16 * d - 15) * a < b := by
  have h1 : (4 * d * s) ^ 2 + 4 * d * (a + b) = n ^ 2 + 3 := by
    have : (4 * d * s) ^ 2 = 16 * d ^ 2 * s ^ 2 := by ring
    rw [this, ← hsq, ← mul_assoc]
    exact hdioph
  have hns : 4 * d * s < n := by
    have hpos : 3 < 4 * d * (a + b) := by nlinarith
    nlinarith
  set k := n - 4 * d * s
  have hnk : n = 4 * d * s + k := by omega
  have hsub : 4 * d * (a + b) = 8 * d * s * k + k ^ 2 + 3 := by
    rw [hnk] at h1
    have hsq_exp : (4 * d * s + k) ^ 2 = (4 * d * s) ^ 2 + 8 * d * s * k + k ^ 2 := by ring
    omega
  have h2sk_lt : 2 * s * k < a + b := by nlinarith
  have hdiff_eq : 4 * d * (a + b - 2 * s * k) = k ^ 2 + 3 := by
    have : 4 * d * (a + b - 2 * s * k) + 8 * d * s * k = 4 * d * (a + b) := by
      have hle : 2 * s * k ≤ a + b := le_of_lt h2sk_lt
      zify [hle]; ring
    omega
  have h4d_le : 4 * d ≤ k ^ 2 + 3 := by
    have h1le : 1 ≤ a + b - 2 * s * k := by omega
    nlinarith
  have hsq_lt : (2 * s * k) ^ 2 < (a + b) ^ 2 := Nat.pow_lt_pow_left h2sk_lt (by decide)
  have hsq_id : (2 * s * k) ^ 2 = 4 * a * b * k ^ 2 := by
    calc (2 * s * k) ^ 2 = 4 * s ^ 2 * k ^ 2 := by ring
      _ = 4 * (a * b) * k ^ 2 := by rw [← hsq]
      _ = 4 * a * b * k ^ 2 := by ring
  rw [hsq_id] at hsq_lt
  have h4d_sub : 4 * a * b * (4 * d - 3) ≤ 4 * a * b * k ^ 2 :=
    Nat.mul_le_mul_left (4 * a * b) (by omega)
  have hlt_ab : 4 * a * b * (4 * d - 3) < (a + b) ^ 2 := lt_of_le_of_lt h4d_sub hsq_lt
  have ha2 : a ^ 2 < a * b := by nlinarith
  have hcomb : (16 * d - 15) * a * b < b * b := by
    have h16 : 4 * a * b * (4 * d - 3) = (16 * d - 15) * a * b + 3 * a * b := by
      zify [show 3 ≤ 4 * d by omega, show 15 ≤ 16 * d by omega]; ring
    have hexp : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b * b := by ring
    nlinarith
  nlinarith

private theorem four_pow_mod_nine (d : ℕ) :
    (d % 3 = 0 → 4 ^ d % 9 = 1) ∧ (d % 3 = 1 → 4 ^ d % 9 = 4) := by
  have h : 4 ^ d % 9 = 4 ^ (d % 3) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod d 3]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h]
  exact ⟨fun h0 => by rw [h0]; decide, fun h1 => by rw [h1]; decide⟩

private theorem cofactor_mod_nine {d p q n : ℕ}
    (hd_mod9 : d % 3 = 1 ∨ d % 9 = 3) (h3n : d % 9 = 3 → 3 ∣ n)
    (hN : p * q = 4 + n ^ 2) (hdvd : p * q ∣ 4 ^ d + 1) :
    (3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 5) ∧
    (¬ 3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 1 ∨ (4 ^ d + 1) / (p * q) % 9 = 4 ∨
      (4 ^ d + 1) / (p * q) % 9 = 7 ∨ (4 ^ d + 1) / (p * q) % 9 = 8) := by
  set c := (4 ^ d + 1) / (p * q)
  have hmul : (4 + n ^ 2) * c = 4 ^ d + 1 := by
    rw [← hN]; exact Nat.mul_div_cancel' hdvd
  have hmod := congrArg (· % 9) hmul
  rw [Nat.mul_mod] at hmod
  refine ⟨?_, ?_⟩
  · intro h3d
    have hd9 : d % 9 = 3 := by omega
    obtain ⟨t, rfl⟩ := h3n hd9
    have h4d9 : 4 ^ d % 9 = 1 := (four_pow_mod_nine d).1 (by omega)
    have hN9 : (4 + (3 * t) ^ 2) % 9 = 4 := by
      rw [show 4 + (3 * t) ^ 2 = 4 + 9 * t ^ 2 by ring]; omega
    rw [hN9, Nat.add_mod, h4d9] at hmod
    omega
  · intro hnot3
    have hd1 : d % 3 = 1 := by omega
    have h4d9 : 4 ^ d % 9 = 4 := (four_pow_mod_nine d).2 hd1
    rw [Nat.add_mod (4 ^ d) 1, h4d9] at hmod
    have hN9 : (4 + n ^ 2) % 9 = 2 ∨ (4 + n ^ 2) % 9 = 4 ∨
        (4 + n ^ 2) % 9 = 5 ∨ (4 + n ^ 2) % 9 = 8 := by
      rw [Nat.add_mod, Nat.pow_mod]
      have : n % 9 < 9 := Nat.mod_lt n (by decide)
      interval_cases (n % 9) <;> decide
    rcases hN9 with hN9 | hN9 | hN9 | hN9 <;> (rw [hN9] at hmod; omega)

private theorem prime_mod_four_of_dvd_four_pow_add_one {r d : ℕ} (hr : r.Prime)
    (hd_pos : 0 < d) (hd : r ∣ 4 ^ d + 1) : r % 4 = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hmod : (4 ^ d + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    have h4 : 4 ^ d % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod]; norm_num
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(2 : ZMod r) ^ d, ?_⟩
    have h4 : (4 : ZMod r) ^ d = ((2 : ZMod r) ^ d) * ((2 : ZMod r) ^ d) := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -hz + h4
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

private theorem exists_prime_mod4_three {m : ℕ} (hm : m % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ r % 4 = 3 ∧ r ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm2 : 2 ≤ m := by omega
    set r := m.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ m := Nat.minFac_dvd m
    have hr_odd : r % 2 = 1 := by
      by_contra h2
      have : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (this.trans hrd)
      omega
    by_cases hr3 : r % 4 = 3
    · exact ⟨r, hrp, hr3, hrd⟩
    · have hr1 : r % 4 = 1 := by omega
      set m' := m / r
      have hmul : r * m' = m := Nat.mul_div_cancel' hrd
      have hm'_lt : m' < m := by
        have := hrp.two_le; nlinarith
      have hm'3 : m' % 4 = 3 := by
        have h4 := congrArg (· % 4) hmul
        rw [Nat.mul_mod, hr1] at h4
        omega
      obtain ⟨q, hqp, hq3, hqd⟩ := ih m' hm'_lt hm'3
      exact ⟨q, hqp, hq3, hqd.trans ⟨r, by rw [← hmul, mul_comm]⟩⟩

private def smallPrimes74 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isPrimeLt5400 (r : ℕ) : Bool :=
  decide (2 ≤ r) && smallPrimes74.all (fun q => r == q || r % q != 0)

private theorem smallPrimes74_cover :
    ∀ j : Fin 74, j.val.Prime → j.val ∈ smallPrimes74 := by decide +kernel

private theorem isPrimeLt5400_sound {r : ℕ} (hlt : r < 5400) (h : isPrimeLt5400 r = true) :
    r.Prime := by
  unfold isPrimeLt5400 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hge2, hall⟩
  by_contra hnp
  set p := r.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpr : p ∣ r := Nat.minFac_dvd r
  have hpsq : p ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hp74 : p < 74 := by nlinarith
  have hmem : p ∈ smallPrimes74 := smallPrimes74_cover ⟨p, hp74⟩ hp
  rcases hall p hmem with heq | hndvd
  · exact hnp (heq ▸ hp)
  · exact hndvd (Nat.mod_eq_zero_of_dvd hpr)

private theorem dvd_of_not_nine_dvd {g y : ℕ} (hnot9 : ¬ 9 ∣ g) (h3y : 3 ∣ y) (hd : g ∣ 3 * y) :
    g ∣ y := by
  by_cases h3g : 3 ∣ g
  · obtain ⟨g', rfl⟩ := h3g
    obtain ⟨y', rfl⟩ := h3y
    have hnot3 : ¬ 3 ∣ g' := fun ⟨t, ht⟩ => hnot9 ⟨t, by rw [ht]; ring⟩
    have hcop : Nat.Coprime g' 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
    have hg' : g' ∣ 3 * y' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    have hg'y' : g' ∣ y' := hcop.dvd_of_dvd_mul_left hg'
    exact Nat.mul_dvd_mul_left 3 hg'y'
  · have hcop : Nat.Coprime g 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3g).symm
    exact hcop.dvd_of_dvd_mul_left hd

private theorem gcd_dvd_of_bad_list {d g x : ℕ} {B : List ℕ}
    (hgd : g ∣ d) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ q : ℕ, q.Prime → q ∣ d → q = 3 ∨ q % 3 = 1)
    (hB : ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ x)))
    (hdvd : g ∣ x * B.prod) : g ∣ x := by
  induction B with
  | nil => simpa using hdvd
  | cons b bs ih =>
    simp only [List.prod_cons] at hdvd
    have hb := hB b (by simp)
    have hrew : x * (b * bs.prod) = b * (x * bs.prod) := by ring
    rw [hrew] at hdvd
    have hstep : g ∣ x * bs.prod := by
      rcases hb.2 with hmod2 | ⟨rfl, h3x⟩
      · have hnb : ¬ b ∣ d := fun hbd => by
          rcases hprim3 b hb.1 hbd with rfl | h1 <;> omega
        have hnbg : ¬ b ∣ g := fun hbg => hnb (hbg.trans hgd)
        exact ((hb.1.coprime_iff_not_dvd.mpr hnbg).symm).dvd_of_dvd_mul_left hdvd
      · exact dvd_of_not_nine_dvd (fun h9 => hnot9 (h9.trans hgd))
          (h3x.trans (dvd_mul_right x bs.prod)) hdvd
    exact ih (fun q hq => hB q (by simp [hq])) hstep

private theorem gcd_dvd_sgood {d r a s : ℕ} {B : List ℕ}
    (hd_odd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ q : ℕ, q.Prime → q ∣ d → q = 3 ∨ q % 3 = 1)
    (hfac : 2 ^ a * s * B.prod = r - 1)
    (hB : ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ s))) :
    Nat.gcd d (r - 1) ∣ s := by
  set g := Nat.gcd d (r - 1)
  have hgd : g ∣ d := Nat.gcd_dvd_left d (r - 1)
  have hgr : g ∣ 2 ^ a * (s * B.prod) := by
    rw [← mul_assoc, hfac]; exact Nat.gcd_dvd_right d (r - 1)
  have hg_odd : ¬ 2 ∣ g := fun h2 => by
    have := Nat.mod_eq_zero_of_dvd (h2.trans hgd); omega
  have hcop2 : Nat.Coprime g (2 ^ a) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hg_odd).symm).pow_right a
  exact gcd_dvd_of_bad_list hgd hnot9 hprim3 hB (hcop2.dvd_of_dvd_mul_left hgr)

private theorem powMod_four_eq_pred_of_gcd_dvd {d r t : ℕ}
    (hr : r.Prime) (hr4 : r % 4 = 1) (hrd : r ∣ 4 ^ d + 1)
    (ht_odd : t % 2 = 1) (hg : Nat.gcd d (r - 1) ∣ t) :
    powMod 4 t r = r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr5 : 5 ≤ r := by
    have := hr.two_le; omega
  have h4ne : (4 : ZMod r) ≠ 0 := by
    change ((4 : ℕ) : ZMod r) ≠ 0
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 4 r).mp h
    have := Nat.le_of_dvd (by decide : 0 < 4) hdiv
    omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have h4d : (4 : ZMod r) ^ d = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hrd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h4_2d : (4 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h4d]; norm_num
  have h4_r1 : (4 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4ne
  have ho_dvd : orderOf (4 : ZMod r) ∣ Nat.gcd (2 * d) (r - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4_2d) (orderOf_dvd_of_pow_eq_one h4_r1)
  have hgcd2 : Nat.gcd (2 * d) (r - 1) ∣ 2 * t := by
    have hr_even : r - 1 = 2 * ((r - 1) / 2) := by omega
    rw [hr_even, Nat.gcd_mul_left]
    apply Nat.mul_dvd_mul_left 2
    have hdiv : Nat.gcd d ((r - 1) / 2) ∣ Nat.gcd d (r - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ⟨2, by omega⟩)
    exact hdiv.trans hg
  have hsq : ((4 : ZMod r) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp (ho_dvd.trans hgcd2)
  have hne1 : (4 : ZMod r) ^ t ≠ 1 := by
    intro h1
    have hdt : ((4 : ZMod r) ^ d) ^ t = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
    rw [h4d, (Nat.odd_iff.mpr ht_odd).neg_one_pow] at hdt
    exact h2ne (by linear_combination -hdt)
  have hneg : (4 : ZMod r) ^ t = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr4t : r ∣ 4 ^ t + 1 := by
    apply (ZMod.natCast_eq_zero_iff (4 ^ t + 1) r).mp
    push_cast; rw [hneg, neg_add_cancel]
  rw [powMod_eq]
  have hmod0 : (4 ^ t + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hr4t
  have hlt : 4 ^ t % r < r := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod] at hmod0
  have h1r : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1r] at hmod0
  by_contra hne
  have hsum_lt : 4 ^ t % r + 1 < r := by omega
  rw [Nat.mod_eq_of_lt hsum_lt] at hmod0
  omega

private inductive ElimCert
  | mod9 : ElimCert
  | mod4Three (r : ℕ) : ElimCert
  | badPrime (r a s : ℕ) (B : List ℕ) : ElimCert
  | forcePrime (r a s q r2 : ℕ) (B : List ℕ) : ElimCert

private def checkBadList (s : ℕ) (B : List ℕ) : Bool :=
  B.all (fun b => decide (b < 5400) && isPrimeLt5400 b && (b % 3 == 2 || (b == 3 && s % 3 == 0)))

private def checkElim (u : ℕ) : ElimCert → Bool
  | .mod9 => ((5 * u) % 9 == 2) || ((5 * u) % 9 == 5 && u % 13 != 0)
  | .mod4Three r => decide (0 < r) && (u % r == 0) && (r % 4 == 3)
  | .badPrime r a s B =>
      decide (r < 5400) && isPrimeLt5400 r && (r % 4 == 1) && (u % r == 0) &&
      (2 ^ a * s * B.prod == r - 1) && (s % 2 == 1) && checkBadList s B &&
      (powMod 4 s r != r - 1)
  | .forcePrime r a s q r2 B =>
      decide (r < 5400) && isPrimeLt5400 r && (r % 4 == 1) && (u % r == 0) &&
      (2 ^ a * s * B.prod == r - 1) && (s % 2 == 1) && checkBadList s B &&
      decide (q < 5400) && isPrimeLt5400 q && (q % 2 == 1) && (s % q == 0) &&
      ((s / q) % q != 0) && (powMod 4 (s / q) r != r - 1) &&
      (if r2 == 0 then
        (q == 3) && ((5 * u) % 9 != 5 || u % 13 != 0)
      else
        decide (r2 < 965) && isPrimeLt5400 r2 && (powMod 4 q r2 == r2 - 1) && ((5 * u) % r2 != 0))

private theorem checkBadList_sound {s : ℕ} {B : List ℕ} (h : checkBadList s B = true) :
    ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ s)) := by
  unfold checkBadList at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at h
  intro b hb
  rcases h b hb with ⟨⟨hlt, hp⟩, hcond⟩
  refine ⟨isPrimeLt5400_sound hlt hp, ?_⟩
  rcases hcond with h2 | ⟨h3, hs3⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h3, Nat.dvd_of_mod_eq_zero hs3⟩

private theorem elim_false {d p q u : ℕ} {cert : ElimCert}
    (hd_odd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hlt : p < q)
    (hc_mul : p * q * (5 * u) = 4 ^ d + 1)
    (h3_65 : 3 ∣ d → 65 ∣ 5 * u)
    (hc9_3 : 3 ∣ d → (5 * u) % 9 = 5)
    (hc9_not3 : ¬ 3 ∣ d → (5 * u) % 9 = 1 ∨ (5 * u) % 9 = 4 ∨
      (5 * u) % 9 = 7 ∨ (5 * u) % 9 = 8)
    (hcert : checkElim u cert = true) : False := by
  have hd_pos : 0 < d := by omega
  have h5u_dvd : 5 * u ∣ 4 ^ d + 1 := ⟨p * q, by rw [← hc_mul, mul_comm]⟩
  have hu_dvd : u ∣ 4 ^ d + 1 := (dvd_mul_left u 5).trans h5u_dvd
  cases cert with
  | mod9 =>
    unfold checkElim at hcert
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    by_cases h3 : 3 ∣ d
    · have h9 := hc9_3 h3
      have h65 := h3_65 h3
      have h13 : u % 13 = 0 := by
        obtain ⟨k, hk⟩ := h65
        have : u = 13 * k := by omega
        omega
      omega
    · have h9 := hc9_not3 h3
      omega
  | mod4Three r =>
    unfold checkElim at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨_, hru⟩, hr3⟩
    obtain ⟨w, hwp, hw3, hwr⟩ := exists_prime_mod4_three hr3
    have hwd : w ∣ 4 ^ d + 1 := (hwr.trans (Nat.dvd_of_mod_eq_zero hru)).trans hu_dvd
    have := prime_mod_four_of_dvd_four_pow_add_one hwp hd_pos hwd
    omega
  | badPrime r a s B =>
    unfold checkElim at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hrlt, hrp⟩, hr4⟩, hru⟩, hfac⟩, hsodd⟩, hB⟩, hne⟩
    have hr_prime : r.Prime := isPrimeLt5400_sound hrlt hrp
    have hrd : r ∣ 4 ^ d + 1 := (Nat.dvd_of_mod_eq_zero hru).trans hu_dvd
    have hg := gcd_dvd_sgood hd_odd hnot9 hprim3 hfac (checkBadList_sound hB)
    exact hne (powMod_four_eq_pred_of_gcd_dvd hr_prime hr4 hrd hsodd hg)
  | forcePrime r a s q0 r2 B =>
    unfold checkElim at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrlt, hrp⟩, hr4⟩, hru⟩, hfac⟩, hsodd⟩, hB⟩, hqlt⟩, hqp⟩, hqodd⟩, hqs⟩, hqnot⟩, hne⟩, htail⟩
    have hr_prime : r.Prime := isPrimeLt5400_sound hrlt hrp
    have hq_prime : q0.Prime := isPrimeLt5400_sound hqlt hqp
    have hrd : r ∣ 4 ^ d + 1 := (Nat.dvd_of_mod_eq_zero hru).trans hu_dvd
    have hg := gcd_dvd_sgood hd_odd hnot9 hprim3 hfac (checkBadList_sound hB)
    have hq_dvd_d : q0 ∣ d := by
      by_contra hndvd
      have hcop : Nat.Coprime (Nat.gcd d (r - 1)) q0 :=
        ((hq_prime.coprime_iff_not_dvd.mpr (fun h => hndvd (h.trans (Nat.gcd_dvd_left d (r - 1))))).symm)
      have hsmul : s = q0 * (s / q0) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqs)).symm
      have hg' : Nat.gcd d (r - 1) ∣ s / q0 := hcop.dvd_of_dvd_mul_left (hsmul ▸ hg)
      have hsq_odd : (s / q0) % 2 = 1 := by
        have h2 := congrArg (· % 2) hsmul
        rw [Nat.mul_mod, hqodd, one_mul] at h2
        omega
      exact hne (powMod_four_eq_pred_of_gcd_dvd hr_prime hr4 hrd hsq_odd hg')
    split_ifs at htail with hr2z'
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at htail
      rcases htail with ⟨rfl, hbad⟩
      have h9 := hc9_3 hq_dvd_d
      have h65 := h3_65 hq_dvd_d
      have h13 : u % 13 = 0 := by
        obtain ⟨k, hk⟩ := h65
        have : u = 13 * k := by omega
        omega
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at htail
      rcases htail with ⟨⟨⟨hr2lt, hr2p⟩, hpow2⟩, hndvd2⟩
      have hr2_prime : r2.Prime := isPrimeLt5400_sound (by omega) hr2p
      rw [powMod_eq] at hpow2
      have hr2_4q : r2 ∣ 4 ^ q0 + 1 := by
        have hr2_ge2 : 2 ≤ r2 := hr2_prime.two_le
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hpow2, Nat.mod_eq_of_lt (by omega : 1 < r2),
          show r2 - 1 + 1 = r2 by omega, Nat.mod_self]
      obtain ⟨t, ht⟩ := hq_dvd_d
      have ht_odd : Odd t := Nat.odd_iff.mpr (by
        have h2 := congrArg (· % 2) ht
        rw [Nat.mul_mod, hqodd, one_mul] at h2
        omega)
      have h4q_4d : 4 ^ q0 + 1 ∣ 4 ^ d + 1 := by
        rw [ht, pow_mul]
        simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow (4 ^ q0) 1
      have hr2_4d : r2 ∣ p * q * (5 * u) := hc_mul ▸ (hr2_4q.trans h4q_4d)
      rcases hr2_prime.dvd_mul.mp hr2_4d with hr2pq | hr2c
      · rcases hr2_prime.dvd_mul.mp hr2pq with hr2p' | hr2q'
        · have := (Nat.prime_dvd_prime_iff_eq hr2_prime hp).mp hr2p'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr2_prime hq).mp hr2q'; omega
      · exact hndvd2 (Nat.mod_eq_zero_of_dvd hr2c)

private def checkChunkAux (base : ℕ) : List ElimCert → Bool
  | [] => true
  | c :: cs =>
      (if decide (5393 ≤ base) || (base % 5 == 0) then true else checkElim base c) &&
      checkChunkAux (base + 8) cs

private theorem checkChunkAux_get {base : ℕ} {L : List ElimCert} (h : checkChunkAux base L = true)
    (i : ℕ) (hi : i < L.length) (hlt : base + 8 * i < 5393) (h5 : (base + 8 * i) % 5 ≠ 0) :
    checkElim (base + 8 * i) (L[i]'hi) = true := by
  induction L generalizing base i with
  | nil => cases hi
  | cons c cs ih =>
    unfold checkChunkAux at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [mul_zero, add_zero] at hlt h5 ⊢
      have hcond : (decide (5393 ≤ base) || (base % 5 == 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        exact ⟨by omega, h5⟩
      simpa [hcond] using h.1
    | succ j =>
      have hj : j < cs.length := Nat.lt_of_succ_lt_succ hi
      have hrew : base + 8 * (j + 1) = (base + 8) + 8 * j := by ring
      rw [hrew] at hlt h5 ⊢
      exact ih h.2 j hj hlt h5

private def certChunk0 : List ElimCert := [
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod9,
  .badPrime 233 3 1 [29],
  .badPrime 241 4 3 [5],
  .mod4Three 3,
  .badPrime 257 8 1 [],
  .mod9,
  .mod4Three 3,
  .badPrime 281 3 7 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .forcePrime 313 3 39 3 0 [],
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod9,
  .badPrime 353 5 1 [11],
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod4Three 3,
  .badPrime 401 4 1 [5, 5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 449 6 7 [],
  .forcePrime 457 3 57 19 229 [],
  .mod9,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .badPrime 521 3 13 [5],
  .mod4Three 23,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 569 3 1 [71],
  .mod9,
  .mod9,
  .forcePrime 593 4 37 37 149 [],
  .badPrime 601 3 3 [5, 5],
  .mod4Three 3,
  .badPrime 617 3 7 [11],
  .mod9,
  .mod4Three 3,
  .badPrime 641 7 1 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 673 5 21 [],
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod9,
  .mod4Three 23
]

private theorem certChunk0_ok : checkChunkAux 201 certChunk0 = true := by decide +kernel
private theorem certChunk0_len : certChunk0.length = 65 := by decide


private def certChunk1 : List ElimCert := [
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .badPrime 761 3 19 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .badPrime 809 3 1 [101],
  .mod4Three 19,
  .mod9,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .badPrime 857 3 1 [107],
  .mod9,
  .mod4Three 3,
  .badPrime 881 4 1 [5, 11],
  .mod4Three 7,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 929 5 1 [29],
  .mod9,
  .mod9,
  .badPrime 953 3 7 [17],
  .mod4Three 31,
  .mod4Three 3,
  .badPrime 977 4 61 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 1033 3 129 [],
  .mod4Three 3,
  .badPrime 1049 3 1 [131],
  .mod9,
  .mod9,
  .badPrime 37 2 3 [3],
  .mod9,
  .mod4Three 3,
  .badPrime 1097 3 1 [137],
  .mod9,
  .mod4Three 3,
  .mod4Three 19,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod9,
  .badPrime 1193 3 1 [149],
  .mod9,
  .mod4Three 3,
  .badPrime 1217 6 19 [],
  .mod9,
  .mod4Three 3
]

private theorem certChunk1_ok : checkChunkAux 721 certChunk1 = true := by decide +kernel
private theorem certChunk1_len : certChunk1.length = 65 := by decide


private def certChunk2 : List ElimCert := [
  .badPrime 17 4 1 [],
  .forcePrime 1249 5 39 3 0 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 1289 3 7 [23],
  .mod9,
  .mod9,
  .badPrime 101 2 1 [5, 5],
  .badPrime 1321 3 3 [5, 11],
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .badPrime 1361 4 1 [5, 17],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 1409 7 1 [11],
  .mod9,
  .mod9,
  .badPrime 1433 3 1 [179],
  .mod9,
  .mod4Three 3,
  .mod4Three 31,
  .mod9,
  .mod4Three 3,
  .badPrime 1481 3 37 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .forcePrime 29 2 7 7 113 [],
  .mod9,
  .badPrime 1553 4 97 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 19,
  .mod9,
  .mod4Three 3,
  .badPrime 1601 6 1 [5, 5],
  .badPrime 1609 3 201 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9,
  .mod9,
  .mod4Three 7,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 1697 5 1 [53],
  .mod9,
  .mod4Three 3,
  .badPrime 1721 3 43 [5],
  .mod4Three 7,
  .mod4Three 3,
  .mod9,
  .badPrime 1753 3 219 []
]

private theorem certChunk2_ok : checkChunkAux 1241 certChunk2 = true := by decide +kernel
private theorem certChunk2_len : certChunk2.length = 65 := by decide


private def certChunk3 : List ElimCert := [
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .mod9,
  .mod9,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .mod4Three 23,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 1889 5 1 [59],
  .mod4Three 7,
  .mod9,
  .badPrime 1913 3 1 [239],
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 11,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod9,
  .mod4Three 19,
  .forcePrime 13 2 3 3 0 [],
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .badPrime 2081 5 13 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 2113 6 3 [11],
  .mod4Three 3,
  .forcePrime 2129 4 133 7 29 [],
  .mod9,
  .mod9,
  .badPrime 2153 3 1 [269],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod4Three 31,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .badPrime 37 2 3 [3],
  .mod9,
  .badPrime 2273 5 1 [71]
]

private theorem certChunk3_ok : checkChunkAux 1761 certChunk3 = true := by decide +kernel
private theorem certChunk3_len : certChunk3.length = 65 := by decide


private def certChunk4 : List ElimCert := [
  .mod9,
  .mod4Three 3,
  .badPrime 2297 3 7 [41],
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 23,
  .mod9,
  .mod9,
  .badPrime 2393 3 13 [23],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 2417 4 151 [],
  .mod9,
  .mod4Three 3,
  .badPrime 2441 3 61 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 2473 3 309 [],
  .mod4Three 3,
  .mod4Three 19,
  .mod9,
  .mod9,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod4Three 43,
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 2609 4 163 [],
  .forcePrime 2617 3 327 3 0 [],
  .mod9,
  .badPrime 2633 3 7 [47],
  .mod9,
  .mod4Three 3,
  .badPrime 2657 5 1 [83],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 2689 7 21 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 2729 3 31 [11],
  .mod9,
  .mod9,
  .badPrime 2753 6 43 [],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 2777 3 1 [347],
  .mod9,
  .mod4Three 3
]

private theorem certChunk4_ok : checkChunkAux 2281 certChunk4 = true := by decide +kernel
private theorem certChunk4_len : certChunk4.length = 65 := by decide


private def certChunk5 : List ElimCert := [
  .badPrime 2801 4 7 [5, 5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 2833 4 3 [59],
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod9,
  .badPrime 17 4 1 [],
  .mod9,
  .mod4Three 3,
  .badPrime 2897 4 181 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 23,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 2969 3 7 [53],
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .badPrime 41 3 1 [5],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .badPrime 3041 5 19 [5],
  .badPrime 3049 3 381 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .forcePrime 3089 4 193 193 773 [],
  .mod9,
  .mod9,
  .mod4Three 11,
  .forcePrime 3121 4 39 3 0 [5],
  .mod4Three 3,
  .badPrime 3137 6 49 [],
  .mod9,
  .mod4Three 3,
  .badPrime 109 2 3 [3, 3],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod4Three 31,
  .mod4Three 3,
  .badPrime 3209 3 1 [401],
  .mod9,
  .mod9,
  .badPrime 61 2 3 [5],
  .mod9,
  .mod4Three 3,
  .badPrime 3257 3 37 [11],
  .mod9,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9
]

private theorem certChunk5_ok : checkChunkAux 2801 certChunk5 = true := by decide +kernel
private theorem certChunk5_len : certChunk5.length = 65 := by decide


private def certChunk6 : List ElimCert := [
  .mod4Three 3,
  .badPrime 3329 8 13 [],
  .mod4Three 47,
  .mod9,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 3449 3 1 [431],
  .mod9,
  .mod9,
  .mod4Three 23,
  .mod4Three 59,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 43,
  .mod9,
  .mod9,
  .badPrime 3593 3 1 [449],
  .badPrime 277 2 3 [23],
  .mod4Three 3,
  .badPrime 3617 5 1 [113],
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 3697 4 21 [11],
  .mod9,
  .mod4Three 47,
  .mod9,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod9,
  .mod4Three 3,
  .badPrime 3761 4 1 [5, 47],
  .forcePrime 3769 3 471 3 0 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod9,
  .badPrime 3833 3 1 [479]
]

private theorem certChunk6_ok : checkChunkAux 3321 certChunk6 = true := by decide +kernel
private theorem certChunk6_len : certChunk6.length = 65 := by decide


private def certChunk7 : List ElimCert := [
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .forcePrime 3881 3 97 97 389 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 3929 3 1 [491],
  .mod9,
  .mod9,
  .mod4Three 59,
  .mod9,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod9,
  .mod4Three 3,
  .badPrime 4001 5 1 [5, 5, 5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 4049 4 1 [11, 23],
  .badPrime 4057 3 507 [],
  .mod9,
  .badPrime 4073 3 1 [509],
  .mod9,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .badPrime 4129 5 129 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod9,
  .mod4Three 7,
  .badPrime 4201 3 21 [5, 5],
  .mod4Three 3,
  .badPrime 4217 3 31 [17],
  .mod9,
  .mod4Three 3,
  .badPrime 4241 4 1 [5, 53],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 4273 4 3 [89],
  .mod4Three 3,
  .badPrime 4289 6 67 [],
  .mod9,
  .mod9,
  .mod4Three 19,
  .mod9,
  .mod4Three 3,
  .badPrime 4337 4 271 [],
  .mod9,
  .mod4Three 3
]

private theorem certChunk7_ok : checkChunkAux 3841 certChunk7 = true := by decide +kernel
private theorem certChunk7_len : certChunk7.length = 65 := by decide


private def certChunk8 : List ElimCert := [
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 4409 3 19 [29],
  .mod4Three 7,
  .mod9,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .badPrime 4457 3 1 [557],
  .mod9,
  .mod4Three 3,
  .badPrime 4481 7 7 [5],
  .mod4Three 67,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 349 2 3 [29],
  .mod9,
  .forcePrime 29 2 7 7 113 [],
  .badPrime 4561 4 57 [5],
  .mod4Three 3,
  .mod4Three 23,
  .mod9,
  .mod4Three 3,
  .mod4Three 43,
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 4649 3 7 [83],
  .mod9,
  .mod9,
  .badPrime 4673 6 73 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .badPrime 4721 4 1 [5, 59],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 17 4 1 [],
  .mod9,
  .badPrime 4793 3 1 [599],
  .mod9,
  .mod4Three 3,
  .forcePrime 4817 4 301 7 29 [],
  .mod9,
  .mod4Three 3,
  .mod4Three 47,
  .forcePrime 13 2 3 3 0 [],
  .mod4Three 3,
  .mod9,
  .mod9
]

private theorem certChunk8_ok : checkChunkAux 4361 certChunk8 = true := by decide +kernel
private theorem certChunk8_len : certChunk8.length = 65 := by decide


private def certChunk9 : List ElimCert := [
  .mod4Three 3,
  .badPrime 4889 3 13 [47],
  .mod9,
  .mod9,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4937 3 1 [617],
  .mod9,
  .mod4Three 3,
  .mod4Three 11,
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 4993 7 39 [],
  .mod4Three 3,
  .badPrime 5009 4 313 [],
  .mod9,
  .mod9,
  .mod4Three 7,
  .mod9,
  .mod4Three 3,
  .forcePrime 13 2 3 3 0 [],
  .mod9,
  .mod4Three 3,
  .badPrime 5081 3 127 [5],
  .mod9,
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 11,
  .mod9,
  .badPrime 5153 5 7 [23],
  .mod9,
  .mod4Three 3,
  .mod4Three 31,
  .mod9,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 5209 3 651 [],
  .mod4Three 3,
  .mod9,
  .mod9,
  .mod4Three 3,
  .badPrime 181 2 3 [3, 5],
  .mod9,
  .mod9,
  .badPrime 5273 3 1 [659],
  .badPrime 5281 5 3 [5, 11],
  .mod4Three 3,
  .badPrime 5297 4 331 [],
  .mod9,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9,
  .mod4Three 3,
  .mod9,
  .badPrime 101 2 1 [5, 5],
  .mod4Three 3,
  .mod4Three 7,
  .mod9,
  .mod9,
  .mod9
]

private theorem certChunk9_ok : checkChunkAux 4881 certChunk9 = true := by decide +kernel
private theorem certChunk9_len : certChunk9.length = 65 := by decide

private theorem cofactor_ge_26965 {d p q : ℕ}
    (hd_odd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hlt : p < q)
    (hpq_d : p * q ∣ 4 ^ d + 1)
    (hc40 : (4 ^ d + 1) / (p * q) % 40 = 5)
    (hnot25 : ¬ 25 ∣ (4 ^ d + 1) / (p * q))
    (h3_65 : 3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q))
    (hc1005 : 1005 ≤ (4 ^ d + 1) / (p * q))
    (hc9_3 : 3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 5)
    (hc9_not3 : ¬ 3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 1 ∨
      (4 ^ d + 1) / (p * q) % 9 = 4 ∨ (4 ^ d + 1) / (p * q) % 9 = 7 ∨
      (4 ^ d + 1) / (p * q) % 9 = 8) :
    26965 ≤ (4 ^ d + 1) / (p * q) := by
  set c := (4 ^ d + 1) / (p * q)
  by_contra hlt26965
  set u := c / 5
  have hcu : c = 5 * u := by omega
  have hu_ge : 201 ≤ u := by omega
  have hu_lt : u < 5393 := by omega
  have hu8 : u % 8 = 1 := by omega
  have hu5 : u % 5 ≠ 0 := by
    intro h0
    apply hnot25
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨v, by omega⟩
  have hc_mul : p * q * (5 * u) = 4 ^ d + 1 := by
    rw [← hcu]; exact Nat.mul_div_cancel' hpq_d
  rw [hcu] at h3_65 hc9_3 hc9_not3
  set idx := (u - 201) / 8
  have hidx_lt : idx < 650 := by omega
  have hu_eq : u = 201 + 8 * idx := by omega
  set blk := idx / 65
  set off := idx % 65
  have hblk_lt : blk < 10 := by omega
  have hoff_lt : off < 65 := Nat.mod_lt idx (by decide)
  have hidx_split : idx = 65 * blk + off := by omega
  interval_cases blk
  · have hbase : u = 201 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk0_ok off (by rw [certChunk0_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 721 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk1_ok off (by rw [certChunk1_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 1241 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk2_ok off (by rw [certChunk2_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 1761 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk3_ok off (by rw [certChunk3_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 2281 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk4_ok off (by rw [certChunk4_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 2801 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk5_ok off (by rw [certChunk5_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 3321 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk6_ok off (by rw [certChunk6_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 3841 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk7_ok off (by rw [certChunk7_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 4361 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk8_ok off (by rw [certChunk8_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc
  · have hbase : u = 4881 + 8 * off := by omega
    have hc := checkChunkAux_get certChunk9_ok off (by rw [certChunk9_len]; exact hoff_lt) (by omega) (by omega)
    rw [← hbase] at hc
    exact elim_false hd_odd hnot9 hprim3 hp hq hp965 hlt hc_mul h3_65 hc9_3 hc9_not3 hc

private theorem order_four_dvd_self {r d : ℕ} (hr : r.Prime) (h2 : 2 < r)
    (hd_odd : d % 2 = 1) (hd : r ∣ 4 ^ d + 1) :
    orderOf (2 : ZMod r) / 4 ∣ d ∧ r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have htwo_ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have h2r := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2r; omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hd
  push_cast at hz
  have h2d : (2 : ZMod r) ^ (2 * d) = -1 := by
    have h4 : (4 : ZMod r) ^ d = (2 : ZMod r) ^ (2 * d) := by rw [pow_mul]; norm_num
    linear_combination hz - h4
  have h4d : (2 : ZMod r) ^ (4 * d) = 1 := by
    rw [show 4 * d = 2 * d * 2 by ring, pow_mul, h2d]; norm_num
  set o := orderOf (2 : ZMod r)
  have ho_dvd : o ∣ 4 * d := orderOf_dvd_of_pow_eq_one h4d
  have ho_not : ¬ o ∣ 2 * d := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h2d] at h1
    exact htwo_ne (by linear_combination -h1)
  have h4o : 4 ∣ o := by
    by_contra hnot4
    have hmod : o % 4 = 1 ∨ o % 4 = 2 ∨ o % 4 = 3 := by omega
    rcases hmod with h1 | h2o | h3
    · have hcop : Nat.Coprime o 2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * d = 2 * (2 * d) by ring] at ho_dvd))
    · obtain ⟨u, hu⟩ : 2 ∣ o := Nat.dvd_of_mod_eq_zero (by omega)
      have hcop : Nat.Coprime u 2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
      have hu2d : u ∣ 2 * d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        (by rw [← hu]; rwa [show 4 * d = 2 * (2 * d) by ring] at ho_dvd)
      exact ho_not (hu ▸ Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left hu2d))
    · have hcop : Nat.Coprime o 2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * d = 2 * (2 * d) by ring] at ho_dvd))
  have ho_eq : o = 4 * (o / 4) := by omega
  have hdm : o / 4 ∣ d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (ho_eq ▸ ho_dvd)
  have hd_pos : 0 < o / 4 := by
    by_contra h0
    have hz0 : o / 4 = 0 := by omega
    rw [hz0] at hdm
    have := zero_dvd_iff.mp hdm; omega
  have hsq : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one (2 : ZMod r)
  have hne1 : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < 2 * (o / 4)) (orderOf_dvd_of_pow_eq_one h)
    omega
  have hneg : (2 : ZMod r) ^ (2 * (o / 4)) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr_dvd : r ∣ 4 ^ (o / 4) + 1 := by
    apply (ZMod.natCast_eq_zero_iff (4 ^ (o / 4) + 1) r).mp
    push_cast
    have h4 : (4 : ZMod r) ^ (o / 4) = (2 : ZMod r) ^ (2 * (o / 4)) := by rw [pow_mul]; norm_num
    rw [h4, hneg, neg_add_cancel]
  exact ⟨hdm, hr_dvd⟩

private theorem order_div_four_ge_13 {r d : ℕ} (hr : r.Prime) (hr965 : 965 ≤ r)
    (hd_odd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ q : ℕ, q.Prime → q ∣ d → q = 3 ∨ q % 3 = 1)
    (hd : r ∣ 4 ^ d + 1) : 13 ≤ orderOf (2 : ZMod r) / 4 := by
  obtain ⟨hdm, hr_dvd⟩ := order_four_dvd_self hr (by omega) hd_odd hd
  set k := orderOf (2 : ZMod r) / 4
  have hk_odd : k % 2 = 1 := by
    obtain ⟨t, ht⟩ := hdm
    have h2 := congrArg (· % 2) ht
    rw [Nat.mul_mod] at h2
    by_contra hk0
    have hk2 : k % 2 = 0 := by omega
    rw [hk2, zero_mul] at h2
    omega
  by_contra hlt13
  have hcases : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 := by omega
  rcases hcases with hk | hk | hk | hk | hk | hk
  · rw [hk] at hr_dvd
    have := Nat.le_of_dvd (by decide : 0 < 4 ^ 1 + 1) hr_dvd; omega
  · rw [hk] at hr_dvd
    have := Nat.le_of_dvd (by decide : 0 < 4 ^ 3 + 1) hr_dvd; omega
  · have := hprim3 5 (by decide) (hk ▸ hdm); omega
  · rw [hk] at hr_dvd
    have hfac : 4 ^ 7 + 1 = 5 * (29 * 113) := by decide
    rw [hfac] at hr_dvd
    rcases hr.dvd_mul.mp hr_dvd with h5 | h29_113
    · have := Nat.le_of_dvd (by decide : 0 < 5) h5; omega
    · rcases hr.dvd_mul.mp h29_113 with h29 | h113
      · have := Nat.le_of_dvd (by decide : 0 < 29) h29; omega
      · have := Nat.le_of_dvd (by decide : 0 < 113) h113; omega
  · exact hnot9 (hk ▸ hdm)
  · have := hprim3 11 (by decide) (hk ▸ hdm); omega

private theorem aurifeuillean_props {d : ℕ} (hd_odd : d % 2 = 1) (hd7 : 7 ≤ d) :
    (2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) = 4 ^ d + 1 ∧
    (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 8 = 1 ∧
    (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 8 = 1 ∧
    2 ^ (d + 2) ≤ 5 * (2 ^ d - 2 ^ ((d + 1) / 2) + 1) := by
  set t := (d + 1) / 2
  have h2t : 2 * t = d + 1 := by omega
  have ht4 : 4 ≤ t := by omega
  have htm : t + 3 ≤ d := by omega
  have hpow_le : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hprod : (2 ^ d - 2 ^ t + 1) * (2 ^ d + 2 ^ t + 1) = 4 ^ d + 1 := by
    zify [hpow_le]
    have h4 : (4 : ℤ) ^ d = ((2 : ℤ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ d := by
      rw [← pow_mul, show t * 2 = d + 1 by omega, pow_succ]; ring
    rw [h4]; linear_combination -h2
  have h8t : 8 ∣ 2 ^ t := by
    rw [show 2 ^ t = 8 * 2 ^ (t - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (t - 3) = t by omega]]
    exact dvd_mul_right 8 _
  have h8d : 8 ∣ 2 ^ d := by
    rw [show 2 ^ d = 8 * 2 ^ (d - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (d - 3) = d by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨ut, hut⟩ := h8t
  obtain ⟨ud, hud⟩ := h8d
  have hL8 : (2 ^ d - 2 ^ t + 1) % 8 = 1 := by omega
  have hM8 : (2 ^ d + 2 ^ t + 1) % 8 = 1 := by omega
  have h8lt : 8 * 2 ^ t ≤ 2 ^ d := by
    calc 8 * 2 ^ t = 2 ^ (t + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) htm
  have h5L : 2 ^ (d + 2) ≤ 5 * (2 ^ d - 2 ^ t + 1) := by
    have hpow2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; ring
    omega
  exact ⟨hprod, hL8, hM8, h5L⟩

private theorem sign_split_props {d p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : n % 2 = 1) (hmul : p * q = 4 + n ^ 2)
    (hpq_d : p * q ∣ 4 ^ d + 1) (hnlt : n < 2 ^ d) :
    Nat.Coprime (2 ^ (d + 1) - n) (2 ^ (d + 1) + n) ∧
    (2 ^ (d + 1) - n) * (2 ^ (d + 1) + n) = (4 * ((4 ^ d + 1) / (p * q)) - 1) * (p * q) ∧
    (p ∣ 2 ^ (d + 1) - n ∨ p ∣ 2 ^ (d + 1) + n) ∧
    (q ∣ 2 ^ (d + 1) - n ∨ q ∣ 2 ^ (d + 1) + n) := by
  set c := (4 ^ d + 1) / (p * q)
  have hc_mul : p * q * c = 4 ^ d + 1 := Nat.mul_div_cancel' hpq_d
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hcz => by
    rw [hcz, mul_zero] at hc_mul
    exact Nat.succ_ne_zero _ hc_mul.symm
  have hle : n ≤ 2 ^ (d + 1) := by
    have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hprod : (2 ^ (d + 1) - n) * (2 ^ (d + 1) + n) = (4 * c - 1) * (p * q) := by
    have h4c : 1 ≤ 4 * c := by omega
    zify [hle, h4c]
    have hmulz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast hmul
    have hcz : (p : ℤ) * q * c = (4 : ℤ) ^ d + 1 := by exact_mod_cast hc_mul
    have hpow : ((2 : ℤ) ^ (d + 1)) ^ 2 = 4 * (4 : ℤ) ^ d := by
      rw [← pow_mul, show (d + 1) * 2 = 2 + 2 * d by ring, pow_add, pow_mul]; norm_num
    linear_combination hpow - 4 * hcz + hmulz
  have hcop : Nat.Coprime (2 ^ (d + 1) - n) (2 ^ (d + 1) + n) := by
    set g := Nat.gcd (2 ^ (d + 1) - n) (2 ^ (d + 1) + n)
    have hgl : g ∣ 2 ^ (d + 1) - n := Nat.gcd_dvd_left _ _
    have hgr : g ∣ 2 ^ (d + 1) + n := Nat.gcd_dvd_right _ _
    have hsum : g ∣ (2 ^ (d + 1) - n) + (2 ^ (d + 1) + n) := Nat.dvd_add hgl hgr
    have hsum_eq : (2 ^ (d + 1) - n) + (2 ^ (d + 1) + n) = 2 ^ (d + 2) := by
      rw [show 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) by rw [pow_succ]; ring]
      omega
    rw [hsum_eq] at hsum
    have h2pow : 2 ∣ 2 ^ (d + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨k, hk⟩ := h2pow
    have hodd_r : (2 ^ (d + 1) + n) % 2 = 1 := by omega
    have hg_odd : ¬ 2 ∣ g := fun h2g => by
      have := Nat.mod_eq_zero_of_dvd (h2g.trans hgr); omega
    have hcop2 : Nat.Coprime g (2 ^ (d + 2)) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hg_odd).symm).pow_right (d + 2)
    exact Nat.dvd_one.mp (hcop2.dvd_of_dvd_mul_right (by simpa using hsum))
  have hp_sp : p ∣ 2 ^ (d + 1) - n ∨ p ∣ 2 ^ (d + 1) + n :=
    hp.dvd_mul.mp (hprod ▸ dvd_mul_of_dvd_right (dvd_mul_right p q) _)
  have hq_sp : q ∣ 2 ^ (d + 1) - n ∨ q ∣ 2 ^ (d + 1) + n :=
    hq.dvd_mul.mp (hprod ▸ dvd_mul_of_dvd_right (dvd_mul_left q p) _)
  exact ⟨hcop, hprod, hp_sp, hq_sp⟩

/-- Finite contiguous least-common-exponent range 192 < d <= 240 (9 admissible values: 193..237). -/
def H1 : Prop :=
  ∀ d : ℕ, 192 < d → d ≤ 240 → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Tail d > 240 where p and q divide the same Aurifeuillean branch of 4 ^ d + 1,
carrying quotient, Pell, mod-3, square-product, order, sign-split, mod-9 cofactor,
and exponential cofactor bounds. -/
def H2 : Prop :=
  ∀ d p q n a b : ℕ, 240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    (d % 3 = 1 ∨ d % 9 = 3) →
    p.Prime → q.Prime → 965 ≤ p → p + 4 * d ≤ q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    1 ≤ a → a < b → a % 2 ≠ b % 2 →
    p = 4 * d * a + 1 → q = 4 * d * b + 1 →
    (d % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
    (d % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 →
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
    (∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) →
    13 ≤ orderOf (2 : ZMod p) / 4 → 13 ≤ orderOf (2 : ZMod q) / 4 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    p * q ∣ 4 ^ d + 1 →
    (p * q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p * q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
    5 * (4 + n ^ 2) ≤ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 →
    2 ^ (d + 2) ≤ (4 ^ d + 1) / (p * q) →
    (4 ^ d + 1) / (p * q) % 40 = 5 →
    ¬ 25 ∣ (4 ^ d + 1) / (p * q) →
    (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) →
    (3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 5) →
    (¬ 3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 1 ∨ (4 ^ d + 1) / (p * q) % 9 = 4 ∨
      (4 ^ d + 1) / (p * q) % 9 = 7 ∨ (4 ^ d + 1) / (p * q) % 9 = 8) →
    Nat.Coprime (2 ^ (d + 1) - n) (2 ^ (d + 1) + n) →
    (2 ^ (d + 1) - n) * (2 ^ (d + 1) + n) = (4 * ((4 ^ d + 1) / (p * q)) - 1) * (p * q) →
    (p ∣ 2 ^ (d + 1) - n ∨ p ∣ 2 ^ (d + 1) + n) →
    (q ∣ 2 ^ (d + 1) - n ∨ q ∣ 2 ^ (d + 1) + n) →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Tail d > 240 where p and q split across opposite Aurifeuillean branches of 4 ^ d + 1,
carrying quotient, Pell, mod-3, square-product, order, sign-split, mod-9 cofactor,
and the sharp 27x cofactor lower bound 26965 <= c (hence 164 * n < 2 ^ d). -/
def H3 : Prop :=
  ∀ d p q n a b : ℕ, 240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    (d % 3 = 1 ∨ d % 9 = 3) →
    p.Prime → q.Prime → 965 ≤ p → p + 4 * d ≤ q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    1 ≤ a → a < b → a % 2 ≠ b % 2 →
    p = 4 * d * a + 1 → q = 4 * d * b + 1 →
    (d % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
    (d % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 →
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
    (∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) →
    13 ≤ orderOf (2 : ZMod p) / 4 → 13 ≤ orderOf (2 : ZMod q) / 4 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    p * q ∣ 4 ^ d + 1 →
    ((p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) ∨
     (p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1)) →
    26965 ≤ (4 ^ d + 1) / (p * q) →
    164 * n < 2 ^ d →
    (4 ^ d + 1) / (p * q) % 40 = 5 →
    ¬ 25 ∣ (4 ^ d + 1) / (p * q) →
    (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) →
    (3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 5) →
    (¬ 3 ∣ d → (4 ^ d + 1) / (p * q) % 9 = 1 ∨ (4 ^ d + 1) / (p * q) % 9 = 4 ∨
      (4 ^ d + 1) / (p * q) % 9 = 7 ∨ (4 ^ d + 1) / (p * q) % 9 = 8) →
    Nat.Coprime (2 ^ (d + 1) - n) (2 ^ (d + 1) + n) →
    (2 ^ (d + 1) - n) * (2 ^ (d + 1) + n) = (4 * ((4 ^ d + 1) / (p * q)) - 1) * (p * q) →
    (p ∣ 2 ^ (d + 1) - n ∨ p ∣ 2 ^ (d + 1) + n) →
    (q ∣ 2 ^ (d + 1) - n ∨ q ∣ 2 ^ (d + 1) + n) →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R2_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 d hd192 hd_odd hnot9 hprim3 p q n hp hq hp773 hgap hmod8 hpq5
    h4p h4q _ hlcm hpq_d hc40 hnot25 h3_65 hc1005 hp_aur hq_aur hn hEq
  have hplt : p < q := by omega
  by_cases hle240 : d ≤ 240
  · exact h1 d hd192 hle240 hd_odd hnot9 hprim3 p q n hp hq hp773 hplt hmod8
      h4p h4q hp_aur hq_aur hn hEq
  have hd240 : 240 < d := by omega
  obtain ⟨a, ha_eq⟩ := h4p
  obtain ⟨b, hb_eq⟩ := h4q
  have hpeq : p = 4 * d * a + 1 := by omega
  have hqeq : q = 4 * d * b + 1 := by omega
  have ha1 : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this, mul_zero] at hpeq; omega
  have hp965 : 965 ≤ p := by nlinarith [hpeq, hd240, ha1]
  have hab : a < b := by nlinarith [hpeq, hqeq, hplt]
  have hpar : a % 2 ≠ b % 2 := by
    intro heq
    have hp8 : p % 8 = (4 * (a % 2) + 1) % 8 := by
      rw [hpeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 8 = 4 by omega]; omega
    have hq8 : q % 8 = (4 * (b % 2) + 1) % 8 := by
      rw [hqeq, Nat.add_mod, Nat.mul_mod, show (4 * d) % 8 = 4 by omega]; omega
    rcases hmod8 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
  have hd_mod9 := d_mod_nine (by omega) hnot9 hprim3
  obtain ⟨hdioph, hpell⟩ := quotient_dioph_and_pell hpeq hqeq hEq
  obtain ⟨hmod3_1, hmod3_9⟩ := mod_three_of_params hd192 hp hq ha1 hab hpeq hqeq hEq
  have hsq_lb : ∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b := fun s hs =>
    square_product_lower_bound hd192 ha1 hab hs hdioph
  obtain ⟨hc9_3, hc9_not3⟩ := cofactor_mod_nine hd_mod9 (fun h => (hmod3_9 h).1) hEq hpq_d
  have hc26965 : 26965 ≤ (4 ^ d + 1) / (p * q) :=
    cofactor_ge_26965 hd_odd hnot9 hprim3 hp hq hp965 hplt hpq_d hc40 hnot25 h3_65
      hc1005 hc9_3 hc9_not3
  have h164n : 164 * n < 2 ^ d := by
    have hmul_le : (4 + n ^ 2) * 26965 ≤ 4 ^ d + 1 := by
      calc (4 + n ^ 2) * 26965 = p * q * 26965 := by rw [hEq]
        _ ≤ p * q * ((4 ^ d + 1) / (p * q)) := Nat.mul_le_mul_left (p * q) hc26965
        _ = 4 ^ d + 1 := Nat.mul_div_cancel' hpq_d
    have h4pow : 4 ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4pow] at hmul_le
    by_contra hle
    have hsq : (2 ^ d) ^ 2 ≤ (164 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [hmul_le, hsq]
  have hnlt : n < 2 ^ d := by omega
  have hdp13 : 13 ≤ orderOf (2 : ZMod p) / 4 :=
    order_div_four_ge_13 hp hp965 hd_odd hnot9 hprim3 ((dvd_mul_right p q).trans hpq_d)
  have hdq13 : 13 ≤ orderOf (2 : ZMod q) / 4 :=
    order_div_four_ge_13 hq (by omega) hd_odd hnot9 hprim3 ((dvd_mul_left q p).trans hpq_d)
  obtain ⟨hcop_sign, hprod_sign, hp_sp, hq_sp⟩ := sign_split_props hp hq hn hEq hpq_d hnlt
  obtain ⟨haur_prod, hL8, hM8, h5L⟩ := aurifeuillean_props hd_odd (by omega)
  set L := 2 ^ d - 2 ^ ((d + 1) / 2) + 1
  set M := 2 ^ d + 2 ^ ((d + 1) / 2) + 1
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hplt)
  have hN8 : (p * q) % 8 = 5 := by
    rw [Nat.mul_mod]
    rcases hmod8 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  have hLleM : L ≤ M := Nat.add_le_add_right (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) 1
  rcases hp_aur with hpL | hpM
  · rcases hq_aur with hqL | hqM
    · have hpqL : p * q ∣ L := hcop_pq.mul_dvd_of_dvd_of_dvd hpL hqL
      obtain ⟨k, hk⟩ := hpqL
      have hk8 : k % 8 = 5 := by
        have h1' := congrArg (· % 8) hk
        rw [hL8, Nat.mul_mod, hN8] at h1'; omega
      have hk5 : 5 ≤ k := by omega
      have h5N : 5 * (4 + n ^ 2) ≤ M := by
        calc 5 * (4 + n ^ 2) = p * q * 5 := by rw [hEq]; ring
          _ ≤ p * q * k := Nat.mul_le_mul_left (p * q) hk5
          _ = L := hk.symm
          _ ≤ M := hLleM
      have hcexp : 2 ^ (d + 2) ≤ (4 ^ d + 1) / (p * q) := by
        have hdiv_eq : (4 ^ d + 1) / (p * q) = k * M := by
          have h1' : 4 ^ d + 1 = p * q * (k * M) := by rw [← haur_prod, hk]; ring
          rw [h1', Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
        rw [hdiv_eq]
        calc 2 ^ (d + 2) ≤ 5 * L := h5L
          _ ≤ 5 * M := Nat.mul_le_mul_left 5 hLleM
          _ ≤ k * M := Nat.mul_le_mul_right M hk5
      exact h2 d p q n a b hd240 hd_odd hnot9 hprim3 hd_mod9 hp hq hp965 hgap hmod8 hpq5
        ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb hdp13 hdq13 hlcm hpq_d
        (Or.inl ⟨k, hk⟩) h5N hcexp hc40 hnot25 h3_65 hc9_3 hc9_not3 hcop_sign hprod_sign
        hp_sp hq_sp hn hEq
    · exact h3 d p q n a b hd240 hd_odd hnot9 hprim3 hd_mod9 hp hq hp965 hgap hmod8 hpq5
        ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb hdp13 hdq13 hlcm hpq_d
        (Or.inl ⟨hpL, hqM⟩) hc26965 h164n hc40 hnot25 h3_65 hc9_3 hc9_not3 hcop_sign
        hprod_sign hp_sp hq_sp hn hEq
  · rcases hq_aur with hqL | hqM
    · exact h3 d p q n a b hd240 hd_odd hnot9 hprim3 hd_mod9 hp hq hp965 hgap hmod8 hpq5
        ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb hdp13 hdq13 hlcm hpq_d
        (Or.inr ⟨hpM, hqL⟩) hc26965 h164n hc40 hnot25 h3_65 hc9_3 hc9_not3 hcop_sign
        hprod_sign hp_sp hq_sp hn hEq
    · have hpqM : p * q ∣ M := hcop_pq.mul_dvd_of_dvd_of_dvd hpM hqM
      obtain ⟨k, hk⟩ := hpqM
      have hk8 : k % 8 = 5 := by
        have h1' := congrArg (· % 8) hk
        rw [hM8, Nat.mul_mod, hN8] at h1'; omega
      have hk5 : 5 ≤ k := by omega
      have h5N : 5 * (4 + n ^ 2) ≤ M := by
        calc 5 * (4 + n ^ 2) = p * q * 5 := by rw [hEq]; ring
          _ ≤ p * q * k := Nat.mul_le_mul_left (p * q) hk5
          _ = M := hk.symm
      have hcexp : 2 ^ (d + 2) ≤ (4 ^ d + 1) / (p * q) := by
        have hdiv_eq : (4 ^ d + 1) / (p * q) = k * L := by
          have h1' : 4 ^ d + 1 = p * q * (k * L) := by rw [← haur_prod, hk]; ring
          rw [h1', Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
        rw [hdiv_eq]
        calc 2 ^ (d + 2) ≤ 5 * L := h5L
          _ ≤ k * L := Nat.mul_le_mul_right L hk5
      exact h2 d p q n a b hd240 hd_odd hnot9 hprim3 hd_mod9 hp hq hp965 hgap hmod8 hpq5
        ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb hdp13 hdq13 hlcm hpq_d
        (Or.inr ⟨k, hk⟩) h5N hcexp hc40 hnot25 h3_65 hc9_3 hc9_not3 hcop_sign hprod_sign
        hp_sp hq_sp hn hEq

end OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1
