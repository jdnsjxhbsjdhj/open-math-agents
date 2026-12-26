import OMAReductions.R_oeis_a118286_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a118286_R1.H1`:
For every prime `p ≡ 1 (mod 3)`, no integer representation `x^2 + y^2 + z^2 = 3 * p^2` has
all three of `x * p, y * p, z * p` congruent to `5` or `7 (mod 12)`.

Elementary proof (no modular forms or Jacobi eta identity needed):
1. Flip signs of `x, y, z` to `x', y', z'` with `x' * p ≡ y' * p ≡ z' * p ≡ 7 (mod 12)`.
   Then `x' ≡ y' ≡ z' (mod 12)`, `y' ≡ 1 (mod 3)`, and `y' * p ≡ 3 (mod 4)`.
2. Setting `s = (x' + y' + z') / 3`, `a = (x' - y') / 12`, `b = (y' - z') / 12` yields
   `p^2 - s^2 = 32 * (a^2 + a * b + b^2)` with `|s| < p`, `p - s ≡ 2 (mod 4)`, and `16 ∣ p + s`.
3. Thus `u = (p - s) / 2` and `v = (p + s) / 16` are positive coprime integers with
   `u * v = a^2 + a * b + b^2`, so every prime `q ≡ 2 (mod 3)` divides `u` and `v` to an
   even power; consequently `3 ∤ u → u ≡ 1 (mod 3)` and `3 ∤ v → v ≡ 1 (mod 3)`.
4. Checking `s (mod 3)`:
   - `s ≡ 0 (mod 3)` gives `u ≡ 2 (mod 3)`, contradiction.
   - `s ≡ 1 (mod 3)` gives `v ≡ 2 (mod 3)`, contradiction.
   - `s ≡ 2 (mod 3)` gives `3 ∣ a^2 + a * b + b^2`, hence `3 ∣ a - b`, so
     `y' = s - 4 * (a - b) ≡ 2 (mod 3)`, contradicting `y' ≡ 1 (mod 3)`.
-/

open Finset

private lemma prime_mod_three_eq_two_dvd_form {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {a b : ℤ} (hdvd : (q : ℤ) ∣ a ^ 2 + a * b + b ^ 2) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : (a : ZMod q) ^ 2 + (a : ZMod q) * (b : ZMod q) + (b : ZMod q) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + a * b + b ^ 2) q).mpr hdvd
    push_cast at this
    exact this
  have hb0 : (b : ZMod q) = 0 := by
    by_contra hb
    set ω : ZMod q := (a : ZMod q) / (b : ZMod q)
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have : (ω ^ 2 + ω + 1) * (b : ZMod q) ^ 2 = 0 := by
        dsimp only [ω]
        field_simp [hb]
        linear_combination hzero
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hb)
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hω0 : ω ≠ 0 := fun h => by rw [h] at hω3; norm_num at hω3
    have hω1 : ω ≠ 1 := fun h => by
      rw [h] at hω
      have h30 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination hω
      have hq3' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
      rcases (Nat.dvd_prime Nat.prime_three).mp hq3' with rfl | rfl <;> omega
    have hflt : ω ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hω0
    have hqeq : q - 1 = 3 * (q / 3) + 1 := by omega
    rw [hqeq, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one] at hflt
    exact hω1 hflt
  have ha0 : (a : ZMod q) = 0 := by
    rw [hb0] at hzero
    have : (a : ZMod q) ^ 2 = 0 := by linear_combination hzero
    exact eq_zero_of_pow_eq_zero this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb0⟩

private lemma even_factorization_of_form {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    ∀ n : ℕ, 0 < n → ∀ a b : ℤ, (n : ℤ) = a ^ 2 + a * b + b ^ 2 → Even (n.factorization q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn a b hform
    by_cases hqn : q ∣ n
    · have hqZ : (q : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by
        rw [← hform]
        exact_mod_cast hqn
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := prime_mod_three_eq_two_dvd_form hq hq3 hqZ
      have hform2 : (n : ℤ) = (q : ℤ) ^ 2 * (a' ^ 2 + a' * b' + b' ^ 2) := by
        rw [hform, ha', hb']
        ring
      have hq2n : q ^ 2 ∣ n := by
        have hposQ : 0 ≤ a' ^ 2 + a' * b' + b' ^ 2 := by
          nlinarith [sq_nonneg (2 * a' + b'), sq_nonneg b']
        have hq2Z : ((q ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) :=
          ⟨a' ^ 2 + a' * b' + b' ^ 2, by push_cast; exact hform2⟩
        exact_mod_cast hq2Z
      set m := n / q ^ 2
      have hnm : n = q ^ 2 * m := (Nat.mul_div_cancel' hq2n).symm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnm; omega
      have hq2_gt1 : 1 < q ^ 2 := by
        have := hq.two_le
        nlinarith
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_pos hq2_gt1
      have hm_form : (m : ℤ) = a' ^ 2 + a' * b' + b' ^ 2 := by
        have hq2_ne : ((q : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne_zero)
        apply mul_left_cancel₀ hq2_ne
        have hnmZ : (n : ℤ) = (q : ℤ) ^ 2 * (m : ℤ) := by exact_mod_cast hnm
        linarith
      have hmeven : Even (m.factorization q) := ih m hm_lt hm_pos a' b' hm_form
      rw [hnm, Nat.factorization_mul (pow_ne_zero 2 hq.ne_zero) hm_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
      exact even_two.add hmeven
    · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
      exact ⟨0, rfl⟩

private lemma mod_three_eq_one_of_coprime_dvd_form {u v : ℕ} {a b : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v)
    (hform : ((u * v : ℕ) : ℤ) = a ^ 2 + a * b + b ^ 2) (h3 : ¬ 3 ∣ u) : u % 3 = 1 := by
  have hprod : ∏ q ∈ u.primeFactors, q ^ u.factorization q = u := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hu.ne'
  have hZ : (u : ZMod 3) = 1 := by
    rw [← hprod]
    push_cast
    apply Finset.prod_eq_one
    intro q hqmem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqu : q ∣ u := Nat.dvd_of_mem_primeFactors hqmem
    have hq3_ne : q % 3 ≠ 0 := fun h0 => h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqu)
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq1 | hq2
    · have hqZ : (q : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hq1]; rfl
      rw [hqZ, one_pow]
    · have heven : Even ((u * v).factorization q) :=
        even_factorization_of_form hq hq2 (u * v) (Nat.mul_pos hu hv) a b hform
      have hv0 : v.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hqv =>
        hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv)
      rw [Nat.factorization_mul hu.ne' hv.ne', Finsupp.add_apply, hv0, add_zero] at heven
      obtain ⟨k, hk⟩ := heven
      have hqZ : (q : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, hq2]; rfl
      rw [hqZ, hk, ← two_mul, pow_mul]
      have h22 : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [h22, one_pow]
  have hval := congrArg ZMod.val hZ
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact hval

private lemma no_rep_uv {p u v : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {y' s a b : ℤ} (hy3_eq : y' % 3 = 1) (hy'_eq : y' = s - 4 * a + 4 * b)
    (hps_mod4 : ((p : ℤ) - s) % 4 = 2 ∧ ((p : ℤ) + s) % 4 = 0)
    (hs_gt : -(p : ℤ) < s) (hs_lt : s < (p : ℤ))
    (hu2 : 2 * (u : ℤ) = (p : ℤ) - s) (hu_pos : 0 < u) (hu_odd : u % 2 = 1)
    (hv16 : 16 * (v : ℤ) = (p : ℤ) + s) (hv_pos : 0 < v)
    (huv_form : ((u * v : ℕ) : ℤ) = a ^ 2 + a * b + b ^ 2) : False := by
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqu : q ∣ u := dvd_trans hqg (Nat.gcd_dvd_left u v)
    have hqv : q ∣ v := dvd_trans hqg (Nat.gcd_dvd_right u v)
    have hq2 : q ≠ 2 := fun h2 => by subst h2; omega
    have hq_sub : (q : ℤ) ∣ (p : ℤ) - s := by
      rw [← hu2]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hqu) 2
    have hq_add : (q : ℤ) ∣ (p : ℤ) + s := by
      rw [← hv16]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hqv) 16
    have hq_2p : (q : ℤ) ∣ 2 * (p : ℤ) := by
      have : 2 * (p : ℤ) = ((p : ℤ) - s) + ((p : ℤ) + s) := by ring
      rw [this]
      exact dvd_add hq_sub hq_add
    have hq_2p_nat : q ∣ 2 * p := by exact_mod_cast hq_2p
    have hqp : q ∣ p :=
      (hq.coprime_iff_not_dvd.mpr fun h2 =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).dvd_of_dvd_mul_left hq_2p_nat
    have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    rw [hq_eq_p] at hq_sub
    have hp_s : (p : ℤ) ∣ s := by
      have : s = (p : ℤ) - ((p : ℤ) - s) := by ring
      rw [this]
      exact dvd_sub dvd_rfl hq_sub
    obtain ⟨k, hk⟩ := hp_s
    have hk0 : k = 0 := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      nlinarith only [hk, hs_gt, hs_lt, hp_pos]
    rw [hk0, mul_zero] at hk
    rw [hk] at hps_mod4
    omega
  have hp3Z : (p : ℤ) % 3 = 1 := by exact_mod_cast hp3
  have hs3 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by
    clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3 hp3Z
    omega
  rcases hs3 with hs0 | hs1 | hs2
  · have hu3 : u % 3 = 2 := by
      have hu3Z : (u : ℤ) % 3 = 2 := by
        clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3
        omega
      exact_mod_cast hu3Z
    have hnot3 : ¬ 3 ∣ u := fun h => by
      have := Nat.mod_eq_zero_of_dvd h
      clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3 hp3Z hs0 h
      omega
    have hu1 := mod_three_eq_one_of_coprime_dvd_form hu_pos hv_pos hcop_uv huv_form hnot3
    rw [hu3] at hu1
    exact absurd hu1 (by decide)
  · have hv3 : v % 3 = 2 := by
      have hv3Z : (v : ℤ) % 3 = 2 := by
        clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv_pos huv_form hcop_uv hp hp3
        omega
      exact_mod_cast hv3Z
    have hnot3 : ¬ 3 ∣ v := fun h => by
      have := Nat.mod_eq_zero_of_dvd h
      clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3 hp3Z hs1 h
      omega
    have hform_vu : ((v * u : ℕ) : ℤ) = a ^ 2 + a * b + b ^ 2 := by
      rw [mul_comm]; exact huv_form
    have hv1 := mod_three_eq_one_of_coprime_dvd_form hv_pos hu_pos hcop_uv.symm hform_vu hnot3
    rw [hv3] at hv1
    exact absurd hv1 (by decide)
  · have hv3 : (3 : ℤ) ∣ (v : ℤ) := by
      have hv3Z : (v : ℤ) % 3 = 0 := by
        clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv_pos huv_form hcop_uv hp hp3
        omega
      exact Int.dvd_of_emod_eq_zero hv3Z
    have hQ3 : (3 : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by
      rw [← huv_form]
      push_cast
      exact dvd_mul_of_dvd_right hv3 (u : ℤ)
    have hab3 : (a - b) % 3 = 0 := by
      have hsq3 : (3 : ℤ) ∣ (a - b) ^ 2 := by
        have : (a - b) ^ 2 = (a ^ 2 + a * b + b ^ 2) - 3 * (a * b) := by ring
        rw [this]
        exact dvd_sub hQ3 (dvd_mul_right 3 _)
      have hmod : ((a - b) ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd hsq3
      have hr : (a - b) % 3 = 0 ∨ (a - b) % 3 = 1 ∨ (a - b) % 3 = 2 := by
        clear hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3 hp3Z hs2 hv3 hQ3 hsq3 hmod
        omega
      rcases hr with h | h | h
      · exact h
      · have h1 : ((a - b) ^ 2) % 3 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
        rw [hmod] at h1; exact absurd h1 (by decide)
      · have h1 : ((a - b) ^ 2) % 3 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
        rw [hmod] at h1; exact absurd h1 (by decide)
    clear hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form hcop_uv hp hp3 hp3Z hv3 hQ3
    omega

private lemma no_rep_sab {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {x' y' z' s a b : ℤ} (hxyz' : x' ^ 2 + y' ^ 2 + z' ^ 2 = 3 * (p : ℤ) ^ 2)
    (hy3_eq : y' % 3 = 1)
    (hpy12 : ((p : ℤ) % 12 = 1 ∧ y' % 12 = 7) ∨ ((p : ℤ) % 12 = 7 ∧ y' % 12 = 1))
    (hx'_eq : x' = s + 8 * a + 4 * b) (hy'_eq : y' = s - 4 * a + 4 * b)
    (hz'_eq : z' = s - 4 * a - 8 * b) : False := by
  have hformZ : (p : ℤ) ^ 2 - s ^ 2 = 32 * (a ^ 2 + a * b + b ^ 2) := by
    have h3 : 3 * ((p : ℤ) ^ 2 - s ^ 2) = 3 * (32 * (a ^ 2 + a * b + b ^ 2)) := by
      rw [hx'_eq, hy'_eq, hz'_eq] at hxyz'
      linear_combination -hxyz'
    linarith only [h3]
  have hQ_nonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith only [sq_nonneg (2 * a + b), sq_nonneg b]
  have hs2_le : s ^ 2 ≤ (p : ℤ) ^ 2 := by linarith only [hformZ, hQ_nonneg]
  have hps_mod4 : ((p : ℤ) - s) % 4 = 2 ∧ ((p : ℤ) + s) % 4 = 0 := by
    rcases hpy12 with ⟨hp1, hy7⟩ | ⟨hp7, hy1⟩ <;> omega
  have hs_ne_p : s ≠ (p : ℤ) := fun h => by rw [h] at hps_mod4; omega
  have hs_ne_neg_p : s ≠ -(p : ℤ) := by
    intro h
    rw [h] at hformZ
    have hQ0 : a ^ 2 + a * b + b ^ 2 = 0 := by
      have h32 : 32 * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -hformZ
      linarith only [h32]
    have hab0 : a = 0 ∧ b = 0 := by
      have h1 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hQ0
      have hb0 : b = 0 := by nlinarith only [h1, sq_nonneg (2 * a + b), sq_nonneg b]
      have ha0 : a = 0 := by nlinarith only [h1, hb0]
      exact ⟨ha0, hb0⟩
    have hy_neg_p : y' = -(p : ℤ) := by rw [hy'_eq, h, hab0.1, hab0.2]; ring
    rcases hpy12 with ⟨hp1, hy7⟩ | ⟨hp7, hy1⟩
    · rw [hy_neg_p] at hy7; omega
    · rw [hy_neg_p] at hy1; omega
  have hs_gt : -(p : ℤ) < s := by
    by_contra hle
    push Not at hle
    have hlt : s < -(p : ℤ) := lt_of_le_of_ne hle hs_ne_neg_p
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    nlinarith only [hs2_le, hlt, hp_pos]
  have hs_lt : s < (p : ℤ) := by
    by_contra hge
    push Not at hge
    have hgt : (p : ℤ) < s := lt_of_le_of_ne hge hs_ne_p.symm
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    nlinarith only [hs2_le, hgt, hp_pos]
  obtain ⟨u, hu2, hu_pos, hu_odd⟩ : ∃ u : ℕ, 2 * (u : ℤ) = (p : ℤ) - s ∧ 0 < u ∧ u % 2 = 1 :=
    ⟨((p : ℤ) - s).toNat / 2, by omega, by omega, by omega⟩
  have hadd_div16 : 16 ∣ ((p : ℤ) + s).toNat := by
    have hcop16 : Nat.Coprime u 16 := by
      have : Nat.Coprime u 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu_odd)
      simpa using this.pow_right 4
    have hprod_nat : 16 ∣ u * ((p : ℤ) + s).toNat := by
      refine ⟨(a ^ 2 + a * b + b ^ 2).toNat, ?_⟩
      have h1 : (u : ℤ) * ((p : ℤ) + s) = 16 * (a ^ 2 + a * b + b ^ 2) := by
        have h2 : (2 * (u : ℤ)) * ((p : ℤ) + s) = 32 * (a ^ 2 + a * b + b ^ 2) := by
          rw [hu2]
          linear_combination hformZ
        linarith only [h2]
      have hsub_nn : 0 ≤ (p : ℤ) + s := by omega
      have h1' : ((u * ((p : ℤ) + s).toNat : ℕ) : ℤ) = ((16 * (a ^ 2 + a * b + b ^ 2).toNat : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hsub_nn, Int.toNat_of_nonneg hQ_nonneg]
        exact h1
      exact_mod_cast h1'
    exact hcop16.symm.dvd_of_dvd_mul_left hprod_nat
  obtain ⟨v, hv16, hv_pos⟩ : ∃ v : ℕ, 16 * (v : ℤ) = (p : ℤ) + s ∧ 0 < v := by
    refine ⟨((p : ℤ) + s).toNat / 16, ?_, ?_⟩
    · have hv_nat : 16 * (((p : ℤ) + s).toNat / 16) = ((p : ℤ) + s).toNat :=
        Nat.mul_div_cancel' hadd_div16
      omega
    · have hv_nat : 16 * (((p : ℤ) + s).toNat / 16) = ((p : ℤ) + s).toNat :=
        Nat.mul_div_cancel' hadd_div16
      omega
  have huv_form : ((u * v : ℕ) : ℤ) = a ^ 2 + a * b + b ^ 2 := by
    have h1 : (32 : ℤ) * ((u * v : ℕ) : ℤ) = 32 * (a ^ 2 + a * b + b ^ 2) := by
      push_cast
      calc (32 : ℤ) * ((u : ℤ) * (v : ℤ))
          = (2 * (u : ℤ)) * (16 * (v : ℤ)) := by ring
        _ = ((p : ℤ) - s) * ((p : ℤ) + s) := by rw [hu2, hv16]
        _ = (p : ℤ) ^ 2 - s ^ 2 := by ring
        _ = 32 * (a ^ 2 + a * b + b ^ 2) := hformZ
    linarith only [h1]
  exact no_rep_uv hp hp3 hy3_eq hy'_eq hps_mod4 hs_gt hs_lt hu2 hu_pos hu_odd hv16 hv_pos huv_form

theorem OMA.solution : OMA.R_oeis_a118286_R1.H1 := by
  intro p hp hp3 x y z hxyz ⟨hx, hy, hz⟩
  let normSign : ℤ → ℤ := fun t => if t * (p : ℤ) % 12 = 7 then t else -t
  have hnorm_sq : ∀ t : ℤ, (normSign t) ^ 2 = t ^ 2 := fun t => by
    dsimp only [normSign]
    split_ifs <;> ring
  have hnorm_mod : ∀ t : ℤ, (t * (p : ℤ) % 12 = 5 ∨ t * (p : ℤ) % 12 = 7) →
      normSign t * (p : ℤ) % 12 = 7 := by
    intro t ht
    dsimp only [normSign]
    split_ifs with h7
    · exact h7
    · have h5 : t * (p : ℤ) % 12 = 5 := ht.resolve_right h7
      have hneg : (-t) * (p : ℤ) = -(t * (p : ℤ)) := by ring
      rw [hneg]
      omega
  obtain ⟨x', hx'_def⟩ : ∃ x', x' = normSign x := ⟨_, rfl⟩
  obtain ⟨y', hy'_def⟩ : ∃ y', y' = normSign y := ⟨_, rfl⟩
  obtain ⟨z', hz'_def⟩ : ∃ z', z' = normSign z := ⟨_, rfl⟩
  have hxyz' : x' ^ 2 + y' ^ 2 + z' ^ 2 = 3 * (p : ℤ) ^ 2 := by
    rw [hx'_def, hy'_def, hz'_def, hnorm_sq x, hnorm_sq y, hnorm_sq z]; exact hxyz
  have hx' : x' * (p : ℤ) % 12 = 7 := hx'_def ▸ hnorm_mod x hx
  have hy' : y' * (p : ℤ) % 12 = 7 := hy'_def ▸ hnorm_mod y hy
  have hz' : z' * (p : ℤ) % 12 = 7 := hz'_def ▸ hnorm_mod z hz
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hp12 : (p : ℤ) % 12 = 1 ∨ (p : ℤ) % 12 = 7 := by omega
  have hmod12_of : ∀ t : ℤ, t * (p : ℤ) % 12 = 7 →
      ((p : ℤ) % 12 = 1 → t % 12 = 7) ∧ ((p : ℤ) % 12 = 7 → t % 12 = 1) := by
    intro t ht
    rw [Int.mul_emod] at ht
    constructor <;> intro hp' <;> rw [hp'] at ht <;> omega
  have hsame : x' % 12 = y' % 12 ∧ y' % 12 = z' % 12 ∧ y' % 3 = 1 ∧
      (((p : ℤ) % 12 = 1 ∧ y' % 12 = 7) ∨ ((p : ℤ) % 12 = 7 ∧ y' % 12 = 1)) := by
    rcases hp12 with hp1 | hp7
    · have hx7 := (hmod12_of x' hx').1 hp1
      have hy7 := (hmod12_of y' hy').1 hp1
      have hz7 := (hmod12_of z' hz').1 hp1
      exact ⟨by omega, by omega, by omega, Or.inl ⟨hp1, hy7⟩⟩
    · have hx1 := (hmod12_of x' hx').2 hp7
      have hy1 := (hmod12_of y' hy').2 hp7
      have hz1 := (hmod12_of z' hz').2 hp7
      exact ⟨by omega, by omega, by omega, Or.inr ⟨hp7, hy1⟩⟩
  exact no_rep_sab hp hp3 hxyz' hsame.2.2.1 hsame.2.2.2
    (s := (x' + y' + z') / 3) (a := (x' - y') / 12) (b := (y' - z') / 12)
    (by omega) (by omega) (by omega)
