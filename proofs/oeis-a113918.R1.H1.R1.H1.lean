import OMAReductions.R_oeis_a113918_R1_H1_R1

/-!
Every base 2 ≤ b ≤ 302 and every seed s ≥ 2 has a zero base-b digit in s^(2^n)
for some n ≥ 1.

Proof structure:
1. Partition the prime factors of b into P_0 (dividing s), P_2 (prime 2 if odd s),
   and P_odd (odd primes not dividing s).
2. If P_odd is nonempty, a general p-adic lifting + CRT argument (valid for ALL
   b ≥ 2 and s ≥ 2) produces t, r_0, L_0, k such that s^(2^(r_0 + L_0 * k)) mod b^(t+1)
   lies below b^t, forcing a zero digit at position t.
3. If P_odd is empty and P_2 is empty, b ∣ s^(2^r) for large r, forcing digit 0 = 0.
4. If P_odd is empty and P_0 is empty, b = 2^a and s is odd, so s^(2^r) ≡ 1 [MOD b^2],
   forcing digit 1 = 0.
5. If P_odd is empty and both P_0, P_2 are nonempty (143 even non-prime-power bases
   b ≤ 302), s^(2^r) mod b^K agrees with the odd-part idempotent e_K, certified
   to satisfy e_K < b^(K-1) by kernel-checked arithmetic.
-/

namespace OMA.A113918H1

private theorem digit_mem_digits {b x t : ℕ} (hb : 1 < b) (hx : b ^ t ≤ x) :
    (x / b ^ t) % b ∈ b.digits x := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hx ⊢
    have hpos : x ≠ 0 := by omega
    rw [Nat.digits_eq_cons_digits_div hb hpos]
    simp
  | succ t ih =>
    have hpos : x ≠ 0 := by
      have := Nat.one_le_pow (t + 1) b (by omega)
      omega
    rw [Nat.digits_eq_cons_digits_div hb hpos]
    have hdiv : b ^ t ≤ x / b := by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]
      exact hx
    have hstep := ih hdiv
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hstep
    simp [hstep]

private theorem zero_mem_digits_of_mod_pow_lt {b x t : ℕ}
    (hb : 2 ≤ b) (hx : b ^ (t + 1) ≤ x) (hrem : x % b ^ (t + 1) < b ^ t) :
    0 ∈ b.digits x := by
  have hle : b ^ t ≤ x :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)).trans hx
  have hdig : (x / b ^ t) % b = 0 := by
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.div_eq_of_lt hrem]
  rw [← hdig]
  exact digit_mem_digits (by omega) hle

private theorem two_pow_dvd_odd_pow_two_pow_sub_one {s : ℕ} (hs : Odd s) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ (r + 2) ∣ s ^ (2 ^ r) - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := hs
    change 8 ∣ (2 * k + 1) ^ 2 - 1
    have heq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    rw [heq]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨j * (j + j + 1), by ring⟩
    · refine ⟨(2 * j + 1) * (j + 1), by ring⟩
  | succ r hr ih =>
    have hpos : 1 ≤ s ^ (2 ^ r) := Nat.one_le_pow _ _ (by obtain ⟨k, rfl⟩ := hs; omega)
    have hfact : s ^ (2 ^ (r + 1)) - 1 = (s ^ (2 ^ r) - 1) * (s ^ (2 ^ r) + 1) := by
      have hsq : s ^ (2 ^ (r + 1)) = s ^ (2 ^ r) * s ^ (2 ^ r) := by
        rw [pow_succ, pow_mul, sq]
      rw [hsq]
      zify [hpos, show 1 ≤ s ^ (2 ^ r) * s ^ (2 ^ r) by nlinarith]
      ring
    have heven : 2 ∣ s ^ (2 ^ r) + 1 := by
      have hodd : Odd (s ^ (2 ^ r)) := hs.pow
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j + 1, by omega⟩
    rw [hfact]
    have hmul : 2 ^ (r + 2) * 2 ∣ (s ^ (2 ^ r) - 1) * (s ^ (2 ^ r) + 1) :=
      Nat.mul_dvd_mul ih heven
    simpa [pow_succ, add_assoc] using hmul

private theorem exists_pow_factor {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ C m : ℕ, ¬ p ∣ m ∧ n = m * p ^ C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k, hk⟩ := hd
      have hk_ne : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
      have hk_lt : k < n := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) hp.one_lt
      obtain ⟨C, m, hnd, hkm⟩ := ih k hk_lt hk_ne
      exact ⟨C + 1, m, hnd, by rw [hk, hkm, pow_succ]; ring⟩
    · exact ⟨0, n, hd, by simp⟩

private theorem dvd_pow_of_prime_dvd {A s : ℕ} (hA : A ≠ 0) (hs : s ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ s) : A ∣ s ^ A := by
  rw [← Nat.factorization_le_iff_dvd hA (pow_ne_zero A hs)]
  intro p
  by_cases hd : p ∈ A.primeFactors
  · rw [Nat.mem_primeFactors] at hd
    have hps : p ∣ s := h p hd.1 hd.2.1
    have hpos : 1 ≤ s.factorization p := by
      have hm : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hd.1, hps, hs⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
      omega
    have hle : A.factorization p ≤ A := by
      have hdvd : p ^ A.factorization p ∣ A := Nat.ordProj_dvd A p
      have h1 : p ^ A.factorization p ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hdvd
      have h2 : A.factorization p < p ^ A.factorization p :=
        (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd.1.two_le _)
      omega
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have hz : A.factorization p = 0 := by
      by_contra hne
      apply hd
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hne
    omega

private theorem exists_mul_modEq_one {c p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ c) :
    ∃ inv : ℕ, c * inv ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have h := Nat.gcd_eq_gcd_ab c p
  rw [hcop.gcd_eq_one] at h
  have hz : ((c : ℤ) * c.gcdA p) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
    have hlin : (c : ℤ) * c.gcdA p = 1 + (p : ℤ) * (-c.gcdB p) := by
      rw [Nat.cast_one] at h; linarith
    rw [hlin, Int.add_mul_emod_self_left]
  let inv := (c.gcdA p % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hinv_cast : (inv : ℤ) = c.gcdA p % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
  refine ⟨inv, ?_⟩
  change (c * inv) % p = 1 % p
  apply Int.ofNat.inj
  calc (((c * inv) % p : ℕ) : ℤ)
      = ((c : ℤ) * (inv : ℤ)) % (p : ℤ) := by push_cast; rfl
    _ = ((c : ℤ) * (c.gcdA p % (p : ℤ))) % (p : ℤ) := by rw [hinv_cast]
    _ = ((c : ℤ) * c.gcdA p) % (p : ℤ) := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (1 : ℤ) % (p : ℤ) := hz
    _ = ((1 % p : ℕ) : ℤ) := by push_cast; rfl

private theorem pow_one_add_mul_modEq {p r m : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    (1 + m * p ^ r) ^ c ≡ 1 + c * m * p ^ r [MOD p ^ (r + 1)] := by
  induction c with
  | zero => simp [Nat.ModEq]
  | succ c ih =>
    rw [pow_succ]
    apply (ih.mul_right (1 + m * p ^ r)).trans
    have halg : (1 + c * m * p ^ r) * (1 + m * p ^ r) =
        (1 + (c + 1) * m * p ^ r) + (c * m * m * p ^ (2 * r - (r + 1))) * p ^ (r + 1) := by
      have hsub : 2 * r - (r + 1) + (r + 1) = 2 * r := by omega
      calc (1 + c * m * p ^ r) * (1 + m * p ^ r)
          = (1 + (c + 1) * m * p ^ r) + c * m * m * p ^ (2 * r) := by
            rw [show 2 * r = r + r by omega, pow_add]; ring
        _ = (1 + (c + 1) * m * p ^ r) +
              (c * m * m * p ^ (2 * r - (r + 1))) * p ^ (r + 1) := by
            rw [mul_assoc (c * m * m), ← pow_add, hsub]
    rw [halg]
    change _ % _ = _ % _
    rw [Nat.add_mul_mod_self_right]

private theorem odd_prime_pow_lift_one {p r m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hr : 1 ≤ r) :
    ∃ q : ℕ, (1 + m * p ^ r) ^ p = 1 + m * p ^ (r + 1) + q * p ^ (r + 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 3 := ⟨p - 3, by omega⟩
  have hdv : p ^ (r + 2) ∣ (1 + m * p ^ r) ^ p - (1 + m * p ^ (r + 1)) := by
    have hle_eq : (1 + m * p ^ r) ^ p =
        (∑ i ∈ Finset.range (k + 1),
          (m * p ^ r) ^ (i + 3) * 1 ^ (p - (i + 3)) * p.choose (i + 3)) +
        ((m * p ^ r) ^ 2 * 1 ^ (p - 2) * p.choose 2) +
        ((m * p ^ r) ^ 1 * 1 ^ (p - 1) * p.choose 1) +
        ((m * p ^ r) ^ 0 * 1 ^ (p - 0) * p.choose 0) := by
      rw [add_comm 1 (m * p ^ r), add_pow, hk]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [← hk, Nat.zero_add, Nat.add_assoc, Nat.cast_id]
    have h0 : (m * p ^ r) ^ 0 * 1 ^ (p - 0) * p.choose 0 = 1 := by simp
    have h1 : (m * p ^ r) ^ 1 * 1 ^ (p - 1) * p.choose 1 = m * p ^ (r + 1) := by
      simp [pow_succ]; ring
    have htail : (1 + m * p ^ r) ^ p - (1 + m * p ^ (r + 1)) =
        (∑ i ∈ Finset.range (k + 1),
          (m * p ^ r) ^ (i + 3) * 1 ^ (p - (i + 3)) * p.choose (i + 3)) +
        ((m * p ^ r) ^ 2 * 1 ^ (p - 2) * p.choose 2) := by
      rw [hle_eq, h0, h1]
      omega
    rw [htail]
    refine dvd_add (Finset.dvd_sum fun i _ => ?_) ?_
    · have hexp : r + 2 ≤ r * (i + 3) := by nlinarith
      have h1d : p ^ (r + 2) ∣ p ^ (r * (i + 3)) := Nat.pow_dvd_pow p hexp
      have h2d : p ^ (r * (i + 3)) ∣ (m * p ^ r) ^ (i + 3) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h1d.trans h2d) _) _
    · have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by omega) (by omega)
      have hpr : p ^ (r + 1) ∣ p ^ (2 * r) := Nat.pow_dvd_pow p (by omega)
      have hmul : p ^ (r + 1) * p ∣ p ^ (2 * r) * p.choose 2 := Nat.mul_dvd_mul hpr hch
      rw [← pow_succ] at hmul
      refine hmul.trans ?_
      rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by omega]
      simp only [one_pow, mul_one]
      exact ⟨m ^ 2, by ring⟩
  have hge : 1 + m * p ^ (r + 1) ≤ (1 + m * p ^ r) ^ p := by
    rw [add_comm 1 (m * p ^ r), add_pow, hk]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [← hk, Nat.zero_add, pow_zero, pow_one, one_pow, mul_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_id]
    have h1 : m * p ^ r * p = m * p ^ (r + 1) := by rw [pow_succ]; ring
    omega
  obtain ⟨q, hq⟩ := hdv
  exact ⟨q, by rw [mul_comm q]; omega⟩

private theorem odd_prime_pow_p_pow {p C m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hC : 1 ≤ C) :
    ∀ k : ℕ, ∃ m' : ℕ, m' ≡ m [MOD p] ∧ (1 + m * p ^ C) ^ (p ^ k) = 1 + m' * p ^ (C + k) := by
  intro k
  induction k with
  | zero => exact ⟨m, Nat.ModEq.refl m, by simp⟩
  | succ k ih =>
    obtain ⟨m', hm', heq⟩ := ih
    obtain ⟨q, hq⟩ := odd_prime_pow_lift_one (m := m') hp hp_odd (show 1 ≤ C + k by omega)
    refine ⟨m' + q * p, ?_, ?_⟩
    · have : m' + q * p ≡ m' [MOD p] := by
        change (m' + q * p) % p = m' % p
        exact Nat.add_mul_mod_self_right m' q p
      exact this.trans hm'
    · rw [pow_succ, pow_mul, heq, hq]
      rw [show C + (k + 1) = (C + k) + 1 by omega, show (C + k) + 2 = ((C + k) + 1) + 1 by omega,
        pow_succ]
      ring

private theorem exists_mul_modEq_one_coprime {c m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime c m) :
    ∃ inv : ℕ, c * inv ≡ 1 [MOD m] := by
  have h := Nat.gcd_eq_gcd_ab c m
  rw [hcop.gcd_eq_one] at h
  have hz : ((c : ℤ) * c.gcdA m) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
    have hlin : (c : ℤ) * c.gcdA m = 1 + (m : ℤ) * (-c.gcdB m) := by
      rw [Nat.cast_one] at h; linarith
    rw [hlin, Int.add_mul_emod_self_left]
  let inv := (c.gcdA m % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  have hinv_cast : (inv : ℤ) = c.gcdA m % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm_pos))
  refine ⟨inv, ?_⟩
  change (c * inv) % m = 1 % m
  apply Int.ofNat.inj
  calc (((c * inv) % m : ℕ) : ℤ)
      = ((c : ℤ) * (inv : ℤ)) % (m : ℤ) := by push_cast; rfl
    _ = ((c : ℤ) * (c.gcdA m % (m : ℤ))) % (m : ℤ) := by rw [hinv_cast]
    _ = ((c : ℤ) * c.gcdA m) % (m : ℤ) := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = (1 : ℤ) % (m : ℤ) := hz
    _ = ((1 % m : ℕ) : ℤ) := by push_cast; rfl

private theorem padic_pow_surj {p C m S K u : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hC : 1 ≤ C) (hm : ¬ p ∣ m) (hCS : C ≤ S) (hSK : S ≤ K) (hu : u ≡ 1 [MOD p ^ S]) :
    ∃ d : ℕ, p ^ (S - C) ∣ d ∧ (1 + m * p ^ C) ^ d ≡ u [MOD p ^ K] := by
  let a := 1 + m * p ^ C
  have hstep : ∀ len : ℕ, ∃ d : ℕ, p ^ (S - C) ∣ d ∧ a ^ d ≡ u [MOD p ^ (S + len)] := by
    intro len
    induction len with
    | zero =>
      exact ⟨0, dvd_zero _, by simpa using hu.symm⟩
    | succ len ih =>
      obtain ⟨d, hd_div, hd_mod⟩ := ih
      set r := S + len with hr_def
      have hr_ge_C : C ≤ r := by omega
      have hr_ge_1 : 1 ≤ r := by omega
      obtain ⟨m', hm'_mod, hm'_eq⟩ := odd_prime_pow_p_pow hp hp_odd hC (r - C)
      rw [show C + (r - C) = r by omega] at hm'_eq
      have hm'_nd : ¬ p ∣ m' := fun hd => hm (by
        have hmod : m % p = m' % p := hm'_mod.symm
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
        omega)
      have ha_mod1 : a ≡ 1 [MOD p] := by
        change (1 + m * p ^ C) % p = 1 % p
        have hpr : p ∣ p ^ C := dvd_pow_self p (by omega)
        obtain ⟨t, ht⟩ := hpr
        rw [ht, show m * (p * t) = (m * t) * p by ring, Nat.add_mul_mod_self_right]
      have had_nd : ¬ p ∣ a ^ d := by
        intro hd
        have h1 : a ^ d ≡ 1 [MOD p] := by simpa using ha_mod1.pow d
        have h0 : a ^ d % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        have h1m : 1 % p = 0 := by change a ^ d % p = 1 % p at h1; omega
        have : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        omega
      have hprod_nd : ¬ p ∣ m' * a ^ d := fun h =>
        (hp.dvd_mul.mp h).elim hm'_nd had_nd
      obtain ⟨inv, hinv⟩ := exists_mul_modEq_one hp hprod_nd
      set rem := u % p ^ r
      set q1 := a ^ d / p ^ r
      set q2 := u / p ^ r
      have had_split : a ^ d = q1 * p ^ r + rem := by
        have heq : a ^ d % p ^ r = rem := hd_mod
        rw [← heq, mul_comm q1]
        exact (Nat.div_add_mod (a ^ d) (p ^ r)).symm
      have hu_split : u = q2 * p ^ r + rem := by
        rw [mul_comm q2]
        exact (Nat.div_add_mod u (p ^ r)).symm
      set diff := q2 + p - q1 % p
      set x := diff * inv
      have hx_mod : q1 + x * (m' * a ^ d) ≡ q2 [MOD p] := by
        have h1 : x * (m' * a ^ d) ≡ diff [MOD p] := by
          have : x * (m' * a ^ d) = diff * (m' * a ^ d * inv) := by dsimp [x]; ring
          rw [this]
          simpa using hinv.mul_left diff
        have h2 : q1 + x * (m' * a ^ d) ≡ q1 + diff [MOD p] := h1.add_left q1
        apply h2.trans
        have hlt : q1 % p ≤ q2 + p :=
          (Nat.mod_lt q1 hp.pos).le.trans (Nat.le_add_left p q2)
        have hlin : q1 + diff = q2 + (q1 / p + 1) * p := by
          have hdm : p * (q1 / p) + q1 % p = q1 := Nat.div_add_mod q1 p
          dsimp [diff]
          rw [show (q1 / p + 1) * p = p * (q1 / p) + p by ring]
          omega
        rw [hlin]
        change _ % _ = _ % _
        exact Nat.add_mul_mod_self_right q2 (q1 / p + 1) p
      have hpow_x : a ^ (x * p ^ (r - C)) ≡ 1 + x * m' * p ^ r [MOD p ^ (r + 1)] := by
        rw [mul_comm x, pow_mul]
        dsimp only [a]
        rw [hm'_eq]
        exact pow_one_add_mul_modEq hr_ge_1 x
      have hcomb : a ^ (d + x * p ^ (r - C)) ≡ u [MOD p ^ (r + 1)] := by
        rw [pow_add a]
        apply (hpow_x.mul_left (a ^ d)).trans
        have hexp : a ^ d * (1 + x * m' * p ^ r) =
            (q1 + x * (m' * a ^ d)) * p ^ r + rem := by
          rw [had_split]; ring
        rw [hexp, hu_split]
        apply Nat.ModEq.add_right rem
        change ((q1 + x * (m' * a ^ d)) * p ^ r) % p ^ (r + 1) = (q2 * p ^ r) % p ^ (r + 1)
        rw [show p ^ (r + 1) = p * p ^ r by rw [pow_succ, mul_comm]]
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
        exact congrArg (· * p ^ r) hx_mod
      refine ⟨d + x * p ^ (r - C), ?_, ?_⟩
      · exact dvd_add hd_div (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) x)
      · rw [show S + (len + 1) = r + 1 by omega]
        exact hcomb
  obtain ⟨d, hd_div, hd_mod⟩ := hstep (K - S)
  rw [show S + (K - S) = K by omega] at hd_mod
  exact ⟨d, hd_div, hd_mod⟩

private theorem coprime_prime_pow_prod {P : Finset ℕ} {p : ℕ} {f : ℕ → ℕ}
    (hp : p.Prime) (hP : ∀ q ∈ P, q.Prime) (hnot : p ∉ P) :
    Nat.Coprime (p ^ f p) (∏ q ∈ P, q ^ f q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hqp : q.Prime := hP q hq
  have hne : p ≠ q := fun heq => hnot (heq ▸ hq)
  have hcpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  exact (hcpq.pow_left (f p)).pow_right (f q)

private theorem exists_crt_prime_pows {P : Finset ℕ} {f res : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ res p [MOD p ^ f p] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hnot ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨x0, hx0⟩ := ih hs
    have hcop := coprime_prime_pow_prod (f := f) hp hs hnot
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop (res p) x0
    refine ⟨x, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hx1
    · exact (hx2.of_dvd (Finset.dvd_prod_of_mem (fun r => r ^ f r) hqs)).trans (hx0 q hqs)

private theorem modEq_prod_prime_pows {P : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, a ≡ b [MOD p ^ f p]) :
    a ≡ b [MOD ∏ p ∈ P, p ^ f p] := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hnot ih =>
    rw [Finset.prod_insert hnot]
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop := coprime_prime_pow_prod (f := f) hp hs hnot
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h p (Finset.mem_insert_self p s), ih hs (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

private theorem pow_modEq_of_exp_modEq {a m e1 e2 M : ℕ}
    (hper : a ^ M ≡ 1 [MOD m]) (he : e1 ≡ e2 [MOD M]) :
    a ^ e1 ≡ a ^ e2 [MOD m] := by
  have hred : ∀ e : ℕ, a ^ e ≡ a ^ (e % M) [MOD m] := by
    intro e
    conv_lhs => rw [← Nat.div_add_mod e M]
    rw [pow_add, pow_mul]
    simpa using (hper.pow (e / M)).mul_right (a ^ (e % M))
  exact (hred e1).trans ((by rw [he] : a ^ (e1 % M) ≡ a ^ (e2 % M) [MOD m]).trans (hred e2).symm)

private theorem coprime_prod_of_disjoint {P1 P2 : Finset ℕ} {f : ℕ → ℕ}
    (h1 : ∀ p ∈ P1, p.Prime) (h2 : ∀ q ∈ P2, q.Prime) (hd : Disjoint P1 P2) :
    Nat.Coprime (∏ p ∈ P1, p ^ f p) (∏ q ∈ P2, q ^ f q) :=
  Nat.Coprime.prod_left fun p hp =>
    coprime_prime_pow_prod (h1 p hp) h2 (Finset.disjoint_left.mp hd hp)

private theorem exists_odd_part_of_prime {p : ℕ} (hp : p.Prime) (_hodd : p ≠ 2) :
    ∃ Q ep : ℕ, Odd Q ∧ 1 ≤ Q ∧ p - 1 = Q * 2 ^ ep := by
  have hne : p - 1 ≠ 0 := by have := hp.two_le; omega
  obtain ⟨ep, Q, hnd, heq⟩ := exists_pow_factor Nat.prime_two hne
  have hQodd : Odd Q := Nat.odd_iff.mpr (by rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
  have hQpos : 1 ≤ Q := by obtain ⟨k, rfl⟩ := hQodd; omega
  exact ⟨Q, ep, hQodd, hQpos, heq⟩

private theorem case_odd_prime_exists {b s A0 A2 B : ℕ} {P0 P2 Podd : Finset ℕ}
    (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hA0 : A0 = ∏ p ∈ P0, p ^ b.factorization p)
    (hA2 : A2 = ∏ p ∈ P2, p ^ b.factorization p)
    (hB : B = ∏ p ∈ Podd, p ^ b.factorization p)
    (hprod : A0 * A2 * B = b)
    (hP0 : ∀ p ∈ P0, p.Prime ∧ p ∣ s)
    (hP2 : ∀ p ∈ P2, p = 2 ∧ ¬ 2 ∣ s)
    (hPodd : ∀ p ∈ Podd, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ s ∧ 1 ≤ b.factorization p)
    (hPodd_ne : Podd.Nonempty)
    (hcop02 : Nat.Coprime A0 A2) (hcop0B : Nat.Coprime A0 B) (hcop2B : Nat.Coprime A2 B) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s ^ (2 ^ n)) := by
  classical
  let Q : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (exists_odd_part_of_prime (hPodd p h).1 (hPodd p h).2.1)
    else 1
  let ep : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then
      Classical.choose (Classical.choose_spec (exists_odd_part_of_prime (hPodd p h).1 (hPodd p h).2.1))
    else 0
  have hQ_spec : ∀ p ∈ Podd, Odd (Q p) ∧ 1 ≤ Q p ∧ p - 1 = Q p * 2 ^ ep p := by
    intro p hp
    simp only [Q, ep, dif_pos hp]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_odd_part_of_prime (hPodd p hp).1 (hPodd p hp).2.1))
  let L0 : ℕ := ∏ p ∈ Podd, (p - 1) * (Q p).totient
  have hL0_ge2 : 2 ≤ L0 := by
    obtain ⟨p0, hp0⟩ := hPodd_ne
    have hp0_ge3 : 3 ≤ p0 := by have := (hPodd p0 hp0).1.two_le; have := (hPodd p0 hp0).2.1; omega
    have hphi_pos : 1 ≤ (Q p0).totient := Nat.totient_pos.mpr (by have := (hQ_spec p0 hp0).2.1; omega)
    have hterm : 2 ≤ (p0 - 1) * (Q p0).totient := by
      have hp2 : 2 ≤ p0 - 1 := by omega
      exact hp2.trans (Nat.le_mul_of_pos_right (p0 - 1) hphi_pos)
    have hpos_all : ∀ p ∈ Podd, 1 ≤ (p - 1) * (Q p).totient := fun p hp => by
      have hp3 : 3 ≤ p := by have := (hPodd p hp).1.two_le; have := (hPodd p hp).2.1; omega
      have hpp : 1 ≤ (Q p).totient := Nat.totient_pos.mpr (by have := (hQ_spec p hp).2.1; omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hdvd : (p0 - 1) * (Q p0).totient ∣ L0 :=
      Finset.dvd_prod_of_mem (fun p => (p - 1) * (Q p).totient) hp0
    have hL0_pos : 0 < L0 := Finset.prod_pos fun p hp => by have := hpos_all p hp; omega
    exact hterm.trans (Nat.le_of_dvd hL0_pos hdvd)
  have h2L0_spec : ∀ p ∈ Podd, ∃ C m : ℕ, 1 ≤ C ∧ ¬ p ∣ m ∧ 2 ^ L0 = 1 + m * p ^ C := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hdvd_p : p - 1 ∣ L0 :=
      (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun q => (q - 1) * (Q q).totient) hp)
    obtain ⟨c, hc⟩ := hdvd_p
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr (by
      exact Nat.odd_iff.mpr (by
        rcases hpp.eq_two_or_odd with rfl | h
        · exact (hp_odd rfl).elim
        · exact h))
    have hfermat : 2 ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop2p
      rwa [Nat.totient_prime hpp] at this
    have hmod1 : 2 ^ L0 ≡ 1 [MOD p] := by
      rw [hc, pow_mul]
      simpa using hfermat.pow c
    have hge4 : 4 ≤ 2 ^ L0 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL0_ge2)
    have hpdvd : p ∣ 2 ^ L0 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod1.symm
    obtain ⟨C, m, hnd, heq⟩ := exists_pow_factor hpp (by omega : 2 ^ L0 - 1 ≠ 0)
    have hCpos : 1 ≤ C := by
      by_contra h0
      have hCz : C = 0 := by omega
      subst hCz
      simp only [pow_zero, mul_one] at heq
      exact hnd (heq ▸ hpdvd)
    exact ⟨C, m, hCpos, hnd, by omega⟩
  have hsp_spec : ∀ p ∈ Podd, ∃ j n : ℕ, 1 ≤ j ∧ ¬ p ∣ n ∧ s ^ (p - 1) = 1 + n * p ^ j := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hns := (hPodd p hp).2.2.1
    have hcop : Nat.Coprime s p := (hpp.coprime_iff_not_dvd.mpr hns).symm
    have hfermat : s ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hpp] at this
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hge4 : 4 ≤ s ^ (p - 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ p - 1)).trans (Nat.pow_le_pow_left hs _))
    have hpdvd : p ∣ s ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hfermat.symm
    obtain ⟨j, n, hnd, heq⟩ := exists_pow_factor hpp (by omega : s ^ (p - 1) - 1 ≠ 0)
    have hjpos : 1 ≤ j := by
      by_contra h0
      have hjz : j = 0 := by omega
      subst hjz
      simp only [pow_zero, mul_one] at heq
      exact hnd (heq ▸ hpdvd)
    exact ⟨j, n, hjpos, hnd, by omega⟩
  let C : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (h2L0_spec p h) else 1
  let m : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (h2L0_spec p h)) else 1
  have hC_spec : ∀ p ∈ Podd, 1 ≤ C p ∧ ¬ p ∣ m p ∧ 2 ^ L0 = 1 + m p * p ^ C p := by
    intro p hp; simp only [C, m, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (h2L0_spec p hp))
  let j : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (hsp_spec p h) else 1
  let ncoef : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (hsp_spec p h)) else 1
  have hj_spec : ∀ p ∈ Podd, 1 ≤ j p ∧ ¬ p ∣ ncoef p ∧ s ^ (p - 1) = 1 + ncoef p * p ^ j p := by
    intro p hp; simp only [j, ncoef, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hsp_spec p hp))
  have h2L0_modQ : ∀ p ∈ Podd, ∀ k : ℕ, 2 ^ (L0 * k) ≡ 1 [MOD Q p] := by
    intro p hp k
    have hcop2Q : Nat.Coprime 2 (Q p) := Nat.coprime_two_left.mpr (hQ_spec p hp).1
    have hdvd_Q : (Q p).totient ∣ L0 :=
      (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem (fun q => (q - 1) * (Q q).totient) hp)
    obtain ⟨c, hc⟩ := hdvd_Q
    rw [hc, mul_assoc, pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop2Q).pow (c * k)
  let A' := A0 * A2
  have hprod' : A' * B = b := hprod
  have hA0_pos : 1 ≤ A0 := by
    rw [hA0]
    exact Finset.prod_pos fun p hp => pow_pos (hP0 p hp).1.pos _
  have hA2_pos : 1 ≤ A2 := by
    rw [hA2]
    exact Finset.prod_pos fun p hp => pow_pos (by have := (hP2 p hp).1; omega : 0 < p) _
  have hA'_pos : 1 ≤ A' := Nat.mul_pos hA0_pos hA2_pos
  have hB_ge3 : 3 ≤ B := by
    obtain ⟨p0, hp0⟩ := hPodd_ne
    have hp0_ge3 : 3 ≤ p0 := by
      have := (hPodd p0 hp0).1.two_le; have := (hPodd p0 hp0).2.1; omega
    have hpow : p0 ≤ p0 ^ b.factorization p0 :=
      Nat.le_self_pow (by have := (hPodd p0 hp0).2.2.2; omega) _
    have hB_pos : 0 < B := by
      rw [hB]; exact Finset.prod_pos fun p hp => pow_pos (hPodd p hp).1.pos _
    exact (hp0_ge3.trans hpow).trans (Nat.le_of_dvd hB_pos (by
      rw [hB]; exact Finset.dvd_prod_of_mem (fun p => p ^ b.factorization p) hp0))
  have hcopA'B : Nat.Coprime A' B := hcop0B.mul_left hcop2B
  let D : ℕ := A'
  have hA'_le_BD : A' ≤ B ^ D :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := D))).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ B) D)
  let t : ℕ := D + 1 + ∑ p ∈ Podd, (j p + C p)
  have ht_gt_D : D < t := by omega
  have ht_ge_jC : ∀ p ∈ Podd, j p + C p ≤ (t - D) * b.factorization p := by
    intro p hp
    have h1 : j p + C p ≤ ∑ q ∈ Podd, (j q + C q) :=
      Finset.single_le_sum (f := fun q => j q + C q) (fun _ _ => Nat.zero_le _) hp
    have h2 : j p + C p ≤ t - D := by omega
    have h3 : 1 ≤ b.factorization p := (hPodd p hp).2.2.2
    exact h2.trans (Nat.le_mul_of_pos_right (t - D) h3)
  let r0 : ℕ := 1 + (t + 1) * b + ∑ p ∈ Podd, ep p
  have hr0_ge1 : 1 ≤ r0 := by omega
  have hr0_ge_ep : ∀ p ∈ Podd, ep p ≤ r0 := by
    intro p hp
    have h1 : ep p ≤ ∑ q ∈ Podd, ep q :=
      Finset.single_le_sum (f := ep) (fun _ _ => Nat.zero_le _) hp
    omega
  let s0 : ℕ := s ^ (2 ^ r0)
  have hb_le_s0 : b ^ (t + 1) ≤ s0 := by
    have h1 : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
    calc b ^ (t + 1)
        ≤ (2 ^ b) ^ (t + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (b * (t + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide) (by dsimp [r0]; rw [mul_comm b]; omega)
      _ ≤ 2 ^ (2 ^ r0) := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
      _ ≤ s ^ (2 ^ r0) := Nat.pow_le_pow_left hs _
  have hA0_dvd_s0 : A0 ^ (t + 1) ∣ s0 := by
    have hA0_dvd_sA0 : A0 ∣ s ^ A0 := dvd_pow_of_prime_dvd (by omega) (by omega) fun p hp hpd => by
      have hmem : p ∈ P0 := by
        rw [hA0] at hpd
        obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q ^ b.factorization q)).mp hpd
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP0 q hq).1).mp (hp.dvd_of_dvd_pow hqd)
        exact hpq ▸ hq
      exact (hP0 p hmem).2
    have hA0_le_b : A0 ≤ b := Nat.le_of_dvd (by omega) (by
      rw [← hprod']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hexp : A0 * (t + 1) ≤ 2 ^ r0 := by
      have h1 : A0 * (t + 1) ≤ (t + 1) * b := by
        rw [mul_comm A0]; exact Nat.mul_le_mul_left (t + 1) hA0_le_b
      have h2 : (t + 1) * b ≤ r0 := by dsimp [r0]; omega
      exact (h1.trans h2).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact (pow_dvd_pow_of_dvd hA0_dvd_sA0 (t + 1)).trans (by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow s hexp)
  have hs0_mod_A2 : s0 ≡ 1 [MOD A2 ^ (t + 1)] := by
    by_cases hP2_ne : P2.Nonempty
    · obtain ⟨p2, hp2⟩ := hP2_ne
      have hp2_eq : p2 = 2 := (hP2 p2 hp2).1
      have hs_odd : Odd s := Nat.odd_iff.mpr (by
        have hnd := (hP2 p2 hp2).2
        rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
      have hP2_eq : P2 = {2} := by
        ext q; simp only [Finset.mem_singleton]
        exact ⟨fun hq => (hP2 q hq).1, fun hq => hq ▸ hp2_eq ▸ hp2⟩
      have hA2_eq : A2 = 2 ^ b.factorization 2 := by rw [hA2, hP2_eq, Finset.prod_singleton]
      have hf2_le_b : b.factorization 2 ≤ b := by
        have hd : 2 ^ b.factorization 2 ∣ b := Nat.ordProj_dvd b 2
        exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_dvd (by omega) hd)
      have hdiv_s0 : 2 ^ (r0 + 2) ∣ s0 - 1 := two_pow_dvd_odd_pow_two_pow_sub_one hs_odd r0 hr0_ge1
      have hle_exp : b.factorization 2 * (t + 1) ≤ r0 + 2 := by
        have h1 : b.factorization 2 * (t + 1) ≤ (t + 1) * b := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (t + 1) hf2_le_b
        dsimp [r0]; omega
      have hdiv2 : A2 ^ (t + 1) ∣ s0 - 1 := by
        rw [hA2_eq, ← pow_mul]
        exact (Nat.pow_dvd_pow 2 hle_exp).trans hdiv_s0
      have hs0_pos : 1 ≤ s0 := Nat.one_le_pow _ _ (by omega)
      exact ((Nat.modEq_iff_dvd' hs0_pos).mpr hdiv2).symm
    · have hP2_empty : P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP2_ne
      rw [hA2, hP2_empty, Finset.prod_empty, one_pow]
      simp [Nat.ModEq, Nat.mod_one]
  obtain ⟨eval, hev0, hev2⟩ :=
    Nat.chineseRemainder ((hcop02.pow_left (t + 1)).pow_right (t + 1)) 0 1
  let M : ℕ := A' ^ (t + 1) * B ^ (t - D)
  have hM_le : M ≤ b ^ t := by
    have hmul : M * B ^ D ≤ b ^ t * B ^ D := by
      calc M * B ^ D
          = A' ^ (t + 1) * (B ^ (t - D) * B ^ D) := by dsimp [M]; ring
        _ = A' ^ (t + 1) * B ^ t := by rw [← pow_add, show t - D + D = t by omega]
        _ = A' * (A' * B) ^ t := by rw [mul_pow, pow_succ]; ring
        _ = A' * b ^ t := by rw [hprod']
        _ ≤ B ^ D * b ^ t := Nat.mul_le_mul_right _ hA'_le_BD
        _ = b ^ t * B ^ D := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < B) D)
  obtain ⟨y0, hy0A, hy0B⟩ :=
    Nat.chineseRemainder ((hcopA'B.pow_left (t + 1)).pow_right (t - D)) eval s0
  let y : ℕ := y0 % M
  have hy_lt : y < b ^ t := (Nat.mod_lt y0 (Nat.mul_pos (pow_pos hA'_pos _) (pow_pos (by omega) _))).trans_le hM_le
  have hy_modA0 : y ≡ 0 [MOD A0 ^ (t + 1)] := by
    have hd : A0 ^ (t + 1) ∣ M :=
      (pow_dvd_pow_of_dvd (dvd_mul_right A0 A2) (t + 1)).trans (dvd_mul_right _ _)
    exact (Nat.mod_modEq y0 M).of_dvd hd |>.trans
      ((hy0A.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right A0 A2) (t + 1))).trans hev0)
  have hy_modA2 : y ≡ 1 [MOD A2 ^ (t + 1)] := by
    have hd : A2 ^ (t + 1) ∣ M :=
      (pow_dvd_pow_of_dvd (dvd_mul_left A2 A0) (t + 1)).trans (dvd_mul_right _ _)
    exact (Nat.mod_modEq y0 M).of_dvd hd |>.trans
      ((hy0A.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left A2 A0) (t + 1))).trans hev2)
  have hy_modB : y ≡ s0 [MOD B ^ (t - D)] :=
    ((Nat.mod_modEq y0 M).of_dvd (dvd_mul_left _ _)).trans hy0B
  let Mp : ℕ → ℕ := fun p => b.factorization p * (t + 1)
  have hMp_ge : ∀ p ∈ Podd, j p + C p ≤ Mp p := by
    intro p hp
    have h1 := ht_ge_jC p hp
    dsimp [Mp]
    have h2 : t - D ≤ t + 1 := by omega
    exact h1.trans (by rw [mul_comm (b.factorization p)]; exact Nat.mul_le_mul_right _ h2)
  have hk_spec : ∀ p ∈ Podd, ∃ kp dp : ℕ,
      s0 * s0 ^ (Q p * dp) ≡ y [MOD p ^ Mp p] ∧
      2 ^ (L0 * kp) ≡ 1 + Q p * dp [MOD p ^ (Mp p - j p)] ∧
      (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] ∧
      (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
    intro p hp
    have hpp := (hPodd p hp).1
    have hp_odd := (hPodd p hp).2.1
    have hns := (hPodd p hp).2.2.1
    have hcop_s0 : Nat.Coprime s0 (p ^ Mp p) :=
      (((hpp.coprime_iff_not_dvd.mpr hns).symm).pow_left (2 ^ r0)).pow_right (Mp p)
    obtain ⟨invp, hinvp⟩ := exists_mul_modEq_one_coprime (pow_pos hpp.pos _) hcop_s0
    let zp := y * invp
    have hsz : s0 * zp ≡ y [MOD p ^ Mp p] := by
      have : s0 * zp = y * (s0 * invp) := by dsimp [zp]; ring
      rw [this]
      simpa using hinvp.mul_left y
    have hdiv_jC : p ^ (j p + C p) ∣ B ^ (t - D) := by
      have h1 : p ^ (j p + C p) ∣ p ^ (b.factorization p * (t - D)) :=
        Nat.pow_dvd_pow p (by rw [mul_comm]; exact ht_ge_jC p hp)
      have h2 : p ^ (b.factorization p * (t - D)) ∣ B ^ (t - D) := by
        rw [pow_mul, hB]
        exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q => q ^ b.factorization q) hp) _
      exact h1.trans h2
    have hzp_mod : zp ≡ 1 [MOD p ^ (j p + C p)] := by
      have hy_s0 : y ≡ s0 [MOD p ^ (j p + C p)] := hy_modB.of_dvd hdiv_jC
      have hinv_jC : s0 * invp ≡ 1 [MOD p ^ (j p + C p)] :=
        hinvp.of_dvd (Nat.pow_dvd_pow p (hMp_ge p hp))
      exact (hy_s0.mul_right invp).trans hinv_jC
    have hs0Q_eq : s0 ^ Q p = (s ^ (p - 1)) ^ (2 ^ (r0 - ep p)) := by
      dsimp [s0]
      rw [← pow_mul, ← pow_mul]
      congr 1
      have hQeq := (hQ_spec p hp).2.2
      have hle_ep := hr0_ge_ep p hp
      calc 2 ^ r0 * Q p
          = Q p * 2 ^ (ep p + (r0 - ep p)) := by rw [mul_comm, show ep p + (r0 - ep p) = r0 by omega]
        _ = (Q p * 2 ^ ep p) * 2 ^ (r0 - ep p) := by rw [pow_add]; ring
        _ = (p - 1) * 2 ^ (r0 - ep p) := by rw [← hQeq]
    have hj_pos := (hj_spec p hp).1
    have hn_nd := (hj_spec p hp).2.1
    have hs_eq := (hj_spec p hp).2.2
    have hs0Q_mod : s0 ^ Q p ≡ 1 + (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p ^ (j p + 1)] := by
      rw [hs0Q_eq, hs_eq]
      exact pow_one_add_mul_modEq hj_pos (2 ^ (r0 - ep p))
    have hs0Q_ge1 : 1 ≤ s0 ^ Q p := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hs0Q_modj : s0 ^ Q p ≡ 1 [MOD p ^ j p] :=
      (hs0Q_mod.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _))).trans (by
        change _ % _ = _ % _
        rw [Nat.add_mul_mod_self_right])
    have hpj_dvd : p ^ j p ∣ s0 ^ Q p - 1 := (Nat.modEq_iff_dvd' hs0Q_ge1).mp hs0Q_modj.symm
    obtain ⟨n', hn'⟩ := hpj_dvd
    have hs0Q_form : s0 ^ Q p = 1 + n' * p ^ j p := by
      rw [mul_comm n']; omega
    have hn'_nd : ¬ p ∣ n' := by
      intro hd
      have hcan : 1 + n' * p ^ j p ≡ 1 + (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p ^ (j p + 1)] :=
        hs0Q_form ▸ hs0Q_mod
      have hcan2 : n' * p ^ j p ≡ (2 ^ (r0 - ep p) * ncoef p) * p ^ j p [MOD p * p ^ j p] := by
        rw [show p * p ^ j p = p ^ (j p + 1) by rw [pow_succ, mul_comm]]
        exact Nat.ModEq.add_left_cancel' 1 hcan
      change (n' * p ^ j p) % (p * p ^ j p) = ((2 ^ (r0 - ep p) * ncoef p) * p ^ j p) % (p * p ^ j p) at hcan2
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hcan2
      have hmod_n' : n' % p = (2 ^ (r0 - ep p) * ncoef p) % p :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hpp.pos _) hcan2
      have hdiv_rhs : p ∣ 2 ^ (r0 - ep p) * ncoef p := by
        rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; omega
      rcases hpp.dvd_mul.mp hdiv_rhs with h2d | hnd
      · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h2d
        exact hp_odd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2)
      · exact hn_nd hnd
    have hC_pos := (hC_spec p hp).1
    have hm_nd := (hC_spec p hp).2.1
    have h2_eq := (hC_spec p hp).2.2
    obtain ⟨dp, hdp_div, hdp_mod⟩ := padic_pow_surj (S := j p + C p) (K := Mp p)
      hpp hp_odd hj_pos hn'_nd (by omega) (hMp_ge p hp) hzp_mod
    rw [show j p + C p - j p = C p by omega] at hdp_div
    rw [← hs0Q_form] at hdp_mod
    have hup_mod : 1 + Q p * dp ≡ 1 [MOD p ^ C p] := by
      obtain ⟨c, hc⟩ := hdp_div
      rw [hc, show Q p * (p ^ C p * c) = (Q p * c) * p ^ C p by ring]
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 (Q p * c) (p ^ C p)
    obtain ⟨kp, _, hkp_mod⟩ := padic_pow_surj (S := C p) (K := Mp p - j p)
      hpp hp_odd hC_pos hm_nd (le_refl _) (by have := hMp_ge p hp; omega) hup_mod
    rw [← h2_eq, ← pow_mul] at hkp_mod
    have hper2 : (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] := by
      obtain ⟨m', _, hm'⟩ := odd_prime_pow_p_pow (m := m p) hpp hp_odd hC_pos (Mp p - j p - C p)
      rw [← h2_eq, show C p + (Mp p - j p - C p) = Mp p - j p by have := hMp_ge p hp; omega] at hm'
      rw [hm']
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 m' (p ^ (Mp p - j p))
    have hpers : (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
      obtain ⟨n'', _, hn''⟩ := odd_prime_pow_p_pow (m := n') hpp hp_odd hj_pos (Mp p - j p)
      rw [← hs0Q_form, show j p + (Mp p - j p) = Mp p by have := hMp_ge p hp; omega] at hn''
      rw [hn'']
      change _ % _ = _ % _
      exact Nat.add_mul_mod_self_right 1 n'' (p ^ Mp p)
    refine ⟨kp, dp, ?_, hkp_mod, hper2, hpers⟩
    rw [← pow_mul] at hdp_mod
    exact (hdp_mod.mul_left s0).trans hsz
  let kp_fn : ℕ → ℕ := fun p => if h : p ∈ Podd then Classical.choose (hk_spec p h) else 0
  let dp_fn : ℕ → ℕ := fun p =>
    if h : p ∈ Podd then Classical.choose (Classical.choose_spec (hk_spec p h)) else 0
  have hkp_spec : ∀ p ∈ Podd,
      s0 * s0 ^ (Q p * dp_fn p) ≡ y [MOD p ^ Mp p] ∧
      2 ^ (L0 * kp_fn p) ≡ 1 + Q p * dp_fn p [MOD p ^ (Mp p - j p)] ∧
      (2 ^ L0) ^ (p ^ (Mp p - j p - C p)) ≡ 1 [MOD p ^ (Mp p - j p)] ∧
      (s0 ^ Q p) ^ (p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
    intro p hp; simp only [kp_fn, dp_fn, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hk_spec p hp))
  obtain ⟨k, hk_crt⟩ := exists_crt_prime_pows (P := Podd) (f := fun p => Mp p - j p - C p)
    (res := kp_fn) (fun p hp => (hPodd p hp).1)
  refine ⟨r0 + L0 * k, by omega, ?_⟩
  have hpow_eq : s ^ (2 ^ (r0 + L0 * k)) = s0 ^ (2 ^ (L0 * k)) := by
    dsimp [s0]; rw [pow_add, pow_mul]
  rw [hpow_eq]
  have hge_bt1 : b ^ (t + 1) ≤ s0 ^ (2 ^ (L0 * k)) :=
    hb_le_s0.trans (Nat.le_self_pow (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) _)) _)
  have hmod_B : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD B ^ (t + 1)] := by
    have hBeq : B ^ (t + 1) = ∏ p ∈ Podd, p ^ Mp p := by
      rw [hB, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by dsimp [Mp]; rw [← pow_mul]
    rw [hBeq]
    refine modEq_prod_prime_pows (fun p hp => (hPodd p hp).1) fun p hp => ?_
    have hpp := (hPodd p hp).1
    obtain ⟨hs_target, hk_target, hper2, hpers⟩ := hkp_spec p hp
    have h2_modp : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD p ^ (Mp p - j p)] := by
      have h1 : (2 ^ L0) ^ k ≡ (2 ^ L0) ^ kp_fn p [MOD p ^ (Mp p - j p)] :=
        pow_modEq_of_exp_modEq hper2 (hk_crt p hp)
      rw [← pow_mul, ← pow_mul] at h1
      exact h1.trans hk_target
    have h2_modQ : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD Q p] := by
      refine (h2L0_modQ p hp k).trans ?_
      change _ % _ = _ % _
      rw [mul_comm (Q p), Nat.add_mul_mod_self_right]
    have hQ_cop : Nat.Coprime (Q p) (p ^ (Mp p - j p)) := by
      refine ((hpp.coprime_iff_not_dvd.mpr ?_).symm).pow_right _
      intro hd
      have hQpos := (hQ_spec p hp).2.1
      have hQeq := (hQ_spec p hp).2.2
      have hQ_lt : Q p < p := by
        have h1 : Q p ≤ p - 1 := by
          rw [hQeq]; exact Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) _)
        have := hpp.two_le; omega
      exact (not_le_of_gt hQ_lt) (Nat.le_of_dvd hQpos hd)
    have h2_modQp : 2 ^ (L0 * k) ≡ 1 + Q p * dp_fn p [MOD Q p * p ^ (Mp p - j p)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hQ_cop).mp ⟨h2_modQ, h2_modp⟩
    have hge1 : 1 ≤ 2 ^ (L0 * k) := Nat.one_le_pow _ _ (by decide)
    have hsub_mod : 2 ^ (L0 * k) - 1 ≡ Q p * dp_fn p [MOD Q p * p ^ (Mp p - j p)] := by
      apply Nat.ModEq.add_left_cancel' 1
      rwa [show 1 + (2 ^ (L0 * k) - 1) = 2 ^ (L0 * k) by omega]
    have hpers' : s0 ^ (Q p * p ^ (Mp p - j p)) ≡ 1 [MOD p ^ Mp p] := by
      rw [pow_mul]
      simpa only [Mp, pow_mul] using hpers
    have hexp_mod : s0 ^ (2 ^ (L0 * k) - 1) ≡ s0 ^ (Q p * dp_fn p) [MOD p ^ Mp p] :=
      pow_modEq_of_exp_modEq hpers' hsub_mod
    have hmul_mod : s0 * s0 ^ (2 ^ (L0 * k) - 1) ≡ y [MOD p ^ Mp p] :=
      (hexp_mod.mul_left s0).trans hs_target
    rwa [← pow_succ', show 2 ^ (L0 * k) - 1 + 1 = 2 ^ (L0 * k) by omega] at hmul_mod
  have hmod_A0 : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A0 ^ (t + 1)] := by
    have h0 : s0 ^ (2 ^ (L0 * k)) ≡ 0 [MOD A0 ^ (t + 1)] := by
      have hd : A0 ^ (t + 1) ∣ s0 ^ (2 ^ (L0 * k)) :=
        hA0_dvd_s0.trans (dvd_pow_self s0 (by positivity))
      exact Nat.modEq_zero_iff_dvd.mpr hd
    exact h0.trans hy_modA0.symm
  have hmod_A2 : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A2 ^ (t + 1)] := by
    have h1 : s0 ^ (2 ^ (L0 * k)) ≡ 1 [MOD A2 ^ (t + 1)] := by
      simpa using hs0_mod_A2.pow (2 ^ (L0 * k))
    exact h1.trans hy_modA2.symm
  have hmod_b : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD b ^ (t + 1)] := by
    have hA' : s0 ^ (2 ^ (L0 * k)) ≡ y [MOD A' ^ (t + 1)] := by
      rw [show A' ^ (t + 1) = A0 ^ (t + 1) * A2 ^ (t + 1) by dsimp [A']; rw [mul_pow]]
      exact (Nat.modEq_and_modEq_iff_modEq_mul ((hcop02.pow_left _).pow_right _)).mp ⟨hmod_A0, hmod_A2⟩
    rw [show b ^ (t + 1) = A' ^ (t + 1) * B ^ (t + 1) by rw [← hprod', mul_pow]]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((hcopA'B.pow_left _).pow_right _)).mp ⟨hA', hmod_B⟩
  have hrem : s0 ^ (2 ^ (L0 * k)) % b ^ (t + 1) < b ^ t := by
    have heq : s0 ^ (2 ^ (L0 * k)) % b ^ (t + 1) = y % b ^ (t + 1) := hmod_b
    rw [heq, Nat.mod_eq_of_lt (hy_lt.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self t)))]
    exact hy_lt
  exact zero_mem_digits_of_mod_pow_lt hb hge_bt1 hrem

private def pow200Go (a base r : ℕ) : ℕ → ℕ
  | 0 => Nat.pow a r
  | k + 1 => Nat.mul (pow200Go a base r k) base

private theorem pow200Go_eq (a r k : ℕ) :
    pow200Go a (a ^ 200) r k = a ^ (200 * k + r) := by
  induction k with
  | zero => simp [pow200Go]
  | succ k ih =>
    simp only [pow200Go, ih]
    change a ^ (200 * k + r) * a ^ 200 = a ^ (200 * (k + 1) + r)
    rw [← pow_add, show 200 * k + r + 200 = 200 * (k + 1) + r by omega]

private def pow200 (a n : ℕ) : ℕ :=
  pow200Go a (Nat.pow a 200) (Nat.mod n 200) (Nat.div n 200)

private theorem pow200_eq (a n : ℕ) : pow200 a n = a ^ n := by
  change pow200Go a (a ^ 200) (n % 200) (n / 200) = a ^ n
  rw [pow200Go_eq, Nat.div_add_mod]

private theorem idem_cert {b A a K u v : ℕ}
    (hA : A * 2 ^ a = b) (hK : 1 ≤ K) (hApos : 0 < A)
    (hlt : Nat.ble (Nat.mul A u) (Nat.sub (pow200 2 (Nat.mul (Nat.sub K 1) a)) 1) = true)
    (heq : Nat.beq (Nat.mul (pow200 A K) u) (Nat.add (Nat.mul (pow200 2 (Nat.mul K a)) v) 1) = true) :
    ∃ K' : ℕ, 1 ≤ K' ∧ ∃ e : ℕ, 1 ≤ e ∧ e < b ^ (K' - 1) ∧ A ^ K' ∣ e ∧ 2 ^ (K' * a) ∣ e - 1 := by
  have heq' : A ^ K * u = 2 ^ (K * a) * v + 1 := by
    have h0 := Nat.eq_of_beq_eq_true heq
    rw [pow200_eq, pow200_eq] at h0
    exact h0
  refine ⟨K, hK, A ^ K * u, by omega, ?_, dvd_mul_right .., ⟨v, by omega⟩⟩
  have h1 : A * u ≤ 2 ^ ((K - 1) * a) - 1 := by
    have h0 := Nat.le_of_ble_eq_true hlt
    rw [pow200_eq] at h0
    exact h0
  have hpos : 1 ≤ 2 ^ ((K - 1) * a) := Nat.one_le_pow _ _ (by decide)
  have h2 : A * u < 2 ^ ((K - 1) * a) := by omega
  calc A ^ K * u
      = A ^ (K - 1) * (A * u) := by
          rw [← mul_assoc, ← pow_succ, show K - 1 + 1 = K by omega]
    _ < A ^ (K - 1) * 2 ^ ((K - 1) * a) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos hApos _)
    _ = (A * 2 ^ a) ^ (K - 1) := by rw [mul_pow, ← pow_mul, mul_comm a]
    _ = b ^ (K - 1) := by rw [hA]

private theorem has_zero_of_idem {b A a s : ℕ}
    (hb : 2 ≤ b) (hA : A * 2 ^ a = b) (hOddA : Odd A) (_ha : 1 ≤ a)
    (hs : 2 ≤ s) (hs_odd : Odd s)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ s)
    (hcert : ∃ K : ℕ, 1 ≤ K ∧ ∃ e : ℕ, 1 ≤ e ∧ e < b ^ (K - 1) ∧ A ^ K ∣ e ∧ 2 ^ (K * a) ∣ e - 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s ^ (2 ^ n)) := by
  obtain ⟨K, hK, e, he_pos, he_lt, heA, he2⟩ := hcert
  have hApos : 1 ≤ A := by obtain ⟨k, rfl⟩ := hOddA; omega
  let r : ℕ := 1 + K * b
  have hge_bK : b ^ K ≤ s ^ (2 ^ r) := by
    have h1 : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
    calc b ^ K
        ≤ (2 ^ b) ^ K := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (K * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
      _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
      _ ≤ s ^ (2 ^ r) := Nat.pow_le_pow_left hs _
  have hAK_dvd : A ^ K ∣ s ^ (2 ^ r) := by
    have hAd : A ∣ s ^ A := dvd_pow_of_prime_dvd (by omega) (by omega) hdiv
    have hA_le_b : A ≤ b := Nat.le_of_dvd (by omega) (by rw [← hA]; exact dvd_mul_right _ _)
    have hexp : A * K ≤ 2 ^ r := by
      have h1 : A * K ≤ K * b := by nlinarith
      have h2 : K * b ≤ r := by dsimp [r]; omega
      exact (h1.trans h2).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact (pow_dvd_pow_of_dvd hAd K).trans (by rw [← pow_mul]; exact Nat.pow_dvd_pow s hexp)
  have h2_dvd : 2 ^ (K * a) ∣ s ^ (2 ^ r) - 1 := by
    have ha_le_b : a ≤ b :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_dvd (by omega) (by rw [← hA]; exact dvd_mul_left _ _))
    have hle : K * a ≤ r + 2 := by dsimp [r]; nlinarith
    exact (Nat.pow_dvd_pow 2 hle).trans (two_pow_dvd_odd_pow_two_pow_sub_one hs_odd r (by dsimp [r]; omega))
  have hs_modA : s ^ (2 ^ r) ≡ e [MOD A ^ K] :=
    (Nat.modEq_zero_iff_dvd.mpr hAK_dvd).trans (Nat.modEq_zero_iff_dvd.mpr heA).symm
  have hs_mod2 : s ^ (2 ^ r) ≡ e [MOD 2 ^ (K * a)] := by
    have hs_pos : 1 ≤ s ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
    have h1 : s ^ (2 ^ r) ≡ 1 [MOD 2 ^ (K * a)] := ((Nat.modEq_iff_dvd' hs_pos).mpr h2_dvd).symm
    have h2 : e ≡ 1 [MOD 2 ^ (K * a)] := ((Nat.modEq_iff_dvd' he_pos).mpr he2).symm
    exact h1.trans h2.symm
  have hcop : Nat.Coprime (A ^ K) (2 ^ (K * a)) :=
    ((Nat.coprime_two_right.mpr hOddA).pow_left K).pow_right (K * a)
  have hs_modb : s ^ (2 ^ r) ≡ e [MOD b ^ K] := by
    have hbeq : b ^ K = A ^ K * 2 ^ (K * a) := by rw [← hA, mul_pow, ← pow_mul, mul_comm a]
    rw [hbeq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hs_modA, hs_mod2⟩
  have hrem : s ^ (2 ^ r) % b ^ K < b ^ (K - 1) := by
    have hlt_bK : e < b ^ K :=
      he_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega : K - 1 < K))
    have : s ^ (2 ^ r) % b ^ K = e % b ^ K := hs_modb
    rw [this, Nat.mod_eq_of_lt hlt_bK]
    exact he_lt
  refine ⟨r, by dsimp [r]; omega, ?_⟩
  have hKeq : K - 1 + 1 = K := by omega
  rw [← hKeq] at hge_bK hrem
  exact zero_mem_digits_of_mod_pow_lt hb hge_bK hrem

private def HasIdemZero (b : ℕ) : Prop :=
  ∀ A a : ℕ, A * 2 ^ a = b → Odd A → 1 ≤ a →
    ∃ K : ℕ, 1 ≤ K ∧ ∃ e : ℕ, 1 ≤ e ∧ e < b ^ (K - 1) ∧ A ^ K ∣ e ∧ 2 ^ (K * a) ∣ e - 1

private theorem idem_cert_for {b A0 a0 K u v : ℕ}
    (hA0 : A0 * 2 ^ a0 = b) (hK : 1 ≤ K) (hA0_odd : Odd A0) (ha0 : 1 ≤ a0)
    (hlt : Nat.ble (Nat.mul A0 u) (Nat.sub (pow200 2 (Nat.mul (Nat.sub K 1) a0)) 1) = true)
    (heq : Nat.beq (Nat.mul (pow200 A0 K) u) (Nat.add (Nat.mul (pow200 2 (Nat.mul K a0)) v) 1) = true) :
    HasIdemZero b := by
  intro A a hA hA_odd _
  have huniq : a = a0 ∧ A = A0 := by
    have heq_prod : A * 2 ^ a = A0 * 2 ^ a0 := hA.trans hA0.symm
    have hpow_eq : a = a0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have h1 : A = A0 * 2 ^ (a0 - a) := by
          have : A * 2 ^ a = (A0 * 2 ^ (a0 - a)) * 2 ^ a := by
            rw [mul_assoc, ← pow_add, show a0 - a + a = a0 by omega]; exact heq_prod
          exact Nat.eq_of_mul_eq_mul_right (by positivity) this
        have h2 : 2 ∣ A := by
          rw [h1]
          exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
        obtain ⟨k, hk⟩ := hA_odd; omega
      · have h1 : A0 = A * 2 ^ (a - a0) := by
          have : (A * 2 ^ (a - a0)) * 2 ^ a0 = A0 * 2 ^ a0 := by
            rw [mul_assoc, ← pow_add, show a - a0 + a0 = a by omega]; exact heq_prod
          exact (Nat.eq_of_mul_eq_mul_right (by positivity) this).symm
        have h2 : 2 ∣ A0 := by
          rw [h1]
          exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
        obtain ⟨k, hk⟩ := hA0_odd; omega
    subst hpow_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) heq_prod⟩
  rw [huniq.1, huniq.2]
  exact idem_cert hA0 hK (by obtain ⟨k, rfl⟩ := hA0_odd; omega) hlt heq

private theorem idem_6 : HasIdemZero 6 := idem_cert_for (A0 := 3) (a0 := 1) (K := 4) (u := 0x1) (v := 0x5) rfl (Nat.succ_pos 3) ⟨1, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_10 : HasIdemZero 10 := idem_cert_for (A0 := 5) (a0 := 1) (K := 4) (u := 0x1) (v := 0x27) rfl (Nat.succ_pos 3) ⟨2, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_12 : HasIdemZero 12 := idem_cert_for (A0 := 3) (a0 := 2) (K := 5) (u := 0x3b) (v := 0xe) rfl (Nat.succ_pos 4) ⟨1, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_14 : HasIdemZero 14 := idem_cert_for (A0 := 7) (a0 := 1) (K := 4) (u := 0x1) (v := 0x96) rfl (Nat.succ_pos 3) ⟨3, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_18 : HasIdemZero 18 := idem_cert_for (A0 := 9) (a0 := 1) (K := 16) (u := 0x181) (v := 0x9e68d230f7c) rfl (Nat.succ_pos 15) ⟨4, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_20 : HasIdemZero 20 := idem_cert_for (A0 := 5) (a0 := 2) (K := 57) (u := 0xb1bd261cae47f9f3b770e57be2d) (v := 0x38a180a02c3813146a91377993c1338b) rfl (Nat.succ_pos 56) ⟨2, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_22 : HasIdemZero 22 := idem_cert_for (A0 := 11) (a0 := 1) (K := 13) (u := 0xf3) (v := 0xee6e25a461) rfl (Nat.succ_pos 12) ⟨5, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_24 : HasIdemZero 24 := idem_cert_for (A0 := 3) (a0 := 3) (K := 3) (u := 0x13) (v := 0x1) rfl (Nat.succ_pos 2) ⟨1, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_26 : HasIdemZero 26 := idem_cert_for (A0 := 13) (a0 := 1) (K := 52) (u := 0x43e9dcfbd0b1) (v := 0x5b0b452becdba042b1ef677df7acb8726ad7baa5001813e) rfl (Nat.succ_pos 51) ⟨6, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_28 : HasIdemZero 28 := idem_cert_for (A0 := 7) (a0 := 2) (K := 11) (u := 0x1a327) (v := 0x303e197) rfl (Nat.succ_pos 10) ⟨3, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_30 : HasIdemZero 30 := idem_cert_for (A0 := 15) (a0 := 1) (K := 32) (u := 0x8001201) (v := 0x103ac1f368194c41cfafae4b49ca1e8) rfl (Nat.succ_pos 31) ⟨7, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_34 : HasIdemZero 34 := idem_cert_for (A0 := 17) (a0 := 1) (K := 31) (u := 0x254ee11) (v := 0x1e8afc8b3bc343ff0a16ae6c3aba79a) rfl (Nat.succ_pos 30) ⟨8, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_36 : HasIdemZero 36 := idem_cert_for (A0 := 9) (a0 := 2) (K := 55) (u := 0xb808df6335525be0f07de8c749) (v := 0xe9e4c4ea436461701306ca0a364305eae01c9d4f11) rfl (Nat.succ_pos 54) ⟨4, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_38 : HasIdemZero 38 := idem_cert_for (A0 := 19) (a0 := 1) (K := 51) (u := 0x29143ad0e6a3) (v := 0x806966d4e355044d03975e784e7256e96338588295f5b111f1f16) rfl (Nat.succ_pos 50) ⟨9, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_40 : HasIdemZero 40 := idem_cert_for (A0 := 5) (a0 := 3) (K := 55) (u := 0x2bb3c69990a515b78b8cd050768ccea066919265) (v := 0x11d2ba4ae9460c070aaa3220365cd39) rfl (Nat.succ_pos 54) ⟨2, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_42 : HasIdemZero 42 := idem_cert_for (A0 := 21) (a0 := 1) (K := 53) (u := 0xa6a05fd1860d) (v := 0x9056441b6fa95379c19089570661ead4e5435ab13c8495b58710ee0fa) rfl (Nat.succ_pos 52) ⟨10, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_44 : HasIdemZero 44 := idem_cert_for (A0 := 11) (a0 := 2) (K := 28) (u := 0xfcb6563a2bb1) (v := 0x1cbfbae2ba0ca5258d632b8) rfl (Nat.succ_pos 27) ⟨5, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_46 : HasIdemZero 46 := idem_cert_for (A0 := 23) (a0 := 1) (K := 69) (u := 0x14d190a913bc3dc7) (v := 0xb5b8701f45e0396eb5d15ea7745ef7750833ed6caa5dfd3a61935dba651c22d2b767fc825daf) rfl (Nat.succ_pos 68) ⟨11, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_48 : HasIdemZero 48 := idem_cert_for (A0 := 3) (a0 := 4) (K := 45) (u := 0x2d0ccd67e63006d25d66eefd9e10d8ac96becfe704db) (v := 0x1c2eebf6c4def434e) rfl (Nat.succ_pos 44) ⟨1, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_50 : HasIdemZero 50 := idem_cert_for (A0 := 25) (a0 := 1) (K := 24) (u := 0x110c1) (v := 0xbaa03428aff79027f69f2733c9) rfl (Nat.succ_pos 23) ⟨12, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_52 : HasIdemZero 52 := idem_cert_for (A0 := 13) (a0 := 2) (K := 86) (u := 0x1edb9a6f69bf764aee8287eed8f8f8c3fbcf8d3049) (v := 0x918d09ba3ed1c3aea0817293cb6da04004f73f545e2c4499f393ca719e3fce24dc2037ce2803c4) rfl (Nat.succ_pos 85) ⟨6, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_54 : HasIdemZero 54 := idem_cert_for (A0 := 27) (a0 := 1) (K := 109) (u := 0x21e943d8a0c538de7c6984ec23) (v := 0x528189dcf7b927fd73266b287b1b4b1d2e793b8767e33de2ec1297d38a6eac5752ca71da2d5645fdeade2ad5b6f13a8a125437dfaef935d36993e982ce59b794) rfl (Nat.succ_pos 108) ⟨13, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_56 : HasIdemZero 56 := idem_cert_for (A0 := 7) (a0 := 3) (K := 15) (u := 0x2879e55187) (v := 0x5762b8ca0) rfl (Nat.succ_pos 14) ⟨3, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_58 : HasIdemZero 58 := idem_cert_for (A0 := 29) (a0 := 1) (K := 106) (u := 0x63afc99580761f1f2dd2badd9) (v := 0xc00bfb9d6bcd2a3b7cf5c9fad1ba52eec34bffb71823c778f74a284f566be4fe40652e319ee5040e06fd824a307c85c69ac5eb3991bcf518816bd0450075c8c) rfl (Nat.succ_pos 105) ⟨14, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_60 : HasIdemZero 60 := idem_cert_for (A0 := 15) (a0 := 2) (K := 49) (u := 0x11044119036fcb961110a3ef) (v := 0x2e1819f7851870009fde27086a99fd9e847a55da914f524) rfl (Nat.succ_pos 48) ⟨7, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_62 : HasIdemZero 62 := idem_cert_for (A0 := 31) (a0 := 1) (K := 6) (u := 0x1) (v := 0xd398ed) rfl (Nat.succ_pos 5) ⟨15, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_66 : HasIdemZero 66 := idem_cert_for (A0 := 33) (a0 := 1) (K := 8) (u := 0x1) (v := 0x147747c71) rfl (Nat.succ_pos 7) ⟨16, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_68 : HasIdemZero 68 := idem_cert_for (A0 := 17) (a0 := 2) (K := 48) (u := 0x658f132be1cbf3f0679501) (v := 0x748431dfbf7ec078102af8bdf3d506e9dec9ce1f20c15af) rfl (Nat.succ_pos 47) ⟨8, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_70 : HasIdemZero 70 := idem_cert_for (A0 := 35) (a0 := 1) (K := 16) (u := 0x2c1) (v := 0xb8d2eccda0b85685605) rfl (Nat.succ_pos 15) ⟨17, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_72 : HasIdemZero 72 := idem_cert_for (A0 := 9) (a0 := 3) (K := 83) (u := 0x1cc28fe15291b6d071c2b94019589d12810e7786057f3335a825296d170e9) (v := 0x7b9eb24daf353a632b961c4a962840154577475a50213b5cea2f4d2e6f2b83f7) rfl (Nat.succ_pos 82) ⟨4, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_74 : HasIdemZero 74 := idem_cert_for (A0 := 37) (a0 := 1) (K := 160) (u := 0x16b14de12ea4de48d884b5192986bdddf544e81) (v := 0x40be9eb302d3314201a14d972bc209828510c3a84d2fa62db701f2e4acc6e20f7128fd386d8923bc38c3e4cb0d790d5e524362c90d9b46729ee404fd87d97c091a39ad83147c2d219abda42d039cfc8469e81185a77b590d827698c3449785819b022c7eebc1a2e) rfl (Nat.succ_pos 159) ⟨18, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_76 : HasIdemZero 76 := idem_cert_for (A0 := 19) (a0 := 2) (K := 20) (u := 0x351464db1) (v := 0x67271688e4b8e8d87893) rfl (Nat.succ_pos 19) ⟨9, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_78 : HasIdemZero 78 := idem_cert_for (A0 := 39) (a0 := 1) (K := 93) (u := 0x1fdc615842311455dfd4b7) (v := 0xb99bcc97fe33c6701405d5869d86a240acd08a310ca470e3f71b8d02beb8adf57d68ca3acc8db12db1bdd0ff898821f52105f2e831483c65b9f66923e) rfl (Nat.succ_pos 92) ⟨19, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_80 : HasIdemZero 80 := idem_cert_for (A0 := 5) (a0 := 4) (K := 73) (u := 0x2053065d622a4c9c689529de3ba5de8bfe508c516e09fdfdb62eda032ed4311c7b48696d) (v := 0x5b797d8fd6b4fd0c5dd5d5175538728a1f0b3a71c) rfl (Nat.succ_pos 72) ⟨2, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_82 : HasIdemZero 82 := idem_cert_for (A0 := 41) (a0 := 1) (K := 29) (u := 0x187439) (v := 0x7e536cb19cd8007659d7accd8cad6b79696b0) rfl (Nat.succ_pos 28) ⟨20, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_84 : HasIdemZero 84 := idem_cert_for (A0 := 21) (a0 := 2) (K := 13) (u := 0x32e6d) (v := 0x1b47a6dd9ec1c) rfl (Nat.succ_pos 12) ⟨10, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_86 : HasIdemZero 86 := idem_cert_for (A0 := 43) (a0 := 1) (K := 94) (u := 0x1ad8d2617dadd9535e56b9) (v := 0x1c28f3a69b2238d4e363f62204c99969ef5db381dbbd791d10e41c2507b59c001a799c48086321fe028c0009899d05bc45eadd4d3fe1e633461f0454ac7dba) rfl (Nat.succ_pos 93) ⟨21, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_88 : HasIdemZero 88 := idem_cert_for (A0 := 11) (a0 := 3) (K := 85) (u := 0x84444cf06b46648275c661d05ba28664305380a67bc23f024d59f5e7497fd3) (v := 0x448bb47ea5e08bfab7108694da086cfaefc57b9417a646236e5048137067ced0de71a6b9) rfl (Nat.succ_pos 84) ⟨5, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_90 : HasIdemZero 90 := idem_cert_for (A0 := 45) (a0 := 1) (K := 9) (u := 0x5) (v := 0x6b87e1a45f1) rfl (Nat.succ_pos 8) ⟨22, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_92 : HasIdemZero 92 := idem_cert_for (A0 := 23) (a0 := 2) (K := 101) (u := 0x66d8974795342960da1e6c0d6428616055330bebfe35c4ec7) (v := 0x2f4f962ecc7952d756ca2dbcc2385392c6396f21e56ff957d0a9adc35759998a1679959441dc9410bbb29e15078fd0777e66e099c795da4e2) rfl (Nat.succ_pos 100) ⟨11, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_94 : HasIdemZero 94 := idem_cert_for (A0 := 47) (a0 := 1) (K := 218) (u := 0x55dc11ecf2473d9b77fd463693282718651432c9e288d84a29fe1) (v := 0xa042c5a3b6b0a4b22c95458071f9e6c89010bd9e10211903a2e396166c695e54eedf7967b77a12ebe41120b5352a71df58e45f9df522c3a97d64bd2ccf349e90b4cb465a01008b292e535210bf20468837fca386bd5c6541854be7bd234c7e42d3355b6f91c617da16037b08ae0589b52b8cdf5c2109d5c52fac047398b0822ada0d0ceedc0d0802dac47f4b1be9317c46a3df1b64649) rfl (Nat.succ_pos 217) ⟨23, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_96 : HasIdemZero 96 := idem_cert_for (A0 := 3) (a0 := 5) (K := 58) (u := 0x40535aed59ebec6085241a6f94767015e3950a0452723a020e8063d1c653bf32e38cdd9) (v := 0xf4bf2f5e4d91c66e16d19) rfl (Nat.succ_pos 57) ⟨1, rfl⟩ (Nat.succ_pos 4) rfl rfl
private theorem idem_98 : HasIdemZero 98 := idem_cert_for (A0 := 49) (a0 := 1) (K := 81) (u := 0x1dec241c0900a8881d1) (v := 0x67956aace267a4918ebba83daa4760945cb2aff0232f795caa2b1417d852b6225fa7452bd8e60991e123b4b0191886961677602f11ba108b) rfl (Nat.succ_pos 80) ⟨24, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_100 : HasIdemZero 100 := idem_cert_for (A0 := 25) (a0 := 2) (K := 27) (u := 0x92200d7dbf9) (v := 0x5f59e4b213f64f6d6404bc2c3b9e5) rfl (Nat.succ_pos 26) ⟨12, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_102 : HasIdemZero 102 := idem_cert_for (A0 := 51) (a0 := 1) (K := 143) (u := 0x7852cc9f5cef6085cc0c546f24f0f9cd73) (v := 0x8623e389d3a1492b7480fba187259ab5c79266e6fa8ff71233c8b9d3034bc4034ca6656031b6080d8fbf24547016defb3565b68f554d96c84147b87b69e656be711f47e78b011952b6d76b5f05e6507f0b30d27b4b622a4b3c3879e960e82f5bd583176ff) rfl (Nat.succ_pos 142) ⟨25, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_104 : HasIdemZero 104 := idem_cert_for (A0 := 13) (a0 := 3) (K := 58) (u := 0x9d3c76480c7f0661ddd8e85422780d68878f2a7db9) (v := 0xf2937549b3af09793494f4c623a24d255a2bdeb4d79bc1eb9f6f) rfl (Nat.succ_pos 57) ⟨6, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_106 : HasIdemZero 106 := idem_cert_for (A0 := 53) (a0 := 1) (K := 31) (u := 0x11454b5) (v := 0x663ceac8563f09caf3475dd7019d28cd8e39ab42807) rfl (Nat.succ_pos 30) ⟨26, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_108 : HasIdemZero 108 := idem_cert_for (A0 := 27) (a0 := 2) (K := 238) (u := 0x1b3c54521597625925fb86864c7d4e992d6af810ab8e550e258a206af7c540b62d5684aa8a81d162ce064077d5841bf8a59694ef2ff94572179699) (v := 0x1590c1ed80bbac31d0be073e2f5c6db598e6d0856b0e8c45b0c358f037490965b523285bb20bfcb68c5ae21c595c7de0eeed66e529f98f560739a52ea380f4aa60c6d2057e19e68e8c27bfa0c98010a0a8624bdc2f868c53327fc9a70c430119e332e5c23b776708e38602126c62e31e4a59f7e8cd771b16dec29fb4325d6b83889d58dd1d5955f810eb6abaa7) rfl (Nat.succ_pos 237) ⟨13, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_110 : HasIdemZero 110 := idem_cert_for (A0 := 55) (a0 := 1) (K := 63) (u := 0xea0582cbe9ba37) (v := 0x2234a044d71e048a9162a2c04ca18a6023c9065f0a818dbae00950c102f4a760a9cba89db00e36d05d69d31c28) rfl (Nat.succ_pos 62) ⟨27, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_112 : HasIdemZero 112 := idem_cert_for (A0 := 7) (a0 := 4) (K := 82) (u := 0x12a853a047b5f85d137e3ce00dbc6d4762d2ef4aa8c8c9d00e32cadc9a83bfdd7ae725546496bcd51) (v := 0x55e97f45657ca76dd99fd9f570e9a8d45a135ed8cce9dcfd06ce3378) rfl (Nat.succ_pos 81) ⟨3, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_114 : HasIdemZero 114 := idem_cert_for (A0 := 57) (a0 := 1) (K := 17) (u := 0x89) (v := 0x263e782e3e4ee6ff7001749) rfl (Nat.succ_pos 16) ⟨28, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_116 : HasIdemZero 116 := idem_cert_for (A0 := 29) (a0 := 2) (K := 114) (u := 0x1180f1fbca1957db028e9c3e92fcdfd321e9b28df803f6550697fc39) (v := 0x3d5e46703f4f4b669df2632131cdebcc08c68d47dba2ca4664ff40c9d011b2db67523eaebce5214f73aae3868e9957045f3db05e01a4d8426213520e15aa2b3d18f7355b0) rfl (Nat.succ_pos 113) ⟨14, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_118 : HasIdemZero 118 := idem_cert_for (A0 := 59) (a0 := 1) (K := 87) (u := 0x1152f26cefeb3d333ed5b) (v := 0x1df41012c671a86de4a8dbf9d39272a7844747ea498d5c12cf2bcdd5dd78122ac5d874ba9959f0392c6ea47509de2e9539dfd6bc75b5ceda0c3799ee302538a) rfl (Nat.succ_pos 86) ⟨29, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_120 : HasIdemZero 120 := idem_cert_for (A0 := 15) (a0 := 3) (K := 125) (u := 0x57a1554c4129d4e35fc363a97a75b690a67a70eb9440ef92a7f8b52f5999b14efcdf324966f846154334e09d452f) (v := 0xe123edeab331ce751787e1948ac0d35026382afc9786da299aab020c5b227e0c4ac8e129ba3f151f5c991960615d71c4c8c7081b52d88a0b880fcfc3) rfl (Nat.succ_pos 124) ⟨7, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_122 : HasIdemZero 122 := idem_cert_for (A0 := 61) (a0 := 1) (K := 60) (u := 0x1aff0862352851) (v := 0x183bc11f61bc6a950870dda9c14fe5816ad8ff7f5924788199dffaec36a251255e573a99e865d85939fd36f5) rfl (Nat.succ_pos 59) ⟨30, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_124 : HasIdemZero 124 := idem_cert_for (A0 := 31) (a0 := 2) (K := 133) (u := 0x19d0fc122e66dcfdcaf577e6dd1cd2b550a609be7a86417df5bd8749421e3335f) (v := 0x307251823a6a78841889e09e8477ea4a1c5c01d877c33ff6cab016f0c63f525eca873aa6106b3a4b66a83668b851e6d65de83b824d864017954fe6ee3e1c4ee2dc5aa04dd0557b3d5222f8bb25dab7d805a) rfl (Nat.succ_pos 132) ⟨15, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_126 : HasIdemZero 126 := idem_cert_for (A0 := 63) (a0 := 1) (K := 8) (u := 0x1) (v := 0xe1b24521be) rfl (Nat.succ_pos 7) ⟨31, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_130 : HasIdemZero 130 := idem_cert_for (A0 := 65) (a0 := 1) (K := 8) (u := 0x1) (v := 0x121ce46e1c2) rfl (Nat.succ_pos 7) ⟨32, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_132 : HasIdemZero 132 := idem_cert_for (A0 := 33) (a0 := 2) (K := 192) (u := 0x7a1739829e105bcc50a25ad1d5dbc7121e4a879b3a5a5872d3d70c23644d02284a9a20df9bc5522fd07d8780016801) (v := 0xaf84c7656e3f992efcb3ed9f135f65ca5dde63fd143470f5272b5ba80b2d4da92803c75b590d8c74dd994bcd3903bf935aa9750199481f2202777c310e3272f8376a4c69714ce45774fc35d03a7d68e3546cdbf54cd3ba6dc3e754725f852d0cbad3b2a726c0e5b2abb1683315b34668d3abd89fc5ff7e30) rfl (Nat.succ_pos 191) ⟨16, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_134 : HasIdemZero 134 := idem_cert_for (A0 := 67) (a0 := 1) (K := 53) (u := 0x201fd6ffb5bb) (v := 0x2d84456421a501034431320f6f7009f5c4f027534df48eb0a899c6e1b8c31cc54e3400db351ac69) rfl (Nat.succ_pos 52) ⟨33, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_136 : HasIdemZero 136 := idem_cert_for (A0 := 17) (a0 := 3) (K := 91) (u := 0x33e879a946a50e082c16c42c3e22fa9e7355ab1fd696c7f6aa53a2a2052360ef451) (v := 0x193a9a75e17fa4db9dfb5704429d2f67decfd89d881c6600dc298f860c4dd814718690cc035585c8c2babac54860) rfl (Nat.succ_pos 90) ⟨8, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_138 : HasIdemZero 138 := idem_cert_for (A0 := 69) (a0 := 1) (K := 20) (u := 0x11d1) (v := 0x503486f816661e83229b195e41d32) rfl (Nat.succ_pos 19) ⟨34, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_140 : HasIdemZero 140 := idem_cert_for (A0 := 35) (a0 := 2) (K := 287) (u := 0xc358c6f2548ed5ad98629aa67741cc38b7cae76e0277f5232cba51fc25e482e9becbc47e6b69c4cb003a13b163ad55d3cd1f853b494f505ece74a8f07680d6f0474f1bba9f4a3) (v := 0x347ed3a4f229e04b6e3262af59dbd8c183851cd07443588108a0f7506226e448e0d926254f8cdc8c7fe170517f128c68ca80b5e4b4feb5b87c56ea7a26a3f3fed9552d3e10f30ffa52156ffd469a77e152f88ca8659a66835348d0c80ebb56cb40671c635eccabdecee3873e3ec3f158410d034df8405839153ff3658b994b3bfe558942e2da17245dfe04853fa3948a7eb58188926ef088bf06807207efea3738a31c6e9f6ba1fc83f20cebc488740c45553ac1ba3206) rfl (Nat.succ_pos 286) ⟨17, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_142 : HasIdemZero 142 := idem_cert_for (A0 := 71) (a0 := 1) (K := 71) (u := 0x14a7db77d69ef507) (v := 0x4005d3bb90a98aa71bb52499e5c63d4b5b18a3ccd698e42a643a3e66c460d8ce7f197e450af7562a6302ca7edeaeaddef4001b4bc6b) rfl (Nat.succ_pos 70) ⟨35, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_144 : HasIdemZero 144 := idem_cert_for (A0 := 9) (a0 := 4) (K := 278) (u := 0xf7fe1f6096b8586ebf9b8399ad4608a5246ea89732f16220be9f81a554f293e80b94dff9d66c213a931c9e07dd1a6f1a9fd2dc6410ba8ecff6e257a205ec24593ca7b7e251d93a0b334fb597d1ac6a633d1542929f2838ea3565e1ab53a6bed3304f6efb5d11f919423acdbbe186ca9f27a89b97719b6899056705f442da0329619a2600a40c3440a691) (v := 0x249690236131a271c6489082a5aee876c15be3902ec22d1143a6db905d176048c2ea9f85ef1d11a176b9c88b1b9d9a0f1f15c07a16375634dc6f2490b83dbf5a9a0f4b61bf2f12f17184bc1f74445ad7706bbd7e8048f39a1fa6a96b0a892ba89241843a6f1e2152f7488a8eaa7) rfl (Nat.succ_pos 277) ⟨4, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_146 : HasIdemZero 146 := idem_cert_for (A0 := 73) (a0 := 1) (K := 314) (u := 0x701c17bffbbf1d1effaa5a5e2a01309c6aa7359396e6a71c86992ee19665404436efc6634f771) (v := 0x155031b465cf99f0f9d3661a6f794099d504c88ba43db9aa511f6d09694af5e7f3129a78f4544c1bfb70540bcbbdcac9a956f66d8968186ab9f07803c2bd356d313cfc530a4068540e0f298492300007c90c1910168c1888e434a6bfacb948f80721e42a01d7eb4a9e374b88449008ce0b5637dc586b0b3c9e914ee54011829934f89cd158c33e14e4b6550a444bf1f4f270c0256f3ca6bb19cd6d90e940a0fdec418e52459383311302444c7a1fb6ac91e32f48e73227c94051dec336b9a08ba25d15031a660929d9c4a0deeeb3ff9e5d25551169b7cbcd4cec5734cc336d65a1d13d3e1c6af9fbcb06ec290fe5a9b62454f) rfl (Nat.succ_pos 313) ⟨36, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_148 : HasIdemZero 148 := idem_cert_for (A0 := 37) (a0 := 2) (K := 342) (u := 0xe857bf14803fcdf6217c3d85806477ac6490b8542b46ea1a1f1e74289200eb6b2b8f683ab7839d0e9387e397b1eccfa4ab93e054fc4855ba2a519f5bb1e95dd5c475d068aa8864394b7ff16391cd206702ef9c2b9) (v := 0x2d0a74ae06793c77bcf0004c4ec5fab5fd633200f36d6aa4e4fc266df8006eefcf02d71b494020d10e0d41efe1c87bc76a07e173d6902a255f49a2deedf4da5dc65a8b877ece3ca239a68886e2dd72adf0fd74a437799a28c2464c36dddcf4318673b973458e16237b665c165d3e10454f002ae024f5d42f5bcbd26986beef70ad28df57959a7818f2cb19728f4206a69e22047e9718522d2f7f448055dda2e3ebc7449f86c558f10883a263bd4df6b0ce49d4a30d21ed18084b2ff00b9b0e65baf05ed91b674a685a3eee08941d64ac3af3801ed24f4fd10d53e8007545) rfl (Nat.succ_pos 341) ⟨18, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_150 : HasIdemZero 150 := idem_cert_for (A0 := 75) (a0 := 1) (K := 192) (u := 0x6f97987dca7c218f0de4563573b4902d2e04fba080f01) (v := 0x6a8acac17ac9103ba863fde041b1f0b182751bd4cb0f9f72538a159a336712507be7f6d6c0a7c16a4936f731684f54bf6ab830fcc0706dde7ae5576bc10d6e0c698367c1f42a8004e0a5634cd0942c15fd7406a42884e72734dc38c33d5a33677c59570a4672c8a4293f4da61ad7517f0e7f6ac6d93c92a8b2b9191cdc7ec08871adda7cf66bf2d5f006fca5e31dd69de85744c4) rfl (Nat.succ_pos 191) ⟨37, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_152 : HasIdemZero 152 := idem_cert_for (A0 := 19) (a0 := 3) (K := 265) (u := 0x98f3cb0c3a1a2bb8ce71df3a9fae69621c2cdcd9cc9aa2ca62447096a452fea12274c1d95f6aa1c499dbcc5e94de4c99b17f055e6b0212624d4dfadce533549b57bf338d7ca82c2041b997e2183ca6f9bc5b6c42febd0d4bce495497b3c12a8650dbb) (v := 0x3e26ea5380c6c28a332927fbc1653b9be836a1f0d13a884cd01a4f9e9231b80d230ea18123e71e4b6008541144562745927fb7549ad8f0487b1318ce4e255872a57136a2d9be12672f749369a976f340d2c31ea47165d64b45de5e2ac9d432883653ccaded74543be1653005b232bfbfca12e0017288215a46b8f29ac15521ef8f4bbabc9edc1aa6fd90ee3a) rfl (Nat.succ_pos 264) ⟨9, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_154 : HasIdemZero 154 := idem_cert_for (A0 := 77) (a0 := 1) (K := 58) (u := 0x55ae0fb42a939) (v := 0xedf2c7cc946b6d1bc479c57ade08e52e89245df2f30d18f8ea0869c315d86a252f91e4256691aa82b7e8585ef) rfl (Nat.succ_pos 57) ⟨38, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_156 : HasIdemZero 156 := idem_cert_for (A0 := 39) (a0 := 2) (K := 264) (u := 0xf686597748d4a31372cfddc3370b3258d325e8d2322899f30c4c850ed8d0cd4ae00c657dde7e2a7f3d4d251d18a15a89e181c8cc36b3cd0ba871dc15ec4ce3fa41) (v := 0x9cb0caca67cfb61c0704b761eb2b9524e73b3e8640c640fd67ab5ea7207ad795f6f3b5ca4641be7e2114f53cce99932c5e7f30f7ea68b545a8c1fb5400004f46085f05011c4956cb291a78fb122bfda366ebd69fab22f4a3a9fcb3be6df8645c2541e16e1200e16686fd9671df7788dfcbfe5b976e4bd9b8687b4fdd9faa4dde578b152e298eb6e2ef3b912a46f383ea25375de16aa63410f5c5e71a5bbbe92cb6a75a1f70c1d551efc6d816c12) rfl (Nat.succ_pos 263) ⟨19, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_158 : HasIdemZero 158 := idem_cert_for (A0 := 79) (a0 := 1) (K := 72) (u := 0xd088c2bf32003a81) (v := 0x2fb6e5ee41ca1d2525c51be747cab0674ba4dfd7e2937461e24cd92b19f5c5e0efaa4d5fd6fbd5cd5eaee20c14da4f14baceeb4d92808436) rfl (Nat.succ_pos 71) ⟨39, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_160 : HasIdemZero 160 := idem_cert_for (A0 := 5) (a0 := 5) (K := 327) (u := 0x6bc3bc2ca7ce2f64b4c8617a58e1e43a3420b0b87a2860cc1adab0cddb8b4553093cc820a1c9a2a50df269ee498b06fea612926a7e05d98dea563289d9b13b1b40f37a7851de86a5cc8d5a06e4d5eacd051f42500ffe1b0685f4d4cdec4a4b7186920881a579b17d2025750ac4c24594abadb16a832f832038a95141867d7c4e8f90e7df435f9de94863fe786ceddb4248d5165a88905101c05a721038829505037346742a9d70edfd91257cca9d80acfe7924422bb0a1056f5d0b7916b3c3652665118736d923a14185fa5) (v := 0x81fcbd1611b09b291c45fcc863554bb5376642e9c1fe430c63997cf8913f5d1879788356a1967485cbe5b635888ad308206120c439cab88539c9e18f2366abb5a5a519c186ba4ed36af7133821af0009758424c05a6aca49afa09a3b2add) rfl (Nat.succ_pos 326) ⟨2, rfl⟩ (Nat.succ_pos 4) rfl rfl
private theorem idem_162 : HasIdemZero 162 := idem_cert_for (A0 := 81) (a0 := 1) (K := 56) (u := 0x1b0d1feb4a81) (v := 0xdd33dd30e97922901b9c7141951b84c59494fffa3c4bc565f07df370d1ce584d4abd73cd02d7f0f79f6daf) rfl (Nat.succ_pos 55) ⟨40, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_164 : HasIdemZero 164 := idem_cert_for (A0 := 41) (a0 := 2) (K := 71) (u := 0x594b586792f3fe22e9408f87569cf933e9) (v := 0x1d2cf1f7667e7763e8d7d9dd2629f5dcfd61321b22435e38a3af8b3acc368d5c67ef6af20fc64569cc7eecafa56956) rfl (Nat.succ_pos 70) ⟨20, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_166 : HasIdemZero 166 := idem_cert_for (A0 := 83) (a0 := 1) (K := 113) (u := 0x2c4b7771289a1ed6a0700a0769b) (v := 0x1ccf7a721a0a5b1238c45747c9b6b5675ae845e7846cf4a721c50e4b7dfece4727919805a59c75367af049753724204f6a96a2b0ccb72cd598ef46093e0031934ff39530027a58dc42d6806f67fab7526713442eb1256faf5cd) rfl (Nat.succ_pos 112) ⟨41, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_168 : HasIdemZero 168 := idem_cert_for (A0 := 21) (a0 := 3) (K := 131) (u := 0x19323e32196f8f3d499bca82f4c28e4a28725c76a21b79d63baee2e84cadabe00c95c56b88ccd1472a6ed45db40710da5) (v := 0x84657afd01e5fcd079d817a3abaf340aeafe46fb871755cc90a8cf3873b22b512a8f61f1708bc777917c37f3d38d38be6045ba5feb06788c32457d3d331e3c2085f7bc23b3d96e) rfl (Nat.succ_pos 130) ⟨10, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_170 : HasIdemZero 170 := idem_cert_for (A0 := 85) (a0 := 1) (K := 54) (u := 0x9209d665899) (v := 0x9d4b1f85062d33d4d9f51e2b8acd0b74f5fadb3cd67e92650bdd471cfc565eb2cc657aff9d7ca3b75a14) rfl (Nat.succ_pos 53) ⟨42, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_172 : HasIdemZero 172 := idem_cert_for (A0 := 43) (a0 := 2) (K := 105) (u := 0x43863a5efb57dabd488ee2c11044767dcf01b8bf6206598c1e3) (v := 0x3916b8b5f9e3f6d43bf6cba71db2c55d5cf4835b3cdc8b17e6d23852cb298c4894bd0750fab22d9d417d57b6a48dc2b5e7cf239f56faef15dce930467fe750e30ea24f8b4f3d5) rfl (Nat.succ_pos 104) ⟨21, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_174 : HasIdemZero 174 := idem_cert_for (A0 := 87) (a0 := 1) (K := 71) (u := 0x7a88fe8733778897) (v := 0x29d15114e9b8f2d2533e4e6b21d3576f719436cc4e4f8c8f4718fd2d1dd84adbe39635b8685d3a65a55590afa946c65bd15e78c8fb993fd9b) rfl (Nat.succ_pos 70) ⟨43, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_176 : HasIdemZero 176 := idem_cert_for (A0 := 11) (a0 := 4) (K := 227) (u := 0xffea5795e5c371b45df43201b192a05484bd147ab9e5fd00cd0873977693f3a9c0144cb489c37af02f270e976e0390123fcd6f65d46178b42c9c2bbd2e673d5a554862058cd07d68fe78a2c0ded15086925bf531083bd612209cbe48d3dea7f6b616f0f88d00000425265f7c9972b7e7b) (v := 0x2723585363de99138e3fbaec7f67c83e9002a22d0a913948196aa44bba779317aa90bb07311a4947e34e4756c3c2871c92ad838988d06f99382f61c79ccddfbc45acc493b0e4c5c50f1873ef586fb86586ec08c1c979883485a284c06807b88fe9e) rfl (Nat.succ_pos 226) ⟨5, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_178 : HasIdemZero 178 := idem_cert_for (A0 := 89) (a0 := 1) (K := 104) (u := 0xb085d3216e7c59262e7e9941) (v := 0x1eb238c3a2893ae2de66131d21f2d37ee2f9e1970b0475da2359bf67b0a05a36578bb4da99ebd8854cc0c3205d69b28af388b4a70bc94b7bf47673b817b9879191de502938aaf0632dae2c626fb05b83288d829) rfl (Nat.succ_pos 103) ⟨44, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_180 : HasIdemZero 180 := idem_cert_for (A0 := 45) (a0 := 2) (K := 95) (u := 0x4f9618de8c3c0aef53934104f51c869f7e70c9fac908ad) (v := 0x41d25ec0396ac82dd3df49af701fbf1681eb791ada45d69db5574c4cd35394bd4c5105faa3f3fd17eda5936a04e81d7d343af6ccc3ce7e64829ab4e837c1a3600) rfl (Nat.succ_pos 94) ⟨22, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_182 : HasIdemZero 182 := idem_cert_for (A0 := 91) (a0 := 1) (K := 353) (u := 0x58329fa8c9a6984f9e1ce5db5c0a5adf3bd7ff6a876be68de353871ddab99c650231dfce6769723ebf6453) (v := 0x68febd9066136eee92ec75422ae309c51c519d562b559cd5b8f5b13c8534c0a959f636780564bb1fab197e6c3d14cff9c31b8296ef5434d5f833225c2631fb2fc4475637a4b129e877d959cabd17355c6c3670c3e3af37dfe03f8cb21d8729b1cafe82b435789d06a0f4308a66723fe9426bc56d1ad7b8cd56040f1ab94e1ae469bacddb0a75944da509c891a7a640f869c042ef426d9f4c4b9e67e1d2383f6c4a8e375dcac5ba970ca5c99f4a445339bada046107d984c5d956e1a22bb133fcb79b4d984797c5086fa8225a1c9df2d6a7b93cf453952fafd2b05ffea795dc65577a7207e4a95c28dce06e7a8d88032ff0f330d9d76e004026fb1244a83979502703cf8e713a359582da10965ce79db5bf779688f79bc31771b9fb47b710) rfl (Nat.succ_pos 352) ⟨45, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_184 : HasIdemZero 184 := idem_cert_for (A0 := 23) (a0 := 3) (K := 12) (u := 0xac3c8a1) (v := 0x3461b5c263c5) rfl (Nat.succ_pos 11) ⟨11, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_186 : HasIdemZero 186 := idem_cert_for (A0 := 93) (a0 := 1) (K := 218) (u := 0x4ebd7cb7862ca2a826bbb6d544bc1c4613c2a9c9b4146693b7e99) (v := 0x391beea7f820105c9ec0b95bc7c24a15cbd0b9dfd4824fa5402aa40ed55ff5643404c917f4c26af741bc5447d6597873ac5717f76f85f600a76645a8a8517d310681d844fcea1c4a10259b2945e9349c47a55718be42ddc67106b0113345bfae5b678fb15114780063bd5f650da59afdb13603a8348933da39ef620ef12cf2d80c766a82bba74ca0a5ee3058f8c250b9395d936a6ee3f158ca1b03bca92a4c65fcf017c39d1ad168afbd6a1a15006c4013d) rfl (Nat.succ_pos 217) ⟨46, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_188 : HasIdemZero 188 := idem_cert_for (A0 := 47) (a0 := 2) (K := 51) (u := 0x494f79e2829bd74cfeeaf86f) (v := 0xb28647356bdaa3d7a6fd145d8259e0c19be5ef4db9953df31b8cb7ccc3ef30357761f) rfl (Nat.succ_pos 50) ⟨23, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_190 : HasIdemZero 190 := idem_cert_for (A0 := 95) (a0 := 1) (K := 8) (u := 0x1) (v := 0x1791c60f6fed) rfl (Nat.succ_pos 7) ⟨47, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_192 : HasIdemZero 192 := idem_cert_for (A0 := 3) (a0 := 6) (K := 28) (u := 0xce4fc8f33edebb3c2bf18786be23d51ebfc479d1) (v := 0x10c496342f) rfl (Nat.succ_pos 27) ⟨1, rfl⟩ (Nat.succ_pos 5) rfl rfl
private theorem idem_194 : HasIdemZero 194 := idem_cert_for (A0 := 97) (a0 := 1) (K := 8) (u := 0x1) (v := 0x1bd81ab557f3) rfl (Nat.succ_pos 7) ⟨48, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_196 : HasIdemZero 196 := idem_cert_for (A0 := 49) (a0 := 2) (K := 149) (u := 0x32b57fa4793239a2f0de0b65d8add1d63ad0c6f88abee5adbfc0d487200821492cf23311) (v := 0x131b1364396d5655954018e1812877c66b86c93a79d1e43ae2e49ba5db90d634b6908351009440ec594a2d719975023b1f01f43540fcfdbfed53aa867c3afbe6d828347581ac02a7827ffd6cdef5b29586848e6ffb1002d895104fd740aeb601a41d02a3bff3d39) rfl (Nat.succ_pos 148) ⟨24, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_198 : HasIdemZero 198 := idem_cert_for (A0 := 99) (a0 := 1) (K := 359) (u := 0x12dbf90a6a5329dfe8ff9b05a2410b8658f587a37b8eb1e68cab929bbd8bd337bb9e5f22718b991d55f79e03) (v := 0x24285ad2c9dffda3ea7ed26393f8fe3409f7fa7db5481059dd72973e1be04a19fe69e96054ff82044dcf44e41bff68b3d8104321358c27a381fe4197e68b37b0ac9bc9767dc3972800a6067888d57146fa8695951d6153a3bee49490ea8f2a8f6b683e1800601aa350336990e35e545c9895614c3eb0470887a93f7a0623ecd6ed03507b996356a383c56b5d910fd127e07efbc458b2c9dc54133e74d4601c2cf43874695fd0f22b184d4a0ea0e65f9f076c32d76f4abd191535788d090815b6a8f2894f69b6d5d7b08a511b7b02cc1a5bc0596728739262f94dca0134db6cb4c8d780c8d5982674f7f632e8e1739f0cf529ef08a21a56ddcdbc8c4a68f17230762d8af2bb0a6fba9a2bb3e933f4be45a838196a26dac403ba26db596910202ba8f28658fb5d55497) rfl (Nat.succ_pos 358) ⟨49, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_200 : HasIdemZero 200 := idem_cert_for (A0 := 25) (a0 := 3) (K := 216) (u := 0x1730e81e25671183a48620db1da81020a2409f8caa34bf078932b5ae6d2635f00520730f191eaf23c98df9badcb22504722511e59f9b8df2af79e87c467c16a4896479725bc414783d1a11a029edd6c1) (v := 0xc32628f03b0952260c857b0ff4826b3b9c244b411870402ac056cf21077ed7e597252ab60faa8afa2ac770acdc11e5709229d2b8acb9c7b70370338c10d3d95e708649b2c7a652d1bf21451e10e33102b70c859b7111e41257d5d8da397cee07c1582c33c0d36e76d07de6a8ebd89e4234ed9d7477705a464ef7ca07) rfl (Nat.succ_pos 215) ⟨12, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_202 : HasIdemZero 202 := idem_cert_for (A0 := 101) (a0 := 1) (K := 14) (u := 0x19) (v := 0xe8226c8a86a30a0cfeb41) rfl (Nat.succ_pos 13) ⟨50, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_204 : HasIdemZero 204 := idem_cert_for (A0 := 51) (a0 := 2) (K := 78) (u := 0x5088089b3e9b5ac97ba486e568113d84976e9) (v := 0x1b7c90ef00622fe3f478bf338e10976042c149e78c5da4e63966ac3aa30059423fdce7c472481230fa9bdf71007dfc8d34669e6a793a3) rfl (Nat.succ_pos 77) ⟨25, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_206 : HasIdemZero 206 := idem_cert_for (A0 := 103) (a0 := 1) (K := 127) (u := 0x708879cd819a1737a03de4d14bdc67) (v := 0x1ffeb58fe7f8c6d56e200cdfa0e58c9a2ec7b7d8b7689ee5756d541566d945282ccf1aa19ade8d3a7fa719823868b5a2398f5ef3bdf5fc232d301e04a371253e00f7b85433adbe6efbb876d998ce3f8e084ffdb1f27c6df847446ccc6259c4acd12df976cd6233ab2b9) rfl (Nat.succ_pos 126) ⟨51, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_208 : HasIdemZero 208 := idem_cert_for (A0 := 13) (a0 := 4) (K := 36) (u := 0xa8950c2a1dec96661eeb66136670aae0f1) (v := 0x18792c086f634ddacb19bd262ad13e8e) rfl (Nat.succ_pos 35) ⟨6, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_210 : HasIdemZero 210 := idem_cert_for (A0 := 105) (a0 := 1) (K := 467) (u := 0x9319cc10bf32516c2f098c51e14273148af95e6212b5d2af85be4141a267151e2705cdd4e65028a389a65a518e173b90f8a41b10357943b21c9) (v := 0xd7c3ddccde9d96d1b88a32c7f2fd3a025b7517c69275b0745fb42a563274ba3175fb6a7c4e0d66b7566e74876baf14b01a7ee9df04a0061ed3a8915fea20187f4df70a0b7c45e7007f8033d7eba82b2e01eebbc3b588cfe3fd19e7435fbffbc3ea5a560f52a3a815f822aafaeb88b17157606a720678b1cc31d96e814c79984f492d8e30551d1efb5310e786c48a7b20a846b68173930bb6a75fe9d389d71d0bc68763fd218fde39937089b2b2fd2a9d0c522b2e4534ee515f2e33c68ef4eb2c7d0d1e43b355eff28c4467688c9bd9c214d26f4b4628ab70ed4d84d54f7253a44da57651144670df614d35870a9853ea22616dc2f34b2773256cdd131c6ef6d3209d4f3937c47209449cec5cfc321a3fbbf285cba87dd5f93720429a0913a354560f301f124e16a350888d063f6072868bd440cf72cceecf66735a686bb99fc33bd5207b777b7c2c84ba4df24df9145bf9debdf0cc289d786b1cc44e96eeff367510bcb8dfca17d7ac3fcf86ed532368c2c6bb7b6096cf8e1207aef9b26e3bbf8a20594d670ced) rfl (Nat.succ_pos 466) ⟨52, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_212 : HasIdemZero 212 := idem_cert_for (A0 := 53) (a0 := 2) (K := 182) (u := 0xbe766bb54b1c7a7f4392c000c6f409e3a1d85cf59102bd1437345ab22ad6a1b036f74fbd9732e5aae4d35ec59) (v := 0x427b54224062395130ec0d23ea9fbc246292821f931f8e6ff470f7951184d757a00c015b8f406f6334f71db47f46eb77bcddb0c575c347aa02ca9232f541723ee02f9dbfa57a27d1a54e6d45aead9edae318a8397d7d6dbb6757c0324daf32db77218e12d9f7853799e35710a527e7070375ba0a24250c97cb978d67c0998d7d9a9) rfl (Nat.succ_pos 181) ⟨26, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_214 : HasIdemZero 214 := idem_cert_for (A0 := 107) (a0 := 1) (K := 189) (u := 0x5083b8fb0cfb8cff55c392c477f0b96f8f90b53d4b653) (v := 0xb11a2649a88fda2b12b1821be6348e3cfee07bf1749985afb6282659fb9479d9171cfbb00e2c0feeb330e8ddf4a788ae47089395708851d2901c701fe82f68fc93acf80d71f09600a26c56f0ebeb92e2e8d2b06c59d12e582bb40bcd1aede08c966ce2bd6cfa433fe194a6018103386d82a1977073edcba8ac11c07d6c9595a7dfdf9c33064967d269d1aea2c38f7640726cf108ea7a7a30741f442a8d33) rfl (Nat.succ_pos 188) ⟨53, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_216 : HasIdemZero 216 := idem_cert_for (A0 := 27) (a0 := 3) (K := 61) (u := 0x5e7a4da8801d618e9dae99a1cc75da1a7e17166987e3) (v := 0x30d776f444b23cc312ff3729c86342ee95b05e451f5c95700f6c3047319611a3289f1e3) rfl (Nat.succ_pos 60) ⟨13, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_218 : HasIdemZero 218 := idem_cert_for (A0 := 109) (a0 := 1) (K := 200) (u := 0x802d8984b7a3862dc7f34252f178d5c561b7addc6d8039e1) (v := 0x18e9e9726c61f595872efedf5b40fc78b3fe21c696155279a27440d427b731ce991afc1cd54d94fd9b2d482836f438ab2b382e4fc48d9aed398f588e04f0e12198598219ce9396b50757c4e68dd86bd52e9bcb9d2579a2e2912f41b7d5a9c94886309b93f50c7d312ff5cdd428d9a2c5be66add3cffb10d56df47a96ae6ed09345bc52756ab4e485ab7146755afb89dc582a6f2a372cd8677041019b3427531c059cd71cc10497f8c) rfl (Nat.succ_pos 199) ⟨54, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_220 : HasIdemZero 220 := idem_cert_for (A0 := 55) (a0 := 2) (K := 407) (u := 0x812d935f044525346689e78d03274e1718155c6e1f174e7db5319d7cfdb487d0491a8c081b16da38a6d270a3f4782d2998e2474e3333886dc2db73c1a21bc905e177cd14fe9f3cb1f415d431efb9f6a1c7b1f18baea1bf3ce22a7515a6f7ffdb6079f79f7) (v := 0x41311ee0cb6e61b818ffdddb69f0f831840b0445c64b3c2d40f26bb7a30f81c04bf1e47bd2bacf9b78f38eb47ac47faa4519b4b8528b355b2682f87ef09b9d936841c9071b1aeee790f400978ea8c88637ec7069857672972b9916324cad2b752b62e6ecc413ce9afe7bde76ee0f8c9fbc6c7b7a5ff5a58b41fa046b827bb4b7c93ccd69acb135b8c912a1d097a96ea4351892488a96b86a0c8b39a4874741e04cf29214073e54d1a58f95401540f3fb19485d38756a132c9316ba34141e9b6877d59464b8cea190ea587e468110e37df3bb1c8acc8cdb60941f3ebab0bd7e32b542786478ed8355238712e52b9f173c2b776fb73870977447957969e3843ca34deae5c6bcb5be7b073da376be66ecefff3709c97190ccd63d06d988958b6812f7a21046a1) rfl (Nat.succ_pos 406) ⟨27, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_222 : HasIdemZero 222 := idem_cert_for (A0 := 111) (a0 := 1) (K := 167) (u := 0x7b6d0418141ab88033906597dbabd1fc2f10eaef) (v := 0x62042ee2923e494691d13f96f58fecc354178deb111571d6e5012052cd5cbd1d0fdafd98fb4d050707741ec9d85a9996f042e94364046ccd69176f0ff7b734220f3835854283d8de1240ad47396a1caf8fb235609c58b208e725f16187acc629c9d8b79a17b986caabf6827d6dc5d02302dee75431fd91ae2333c1263019e8693476c64c519d0182560896f70e) rfl (Nat.succ_pos 166) ⟨55, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_224 : HasIdemZero 224 := idem_cert_for (A0 := 7) (a0 := 5) (K := 131) (u := 0x2a1faa333a885e12ee837f3894b9a994fb7ff466727e8fae15d88f8144c1afe9413be8eb43a6af31fb538c28f69aa163f42cb8a3a5c75299a6611208dab6658f9a45f183cc72e5ee63c1ee678fd5678667) (v := 0x478253b372912502057bb3949f0bc58e8a04ff5461f92dc116e7633933588c17ff33e6edb5cdbbefadba3a60f8) rfl (Nat.succ_pos 130) ⟨3, rfl⟩ (Nat.succ_pos 4) rfl rfl
private theorem idem_226 : HasIdemZero 226 := idem_cert_for (A0 := 113) (a0 := 1) (K := 16) (u := 0x101) (v := 0x22fb1041e0112016c148745397) rfl (Nat.succ_pos 15) ⟨56, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_228 : HasIdemZero 228 := idem_cert_for (A0 := 57) (a0 := 2) (K := 173) (u := 0x268f9d7960fefe78a47166ffd0e52849e215ad3ff362c6e26a1f64355859340b98bd3cd1b267408deaee9) (v := 0x14856d139f38c15e69a3fa3f92294762c885b458f80e663f17fbf0b58b7ec9a5a0af244ff2de83d65efd32571d446ebafc5bab5a94323d8a0b267fea8a9c457dce4a13c17ce0c1026cc54a93915ae60fb4acaf9e36c6034402864e5dae503744d11258e54aa06e92b2114768d3993b4ab40be92e3796521e599b076677f) rfl (Nat.succ_pos 172) ⟨28, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_230 : HasIdemZero 230 := idem_cert_for (A0 := 115) (a0 := 1) (K := 233) (u := 0x126c77a22a0cd6cb6bea2a6da1b3770cefa66d49f0219119ea7063edb) (v := 0x49a72c7bcd134f88d12c4ba193f4c1ea6eacb682e16fe35d092fde9dab0d9b2ba956cd143d18ab0f5b87db5c800087b094b11ad4252781b3bea17fabecbc58e78bf11c750093cfad04d4e9c6754094b18c1bd55a9b4c37cde4803913e569da3baf9038899ae046b7c1e7baadad32ddd829dc2ca7588216ae894a3e460077de95fba4182a012d49541f9b96b844dea694df67274561b571ca8fe3718927f7946edd17213e4a0a43b882e8b15e8fae3f4e372905528a315574736c22ca87be9c1c918e924adee01) rfl (Nat.succ_pos 232) ⟨57, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_232 : HasIdemZero 232 := idem_cert_for (A0 := 29) (a0 := 3) (K := 53) (u := 0x2f7007d51cf75941d311b0269e97b8e7288765) (v := 0x1075ef708bd89d095dee76be7e3e3d80ec7a03fe734b0539bc96f03a93dd3b7) rfl (Nat.succ_pos 52) ⟨14, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_234 : HasIdemZero 234 := idem_cert_for (A0 := 117) (a0 := 1) (K := 123) (u := 0x39369890b3d47f2bb8d7063cf9765) (v := 0xedb91d1df5ea53a428f659204fbdefeb14e89f3eb9daf5c26f9ae59957405f5173f58ed40e462f611c507dfbc0bf444a81468f97dc35d81b15b01c7011b79ff18143ecfd94d46fe3cfd39748ac52e036ba8a11d85835ac13d2a69ef82b49cac7a430c8b0fa46a13ec) rfl (Nat.succ_pos 122) ⟨58, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_236 : HasIdemZero 236 := idem_cert_for (A0 := 59) (a0 := 2) (K := 592) (u := 0xf9a4107a97297563f86f6631fdcbd0c337eb1f7c3a900dcf956b8910068f7097bb3b70926c7ebf5ea62b2586e953b75176014bdd5050460b4169291e4b5cd614b66fabc3900e592ec2bdd8db827345b878b927e9f3881cc96ebba37b4ed7b8580f6b337cb99ac43d7a4a1e40103d87cf65fe91316ca4b5cfc072c572ab6763475db9bdead1762a59daeae8edf2bbebe0afcd41) (v := 0x59c8d9732f69bddd4077a8a2147639b3b0529da55bc88c47788e470723846966f4b1b42d8aad12e1f0a3639b0dd9c0487072879cdd020b5c1ef6b8c5413998979804e3ee8c088e078e57cef8f5e3abd360afc0efe2e700f56f5370887be6ba288ef3d7f6022c792526a919e9a67e8707c75f0004882e98e450b195aa525eb97ca0aea499b0f5af4aac9414d31ac89ed9c108712b0ef8f8dc3297bec4f9a68c8637779d1d1c0cb4c01f9485ac26b58ddadd5a2b0a20028da62e3e59e3e1d2e70bb61c0e63da83536fc65d4fd1524c58e33a635679179b8dfd9d124b5e1878fd05adecf898c5dc164c3f68307f746d2118900fdd11df2c3248d96664f5dcb1c55084888c52fd9ca984eaeed9079719546bb94b01391fd83e67b70bd086eec2495f60ec05d5388408d33448cfaf278f2c96f0d6f9bce56b9b984c02afac02f46ed04fac29511eac87a3463f6aad0e3f14fdeb4614a096df7d22a1a8cfbc9040282672ac907253a736dcd3b6e4db020010d99de119c1ca52119ba29e6f6ecaf40c455b6a958a5bccbdfb494386cfd35bce691e7b8b5178fff924c20d872d0f15cce7776de31cacc9411f12137522ef58742c2a752) rfl (Nat.succ_pos 591) ⟨29, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_238 : HasIdemZero 238 := idem_cert_for (A0 := 119) (a0 := 1) (K := 126) (u := 0x29016ae09d7c838159a568cd794351) (v := 0x1134918f34147e7573299365765fa15fd6ad0f5a68de45982c436f929ff2d43c7659d3af001ecfab60be9fb214dd5b04fc6945525d4e58b96a795a2aa078fb77f9c5821bea7e704098b8dcfe45fd0a00a993ca8aef96938e3c34d1b1291768201d04ed864de20ec78a345773) rfl (Nat.succ_pos 125) ⟨59, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_240 : HasIdemZero 240 := idem_cert_for (A0 := 15) (a0 := 4) (K := 211) (u := 0x5c58668153e9dd69fa6c86a298e2a5d96d889346c109d80b19d8a0b74b076188bb3d9b592c71efe47c586d140a4784f1575443c441daba75dfc796e902aaa6e1b6f641294a5896f4daea2465462d0e7bef4a1b8540d92441aceda1cdbc4a8cdc6a6cfabbb0ba474cf) (v := 0x760503c2786d8e17d7a743dd7f42e22afd21e858fd1b564d1b5436847dc33333f413a0882603da3fd666a7091742fb244fed62df8d5fbf2996a5d3e444fe9d5c1665e5e5503080dcb02beed5bcebfc821cff40ecbe9e9d39a25c9dd62b9ed847c72b06fa3c3b) rfl (Nat.succ_pos 210) ⟨7, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_242 : HasIdemZero 242 := idem_cert_for (A0 := 121) (a0 := 1) (K := 18) (u := 0x251) (v := 0xd77b81dd2fb178329e104d9c5b2ba) rfl (Nat.succ_pos 17) ⟨60, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_244 : HasIdemZero 244 := idem_cert_for (A0 := 61) (a0 := 2) (K := 65) (u := 0x3280682cc8b9aba130620df68638615) (v := 0x23a8a33513590f6b96d40aaa632bea40fd56cb4be305132052875d7f9f9f9a29d11756f19a9beaee672e20375f03cf4) rfl (Nat.succ_pos 64) ⟨30, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_246 : HasIdemZero 246 := idem_cert_for (A0 := 123) (a0 := 1) (K := 322) (u := 0x1ff7f5858c381e86c6760264563d56bc71d4a4a11fc3c00a4e8b21e6939d0463d6aa3c3b8a33e29) (v := 0x59c697b53b05398cfdc175d415ae0b937cef24e46bf959ab4eb0fe4e698252255086141f76d7f02e8a68792038bebcf49f0ca3164a4f81d5afe560eae350045e565f3521f36f0568a1da9f060af5dde3ebad13c5f257b7effea0ff17c932c7542c35c4bfba584a3d7c2185b11544b0c26b3280f6327270ae68a294ee39d8fcfba6221cf6db90c728ad02d72cc517425d265b9377f6178f8498a00c50d53c9de921f3fe5c8b27fea75f21017b47e093e2c783eda78170c2abbb1edfe83062249a3b226098aa4b7b7167f21e29898e81a932134b896f0ed70b767690699d5ad25887780039ead9c1e0cfc09ae42b9d07960231a29050187b7fac4023cba73666995f260d3f9a7034c912de2582b94059526d38f7963257a) rfl (Nat.succ_pos 321) ⟨61, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_248 : HasIdemZero 248 := idem_cert_for (A0 := 31) (a0 := 3) (K := 521) (u := 0x315d9c67a3459d6967c2f3aa0f79a1b7766df2abe7494535df80bb540a5ef326dcda795d6ca8860b56424e3c689768adba1ab731e16231c3cc444280958809d3434f73ffbc6e12f7375da65f6a1f56e79d7648975eaa61baac917347d2b6ae3c35909ba7b788e8a4b2b068221ed40967211e695169e1797b1dc63ca84a326ccf9069e03f0dbe38e1804239af5d0dd9badb050008e3ceb6e2ade9d8a88af42ad53f9506bc5bdfd73519cf7d4d693b676db29ce880bc64f26a565017aa13e7b55f08adf) (v := 0xd9064316152487166f01d6b6e69584c33861698319678450e61176b173eaad89ca3b4b00b5be66057ae9349bbc44ff2228f1dad20e56c58786a6f3d8d70c3aee10aa9ff6bd14ce4d3ca7a809bfd2a28ab76727867705e4e6f225307c45aa18b8dd0c7295b90e91c51b14f2b103fade865877f52932fb1236108b35b4c0aad5300c610c0a84f21f299f75c0a5771ed3f3bfd784385c3b170a9d0e1ed88a92bcbfa8d5749b6025d0d57f988e35490e20599e9f1d16b9ccc08c767f31eb1094ab896b39b2bdfd8bf9ad888bf8d58e85cf182500f7dc3d491c4940c412d797eea872191369f2d9d591bbc2bca05bf8a1d560c2b2808cb18a741259850a259cb84393cf302e0939d4c31599f8714aa44d544470c85636dc65980c97b00050896ebc89da1555b232696e3ea7f8c7a3f6c1510826d72b95d40ed3ec0345b5681487bab7cd2) rfl (Nat.succ_pos 520) ⟨15, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_250 : HasIdemZero 250 := idem_cert_for (A0 := 125) (a0 := 1) (K := 175) (u := 0x1e57a8c06f152dd5f9fe463d55c2257d58400827bd) (v := 0x1e99e504ab31629a3aef2e4383881f7688a951afd34b4d60bf47ac1040deafbdc2758455cbee7c30fbf8eaac3b7c247b1a26755de030aa5f2c2e27611ff489acbfda9d92781202886d1f4ed9fa95e895aa0ef36735e61f01fb2868e60904c3dd9010e8d4dfa01adee789d2295a61793cf2efe101e57669059a77f7a2e33d41c6f81ad743d09a1b4b1048c93d7780f5142a4a21e01415c10) rfl (Nat.succ_pos 174) ⟨62, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_252 : HasIdemZero 252 := idem_cert_for (A0 := 63) (a0 := 2) (K := 4) (u := 0x1) (v := 0xf05f) rfl (Nat.succ_pos 3) ⟨31, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_254 : HasIdemZero 254 := idem_cert_for (A0 := 127) (a0 := 1) (K := 8) (u := 0x1) (v := 0xf06e445906fc) rfl (Nat.succ_pos 7) ⟨63, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_258 : HasIdemZero 258 := idem_cert_for (A0 := 129) (a0 := 1) (K := 188) (u := 0xd94d7d12ddd3a1eda01b6f9290528bd0acce1b9d92201) (v := 0x3aa8c354f7893a3e2922cd563815996ff6f63b8df3868c11ceb8f9f5912a2dcc10a796778893f89da60dee9d9b607c2b59378f8c00f97ef2758b33ebe6bef043b05a9e969e0adefdcbb8643d15a3f2394880014f1b679153eafe9328925a5fba474c16057e6bdb600ca8e1702d88950fbd035d1d2676721f64f4316ea0cb1ff5f4baee80fc0d55014140d27665ed689888c3f3b800676d7c7fcfffb8733e692dfd91444b) rfl (Nat.succ_pos 187) ⟨64, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_260 : HasIdemZero 260 := idem_cert_for (A0 := 65) (a0 := 2) (K := 19) (u := 0x3e43db41) (v := 0x53983ddaac52979fe0cd3bc9252) rfl (Nat.succ_pos 18) ⟨32, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_262 : HasIdemZero 262 := idem_cert_for (A0 := 131) (a0 := 1) (K := 363) (u := 0x100727d23e66feab762e29c1f5e0dd5bd1e3530b4d6a3c050627ad34b8fda479bc16a9cddac4729e54d8d9b33) (v := 0x4647ff2fc6efbe9ec4b017dc12a420a1498d916c9625698069069c38ffb7d3cda39586bd7f03a3ab30e208f0b375eba9d9375b7ceaad49a228084c6554368be101cb4cc30b930adfec208dfdaafa12d5128779332e2f2cee3d532733952762f4eded6578f2189cc1a78d0d08b64faee40b3025a1e271852a4279e4197e5d18c491120d3ac4186facc5746690f694713a7c71dca0f8e0ed328c023c7b16d58c4cc42011e1fa153c261539d9e1e54ae314bd0c0c29e3d3cb296f67dbbd5f7bf5d9b6d783358f7f69e178e43da95f0e8fdcb8c6d5ba556332197f36c3133b8eda4be316ba6d3931f4c78e4e5d64c300c39dceb3af5a17a53e9033337a1ee2b4beccc39ef8ea6aa6cd3bc4ec3236aaa75964fd16acf1b74f828124e1d0c1b68fb31e032d767b760b047b361cd11baf240c946be7c46fbe8a64add85e5c361727) rfl (Nat.succ_pos 362) ⟨65, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_264 : HasIdemZero 264 := idem_cert_for (A0 := 33) (a0 := 3) (K := 49) (u := 0x2a36f8c3b4a4722f5fbe0fe561dc5b69de1) (v := 0x2fab52ef2fdaf61a83c0bab9e26e7eb6ebab4a29ef5ffc86f128c4832485) rfl (Nat.succ_pos 48) ⟨16, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_266 : HasIdemZero 266 := idem_cert_for (A0 := 133) (a0 := 1) (K := 104) (u := 0xef4e9704789d8c9e350fcba1) (v := 0x324947995b265fde023526b9d84ec5dbf61b27c59f7be1dbaeeb1ae37fbb67a2c562c8a4b12bb93d3c9051d7d8d963445540af14de2232948be731f76c4893ca02bba4a92ba9fe18ec7c328314abff3747c3a38040749db560a643) rfl (Nat.succ_pos 103) ⟨66, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_268 : HasIdemZero 268 := idem_cert_for (A0 := 67) (a0 := 2) (K := 392) (u := 0xe86a90b8b8ecd603201f23f193a7abf9e2d43e736c1b93d8f76d82d7478d7842ee7d0ee15bcf04722b278884b57b7edd692bb42f54c339c6d8ea5d230a70ff2fee95f7041901dc2a8626c26484deaf4797be68e84d5a9187d6226cf78ea97fe661) (v := 0x3679ac3e69424c2684ca80ee6f2b00896b124c7515c67405c8f0c59d642022cec6fcdfbba4a1e856dc0f58cfa7b36e5149961ccfed2a0d3d95d1efd460a084f8928e00294d6f64b5d729d4a5aa50a098055116aa19b44a3a5517f2243b234162a522f5d96ad9770ebd63419abe10826c402f7a8b37c39ac3eb299bd2291125dc516c88919057c25f363b5bf80e965d4db1d00b8b99e90f3bda4c658db0a15cffbae46436c55aa0a5dda995fba68c6b0a44e3c3d737ade44bc76d780d41c92bb2662ce4ec0364e16927e61b2fc7129ac4ba1e51798b0543fc7408e0c8ef18a9b5048e27731c22a87a34e41e528fb50d350f7a8d3ce99aa6f00cbbd94ddbe7d66c006f505b088f3fbaf865caa94b14cb3b88d498df434c1913bd9e2af646965f254e9ae7cef53c63747) rfl (Nat.succ_pos 391) ⟨33, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_270 : HasIdemZero 270 := idem_cert_for (A0 := 135) (a0 := 1) (K := 320) (u := 0x8e50a4b8770e73ef1d7fcc7330b4d6022e9f5a718754eb81e67087fadfa06d3c51ac22cf885201) (v := 0xd4e2bc0f0c000f0f90200e733aa87c09a7ee649c37d3883dfca4dcb2d562d7e806699a76cd3c22addde1e47276f254f7d787e27063bd5ea9315e945f9d8501bbd5c4441238c179a22638519363cadb97c2ccb7dc38e8011596c0e510764c1a2a0482b251082d02100c2f4cfb29b7dfedcde5b42de37be86b4a15986b4b676b8291d64571d5c5a7ae5e86999a4e84760ea3644aaf2629bc583d34f004a58e8bb725f21685f3faadaa8558a1aeb0d46955f4a4c0139f370a25ebe010ddfd472fc9f9dd83be4ed53de5c5a3212b0c3b1eeec0a2e9341542421e3bd424d8f12c8ca5c1509a58197edd49dff770d40bf05308676744ce86c1fc5f9b377db12402375806e72d1f6ad3905c98d4a08bec09dbf19fef7376756dc199b42f) rfl (Nat.succ_pos 319) ⟨67, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_272 : HasIdemZero 272 := idem_cert_for (A0 := 17) (a0 := 4) (K := 170) (u := 0x3445cc8e64d45274085c68c02a915ae788102984227fcbf362038c3ed7ff8e6f888385c874e642b0aef537401ecfacf0c651d664a8d945d131c2b5722cd93cb6129e7901f9b78000b2cf8953adc05f5e5a87fc61) (v := 0x17dcc67efa4182532a0da8f16b97a0847ac8dc6b3f071d0f4f8d1115c55e71b30de180eb732aece4bde8fc7cc0a13161b378ca12b05f4f3963de361e16ddd974b12ea38baa5c93bda90bb23b4dcac06186ac793cad7e) rfl (Nat.succ_pos 169) ⟨8, rfl⟩ (Nat.succ_pos 3) rfl rfl
private theorem idem_274 : HasIdemZero 274 := idem_cert_for (A0 := 137) (a0 := 1) (K := 72) (u := 0x911eb4107e6fbac1) (v := 0x4b8d7f5c4edbd60dea37ef257d22d4dea63ccec79ca66fd1697a9a087e7e46bb4474963e47185e7aaa6fa2128f76fd439187402394ffbbb40dd597b7f18308) rfl (Nat.succ_pos 71) ⟨68, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_276 : HasIdemZero 276 := idem_cert_for (A0 := 69) (a0 := 2) (K := 207) (u := 0x1069d898be40a2cfe0621f6bad4de46a5265a21da8efe03f33bf2f3ce0490beaa73433eb16c160f1bd539ea96006dc4f1d2c85) (v := 0x5a987da967c6512e2c04b1d994d7c03feb1a698b4e2b58d747b7d996455720407c1b00476cf169e497c3552dafd829a605c4a5794254e8a9330687ea08918000fc2526ff81e4dd94e9ac65f4edb5e892c90e40050b58c073ae7a1c5b97b540b74d432ce45007639870ff5dcf3abbb0be396452230d0beeaba0f0f8c97cd907ea85735822563cb5cdad28b2bc0897b6c4a00b9cbdd8dd235b2e12ed0f18) rfl (Nat.succ_pos 206) ⟨34, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_278 : HasIdemZero 278 := idem_cert_for (A0 := 139) (a0 := 1) (K := 297) (u := 0x82d85ef0ccb12e6987df67dd1f35e7a79b2c2e47cdf104898be309c59a0e38c5ece7ac83) (v := 0x147ec6ed72e9a15b09a98e8c2a123a50a42e57e24f69400a59f0bf78a18553f9c6be4e92cb1d7e1e07d58d2fb707aac4734dd63efc448b34b0219defba62760eca041777b7da5aaddd2d2c30227f333cbfb838663ce6e57dfd2856c85da7fc0ce4b6a39d4829c7d15d7224331fd6218c7e6d62a6f7128ccdbc945869be7db6fe1de7a7947c4af663f0b3a7f611f890a90a137235e7b23b2d342fd5fb0241c6612c239843e3b37e0c13da4bcfa5c377422ae62a20447732c734245af444d0f02150eb2a71df9f0d11a00d39695bfb7605cd9d7a535eea73ad7414c30e03c4518671ae81dd1068f979db9e3cf5fd0d27281b8bddafada5c05738c7c66acd04533ddc5bfe4bda7c0d8) rfl (Nat.succ_pos 296) ⟨69, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_280 : HasIdemZero 280 := idem_cert_for (A0 := 35) (a0 := 3) (K := 801) (u := 0x3bd537133b878d0c8772588b1b49965e6ae805cc7cea2c7559b0a57809212ad7dca90405c5821401d14197e7f989a79b4d0bb513415e7b174292c4471514684bc69cc0480b0ac85524aee44dba89ed4a0369a5c79881bd0b21fedd0160199a6eb0b65d6b04eef7a41e8048597fc0e6b4c927fe5c6584be63b49fc65f35453d03a65b0f8d32d4708f0aeea0bd97c364c6811c7d960ec43a8e73976581bbb11c99fc6a5586049add2a4c1e331db3d92042ae20acc53751f5fc11e16969c9e873d57ae5bef1e536647a9daf57385672a33ec4c18099a79e4500f1e48fa9c05bdabcbbeb2a2673f762386886dce4d75a17d4b024cb6c9912c2422917ec554b0bf42ded6a5491aed67b050a64a58378ef5e1dd19114f40762f0581e833fb4b75074bd594d7f6aca4583a71cc880b) (v := 0xafe4e147457ea0a93e0b7aaca708931fa43bac27ba22cccdeb02e808d31390b70b794b9a4a53ca65a4324545117499a6447d8eb65a3b1fd1b7a6d36595a81b4dfa5f87f9ee2d467cf21f92d2042963e463b99c9924f9136726599913c72f5e9d14f31fce8e92a90403f147bceabbe9e1678c217f69cf58ead456d121bf9e90ae543bb71a6b43b87c6349539af8ba8624a66613fd58d5c9c68d83170ba0af44f88e83ae74537d0a9a27a955f8de2b6f126c89bc99021740338f81d58f8f1360a045dee318fea2f53575b13509e9309b37702301df5fdafa019f3d5ad7e6353b0913f23866dc19e0887e280ef8f442a1dc025e3aae2a14802a7231e737daf520dcbdb2a6358135afefd476a9c6709c28c1701f06f43221a7b4bd893b4a487beff2fa6d776d13930b50275e69a0753924e2fb8d69fadd666a4fa156b08f9bb8d89ec08385ef99653af22f2be5a1a094adf92e29e32195d55291486dcd54cb5ffb634d9a16f0f1df2bc31b11a713de1c839066b1e99a4f725ce06863e1201c714c690f20bff484d517ab6737517a5181709823e21088d2baa5b8e9085ee22220dcae74625bac35ab27806b656cd4de2aea7821974bea2197c1a4bf54dc9773649a0d5cd9ad7321da1bf17425f4d64e8445df829d0f8aa70f6fa17501203f00d0b2966d7475745a82ea2ab13d62083b8a16073a0dee3ab702982956fe7a24049661d09) rfl (Nat.succ_pos 800) ⟨17, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_282 : HasIdemZero 282 := idem_cert_for (A0 := 141) (a0 := 1) (K := 115) (u := 0x410f751f27d27f907d1828faa7d) (v := 0x10d1f0efae0ae6f240bc4546778bf466b28d6b83e76d275fee4f54b3707a32bba68856ee7ddaf30911fe08bfaff7f4f30b96aa0ad4f8885679a7178f478783efd31a7afa0c11c5aa2f4a5acbd43d8d5f1a4a3e292050fd93d52b6970c98c71330879887ce21f) rfl (Nat.succ_pos 114) ⟨70, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_284 : HasIdemZero 284 := idem_cert_for (A0 := 71) (a0 := 2) (K := 277) (u := 0xc09ff8402bf417faade3d69cf028bfb42b8e3f1b4eb55ac5503e5a22981b769cc29a2e2c2e4c529e2c51e4110e633a5853ee6b9260fe7ead97e4cabe6db61935a9b58657) (v := 0x2194e8c55a86534357ec82d59d397b6100f755362bb370f96edca2e29f9e864d7404c7917cb4bf74bb877fd8b88ac543d0d024e156ce3414afba98f9de4e69a1aaa0821ad97b67424c187e7c85e0ef1841270ecdc81c00cf5e9c906d3249926c08f381fdfa9092bff844a78f2c6313bcb2b886d28c9373841af9a58a38f6e6955d159f132a8477fb9ba437cc99e5f7b10dade37ef97bd2eb36eaec61416c9a4dfa2947c29aa58ac8b4a4e4d8d2971ddbf7f5c3dafc90771452fe2bff0062a2d28eb570fb13d9d5d90330fcec9f22439d91083086) rfl (Nat.succ_pos 276) ⟨35, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_286 : HasIdemZero 286 := idem_cert_for (A0 := 143) (a0 := 1) (K := 75) (u := 0x28c3e1b24f29033cf) (v := 0xa1f93fa72cf3b83f6d0143c2ca63376683a4b370fa2eed1e54f9bc0cb77c257f0643a1db47c69f6c49cc3a40c1e33f24b1f47363592f6adf235728d34f79978fdd38) rfl (Nat.succ_pos 74) ⟨71, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_288 : HasIdemZero 288 := idem_cert_for (A0 := 9) (a0 := 5) (K := 1162) (u := 0x315eebd02cc6f6c4e9d130d101e05560338305839ff152d2bda04471c1b7ea716083ae0712ac47af34237f8ea660e124a3578d7bf648a9b5045d322d06499050595b98000f8e6bb0b224adfad3171f9f9612870ed083a52ebefa58beecf0b5c778e86ef38c4be73c84367dd50fa4a8be5027f64432d21c1d737e4ab3a97b5bc27c31b5f99dc883136995035ee7f1a8fe258e9129d6a0f8e0667d6e29498b1b98ec93840d977d567491ed3e62ebc688d6eb839fd98357aa1d151b7c4c6c9071afba0079425c1d2e058b794a57ab59bb82d4365e316fd37acd5a1ebfdb3c72cf4cfbc81f9dea313e7e06941dab79211dcf7bfe650f5d2e32bbeaced7c9d363f12a36653f4294644ee7fec9a32f05e59d7f8dc62e73a9c4fd4fff945655d618e5935b5d35e517f7e8c0347eea09ab23f53f22e5908fecb64bc68e1fb77bde36eaa9a558d07c2badf9382609ba92a526afde7639076757e0c85fc96007910e89c29725cd9681c9a5009adedf702af8f5325ea5006bf7948447f929cd0d7137c1cee3a1ba340e1b39a588a828e164597b25145b4244fd6aa287c4731794ecb434de901036db70a2cfd188a7e0c9af4b30bb4e1a85090c29622c9d78f4664e32dba88bfe6d9c9ec54e10af8cbe7d7cc7da4d748dddaa51312be46cdad547cb5184aaff272d85f99232e4a586bbd447b703700d74631a1aca4f81cd18d5ca67a22d7c7c1cca7c9408f954db2fb4c833f45a5020d523dfb17fc04a945a311c2b380530d9a7224ba5a2b654b4d35637f32fe7d7b2ecb7cee0284b19b06eeb080b5d7578dd28eab64f9497723c946f14648318ecb5bddbcf23a7d5cf1259daa66eff31b7ebc2136e5b52c3dfcd3ad0f6b1766e63071ba6ac98b7b9e324f9676c7e2ebce3d6ddf8a1d2a8c375177a770ceca40c1c63de1f56ff1f2f0c58e5bde1492e9e0bf6ddec48c82bf3af97493c71608992b37a4e306ee516348022f095872f56800b8da974bea98bd63b4537e2fbd0fc791230c52aa68b171) (v := 0x8726df309676f4ec65db5ddf430744f3681473eb0c89115a59492964aa00fa71d39a8ef58197390f074f77869a6e3db57d78f95f164d4912b74ff998ad77bbdd10bb01b5ec0198774a38ceeb91167070c1b0929bbeb168b19004a9a11ad78c4565df647c1a38951d6957d124e20b0d4c5db93c1fe6127f873c45989d0d116849c8a95400f913961b24adbed69bb117bde589a72f0d53a07ea007add95176e2fd7b823587abad982778d1182ed19526bfb28a2d769923358936be92d0392158a10a092abdffa1c5fc86e2d40ed7c94de7ba796f5ba2d191068ec7dc56c574ec37e721057264af801a6751bfecc1b79e87819a6865a6263fd79c43664fa46d2c6e38b35cf1f748ba6d1ffdee77b76eecd7d2f6f440400f3ab7c9a30c2841a28a711dc9f95e09cf39494312bb93859448cfbb32905e1eedf9c0f420e99f6eca3b677a03ed227e27b800f3791a7c21491651d40b24ccd45eb765a95745f83b3e72f949e0d7b94674fa140d8ff867f44bafe4136787bb72aee76429d2e2b0aad051690e78439f87706bfd7974a65a96a540708bbc9ec9f06a4c520d4696e0029e5fcc47563638fa3b1e12814082e4da759f7558edf8602e61a427d825d51196a7ecb9016518a919a1c47a2ac7cbc) rfl (Nat.succ_pos 1161) ⟨4, rfl⟩ (Nat.succ_pos 4) rfl rfl
private theorem idem_290 : HasIdemZero 290 := idem_cert_for (A0 := 145) (a0 := 1) (K := 434) (u := 0x1f4b4eb2b6bf1f563c7ddf97a9dd225379662a8ef1c065b77d0a14662c614fd2176bdb19f8f24bc2687e17ae4b7b585c68946e7f6e1) (v := 0x845d2f86c280e62219026fe935a33a656d6bdd37c8a390156bccf448d9ff2a9aa6882819375b0b406f9e33332a5857e5bdeb6c172fcc94e0aefe0661642f60274b36fd226bc15876a41174b6f1a953fa7b0957e250c3ae16fd6b264a545bdad1724fe7e1dd43a0ccc9cc7b0b1ff846d45b1f1db93b3b8abf485dd5502c5e84ac9fbfab4accb5993053a7fcba0edad06b8ce07b0f6194ad5769f3725f6d027557945e229b11883f835ca51905422e230381df3c0898991e37f417c400e67483e8dbd44d63fd94ea7584774e56b4ff2d84eb7f26fd92b5a344145a0e62ed95184edf91121283a9cb77b38073b4d1ddf512be6eab234935aa53c4534d93d09bf9374be5b84561643231e48a889219f5f4acd3d700e399ea69074e04935c45460bb685ca6c5f384bafc1453793c981cc73b491740f7b53dc4bc4eb5b4961537c01b90e3ab290829b10105ca7b6a5fd31423980923dabfd51006a4c27cffd5aea9a18d3a41b6457bc315f4d9d6cf1fa2707806eb684b3be032f5995fec0a204805be6eccd86bed) rfl (Nat.succ_pos 433) ⟨72, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_292 : HasIdemZero 292 := idem_cert_for (A0 := 73) (a0 := 2) (K := 371) (u := 0x140206c6779c59f7f4448281cf424b0e27c0c7e22f7f6318cc892caf1b69c91e30ff83b6946f9470fc72d1af4c5640968a75cdb878704cf39920693cddbe8dbd6d705f4f4de5c4780421365e35195be4b0a815bb1609939870d39f29) (v := 0x6b7113c95a14fa8d65eedd2aed51ccb2af1835b6e5a03a59a33257270f2afc69159397529a1d51ae36260a52be82e7a3affca316b9d1822da3da1b65bbbb78b1cdb4ece29b5ef583b5d1c291ef437d47b51f47121b823a3e878775d659c29959d9597c1aaab27ed620ea8ae24164cd21cc5c5b734820a41e4cc4ca2c0589ac56175aad2b9bf1d574b8ef4f75aef8cc29a5ca3dc75802e8c471047bb888575fc4f26abb376f538aee20a0c5825eea40e72fd0a57f4a37bc92811b9651d3549204a52e8a98f7f448f54cbde9a596073b0a086cc70bf57ceab4f2438977d71afa7523506ee1df2bdc799b00d8dc660a8a0007e91ba57f12d7bfd54c6852720bfd5b2a464e024312a408332a6dd290427c1fcc6edfe6481fc7eb0cec378f516b) rfl (Nat.succ_pos 370) ⟨36, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_294 : HasIdemZero 294 := idem_cert_for (A0 := 147) (a0 := 1) (K := 187) (u := 0x567b9f2f7b8d97bef627af8e0c991c8c7b8aba6c6c1c3) (v := 0x36af57a96834bb4f73f863fda8d78606156b748332120a17eb8482e8cdf09a814fbb16278dd5e23a2e06050981b53a9404cfa008ad74213bf8bf0a7e890bcbd54f5c8b2682d70ac70ad9d024ecb8acca010c89e0ae13f5af87fe0b3fbc47b7fc8b43f27c9cfac62a2f46f44dff19dd25fb34566128b464aecf8c0c47e07a6ae4903305590af9434f7309abc0a22ed14b2ddfeaf3201e7800d552b289926be6057327e5e920e2eb6) rfl (Nat.succ_pos 186) ⟨73, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_296 : HasIdemZero 296 := idem_cert_for (A0 := 37) (a0 := 3) (K := 111) (u := 0xb674433bbc811f93ec0b178821489eda5b63c6a6aa7685aeaa55e482dbbc86b3ddf1a6f3143a3c2e5) (v := 0x1b1bf85d7e57ce91eb93cfbe897d42de9562e463433f0a4b33c7148a6f06d93ab8568ed91af2e7548510035fbe40d8ad3bfe952686294fb42955d534e4ed190325f98e63f3aaa75) rfl (Nat.succ_pos 110) ⟨18, rfl⟩ (Nat.succ_pos 2) rfl rfl
private theorem idem_298 : HasIdemZero 298 := idem_cert_for (A0 := 149) (a0 := 1) (K := 25) (u := 0x8a1d) (v := 0x6043877b1a87ba2aa8381405a90118534481f0ba3db) rfl (Nat.succ_pos 24) ⟨74, rfl⟩ (Nat.succ_pos 0) rfl rfl
private theorem idem_300 : HasIdemZero 300 := idem_cert_for (A0 := 75) (a0 := 2) (K := 115) (u := 0x16a7745d7255dedc35178ab4d9a30bb40300762238a5d26047fc3d7b) (v := 0x70a958c1a4bb5dc81326e116ebf85b953cedd15c62c4424bf9b48a17493bb0bd56a7c39a12a45b1911f6d03c97deb6e913b15df47e91ad6bcb7b410e3438f39254a0047b2f0956147c86f296ca7ce177b1ec4bcef9b0b7913) rfl (Nat.succ_pos 114) ⟨37, rfl⟩ (Nat.succ_pos 1) rfl rfl
private theorem idem_302 : HasIdemZero 302 := idem_cert_for (A0 := 151) (a0 := 1) (K := 299) (u := 0x4e3854fbe00b9205fc5bf086c1df7a8d15c06f4ff67279242af4fd11344f77e19ecbbe9f7) (v := 0xbe58ae5624a230cb7ea920bc83eac6e99aaf477c241b255924f790975c1e5fbae874ca2c7052f18cff8e812e56092c4e8741f75d8aa1e5e32da666444885c0115043c71d635f91c5be9ff94b95426ca38538910dc1ba527ca1ef955b6e87f1bad191e9e9c34017659724117288da00ce83d7e36593111ed79b6e93708d53ef3e364442f3c320e0487f04f0965478536cf443f69107447fe1a507c42ba447a3ba36ccac60cfa5af86294c2974f21480a72302e0ef33de851a4e2e4a8cd25293ee018007fcc10e68ffe75fba0c2fd2a9349ee2eb3bf7b5f995ef6b3693d599066873fa3053856b993a90a7d6d42654a33e3c0abfe25957a4aef52ff4e0a7df37bf045c4a8bb269d83404d7da86af3) rfl (Nat.succ_pos 298) ⟨75, rfl⟩ (Nat.succ_pos 0) rfl rfl

private theorem case4_all {b A a : ℕ} (hb1 : 2 ≤ b) (hb2 : b ≤ 302)
    (hA : A * 2 ^ a = b) (hOddA : Odd A) (hA3 : 3 ≤ A) (ha : 1 ≤ a) :
    HasIdemZero b := by
  have he : b % 2 = 0 := by
    have h2 : 2 ∣ b := by rw [← hA]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    exact Nat.dvd_iff_mod_eq_zero.mp h2
  have hnp : ∀ k : ℕ, b ≠ 2 ^ k := by
    intro k hk
    have hdv : A ∣ 2 ^ k := ⟨2 ^ a, by rw [← hk, ← hA]⟩
    have hp : ∀ p : ℕ, p.Prime → p ∣ A → p = 2 := fun p hp hpd =>
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (hpd.trans hdv))
    obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd (by omega : A ≠ 1)
    have hq2 : q = 2 := hp q hq.1 hq.2
    subst hq2
    obtain ⟨m, hm⟩ := hOddA
    omega
  have hn2 : b ≠ 2 := hnp 1
  have hn4 : b ≠ 4 := hnp 2
  have hn8 : b ≠ 8 := hnp 3
  have hn16 : b ≠ 16 := hnp 4
  have hn32 : b ≠ 32 := hnp 5
  have hn64 : b ≠ 64 := hnp 6
  have hn128 : b ≠ 128 := hnp 7
  have hn256 : b ≠ 256 := hnp 8
  have h6 : 6 ≤ b := by omega
  by_cases h : b ≤ 156
  · -- 6..156
    by_cases h : b ≤ 82
    · -- 6..82
      by_cases h : b ≤ 44
      · -- 6..44
        by_cases h : b ≤ 24
        · -- 6..24
          by_cases h : b ≤ 14
          · -- 6..14
            by_cases h : b ≤ 10
            · -- 6..10
              by_cases h : b ≤ 6
              · -- 6..6
                have : b = 6 := by omega
                exact this ▸ idem_6
              · -- 10..10
                have : b = 10 := by omega
                exact this ▸ idem_10
            · -- 12..14
              by_cases h : b ≤ 12
              · -- 12..12
                have : b = 12 := by omega
                exact this ▸ idem_12
              · -- 14..14
                have : b = 14 := by omega
                exact this ▸ idem_14
          · -- 18..24
            by_cases h : b ≤ 20
            · -- 18..20
              by_cases h : b ≤ 18
              · -- 18..18
                have : b = 18 := by omega
                exact this ▸ idem_18
              · -- 20..20
                have : b = 20 := by omega
                exact this ▸ idem_20
            · -- 22..24
              by_cases h : b ≤ 22
              · -- 22..22
                have : b = 22 := by omega
                exact this ▸ idem_22
              · -- 24..24
                have : b = 24 := by omega
                exact this ▸ idem_24
        · -- 26..44
          by_cases h : b ≤ 34
          · -- 26..34
            by_cases h : b ≤ 28
            · -- 26..28
              by_cases h : b ≤ 26
              · -- 26..26
                have : b = 26 := by omega
                exact this ▸ idem_26
              · -- 28..28
                have : b = 28 := by omega
                exact this ▸ idem_28
            · -- 30..34
              by_cases h : b ≤ 30
              · -- 30..30
                have : b = 30 := by omega
                exact this ▸ idem_30
              · -- 34..34
                have : b = 34 := by omega
                exact this ▸ idem_34
          · -- 36..44
            by_cases h : b ≤ 38
            · -- 36..38
              by_cases h : b ≤ 36
              · -- 36..36
                have : b = 36 := by omega
                exact this ▸ idem_36
              · -- 38..38
                have : b = 38 := by omega
                exact this ▸ idem_38
            · -- 40..44
              by_cases h : b ≤ 40
              · -- 40..40
                have : b = 40 := by omega
                exact this ▸ idem_40
              · -- 42..44
                by_cases h : b ≤ 42
                · -- 42..42
                  have : b = 42 := by omega
                  exact this ▸ idem_42
                · -- 44..44
                  have : b = 44 := by omega
                  exact this ▸ idem_44
      · -- 46..82
        by_cases h : b ≤ 62
        · -- 46..62
          by_cases h : b ≤ 52
          · -- 46..52
            by_cases h : b ≤ 48
            · -- 46..48
              by_cases h : b ≤ 46
              · -- 46..46
                have : b = 46 := by omega
                exact this ▸ idem_46
              · -- 48..48
                have : b = 48 := by omega
                exact this ▸ idem_48
            · -- 50..52
              by_cases h : b ≤ 50
              · -- 50..50
                have : b = 50 := by omega
                exact this ▸ idem_50
              · -- 52..52
                have : b = 52 := by omega
                exact this ▸ idem_52
          · -- 54..62
            by_cases h : b ≤ 56
            · -- 54..56
              by_cases h : b ≤ 54
              · -- 54..54
                have : b = 54 := by omega
                exact this ▸ idem_54
              · -- 56..56
                have : b = 56 := by omega
                exact this ▸ idem_56
            · -- 58..62
              by_cases h : b ≤ 58
              · -- 58..58
                have : b = 58 := by omega
                exact this ▸ idem_58
              · -- 60..62
                by_cases h : b ≤ 60
                · -- 60..60
                  have : b = 60 := by omega
                  exact this ▸ idem_60
                · -- 62..62
                  have : b = 62 := by omega
                  exact this ▸ idem_62
        · -- 66..82
          by_cases h : b ≤ 72
          · -- 66..72
            by_cases h : b ≤ 68
            · -- 66..68
              by_cases h : b ≤ 66
              · -- 66..66
                have : b = 66 := by omega
                exact this ▸ idem_66
              · -- 68..68
                have : b = 68 := by omega
                exact this ▸ idem_68
            · -- 70..72
              by_cases h : b ≤ 70
              · -- 70..70
                have : b = 70 := by omega
                exact this ▸ idem_70
              · -- 72..72
                have : b = 72 := by omega
                exact this ▸ idem_72
          · -- 74..82
            by_cases h : b ≤ 76
            · -- 74..76
              by_cases h : b ≤ 74
              · -- 74..74
                have : b = 74 := by omega
                exact this ▸ idem_74
              · -- 76..76
                have : b = 76 := by omega
                exact this ▸ idem_76
            · -- 78..82
              by_cases h : b ≤ 78
              · -- 78..78
                have : b = 78 := by omega
                exact this ▸ idem_78
              · -- 80..82
                by_cases h : b ≤ 80
                · -- 80..80
                  have : b = 80 := by omega
                  exact this ▸ idem_80
                · -- 82..82
                  have : b = 82 := by omega
                  exact this ▸ idem_82
    · -- 84..156
      by_cases h : b ≤ 118
      · -- 84..118
        by_cases h : b ≤ 100
        · -- 84..100
          by_cases h : b ≤ 90
          · -- 84..90
            by_cases h : b ≤ 86
            · -- 84..86
              by_cases h : b ≤ 84
              · -- 84..84
                have : b = 84 := by omega
                exact this ▸ idem_84
              · -- 86..86
                have : b = 86 := by omega
                exact this ▸ idem_86
            · -- 88..90
              by_cases h : b ≤ 88
              · -- 88..88
                have : b = 88 := by omega
                exact this ▸ idem_88
              · -- 90..90
                have : b = 90 := by omega
                exact this ▸ idem_90
          · -- 92..100
            by_cases h : b ≤ 94
            · -- 92..94
              by_cases h : b ≤ 92
              · -- 92..92
                have : b = 92 := by omega
                exact this ▸ idem_92
              · -- 94..94
                have : b = 94 := by omega
                exact this ▸ idem_94
            · -- 96..100
              by_cases h : b ≤ 96
              · -- 96..96
                have : b = 96 := by omega
                exact this ▸ idem_96
              · -- 98..100
                by_cases h : b ≤ 98
                · -- 98..98
                  have : b = 98 := by omega
                  exact this ▸ idem_98
                · -- 100..100
                  have : b = 100 := by omega
                  exact this ▸ idem_100
        · -- 102..118
          by_cases h : b ≤ 108
          · -- 102..108
            by_cases h : b ≤ 104
            · -- 102..104
              by_cases h : b ≤ 102
              · -- 102..102
                have : b = 102 := by omega
                exact this ▸ idem_102
              · -- 104..104
                have : b = 104 := by omega
                exact this ▸ idem_104
            · -- 106..108
              by_cases h : b ≤ 106
              · -- 106..106
                have : b = 106 := by omega
                exact this ▸ idem_106
              · -- 108..108
                have : b = 108 := by omega
                exact this ▸ idem_108
          · -- 110..118
            by_cases h : b ≤ 112
            · -- 110..112
              by_cases h : b ≤ 110
              · -- 110..110
                have : b = 110 := by omega
                exact this ▸ idem_110
              · -- 112..112
                have : b = 112 := by omega
                exact this ▸ idem_112
            · -- 114..118
              by_cases h : b ≤ 114
              · -- 114..114
                have : b = 114 := by omega
                exact this ▸ idem_114
              · -- 116..118
                by_cases h : b ≤ 116
                · -- 116..116
                  have : b = 116 := by omega
                  exact this ▸ idem_116
                · -- 118..118
                  have : b = 118 := by omega
                  exact this ▸ idem_118
      · -- 120..156
        by_cases h : b ≤ 138
        · -- 120..138
          by_cases h : b ≤ 126
          · -- 120..126
            by_cases h : b ≤ 122
            · -- 120..122
              by_cases h : b ≤ 120
              · -- 120..120
                have : b = 120 := by omega
                exact this ▸ idem_120
              · -- 122..122
                have : b = 122 := by omega
                exact this ▸ idem_122
            · -- 124..126
              by_cases h : b ≤ 124
              · -- 124..124
                have : b = 124 := by omega
                exact this ▸ idem_124
              · -- 126..126
                have : b = 126 := by omega
                exact this ▸ idem_126
          · -- 130..138
            by_cases h : b ≤ 132
            · -- 130..132
              by_cases h : b ≤ 130
              · -- 130..130
                have : b = 130 := by omega
                exact this ▸ idem_130
              · -- 132..132
                have : b = 132 := by omega
                exact this ▸ idem_132
            · -- 134..138
              by_cases h : b ≤ 134
              · -- 134..134
                have : b = 134 := by omega
                exact this ▸ idem_134
              · -- 136..138
                by_cases h : b ≤ 136
                · -- 136..136
                  have : b = 136 := by omega
                  exact this ▸ idem_136
                · -- 138..138
                  have : b = 138 := by omega
                  exact this ▸ idem_138
        · -- 140..156
          by_cases h : b ≤ 146
          · -- 140..146
            by_cases h : b ≤ 142
            · -- 140..142
              by_cases h : b ≤ 140
              · -- 140..140
                have : b = 140 := by omega
                exact this ▸ idem_140
              · -- 142..142
                have : b = 142 := by omega
                exact this ▸ idem_142
            · -- 144..146
              by_cases h : b ≤ 144
              · -- 144..144
                have : b = 144 := by omega
                exact this ▸ idem_144
              · -- 146..146
                have : b = 146 := by omega
                exact this ▸ idem_146
          · -- 148..156
            by_cases h : b ≤ 150
            · -- 148..150
              by_cases h : b ≤ 148
              · -- 148..148
                have : b = 148 := by omega
                exact this ▸ idem_148
              · -- 150..150
                have : b = 150 := by omega
                exact this ▸ idem_150
            · -- 152..156
              by_cases h : b ≤ 152
              · -- 152..152
                have : b = 152 := by omega
                exact this ▸ idem_152
              · -- 154..156
                by_cases h : b ≤ 154
                · -- 154..154
                  have : b = 154 := by omega
                  exact this ▸ idem_154
                · -- 156..156
                  have : b = 156 := by omega
                  exact this ▸ idem_156
  · -- 158..302
    by_cases h : b ≤ 228
    · -- 158..228
      by_cases h : b ≤ 192
      · -- 158..192
        by_cases h : b ≤ 174
        · -- 158..174
          by_cases h : b ≤ 164
          · -- 158..164
            by_cases h : b ≤ 160
            · -- 158..160
              by_cases h : b ≤ 158
              · -- 158..158
                have : b = 158 := by omega
                exact this ▸ idem_158
              · -- 160..160
                have : b = 160 := by omega
                exact this ▸ idem_160
            · -- 162..164
              by_cases h : b ≤ 162
              · -- 162..162
                have : b = 162 := by omega
                exact this ▸ idem_162
              · -- 164..164
                have : b = 164 := by omega
                exact this ▸ idem_164
          · -- 166..174
            by_cases h : b ≤ 168
            · -- 166..168
              by_cases h : b ≤ 166
              · -- 166..166
                have : b = 166 := by omega
                exact this ▸ idem_166
              · -- 168..168
                have : b = 168 := by omega
                exact this ▸ idem_168
            · -- 170..174
              by_cases h : b ≤ 170
              · -- 170..170
                have : b = 170 := by omega
                exact this ▸ idem_170
              · -- 172..174
                by_cases h : b ≤ 172
                · -- 172..172
                  have : b = 172 := by omega
                  exact this ▸ idem_172
                · -- 174..174
                  have : b = 174 := by omega
                  exact this ▸ idem_174
        · -- 176..192
          by_cases h : b ≤ 182
          · -- 176..182
            by_cases h : b ≤ 178
            · -- 176..178
              by_cases h : b ≤ 176
              · -- 176..176
                have : b = 176 := by omega
                exact this ▸ idem_176
              · -- 178..178
                have : b = 178 := by omega
                exact this ▸ idem_178
            · -- 180..182
              by_cases h : b ≤ 180
              · -- 180..180
                have : b = 180 := by omega
                exact this ▸ idem_180
              · -- 182..182
                have : b = 182 := by omega
                exact this ▸ idem_182
          · -- 184..192
            by_cases h : b ≤ 186
            · -- 184..186
              by_cases h : b ≤ 184
              · -- 184..184
                have : b = 184 := by omega
                exact this ▸ idem_184
              · -- 186..186
                have : b = 186 := by omega
                exact this ▸ idem_186
            · -- 188..192
              by_cases h : b ≤ 188
              · -- 188..188
                have : b = 188 := by omega
                exact this ▸ idem_188
              · -- 190..192
                by_cases h : b ≤ 190
                · -- 190..190
                  have : b = 190 := by omega
                  exact this ▸ idem_190
                · -- 192..192
                  have : b = 192 := by omega
                  exact this ▸ idem_192
      · -- 194..228
        by_cases h : b ≤ 210
        · -- 194..210
          by_cases h : b ≤ 200
          · -- 194..200
            by_cases h : b ≤ 196
            · -- 194..196
              by_cases h : b ≤ 194
              · -- 194..194
                have : b = 194 := by omega
                exact this ▸ idem_194
              · -- 196..196
                have : b = 196 := by omega
                exact this ▸ idem_196
            · -- 198..200
              by_cases h : b ≤ 198
              · -- 198..198
                have : b = 198 := by omega
                exact this ▸ idem_198
              · -- 200..200
                have : b = 200 := by omega
                exact this ▸ idem_200
          · -- 202..210
            by_cases h : b ≤ 204
            · -- 202..204
              by_cases h : b ≤ 202
              · -- 202..202
                have : b = 202 := by omega
                exact this ▸ idem_202
              · -- 204..204
                have : b = 204 := by omega
                exact this ▸ idem_204
            · -- 206..210
              by_cases h : b ≤ 206
              · -- 206..206
                have : b = 206 := by omega
                exact this ▸ idem_206
              · -- 208..210
                by_cases h : b ≤ 208
                · -- 208..208
                  have : b = 208 := by omega
                  exact this ▸ idem_208
                · -- 210..210
                  have : b = 210 := by omega
                  exact this ▸ idem_210
        · -- 212..228
          by_cases h : b ≤ 218
          · -- 212..218
            by_cases h : b ≤ 214
            · -- 212..214
              by_cases h : b ≤ 212
              · -- 212..212
                have : b = 212 := by omega
                exact this ▸ idem_212
              · -- 214..214
                have : b = 214 := by omega
                exact this ▸ idem_214
            · -- 216..218
              by_cases h : b ≤ 216
              · -- 216..216
                have : b = 216 := by omega
                exact this ▸ idem_216
              · -- 218..218
                have : b = 218 := by omega
                exact this ▸ idem_218
          · -- 220..228
            by_cases h : b ≤ 222
            · -- 220..222
              by_cases h : b ≤ 220
              · -- 220..220
                have : b = 220 := by omega
                exact this ▸ idem_220
              · -- 222..222
                have : b = 222 := by omega
                exact this ▸ idem_222
            · -- 224..228
              by_cases h : b ≤ 224
              · -- 224..224
                have : b = 224 := by omega
                exact this ▸ idem_224
              · -- 226..228
                by_cases h : b ≤ 226
                · -- 226..226
                  have : b = 226 := by omega
                  exact this ▸ idem_226
                · -- 228..228
                  have : b = 228 := by omega
                  exact this ▸ idem_228
    · -- 230..302
      by_cases h : b ≤ 266
      · -- 230..266
        by_cases h : b ≤ 246
        · -- 230..246
          by_cases h : b ≤ 236
          · -- 230..236
            by_cases h : b ≤ 232
            · -- 230..232
              by_cases h : b ≤ 230
              · -- 230..230
                have : b = 230 := by omega
                exact this ▸ idem_230
              · -- 232..232
                have : b = 232 := by omega
                exact this ▸ idem_232
            · -- 234..236
              by_cases h : b ≤ 234
              · -- 234..234
                have : b = 234 := by omega
                exact this ▸ idem_234
              · -- 236..236
                have : b = 236 := by omega
                exact this ▸ idem_236
          · -- 238..246
            by_cases h : b ≤ 240
            · -- 238..240
              by_cases h : b ≤ 238
              · -- 238..238
                have : b = 238 := by omega
                exact this ▸ idem_238
              · -- 240..240
                have : b = 240 := by omega
                exact this ▸ idem_240
            · -- 242..246
              by_cases h : b ≤ 242
              · -- 242..242
                have : b = 242 := by omega
                exact this ▸ idem_242
              · -- 244..246
                by_cases h : b ≤ 244
                · -- 244..244
                  have : b = 244 := by omega
                  exact this ▸ idem_244
                · -- 246..246
                  have : b = 246 := by omega
                  exact this ▸ idem_246
        · -- 248..266
          by_cases h : b ≤ 254
          · -- 248..254
            by_cases h : b ≤ 250
            · -- 248..250
              by_cases h : b ≤ 248
              · -- 248..248
                have : b = 248 := by omega
                exact this ▸ idem_248
              · -- 250..250
                have : b = 250 := by omega
                exact this ▸ idem_250
            · -- 252..254
              by_cases h : b ≤ 252
              · -- 252..252
                have : b = 252 := by omega
                exact this ▸ idem_252
              · -- 254..254
                have : b = 254 := by omega
                exact this ▸ idem_254
          · -- 258..266
            by_cases h : b ≤ 260
            · -- 258..260
              by_cases h : b ≤ 258
              · -- 258..258
                have : b = 258 := by omega
                exact this ▸ idem_258
              · -- 260..260
                have : b = 260 := by omega
                exact this ▸ idem_260
            · -- 262..266
              by_cases h : b ≤ 262
              · -- 262..262
                have : b = 262 := by omega
                exact this ▸ idem_262
              · -- 264..266
                by_cases h : b ≤ 264
                · -- 264..264
                  have : b = 264 := by omega
                  exact this ▸ idem_264
                · -- 266..266
                  have : b = 266 := by omega
                  exact this ▸ idem_266
      · -- 268..302
        by_cases h : b ≤ 284
        · -- 268..284
          by_cases h : b ≤ 274
          · -- 268..274
            by_cases h : b ≤ 270
            · -- 268..270
              by_cases h : b ≤ 268
              · -- 268..268
                have : b = 268 := by omega
                exact this ▸ idem_268
              · -- 270..270
                have : b = 270 := by omega
                exact this ▸ idem_270
            · -- 272..274
              by_cases h : b ≤ 272
              · -- 272..272
                have : b = 272 := by omega
                exact this ▸ idem_272
              · -- 274..274
                have : b = 274 := by omega
                exact this ▸ idem_274
          · -- 276..284
            by_cases h : b ≤ 278
            · -- 276..278
              by_cases h : b ≤ 276
              · -- 276..276
                have : b = 276 := by omega
                exact this ▸ idem_276
              · -- 278..278
                have : b = 278 := by omega
                exact this ▸ idem_278
            · -- 280..284
              by_cases h : b ≤ 280
              · -- 280..280
                have : b = 280 := by omega
                exact this ▸ idem_280
              · -- 282..284
                by_cases h : b ≤ 282
                · -- 282..282
                  have : b = 282 := by omega
                  exact this ▸ idem_282
                · -- 284..284
                  have : b = 284 := by omega
                  exact this ▸ idem_284
        · -- 286..302
          by_cases h : b ≤ 292
          · -- 286..292
            by_cases h : b ≤ 288
            · -- 286..288
              by_cases h : b ≤ 286
              · -- 286..286
                have : b = 286 := by omega
                exact this ▸ idem_286
              · -- 288..288
                have : b = 288 := by omega
                exact this ▸ idem_288
            · -- 290..292
              by_cases h : b ≤ 290
              · -- 290..290
                have : b = 290 := by omega
                exact this ▸ idem_290
              · -- 292..292
                have : b = 292 := by omega
                exact this ▸ idem_292
          · -- 294..302
            by_cases h : b ≤ 296
            · -- 294..296
              by_cases h : b ≤ 294
              · -- 294..294
                have : b = 294 := by omega
                exact this ▸ idem_294
              · -- 296..296
                have : b = 296 := by omega
                exact this ▸ idem_296
            · -- 298..302
              by_cases h : b ≤ 298
              · -- 298..298
                have : b = 298 := by omega
                exact this ▸ idem_298
              · -- 300..302
                by_cases h : b ≤ 300
                · -- 300..300
                  have : b = 300 := by omega
                  exact this ▸ idem_300
                · -- 302..302
                  have : b = 302 := by omega
                  exact this ▸ idem_302

private theorem main_bound {b s : ℕ} (hb1 : 2 ≤ b) (hb2 : b ≤ 302) (hs : 2 ≤ s) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s ^ (2 ^ n)) := by
  let P := b.primeFactors
  let P0 := P.filter (fun p => p ∣ s)
  let Pnot0 := P.filter (fun p => ¬ p ∣ s)
  let P2 := Pnot0.filter (fun p => p = 2)
  let Podd := Pnot0.filter (fun p => p ≠ 2)
  let f : ℕ → ℕ := fun p => p ^ b.factorization p
  let A0 := ∏ p ∈ P0, f p
  let A2 := ∏ p ∈ P2, f p
  let B := ∏ p ∈ Podd, f p
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hP0_sub : ∀ p ∈ P0, p.Prime ∧ p ∣ s := by
    intro p hp
    have := Finset.mem_filter.mp hp
    exact ⟨hP_prime p this.1, this.2⟩
  have hP2_sub : ∀ p ∈ P2, p = 2 ∧ ¬ 2 ∣ s := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact ⟨h1.2, h1.2 ▸ h2.2⟩
  have hPodd_sub : ∀ p ∈ Podd, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ s ∧ 1 ≤ b.factorization p := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    have hnz : b.factorization p ≠ 0 := by
      have hm : p ∈ b.factorization.support := by
        rw [Nat.support_factorization]; exact h2.1
      exact Finsupp.mem_support_iff.mp hm
    exact ⟨hP_prime p h2.1, h1.2, h2.2, by omega⟩
  have hprod : A0 * A2 * B = b := by
    calc A0 * A2 * B
        = A0 * (A2 * B) := mul_assoc _ _ _
      _ = A0 * (∏ p ∈ Pnot0, f p) := by
          congr 1; exact Finset.prod_filter_mul_prod_filter_not Pnot0 (fun p => p = 2) f
      _ = ∏ p ∈ P, f p := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ s) f
      _ = b := by
          rw [show P = b.factorization.support from (Nat.support_factorization b).symm]
          exact Nat.prod_factorization_pow_eq_self (by omega)
  have hP2_prime : ∀ p ∈ P2, p.Prime := fun p hp => (hP2_sub p hp).1 ▸ Nat.prime_two
  have hcop02 : Nat.Coprime A0 A2 :=
    coprime_prod_of_disjoint (fun p hp => (hP0_sub p hp).1) hP2_prime (by
      rw [Finset.disjoint_left]
      intro p hp0 hp2
      exact (hP2_sub p hp2).2 ((hP2_sub p hp2).1 ▸ (hP0_sub p hp0).2))
  have hcop0B : Nat.Coprime A0 B :=
    coprime_prod_of_disjoint (fun p hp => (hP0_sub p hp).1) (fun p hp => (hPodd_sub p hp).1) (by
      rw [Finset.disjoint_left]
      intro p hp0 hpo
      exact (hPodd_sub p hpo).2.2.1 (hP0_sub p hp0).2)
  have hcop2B : Nat.Coprime A2 B :=
    coprime_prod_of_disjoint hP2_prime (fun p hp => (hPodd_sub p hp).1) (by
      rw [Finset.disjoint_left]
      intro p hp2 hpo
      exact (hPodd_sub p hpo).2.1 (hP2_sub p hp2).1)
  by_cases hPodd_ne : Podd.Nonempty
  · exact case_odd_prime_exists hb1 hs rfl rfl rfl hprod hP0_sub hP2_sub hPodd_sub hPodd_ne
      hcop02 hcop0B hcop2B
  · have hPodd_empty : Podd = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPodd_ne
    have hB_one : B = 1 := by simp [B, hPodd_empty]
    have hA02 : A0 * A2 = b := by simpa [hB_one] using hprod
    have hA0_div : ∀ p : ℕ, p.Prime → p ∣ A0 → p ∣ s := by
      intro p hp hpd
      obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hp.prime f).mp hpd
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP0_sub q hq).1).mp (hp.dvd_of_dvd_pow hqd)
      exact hpq ▸ (hP0_sub q hq).2
    by_cases hP2_ne : P2.Nonempty
    · obtain ⟨p2, hp2⟩ := hP2_ne
      have hs_odd : Odd s := Nat.odd_iff.mpr (by
        have hnd := (hP2_sub p2 hp2).2
        rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega)
      have hP2_eq : P2 = {2} := by
        ext q; simp only [Finset.mem_singleton]
        exact ⟨fun hq => (hP2_sub q hq).1, fun hq => hq ▸ (hP2_sub p2 hp2).1 ▸ hp2⟩
      set a := b.factorization 2
      have ha_pos : 1 ≤ a := by
        have hm : 2 ∈ b.factorization.support := by
          rw [Nat.support_factorization]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((hP2_sub p2 hp2).1 ▸ hp2)).1).1
        have := Finsupp.mem_support_iff.mp hm
        omega
      have hA2_eq : A2 = 2 ^ a := by simp [A2, hP2_eq, f, a]
      have hA0a : A0 * 2 ^ a = b := hA2_eq ▸ hA02
      by_cases hP0_ne : P0.Nonempty
      · have hA0_odd : Odd A0 := Nat.odd_iff.mpr (by
          by_contra heven
          have h2dvd : 2 ∣ A0 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          exact (hP2_sub p2 hp2).2 (hA0_div 2 Nat.prime_two h2dvd))
        have hA0_ge3 : 3 ≤ A0 := by
          obtain ⟨q, hq⟩ := hP0_ne
          have hqp := (hP0_sub q hq).1
          have hq_ne2 : q ≠ 2 := fun heq => (hP2_sub p2 hp2).2 (heq ▸ (hP0_sub q hq).2)
          have hq3 : 3 ≤ q := by have := hqp.two_le; omega
          have hq_pos : 1 ≤ b.factorization q := by
            have hm : q ∈ b.factorization.support := by
              rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1
            have := Finsupp.mem_support_iff.mp hm; omega
          have hA0_pos : 0 < A0 := Finset.prod_pos fun r hr => pow_pos (hP0_sub r hr).1.pos _
          have hqd : q ∣ A0 :=
            (dvd_pow_self q (by omega)).trans (Finset.dvd_prod_of_mem f hq)
          exact hq3.trans (Nat.le_of_dvd hA0_pos hqd)
        exact has_zero_of_idem hb1 hA0a hA0_odd ha_pos hs hs_odd hA0_div
          (case4_all hb1 hb2 hA0a hA0_odd hA0_ge3 ha_pos A0 a hA0a hA0_odd ha_pos)
      · have hP0_empty : P0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP0_ne
        have hA0_one : A0 = 1 := by simp [A0, hP0_empty]
        have hb_pow2 : b = 2 ^ a := by simpa [hA0_one] using hA0a.symm
        let r : ℕ := 2 * a
        have hge : b ^ 2 ≤ s ^ (2 ^ r) := by
          calc b ^ 2 = 2 ^ r := by rw [hb_pow2, ← pow_mul, mul_comm a]
            _ ≤ 2 ^ (2 ^ r) := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ s ^ (2 ^ r) := Nat.pow_le_pow_left hs _
        have hdv : b ^ 2 ∣ s ^ (2 ^ r) - 1 := by
          rw [hb_pow2, ← pow_mul, mul_comm a]
          exact (Nat.pow_dvd_pow 2 (by omega : r ≤ r + 2)).trans
            (two_pow_dvd_odd_pow_two_pow_sub_one hs_odd r (by dsimp [r]; omega))
        have hs_pos : 1 ≤ s ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
        have hmod1 : s ^ (2 ^ r) ≡ 1 [MOD b ^ 2] := ((Nat.modEq_iff_dvd' hs_pos).mpr hdv).symm
        have hrem : s ^ (2 ^ r) % b ^ 2 < b := by
          have h1 : s ^ (2 ^ r) % b ^ 2 = 1 % b ^ 2 := hmod1
          rw [h1, Nat.mod_eq_of_lt (by nlinarith : 1 < b ^ 2)]
          omega
        exact ⟨r, by dsimp [r]; omega, zero_mem_digits_of_mod_pow_lt hb1 (t := 1) hge (by simpa using hrem)⟩
    · have hP2_empty : P2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP2_ne
      have hA2_one : A2 = 1 := by simp [A2, hP2_empty]
      have hA0_eq : A0 = b := by simpa [hA2_one] using hA02
      have hbdvd : b ∣ s ^ b := dvd_pow_of_prime_dvd (by omega) (by omega) (hA0_eq ▸ hA0_div)
      have hdiv_pow : b ∣ s ^ (2 ^ b) := hbdvd.trans (Nat.pow_dvd_pow s (Nat.le_of_lt Nat.lt_two_pow_self))
      refine ⟨b, by omega, ?_⟩
      have h0 : (s ^ (2 ^ b) / b ^ 0) % b = 0 := by
        simp [Nat.dvd_iff_mod_eq_zero.mp hdiv_pow]
      rw [← h0]
      exact digit_mem_digits (by omega) (by simp [Nat.one_le_pow _ _ (by omega : 0 < s)])

end OMA.A113918H1

theorem OMA.solution : OMA.R_oeis_a113918_R1_H1_R1.H1 := by
  intro b hb1 hb2 s _ hs _
  exact OMA.A113918H1.main_bound hb1 hb2 hs
