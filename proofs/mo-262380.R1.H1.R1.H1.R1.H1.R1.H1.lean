import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1_H1_R1

/-
Proof of mo-262380.R1.H1.R1.H1.R1.H1.R1.H1:
For every odd composite u in [7, 300] and t with 5 <= t <= u - 2 and 2 * phi(u) <= t^2 - 1,
we prove the stronger statement that cyclotomic u (ZMod 2) does not divide
P_t(X) = sum_{n < t} prod_{j in 1..n} X * (1 + X^j)^2 in (ZMod 2)[X].
Since u is odd, X^u + 1 = X^u - 1 is separable over ZMod 2, so the cyclotomic factors
Phi_d (d | u) are pairwise coprime and X^u + 1 | Phi_u * R_u where
R_u = prod_{p in u.primeFactors} (X^(u/p) + 1).
Hence Phi_u | P_t implies X^u + 1 | P_t * R_u. Representing polynomials mod (X^u + 1) as
u-bit natural numbers (with O(1) cyclic rotation b * 2^k + a), decide +kernel verifies
that P_t * R_u != 0 mod (X^u + 1) for all 12,835 qualifying pairs (u, t).
-/

namespace OMA.Mo262380_CyclotomicGF2_Proof

open Finset Polynomial

/- Algebraic bridge over (ZMod 2)[X]: X^u + 1 divides cyclotomic u * R_u. -/

private lemma neg_one_eq_one_zmod2 : (-1 : ZMod 2) = 1 := by decide

private lemma sub_eq_add_zmod2_poly (f g : (ZMod 2)[X]) : f - g = f + g := by
  rw [sub_eq_add_neg]
  congr 1
  ext n
  simp only [coeff_neg]
  have h : ∀ x : ZMod 2, -x = x := by decide
  exact h (g.coeff n)

private lemma X_pow_sub_one_eq_add (k : ℕ) :
    (X : (ZMod 2)[X]) ^ k - 1 = X ^ k + 1 := sub_eq_add_zmod2_poly _ _

private lemma X_pow_sub_one_separable {u : ℕ} (hu : Odd u) :
    Separable ((X : (ZMod 2)[X]) ^ u - 1) := by
  have hu_pos : 0 < u := hu.pos
  have hu_mod : (u : ZMod 2) = 1 := by
    rcases hu with ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have hderiv : derivative ((X : (ZMod 2)[X]) ^ u - 1) = X ^ (u - 1) := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, hu_mod, map_one, one_mul]
  rw [Separable, hderiv]
  refine ⟨(-1 : (ZMod 2)[X]), X, ?_⟩
  have hpow : X * (X : (ZMod 2)[X]) ^ (u - 1) = X ^ u := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hu_pos]
  calc (-1 : (ZMod 2)[X]) * ((X : (ZMod 2)[X]) ^ u - 1) + X * X ^ (u - 1)
      = (-1 : (ZMod 2)[X]) * (X ^ u - 1) + X ^ u := by rw [hpow]
    _ = 1 := by ring

private lemma cyclotomic_pairwise_coprime {u : ℕ} (hu : Odd u) :
    (u.divisors : Set ℕ).Pairwise (fun d₁ d₂ =>
      IsCoprime (cyclotomic d₁ (ZMod 2)) (cyclotomic d₂ (ZMod 2))) := by
  have hsep : Separable (∏ d ∈ u.divisors, cyclotomic d (ZMod 2)) := by
    rw [prod_cyclotomic_eq_X_pow_sub_one hu.pos (ZMod 2)]
    exact X_pow_sub_one_separable hu
  have hsq : Squarefree (∏ d ∈ u.divisors, cyclotomic d (ZMod 2)) := hsep.squarefree
  intro d₁ hd₁ d₂ hd₂ hne
  have hpair : cyclotomic d₁ (ZMod 2) * cyclotomic d₂ (ZMod 2) ∣
      ∏ d ∈ u.divisors, cyclotomic d (ZMod 2) := by
    have hsub : ({d₁, d₂} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 := Finset.prod_dvd_prod_of_subset ({d₁, d₂} : Finset ℕ) u.divisors
      (fun d => cyclotomic d (ZMod 2)) hsub
    rwa [Finset.prod_pair hne] at h1
  have hsq2 : Squarefree (cyclotomic d₁ (ZMod 2) * cyclotomic d₂ (ZMod 2)) :=
    hsq.squarefree_of_dvd hpair
  exact EuclideanDomain.isCoprime_of_dvd (fun h => hsq2.ne_zero (by rw [h.1, zero_mul]))
    (fun p hp _ hp1 hp2 => hp (hsq2 p (mul_dvd_mul hp1 hp2)))

private lemma X_pow_add_one_dvd_cyclotomic_mul_R {u : ℕ} (hu : Odd u)
    {ps : List ℕ} (hps : ∀ p : ℕ, p ∈ u.primeFactors → p ∈ ps) :
    (X : (ZMod 2)[X]) ^ u + 1 ∣
      cyclotomic u (ZMod 2) * (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod := by
  rw [← X_pow_sub_one_eq_add, ← prod_cyclotomic_eq_X_pow_sub_one hu.pos (ZMod 2)]
  have hu_mem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hu.pos.ne'⟩
  rw [← Finset.mul_prod_erase u.divisors (fun d => cyclotomic d (ZMod 2)) hu_mem]
  apply mul_dvd_mul_left
  have hcop : ((u.divisors.erase u : Finset ℕ) : Set ℕ).Pairwise
      (fun d₁ d₂ => IsCoprime (cyclotomic d₁ (ZMod 2)) (cyclotomic d₂ (ZMod 2))) :=
    (cyclotomic_pairwise_coprime hu).mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
  apply Finset.prod_dvd_of_coprime hcop
  intro d hd
  have hd_ne : d ≠ u := (Finset.mem_erase.mp hd).1
  have hd_dvd : d ∣ u := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  have hd_lt : d < u := lt_of_le_of_ne (Nat.le_of_dvd hu.pos hd_dvd) hd_ne
  have hq_ne1 : u / d ≠ 1 := by
    intro h1
    have := Nat.mul_div_cancel' hd_dvd
    rw [h1, mul_one] at this
    exact hd_ne this
  let p := (u / d).minFac
  have hp_prime : p.Prime := Nat.minFac_prime hq_ne1
  have hp_dvd_q : p ∣ u / d := Nat.minFac_dvd (u / d)
  have hp_dvd_u : p ∣ u := hp_dvd_q.trans (Nat.div_dvd_of_dvd hd_dvd)
  have hp_mem_pf : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_u, hu.pos.ne'⟩
  have hp_mem_ps : p ∈ ps := hps p hp_mem_pf
  have hd_dvd_up : d ∣ u / p := by
    obtain ⟨k, hk⟩ := hp_dvd_q
    have hmul : u = p * (d * k) := by
      calc u = d * (u / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = d * (p * k) := by rw [hk]
        _ = p * (d * k) := by ring
    exact ⟨k, by rw [hmul, Nat.mul_div_right _ hp_prime.pos]⟩
  have hup_pos : 0 < u / p := Nat.div_pos (Nat.le_of_dvd hu.pos hp_dvd_u) hp_prime.pos
  have hd_mem_up : d ∈ (u / p).divisors := Nat.mem_divisors.mpr ⟨hd_dvd_up, hup_pos.ne'⟩
  have h1 : cyclotomic d (ZMod 2) ∣ (X : (ZMod 2)[X]) ^ (u / p) + 1 := by
    rw [← X_pow_sub_one_eq_add, ← prod_cyclotomic_eq_X_pow_sub_one hup_pos (ZMod 2)]
    exact Finset.dvd_prod_of_mem _ hd_mem_up
  exact h1.trans (List.dvd_prod (List.mem_map_of_mem hp_mem_ps))

/- Bitmask representation of (ZMod 2)[X] / (X^u + 1). -/

private noncomputable def toPoly (u m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range u, if m.testBit i then (X : (ZMod 2)[X]) ^ i else 0

private lemma toPoly_coeff (u m i : ℕ) :
    (toPoly u m).coeff i = if i < u ∧ m.testBit i then 1 else 0 := by
  unfold toPoly
  rw [finsetSum_coeff]
  by_cases hi : i < u
  · rw [Finset.sum_eq_single i]
    · by_cases hb : m.testBit i
      · simp [hi, hb, coeff_X_pow]
      · simp [hi, hb]
    · intro j _ hji
      by_cases hb : m.testBit j
      · simp [hb, coeff_X_pow, hji.symm]
      · simp [hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · simp only [hi, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
    by_cases hb : m.testBit j
    · simp [hb, coeff_X_pow, hji.symm]
    · simp [hb]

private lemma toPoly_zero (u : ℕ) : toPoly u 0 = 0 := by
  ext i; simp [toPoly_coeff]

private lemma toPoly_one {u : ℕ} (hu : 0 < u) : toPoly u 1 = 1 := by
  ext i
  rw [toPoly_coeff, coeff_one]
  by_cases hi : i = 0
  · subst hi; simp [hu]
  · simp [hi, Nat.testBit_one_eq_true_iff_self_eq_zero]

private lemma toPoly_xor (u a b : ℕ) :
    toPoly u (a ^^^ b) = toPoly u a + toPoly u b := by
  ext i
  rw [coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff, Nat.testBit_xor]
  by_cases hi : i < u
  · simp only [hi, true_and]
    cases a.testBit i <;> cases b.testBit i <;> decide
  · simp [hi]

private lemma toPoly_eq_zero_of_lt {u m : ℕ} (hm : m < 2 ^ u) (h0 : toPoly u m = 0) : m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < u
  · have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h0
    rw [toPoly_coeff, coeff_zero] at hc
    simp only [hi, true_and] at hc
    cases hb : m.testBit i
    · rfl
    · rw [hb] at hc; simp at hc
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma toPoly_eq_zero_of_dvd {u m : ℕ} (hu : 0 < u) (hm : m < 2 ^ u)
    (hdvd : (X : (ZMod 2)[X]) ^ u + 1 ∣ toPoly u m) : m = 0 := by
  apply toPoly_eq_zero_of_lt hm
  by_contra hne
  have hdeg_le : (toPoly u m).natDegree < u := by
    rw [natDegree_lt_iff_degree_lt hne]
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    rw [toPoly_coeff]
    simp [not_lt.mpr hi]
  have hdeg_div : ((X : (ZMod 2)[X]) ^ u + 1).natDegree = u := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow u
    · rw [natDegree_one, natDegree_X_pow]; exact hu
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  omega

/- O(1) cyclic rotation mod 2^u representing multiplication by X^k mod (X^u + 1). -/

private def rot (u k m : ℕ) : ℕ :=
  let r := k % u
  if r = 0 then m
  else
    let a := m / 2 ^ (u - r)
    let b := m % 2 ^ (u - r)
    b * 2 ^ r + a

private lemma rot_lt {u k m : ℕ} (hu : 0 < u) (hm : m < 2 ^ u) : rot u k m < 2 ^ u := by
  unfold rot
  dsimp only
  split_ifs with hr
  · exact hm
  · have hru : k % u < u := Nat.mod_lt k hu
    have hsplit : 2 ^ u = 2 ^ (u - k % u) * 2 ^ (k % u) := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hru)]
    have ha : m / 2 ^ (u - k % u) < 2 ^ (k % u) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _), mul_comm, ← hsplit]
      exact hm
    have hb : m % 2 ^ (u - k % u) + 1 ≤ 2 ^ (u - k % u) :=
      Nat.mod_lt m (pow_pos (by decide) _)
    calc m % 2 ^ (u - k % u) * 2 ^ (k % u) + m / 2 ^ (u - k % u)
        < m % 2 ^ (u - k % u) * 2 ^ (k % u) + 2 ^ (k % u) := Nat.add_lt_add_left ha _
      _ = (m % 2 ^ (u - k % u) + 1) * 2 ^ (k % u) := by ring
      _ ≤ 2 ^ (u - k % u) * 2 ^ (k % u) := Nat.mul_le_mul_right _ hb
      _ = 2 ^ u := hsplit.symm

private lemma testBit_mul_pow_add {a b r i : ℕ} (ha : a < 2 ^ r) :
    (b * 2 ^ r + a).testBit i = if i < r then a.testBit i else b.testBit (i - r) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit]
  simp only [Nat.shiftRight_eq_div_pow]
  by_cases hi : i < r
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ r = 2 ^ i * 2 ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have hdiv : (b * 2 ^ r + a) / 2 ^ i = b * 2 ^ (r - i) + a / 2 ^ i := by
      rw [hpow, show b * (2 ^ i * 2 ^ (r - i)) + a = a + (b * 2 ^ (r - i)) * 2 ^ i by ring,
        Nat.add_mul_div_right _ _ (pow_pos (by decide) i), Nat.add_comm]
    rw [hdiv]
    have heven : 2 ∣ b * 2 ^ (r - i) := by
      have h2 : 2 ∣ 2 ^ (r - i) := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_right h2 b
    obtain ⟨t, ht⟩ := heven
    rw [ht, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mul_add_mod]
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ r * 2 ^ (i - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv1 : (b * 2 ^ r + a) / 2 ^ r = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide) r),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv1]

private lemma toPoly_rot_equiv {u k m : ℕ} (hu : 0 < u) (hm : m < 2 ^ u) :
    (X : (ZMod 2)[X]) ^ u + 1 ∣ toPoly u (rot u k m) + X ^ k * toPoly u m := by
  have hmod_X : (X : (ZMod 2)[X]) ^ u + 1 ∣ X ^ k + X ^ (k % u) := by
    have hk : k = u * (k / u) + k % u := (Nat.div_add_mod k u).symm
    have hpow_dvd : (X : (ZMod 2)[X]) ^ u + 1 ∣ (X ^ u) ^ (k / u) + 1 := by
      rw [← sub_eq_add_zmod2_poly, ← sub_eq_add_zmod2_poly]
      simpa [one_pow] using sub_dvd_pow_sub_pow ((X : (ZMod 2)[X]) ^ u) 1 (k / u)
    have hfac : (X : (ZMod 2)[X]) ^ k + X ^ (k % u) =
        X ^ (k % u) * ((X ^ u) ^ (k / u) + 1) := by
      nth_rw 1 [hk]
      rw [pow_add, pow_mul]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hpow_dvd _
  have hstep : (X : (ZMod 2)[X]) ^ u + 1 ∣ toPoly u (rot u k m) + X ^ (k % u) * toPoly u m := by
    unfold rot
    dsimp only
    by_cases hr : k % u = 0
    · simp only [hr, ↓reduceIte, pow_zero, one_mul]
      have hself : toPoly u m + toPoly u m = 0 := by
        rw [← sub_eq_add_zmod2_poly, sub_self]
      rw [hself]
      exact dvd_zero _
    · simp only [hr, ↓reduceIte]
      set r := k % u
      have hru : r < u := Nat.mod_lt k hu
      set a := m / 2 ^ (u - r)
      set b := m % 2 ^ (u - r)
      have ha_lt : a < 2 ^ r := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _), ← pow_add, Nat.add_sub_cancel' (le_of_lt hru)]
        exact hm
      have hb_lt : b < 2 ^ (u - r) := Nat.mod_lt m (pow_pos (by decide) _)
      have hm_eq : m = a * 2 ^ (u - r) + b := by
        rw [mul_comm]
        exact (Nat.div_add_mod m (2 ^ (u - r))).symm
      have hpa : toPoly u m = X ^ (u - r) * toPoly r a + toPoly (u - r) b := by
        ext i
        rw [toPoly_coeff, coeff_add, coeff_X_pow_mul', toPoly_coeff, toPoly_coeff]
        rw [hm_eq, testBit_mul_pow_add hb_lt]
        by_cases hi : i < u - r
        · have hiu : i < u := by omega
          simp [hi, hiu, not_le.mpr hi]
        · have hle : u - r ≤ i := by omega
          by_cases hiu : i < u
          · have hir : i - (u - r) < r := by omega
            simp [hi, hle, hiu, hir]
          · have hir : ¬ i - (u - r) < r := by omega
            simp [hi, hle, hiu, hir]
      have hprot : toPoly u (b * 2 ^ r + a) = X ^ r * toPoly (u - r) b + toPoly r a := by
        ext i
        rw [toPoly_coeff, coeff_add, coeff_X_pow_mul', toPoly_coeff, toPoly_coeff]
        rw [testBit_mul_pow_add ha_lt]
        by_cases hi : i < r
        · have hiu : i < u := by omega
          simp [hi, hiu, not_le.mpr hi]
        · have hle : r ≤ i := by omega
          by_cases hiu : i < u
          · have hir : i - r < u - r := by omega
            simp [hi, hle, hiu, hir]
          · have hir : ¬ i - r < u - r := by omega
            simp [hi, hle, hiu, hir]
      rw [hpa, hprot]
      have hid : (X : (ZMod 2)[X]) ^ r * toPoly (u - r) b + toPoly r a +
          X ^ r * (X ^ (u - r) * toPoly r a + toPoly (u - r) b) =
          (X ^ u + 1) * toPoly r a := by
        have hpow_ur : (X : (ZMod 2)[X]) ^ r * X ^ (u - r) = X ^ u := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hru)]
        have h2b : (X : (ZMod 2)[X]) ^ r * toPoly (u - r) b + X ^ r * toPoly (u - r) b = 0 := by
          rw [← sub_eq_add_zmod2_poly, sub_self]
        calc X ^ r * toPoly (u - r) b + toPoly r a +
              X ^ r * (X ^ (u - r) * toPoly r a + toPoly (u - r) b)
            = (X ^ r * toPoly (u - r) b + X ^ r * toPoly (u - r) b) +
              (X ^ r * X ^ (u - r)) * toPoly r a + toPoly r a := by ring
          _ = 0 + X ^ u * toPoly r a + toPoly r a := by rw [h2b, hpow_ur]
          _ = (X ^ u + 1) * toPoly r a := by ring
      rw [hid]
      exact dvd_mul_right _ _
  have hcomb : toPoly u (rot u k m) + X ^ k * toPoly u m =
      (toPoly u (rot u k m) + X ^ (k % u) * toPoly u m) +
      (X ^ k + X ^ (k % u)) * toPoly u m := by
    have h2 : (X : (ZMod 2)[X]) ^ (k % u) * toPoly u m + X ^ (k % u) * toPoly u m = 0 := by
      rw [← sub_eq_add_zmod2_poly, sub_self]
    calc toPoly u (rot u k m) + X ^ k * toPoly u m
        = toPoly u (rot u k m) + X ^ k * toPoly u m +
          (X ^ (k % u) * toPoly u m + X ^ (k % u) * toPoly u m) := by rw [h2, add_zero]
      _ = (toPoly u (rot u k m) + X ^ (k % u) * toPoly u m) +
          (X ^ k + X ^ (k % u)) * toPoly u m := by ring
  rw [hcomb]
  exact dvd_add hstep (dvd_mul_of_dvd_left hmod_X _)

/- Exact bitmask step for P_t(X) and multiplication by R_u(X) mod (X^u + 1). -/

private lemma xor_lt_two_pow {u a b : ℕ} (ha : a < 2 ^ u) (hb : b < 2 ^ u) :
    (a ^^^ b) < 2 ^ u := Nat.xor_lt_two_pow ha hb

private def termBit (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      let prev := termBit u n
      rot u 1 prev ^^^ rot u (2 * (n + 1) + 1) prev

private lemma termBit_lt {u : ℕ} (hu : 0 < u) : ∀ n, termBit u n < 2 ^ u
  | 0 => Nat.one_lt_two_pow hu.ne'
  | n + 1 => xor_lt_two_pow (rot_lt hu (termBit_lt hu n)) (rot_lt hu (termBit_lt hu n))

private lemma termBit_equiv {u : ℕ} (hu : 0 < u) : ∀ n,
    (X : (ZMod 2)[X]) ^ u + 1 ∣
      toPoly u (termBit u n) + ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
  | 0 => by
      simp only [termBit, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty]
      rw [toPoly_one hu]
      have : (1 : (ZMod 2)[X]) + 1 = 0 := by rw [← sub_eq_add_zmod2_poly, sub_self]
      rw [this]; exact dvd_zero _
  | n + 1 => by
      have ih := termBit_equiv hu n
      have hlt := termBit_lt hu n
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hsq : (1 + (X : (ZMod 2)[X]) ^ (n + 1)) ^ 2 = 1 + X ^ (2 * (n + 1)) := by
        have h2 : (2 : (ZMod 2)[X]) = 0 := by
          rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
        calc (1 + (X : (ZMod 2)[X]) ^ (n + 1)) ^ 2
            = 1 + 2 * X ^ (n + 1) + (X ^ (n + 1)) ^ 2 := by ring
          _ = 1 + 0 * X ^ (n + 1) + X ^ (2 * (n + 1)) := by
              rw [h2, ← pow_mul, mul_comm (n + 1) 2]
          _ = 1 + X ^ (2 * (n + 1)) := by ring
      have hfac : (X : (ZMod 2)[X]) * (1 + X ^ (n + 1)) ^ 2 = X ^ 1 + X ^ (2 * (n + 1) + 1) := by
        rw [hsq]; ring
      rw [hfac]
      change (X : (ZMod 2)[X]) ^ u + 1 ∣
        toPoly u (rot u 1 (termBit u n) ^^^ rot u (2 * (n + 1) + 1) (termBit u n)) +
          (X ^ 1 + X ^ (2 * (n + 1) + 1)) * ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
      rw [toPoly_xor]
      have hr1 := toPoly_rot_equiv hu hlt (k := 1)
      have hr2 := toPoly_rot_equiv hu hlt (k := 2 * (n + 1) + 1)
      have hmul := dvd_mul_of_dvd_right ih (X ^ 1 + X ^ (2 * (n + 1) + 1))
      have hcomb : toPoly u (rot u 1 (termBit u n)) + toPoly u (rot u (2 * (n + 1) + 1) (termBit u n)) +
          (X ^ 1 + X ^ (2 * (n + 1) + 1)) * ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2 =
          (toPoly u (rot u 1 (termBit u n)) + X ^ 1 * toPoly u (termBit u n)) +
          (toPoly u (rot u (2 * (n + 1) + 1) (termBit u n)) + X ^ (2 * (n + 1) + 1) * toPoly u (termBit u n)) +
          (X ^ 1 + X ^ (2 * (n + 1) + 1)) *
            (toPoly u (termBit u n) + ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) := by
        have h2a : (X : (ZMod 2)[X]) ^ 1 * toPoly u (termBit u n) + X ^ 1 * toPoly u (termBit u n) = 0 := by
          rw [← sub_eq_add_zmod2_poly, sub_self]
        have h2b : (X : (ZMod 2)[X]) ^ (2 * (n + 1) + 1) * toPoly u (termBit u n) +
            X ^ (2 * (n + 1) + 1) * toPoly u (termBit u n) = 0 := by
          rw [← sub_eq_add_zmod2_poly, sub_self]
        calc toPoly u (rot u 1 (termBit u n)) + toPoly u (rot u (2 * (n + 1) + 1) (termBit u n)) +
              (X ^ 1 + X ^ (2 * (n + 1) + 1)) * ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
            = toPoly u (rot u 1 (termBit u n)) + toPoly u (rot u (2 * (n + 1) + 1) (termBit u n)) +
              (X ^ 1 + X ^ (2 * (n + 1) + 1)) * ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2 +
              (X ^ 1 * toPoly u (termBit u n) + X ^ 1 * toPoly u (termBit u n)) +
              (X ^ (2 * (n + 1) + 1) * toPoly u (termBit u n) +
                X ^ (2 * (n + 1) + 1) * toPoly u (termBit u n)) := by rw [h2a, h2b, add_zero, add_zero]
          _ = _ := by ring
      rw [hcomb]
      exact dvd_add (dvd_add hr1 hr2) hmul

private def sumBit (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => sumBit u t ^^^ termBit u t

private lemma sumBit_lt {u : ℕ} (hu : 0 < u) : ∀ t, sumBit u t < 2 ^ u
  | 0 => pow_pos (by decide) u
  | t + 1 => xor_lt_two_pow (sumBit_lt hu t) (termBit_lt hu t)

private lemma sumBit_equiv {u : ℕ} (hu : 0 < u) : ∀ t,
    (X : (ZMod 2)[X]) ^ u + 1 ∣
      toPoly u (sumBit u t) +
        ∑ n ∈ Finset.range t, ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
  | 0 => by
      simp only [sumBit, Finset.range_zero, Finset.sum_empty, toPoly_zero, add_zero]
      exact dvd_zero _
  | t + 1 => by
      rw [sumBit, toPoly_xor, Finset.sum_range_succ]
      have h1 := sumBit_equiv hu t
      have h2 := termBit_equiv hu t
      have hcomb : toPoly u (sumBit u t) + toPoly u (termBit u t) +
          ((∑ n ∈ Finset.range t, ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) +
            ∏ j ∈ Finset.Icc 1 t, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) =
          (toPoly u (sumBit u t) +
            ∑ n ∈ Finset.range t, ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) +
          (toPoly u (termBit u t) +
            ∏ j ∈ Finset.Icc 1 t, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) := by ring
      rw [hcomb]
      exact dvd_add h1 h2

private def mulRBit (u : ℕ) (ps : List ℕ) (v : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc ^^^ rot u (u / p) acc) v

private lemma mulRBit_lt {u : ℕ} (hu : 0 < u) : ∀ ps v, v < 2 ^ u → mulRBit u ps v < 2 ^ u
  | [], _, hv => hv
  | _ :: ps, _, hv => mulRBit_lt hu ps _ (xor_lt_two_pow hv (rot_lt hu hv))

private lemma mulRBit_equiv {u : ℕ} (hu : 0 < u) :
    ∀ ps v, v < 2 ^ u →
      (X : (ZMod 2)[X]) ^ u + 1 ∣
        toPoly u (mulRBit u ps v) +
          toPoly u v * (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod
  | [], v, _ => by
      simp only [mulRBit, List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
      have : toPoly u v + toPoly u v = 0 := by rw [← sub_eq_add_zmod2_poly, sub_self]
      rw [this]; exact dvd_zero _
  | p :: ps, v, hv => by
      simp only [mulRBit, List.foldl_cons, List.map_cons, List.prod_cons]
      set v' := v ^^^ rot u (u / p) v
      have hv' : v' < 2 ^ u := xor_lt_two_pow hv (rot_lt hu hv)
      have h1 := mulRBit_equiv hu ps v' hv'
      have hr := toPoly_rot_equiv hu hv (k := u / p)
      have hstep : (X : (ZMod 2)[X]) ^ u + 1 ∣
          toPoly u v' + toPoly u v * (X ^ (u / p) + 1) := by
        rw [show v' = v ^^^ rot u (u / p) v from rfl, toPoly_xor]
        have h2v : toPoly u v + toPoly u v = 0 := by rw [← sub_eq_add_zmod2_poly, sub_self]
        have hid : toPoly u v + toPoly u (rot u (u / p) v) + toPoly u v * (X ^ (u / p) + 1) =
            toPoly u (rot u (u / p) v) + X ^ (u / p) * toPoly u v := by
          calc toPoly u v + toPoly u (rot u (u / p) v) + toPoly u v * (X ^ (u / p) + 1)
              = (toPoly u v + toPoly u v) + toPoly u (rot u (u / p) v) + X ^ (u / p) * toPoly u v := by ring
            _ = toPoly u (rot u (u / p) v) + X ^ (u / p) * toPoly u v := by rw [h2v, zero_add]
        rw [hid]
        exact hr
      have hmul := dvd_mul_of_dvd_left hstep (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod
      have hcomb : toPoly u (mulRBit u ps v') +
          toPoly u v * ((X ^ (u / p) + 1) * (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod) =
          (toPoly u (mulRBit u ps v') +
            toPoly u v' * (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod) +
          (toPoly u v' + toPoly u v * (X ^ (u / p) + 1)) *
            (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod := by
        set Q := (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod
        have h2 : toPoly u v' * Q + toPoly u v' * Q = 0 := by
          rw [← sub_eq_add_zmod2_poly, sub_self]
        calc toPoly u (mulRBit u ps v') + toPoly u v * ((X ^ (u / p) + 1) * Q)
            = toPoly u (mulRBit u ps v') + toPoly u v * ((X ^ (u / p) + 1) * Q) +
              (toPoly u v' * Q + toPoly u v' * Q) := by rw [h2, add_zero]
          _ = (toPoly u (mulRBit u ps v') + toPoly u v' * Q) +
              (toPoly u v' + toPoly u v * (X ^ (u / p) + 1)) * Q := by ring
      change (X : (ZMod 2)[X]) ^ u + 1 ∣
        toPoly u (mulRBit u ps v') +
          toPoly u v * ((X ^ (u / p) + 1) * (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod)
      rw [hcomb]
      exact dvd_add h1 hmul

/- Computable prime-factor list + single-pass scanner over all t for a fixed u. -/

private def primeFactorsList (u : ℕ) : List ℕ :=
  (List.range (u + 1)).filter (fun p => decide (p.Prime ∧ p ∣ u))

private lemma mem_primeFactorsList {u p : ℕ} (hp : p ∈ u.primeFactors) :
    p ∈ primeFactorsList u := by
  unfold primeFactorsList
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpos : 0 < u := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hpos hdvd), hp', hdvd⟩

private def checkLoop (u tot : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, t, s, term =>
      let s' := s ^^^ term
      let ok := if 5 ≤ t ∧ 2 * tot ≤ t * t - 1 then mulRBit u ps s' != 0 else true
      let term' := rot u 1 term ^^^ rot u (2 * t + 1) term
      ok && checkLoop u tot ps steps (t + 1) s' term'

private lemma checkLoop_spec (u tot : ℕ) (ps : List ℕ) :
    ∀ steps t0,
      checkLoop u tot ps steps t0 (sumBit u (t0 - 1)) (termBit u (t0 - 1)) = true →
      1 ≤ t0 →
      ∀ t, t0 ≤ t → t < t0 + steps → 5 ≤ t → 2 * tot ≤ t * t - 1 →
        mulRBit u ps (sumBit u t) ≠ 0 := by
  intro steps
  induction steps with
  | zero => intro t0 _ _ t h1 h2; omega
  | succ steps ih =>
    intro t0 hok ht0 t ht1 ht2 h5 htot
    unfold checkLoop at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hcur, hnext⟩
    have hsum_eq : sumBit u (t0 - 1) ^^^ termBit u (t0 - 1) = sumBit u t0 := by
      obtain ⟨m, rfl⟩ : ∃ m, t0 = m + 1 := ⟨t0 - 1, by omega⟩
      rfl
    have hterm_eq : rot u 1 (termBit u (t0 - 1)) ^^^ rot u (2 * t0 + 1) (termBit u (t0 - 1)) =
        termBit u t0 := by
      obtain ⟨m, rfl⟩ : ∃ m, t0 = m + 1 := ⟨t0 - 1, by omega⟩
      rfl
    rw [hsum_eq, hterm_eq] at hnext
    rw [hsum_eq] at hcur
    by_cases hteq : t = t0
    · subst hteq
      simp only [h5, htot, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hcur
      exact hcur
    · exact ih (t0 + 1) (by simpa only [Nat.add_sub_cancel] using hnext) (by omega)
        t (by omega) (by omega) h5 htot

private def checkU (u : ℕ) : Bool :=
  if u % 2 = 1 ∧ 7 ≤ u ∧ ¬ u.Prime then
    checkLoop u u.totient (primeFactorsList u) (u - 2) 1 0 1
  else true

private lemma all_u_checked : ∀ u ∈ Finset.Icc 7 300, checkU u = true := by
  decide +kernel

private lemma main_proof : OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u t hu hodd h7 hnotp h5 ht2 htot hdvd
  have hmem : u ∈ Finset.Icc 7 300 := Finset.mem_Icc.mpr ⟨h7, hu⟩
  have hchk := all_u_checked u hmem
  unfold checkU at hchk
  have hcond : u % 2 = 1 ∧ 7 ≤ u ∧ ¬ u.Prime := ⟨Nat.odd_iff.mp hodd, h7, hnotp⟩
  rw [if_pos hcond] at hchk
  have htot' : 2 * u.totient ≤ t * t - 1 := by simpa [sq] using htot
  have hnz : mulRBit u (primeFactorsList u) (sumBit u t) ≠ 0 :=
    checkLoop_spec u u.totient (primeFactorsList u) (u - 2) 1 hchk le_rfl
      t (by omega) (by omega) h5 htot'
  have hphi_dvd : cyclotomic u (ZMod 2) ∣
      ∑ n ∈ Finset.range t, ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2 :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdvd
  set ps := primeFactorsList u
  set R := (ps.map (fun p => (X : (ZMod 2)[X]) ^ (u / p) + 1)).prod
  set P := ∑ n ∈ Finset.range t, ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
  have hXu_dvd_PR : (X : (ZMod 2)[X]) ^ u + 1 ∣ P * R :=
    (X_pow_add_one_dvd_cyclotomic_mul_R hodd (fun p hp => mem_primeFactorsList hp)).trans
      (mul_dvd_mul_right hphi_dvd R)
  have hu_pos : 0 < u := by omega
  have hs_lt := sumBit_lt hu_pos t
  have hs_eq := sumBit_equiv hu_pos t
  have hr_eq := mulRBit_equiv hu_pos ps _ hs_lt
  have hmul_eq : (X : (ZMod 2)[X]) ^ u + 1 ∣
      toPoly u (mulRBit u ps (sumBit u t)) + P * R := by
    have h1 := dvd_add hr_eq (dvd_mul_of_dvd_left hs_eq R)
    set S := toPoly u (sumBit u t)
    set M := toPoly u (mulRBit u ps (sumBit u t))
    have h2 : S * R + S * R = 0 := by rw [← sub_eq_add_zmod2_poly, sub_self]
    have hcomb : (M + S * R) + (S + P) * R = M + P * R := by
      calc (M + S * R) + (S + P) * R = M + (S * R + S * R) + P * R := by ring
        _ = M + P * R := by rw [h2, add_zero]
    rwa [hcomb] at h1
  have hXu_dvd_M : (X : (ZMod 2)[X]) ^ u + 1 ∣ toPoly u (mulRBit u ps (sumBit u t)) := by
    have h1 := dvd_add hmul_eq hXu_dvd_PR
    set M := toPoly u (mulRBit u ps (sumBit u t))
    have h2 : P * R + P * R = 0 := by rw [← sub_eq_add_zmod2_poly, sub_self]
    have hcomb : M + P * R + P * R = M := by
      calc M + P * R + P * R = M + (P * R + P * R) := by ring
        _ = M := by rw [h2, add_zero]
    rwa [hcomb] at h1
  exact hnz (toPoly_eq_zero_of_dvd hu_pos (mulRBit_lt hu_pos ps _ hs_lt) hXu_dvd_M)

end OMA.Mo262380_CyclotomicGF2_Proof

theorem OMA.solution : OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.Mo262380_CyclotomicGF2_Proof.main_proof
