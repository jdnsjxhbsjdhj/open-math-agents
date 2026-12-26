import OMAReductions.R_oeis_a221671_R1

namespace OMA.P_oeis_a221671_R1_H1

open OMA.S_oeis_a221671 OMA.R_oeis_a221671_R1

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  have h := Nat.mod_lt n (by decide : 0 < 2)
  rw [sq, Nat.mul_mod]
  interval_cases hm : n % 2 <;> decide

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have h := Nat.mod_lt n (by decide : 0 < 4)
  rw [sq, Nat.mul_mod]
  interval_cases hm : n % 4 <;> omega

private lemma sq_add_sq_mod_three {A D : ℕ} (h : (A ^ 2 + D ^ 2) % 3 = 0) :
    A % 3 = 0 ∧ D % 3 = 0 := by
  have hA := Nat.mod_lt A (by decide : 0 < 3)
  have hD := Nat.mod_lt D (by decide : 0 < 3)
  have h1 : A ^ 2 % 3 = (A % 3) * (A % 3) % 3 := by rw [sq, Nat.mul_mod]
  have h2 : D ^ 2 % 3 = (D % 3) * (D % 3) % 3 := by rw [sq, Nat.mul_mod]
  rw [Nat.add_mod, h1, h2] at h
  interval_cases hAm : A % 3 <;> interval_cases hDm : D % 3 <;> simp_all

/-- If `a` and `b` are coprime natural numbers whose product is a square `c ^ 2`,
then both `a` and `b` are squares. -/
private lemma exists_sq_of_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b)
    (hmul : a * b = c ^ 2) : (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) := by
  have h1 : ∀ {x y z : ℕ}, Nat.Coprime x y → x * y = z ^ 2 → ∃ u : ℕ, x = u ^ 2 := by
    intro x y z hxy heq
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact ⟨0, by norm_num⟩
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [mul_zero] at heq
      have hz : z = 0 := by nlinarith
      subst hz
      simp only [Nat.coprime_zero_right] at hxy
      exact ⟨1, by omega⟩
    have hz0 : z ≠ 0 := by
      intro hz
      subst hz
      have := Nat.mul_pos hx hy
      omega
    have heven : ∀ p : ℕ, Even (x.factorization p) := by
      intro p
      by_cases hp : p.Prime
      · have hfac : (x * y).factorization p = (z ^ 2).factorization p := by rw [heq]
        rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul] at hfac
        by_cases hpx : p ∣ x
        · have hpy : ¬ p ∣ y := fun h => hp.not_dvd_one (hxy ▸ Nat.dvd_gcd hpx h)
          have hy0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
          rw [hy0, add_zero] at hfac
          exact ⟨z.factorization p, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hpx]
          exact ⟨0, rfl⟩
      · rw [Nat.factorization_eq_zero_of_not_prime x hp]
        exact ⟨0, rfl⟩
    refine ⟨x.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
    rw [sq, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun p _ => ?_
    rw [← pow_add]
    obtain ⟨m, hm⟩ := heven p
    congr 1
    omega
  exact ⟨h1 hcop hmul, h1 hcop.symm (mul_comm a b ▸ hmul)⟩

/-- If `x * y = z * w` with `Coprime x y` and `Coprime z w`, then `p = gcd x z`, `q = gcd x w`,
`r = gcd y z`, `s = gcd y w` give a pairwise-coprime product factorization. -/
private lemma factor_coprime_mul_eq {x y z w : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w) (heq : x * y = z * w) :
    let p := Nat.gcd x z
    let q := Nat.gcd x w
    let r := Nat.gcd y z
    let s := Nat.gcd y w
    0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧
    x = p * q ∧ y = r * s ∧ z = p * r ∧ w = q * s ∧
    Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime p s ∧
    Nat.Coprime q r ∧ Nat.Coprime q s ∧ Nat.Coprime r s := by
  intro p q r s
  have hgcd_mul : ∀ {a b c : ℕ}, 0 < a → Nat.Coprime b c → a ∣ b * c → a = Nat.gcd a b * Nat.gcd a c := by
    intro a b c ha hbc hdvd
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
    have hcop_ab' : Nat.Coprime a' b' := by
      have h1 : g * Nat.gcd a' b' = g * 1 := by
        rw [← Nat.gcd_mul_left, ← ha', ← hb', mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have ha'_dvd : a' ∣ b' * c := by
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
      calc g * (b' * c) = (g * b') * c := by ring
        _ = b * c := by rw [← hb']
        _ = a * k := hk
        _ = g * (a' * k) := by rw [ha']; ring
    have ha'_c : a' ∣ c := hcop_ab'.dvd_of_dvd_mul_left ha'_dvd
    have ha'_gcd : a' ∣ Nat.gcd a c := Nat.dvd_gcd ⟨g, by rw [ha', mul_comm]⟩ ha'_c
    have hcop_g : Nat.Coprime g (Nat.gcd a c) :=
      hbc.coprime_dvd_left (Nat.gcd_dvd_right a b) |>.coprime_dvd_right (Nat.gcd_dvd_right a c)
    apply Nat.dvd_antisymm
    · conv_lhs => rw [ha']
      exact mul_dvd_mul_left g ha'_gcd
    · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a c)
  have hxpq : x = p * q := hgcd_mul hx hzw ⟨y, heq.symm⟩
  have hyrs : y = r * s := hgcd_mul hy hzw ⟨x, by rw [mul_comm y x, heq]⟩
  have hzpr : z = p * r := by
    have := hgcd_mul hz hxy ⟨w, heq⟩
    simpa only [p, r, Nat.gcd_comm] using this
  have hwqs : w = q * s := by
    have := hgcd_mul hw hxy ⟨z, by rw [mul_comm w z, ← heq]⟩
    simpa only [q, s, Nat.gcd_comm] using this
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hxpq; omega)
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hxpq; omega)
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hyrs; omega)
  have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hyrs; omega)
  have hpq : Nat.Coprime p q :=
    hzw.coprime_dvd_left (Nat.gcd_dvd_right x z) |>.coprime_dvd_right (Nat.gcd_dvd_right x w)
  have hpr : Nat.Coprime p r :=
    hxy.coprime_dvd_left (Nat.gcd_dvd_left x z) |>.coprime_dvd_right (Nat.gcd_dvd_left y z)
  have hps : Nat.Coprime p s :=
    hxy.coprime_dvd_left (Nat.gcd_dvd_left x z) |>.coprime_dvd_right (Nat.gcd_dvd_left y w)
  have hqr : Nat.Coprime q r :=
    hxy.coprime_dvd_left (Nat.gcd_dvd_left x w) |>.coprime_dvd_right (Nat.gcd_dvd_left y z)
  have hqs : Nat.Coprime q s :=
    hxy.coprime_dvd_left (Nat.gcd_dvd_left x w) |>.coprime_dvd_right (Nat.gcd_dvd_left y w)
  have hrs : Nat.Coprime r s :=
    hzw.coprime_dvd_left (Nat.gcd_dvd_right y z) |>.coprime_dvd_right (Nat.gcd_dvd_right y w)
  exact ⟨hp, hq, hr, hs, hxpq, hyrs, hzpr, hwqs, hpq, hpr, hps, hqr, hqs, hrs⟩

/-- Primitive Pythagorean triple parametrization for `X ^ 2 + Y ^ 2 = Z ^ 2` with `X` odd,
`Y` even, `0 < X`, `0 < Y`, `Coprime X Y`. -/
private lemma pyth_param {X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y) (hXodd : X % 2 = 1)
    (hYeven : Y % 2 = 0) (hcop : Nat.Coprime X Y) (heq : X ^ 2 + Y ^ 2 = Z ^ 2) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ (u + v) % 2 = 1 ∧
      X = u ^ 2 - v ^ 2 ∧ Y = 2 * u * v ∧ Z = u ^ 2 + v ^ 2 := by
  have hZgt : X < Z := by nlinarith
  have hZodd : Z % 2 = 1 := by
    have h1 : (X ^ 2 + Y ^ 2) % 2 = Z ^ 2 % 2 := congrArg (· % 2) heq
    have h2 : X ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hXodd]
    have h3 : Y ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hYeven]
    have h4 : Z ^ 2 % 2 = 1 := by omega
    by_contra hZ
    have hZ0 : Z % 2 = 0 := by omega
    rw [sq, Nat.mul_mod, hZ0] at h4
    omega
  set a := (Z + X) / 2
  set b := (Z - X) / 2
  set y' := Y / 2
  have ha2 : 2 * a = Z + X := by omega
  have hb2 : 2 * b = Z - X := by omega
  have hy2 : 2 * y' = Y := by omega
  have hmul : a * b = y' ^ 2 := by
    zify [hZgt.le] at ha2 hb2 hy2 heq ⊢
    nlinarith only [ha2, hb2, hy2, heq]
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd a b
    have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have hgX : g ∣ X := by
      have : X = a - b := by omega
      rw [this]
      exact Nat.dvd_sub hga hgb
    have hgY2 : g ∣ y' ^ 2 := hmul ▸ dvd_mul_of_dvd_left hga b
    have hgY' : g ∣ Y := by
      have hsub : g ∣ Y ^ 2 := by
        have : Y ^ 2 = 4 * y' ^ 2 := by nlinarith
        rw [this]
        exact dvd_mul_of_dvd_right hgY2 4
      -- since Coprime g X? Wait: g | X and g | Y^2, so gcd(g, Y) | gcd(X, Y) = 1
      -- Actually g | a + b = Z, and if prime p | g then p | X and p | Y^2 => p | Y => p | 1.
      by_contra hnd
      -- wait: directly show g = 1 from g | X and g | Y^2!
      exact absurd (by
        have hcg : Nat.Coprime g Y := hcop.coprime_dvd_left hgX
        have hcg2 : Nat.Coprime g (Y ^ 2) := hcg.pow_right 2
        have hg1 : g = 1 := Nat.eq_one_of_dvd_one (hcg2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hsub)
        rw [hg1]
        exact one_dvd Y) hnd
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgX hgY')
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_sq_of_coprime_mul_eq_sq hcop_ab hmul
  have hb_pos : 0 < b := by omega
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h] at hv; omega)
  have hba : b < a := by omega
  have hu_gt : v < u := by
    have hsq : v ^ 2 < u ^ 2 := by omega
    nlinarith only [hsq]
  have hcop_uv : Nat.Coprime u v := by
    rw [hu, hv] at hcop_ab
    exact (hcop_ab.coprime_dvd_left ⟨u, by ring⟩).coprime_dvd_right ⟨v, by ring⟩
  have hXeq : X = u ^ 2 - v ^ 2 := by omega
  have hZeq : Z = u ^ 2 + v ^ 2 := by omega
  have hy'eq : y' = u * v := by
    have hsq : y' ^ 2 = (u * v) ^ 2 := by
      rw [← hmul, hu, hv]; ring
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hYeq : Y = 2 * u * v := by rw [← hy2, hy'eq]; ring
  have huv_odd : (u + v) % 2 = 1 := by
    have hX1 : (u ^ 2 - v ^ 2) % 2 = 1 := hXeq ▸ hXodd
    have hsub : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu_gt.le 2
    have h2 : (u ^ 2) % 2 ≠ (v ^ 2) % 2 := by omega
    rw [sq_mod_two, sq_mod_two] at h2
    omega
  exact ⟨u, v, hv_pos, hu_gt, hcop_uv, huv_odd, hXeq, hYeq, hZeq⟩

/-- No positive pairwise-coprime `(A, D)` with `A` odd, `D` even can satisfy both
`A ^ 2 + D ^ 2 = C ^ 2` and `A ^ 2 + 4 * D ^ 2 = B ^ 2`, combined with the symmetric
descent system `p ^ 2 + V ^ 2 = s ^ 2 + U ^ 2` and `p * s = 2 * U * V`. -/
private lemma no_descent_system :
    ∀ N p s U V : ℕ, p * s = N →
      0 < s → s < p → 0 < V → V < U →
      Nat.Coprime p s → Nat.Coprime U V →
      (p + s) % 2 = 1 → (U + V) % 2 = 1 →
      p ^ 2 + V ^ 2 = s ^ 2 + U ^ 2 → p * s = 2 * U * V → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro p s U V hN hs hsp hV hVU hps hUV hps_odd hUV_odd hsq hmul
    -- Helper: from A^2 + D^2 = C^2 and A^2 + (2*D)^2 = B^2 (A odd, D even, Coprime A D, D < N), get False.
    have from_double_pyth : ∀ {A D B C : ℕ}, 0 < A → 0 < D → A % 2 = 1 → D % 2 = 0 →
        Nat.Coprime A D → D < N →
        A ^ 2 + D ^ 2 = C ^ 2 → A ^ 2 + (2 * D) ^ 2 = B ^ 2 → False := by
      intro A D B C hA hD hAodd hDeven hAD hDN hC hB
      obtain ⟨u, v, hv, hvu, huv_cop, huv_odd, hAu, hDu, _⟩ :=
        pyth_param hA hD hAodd hDeven hAD hC
      have hAD2 : Nat.Coprime A (2 * D) := by
        refine Nat.Coprime.mul_right ?_ hAD
        rw [Nat.coprime_comm]
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
      obtain ⟨m, n, hn, hnm, hmn_cop, hmn_odd, hAm, hDm, _⟩ :=
        pyth_param hA (by omega : 0 < 2 * D) hAodd (by omega) hAD2 hB
      have hmn_eq : m * n = D := by linarith only [hDm]
      have hmn_mul : m * n = 2 * u * v := by linarith only [hmn_eq, hDu]
      have hsq' : m ^ 2 + v ^ 2 = n ^ 2 + u ^ 2 := by
        have h1 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
        have h2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
        omega
      exact ih (m * n) (by linarith only [hmn_eq, hDN]) m n u v rfl hn hnm hv hvu hmn_cop huv_cop hmn_odd huv_odd hsq' hmn_mul
    -- Helper: gcd(A^2 + D^2, A^2 + 4 * D^2) = 1 whenever Coprime A D.
    have cop_sum_sq : ∀ {A D : ℕ}, Nat.Coprime A D → Nat.Coprime (A ^ 2 + D ^ 2) (A ^ 2 + 4 * D ^ 2) := by
      intro A D hAD
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hq1 : q ∣ A ^ 2 + D ^ 2 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ A ^ 2 + 4 * D ^ 2 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hq3D : q ∣ 3 * D ^ 2 := by
        have : (A ^ 2 + 4 * D ^ 2) - (A ^ 2 + D ^ 2) = 3 * D ^ 2 := by omega
        rw [← this]
        exact Nat.dvd_sub hq2 hq1
      rcases hq.dvd_mul.mp hq3D with hq3 | hqD2
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
        subst hqeq
        have hmod : (A ^ 2 + D ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hq1
        obtain ⟨hA3, hD3⟩ := sq_add_sq_mod_three hmod
        exact Nat.prime_three.not_dvd_one
          (hAD.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hA3) (Nat.dvd_of_mod_eq_zero hD3))
      · have hqD : q ∣ D := hq.dvd_of_dvd_pow hqD2
        have hqA2 : q ∣ A ^ 2 := by
          have : A ^ 2 = (A ^ 2 + D ^ 2) - D ^ 2 := by omega
          rw [this]
          exact Nat.dvd_sub hq1 hqD2
        have hqA : q ∣ A := hq.dvd_of_dvd_pow hqA2
        exact hq.not_dvd_one (hAD.gcd_eq_one ▸ Nat.dvd_gcd hqA hqD)
    -- Determine parity: p % 2 = U % 2 via mod 4.
    have hpar : p % 2 = U % 2 := by
      have h4 : (p ^ 2 + V ^ 2) % 4 = (s ^ 2 + U ^ 2) % 4 := congrArg (· % 4) hsq
      have hL : (p ^ 2 + V ^ 2) % 4 = (p % 2 + V % 2) % 4 := by
        rw [Nat.add_mod, sq_mod_four, sq_mod_four]
      have hR : (s ^ 2 + U ^ 2) % 4 = (s % 2 + U % 2) % 4 := by
        rw [Nat.add_mod, sq_mod_four, sq_mod_four]
      omega
    by_cases hp_odd : p % 2 = 1
    · -- Case A: p, U odd; s, V even.
      have hs_even : s % 2 = 0 := by omega
      have hU_odd : U % 2 = 1 := by omega
      have hV_even : V % 2 = 0 := by omega
      set s' := s / 2
      have hs2 : s = 2 * s' := by omega
      have hs'_pos : 0 < s' := by omega
      have hps' : Nat.Coprime p s' := hps.coprime_dvd_right ⟨2, by omega⟩
      have hmul' : p * s' = U * V := by rw [hs2] at hmul; linarith only [hmul]
      obtain ⟨hA, hB, hC, hD, hpAB, hs'CD, hUAC, hVBD, _, _, hAD, hBC, _, _⟩ :=
        factor_coprime_mul_eq (by omega) hs'_pos (by omega) hV hps' hUV hmul'
      set A := Nat.gcd p U
      set B := Nat.gcd p V
      set C := Nat.gcd s' U
      set D := Nat.gcd s' V
      change 0 < A at hA; change 0 < B at hB; change 0 < C at hC; change 0 < D at hD
      change p = A * B at hpAB; change s' = C * D at hs'CD
      change U = A * C at hUAC; change V = B * D at hVBD
      change Nat.Coprime A D at hAD; change Nat.Coprime B C at hBC
      have hAodd : A % 2 = 1 := by
        by_contra h; have h0 : A % 2 = 0 := by omega
        have : p % 2 = 0 := by rw [hpAB, Nat.mul_mod, h0]; norm_num
        omega
      have hBodd : B % 2 = 1 := by
        by_contra h; have h0 : B % 2 = 0 := by omega
        have : p % 2 = 0 := by rw [hpAB, Nat.mul_mod, h0]; norm_num
        omega
      have hDeven : D % 2 = 0 := by
        have : (B * D) % 2 = 0 := hVBD ▸ hV_even
        rw [Nat.mul_mod, hBodd] at this
        omega
      have hrel : B ^ 2 * (A ^ 2 + D ^ 2) = C ^ 2 * (A ^ 2 + 4 * D ^ 2) := by
        have hsCD : s = 2 * C * D := by rw [hs2, hs'CD]; ring
        rw [hpAB, hVBD, hsCD, hUAC] at hsq
        linarith only [hsq]
      have hBC2 : Nat.Coprime (B ^ 2) (C ^ 2) := (hBC.pow_left 2).pow_right 2
      have hADsq : Nat.Coprime (A ^ 2 + D ^ 2) (A ^ 2 + 4 * D ^ 2) := cop_sum_sq hAD
      have hC_eq : A ^ 2 + D ^ 2 = C ^ 2 := by
        apply Nat.dvd_antisymm
        · exact hADsq.dvd_of_dvd_mul_right ⟨B ^ 2, by linarith⟩
        · exact hBC2.symm.dvd_of_dvd_mul_left ⟨A ^ 2 + 4 * D ^ 2, by linarith⟩
      have hB_eq : A ^ 2 + (2 * D) ^ 2 = B ^ 2 := by
        have h4 : A ^ 2 + 4 * D ^ 2 = B ^ 2 := by
          apply Nat.dvd_antisymm
          · exact hADsq.symm.dvd_of_dvd_mul_right ⟨C ^ 2, by linarith⟩
          · exact hBC2.dvd_of_dvd_mul_left ⟨A ^ 2 + D ^ 2, by linarith⟩
        linarith
      have hD_lt : D < N := by
        have h1 : D ≤ s' := by rw [hs'CD]; exact Nat.le_mul_of_pos_left D hC
        have h2 : s' < s := by omega
        have h3 : s ≤ p * s := Nat.le_mul_of_pos_left s (by omega)
        omega
      exact from_double_pyth hA hD hAodd hDeven hAD hD_lt hC_eq hB_eq
    · -- Case B: p, U even; s, V odd.
      have hp_even : p % 2 = 0 := by omega
      have hs_odd : s % 2 = 1 := by omega
      have hU_even : U % 2 = 0 := by omega
      have hV_odd : V % 2 = 1 := by omega
      set p' := p / 2
      have hp2 : p = 2 * p' := by omega
      have hp'_pos : 0 < p' := by omega
      have hp's : Nat.Coprime p' s := hps.coprime_dvd_left ⟨2, by omega⟩
      have hmul' : p' * s = U * V := by rw [hp2] at hmul; linarith only [hmul]
      obtain ⟨hA, hB, hC, hD, hp'AB, hsCD, hUAC, hVBD, _, _, hAD, hBC, _, _⟩ :=
        factor_coprime_mul_eq hp'_pos hs (by omega) hV hp's hUV hmul'
      set A := Nat.gcd p' U
      set B := Nat.gcd p' V
      set C := Nat.gcd s U
      set D := Nat.gcd s V
      change 0 < A at hA; change 0 < B at hB; change 0 < C at hC; change 0 < D at hD
      change p' = A * B at hp'AB; change s = C * D at hsCD
      change U = A * C at hUAC; change V = B * D at hVBD
      change Nat.Coprime A D at hAD; change Nat.Coprime B C at hBC
      have hCodd : C % 2 = 1 := by
        by_contra h; have h0 : C % 2 = 0 := by omega
        have : s % 2 = 0 := by rw [hsCD, Nat.mul_mod, h0]; norm_num
        omega
      have hDodd : D % 2 = 1 := by
        by_contra h; have h0 : D % 2 = 0 := by omega
        have : s % 2 = 0 := by rw [hsCD, Nat.mul_mod, h0]; norm_num
        omega
      have hAeven : A % 2 = 0 := by
        have : (A * C) % 2 = 0 := hUAC ▸ hU_even
        rw [Nat.mul_mod, hCodd] at this
        omega
      have hrel : B ^ 2 * (D ^ 2 + 4 * A ^ 2) = C ^ 2 * (D ^ 2 + A ^ 2) := by
        have hpAB : p = 2 * A * B := by rw [hp2, hp'AB]; ring
        rw [hpAB, hVBD, hsCD, hUAC] at hsq
        linarith only [hsq]
      have hBC2 : Nat.Coprime (B ^ 2) (C ^ 2) := (hBC.pow_left 2).pow_right 2
      have hDAsq : Nat.Coprime (D ^ 2 + A ^ 2) (D ^ 2 + 4 * A ^ 2) := cop_sum_sq hAD.symm
      have hB_eq : D ^ 2 + A ^ 2 = B ^ 2 := by
        apply Nat.dvd_antisymm
        · exact hDAsq.dvd_of_dvd_mul_right ⟨C ^ 2, by linarith⟩
        · exact hBC2.dvd_of_dvd_mul_left ⟨D ^ 2 + 4 * A ^ 2, by linarith⟩
      have hC_eq : D ^ 2 + (2 * A) ^ 2 = C ^ 2 := by
        have h4 : D ^ 2 + 4 * A ^ 2 = C ^ 2 := by
          apply Nat.dvd_antisymm
          · exact hDAsq.symm.dvd_of_dvd_mul_right ⟨B ^ 2, by linarith⟩
          · exact hBC2.symm.dvd_of_dvd_mul_left ⟨D ^ 2 + A ^ 2, by linarith⟩
        linarith
      have hA_lt : A < N := by
        have h1 : A ≤ p' := by rw [hp'AB]; exact Nat.le_mul_of_pos_right A hB
        have h2 : p' < p := by omega
        have h3 : p ≤ p * s := Nat.le_mul_of_pos_right p hs
        omega
      exact from_double_pyth hD hA hDodd hAeven hAD.symm hA_lt hB_eq hC_eq

/-- `2 * b ^ 2 ≠ c ^ 2` for positive `b`. -/
private lemma two_mul_sq_ne_sq : ∀ b c : ℕ, 0 < b → 2 * b ^ 2 ≠ c ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro c hb heq
    have hc_even : c % 2 = 0 := by
      have h1 : (2 * b ^ 2) % 2 = c ^ 2 % 2 := congrArg (· % 2) heq
      rw [sq_mod_two] at h1
      omega
    set c' := c / 2
    have hc2 : c = 2 * c' := by omega
    have hb2 : b ^ 2 = 2 * c' ^ 2 := by nlinarith only [heq, hc2]
    have hb_even : b % 2 = 0 := by
      have h1 : b ^ 2 % 2 = (2 * c' ^ 2) % 2 := congrArg (· % 2) hb2
      rw [sq_mod_two] at h1
      omega
    set b' := b / 2
    have hb2' : b = 2 * b' := by omega
    exact ih b' (by omega) c' (by omega) (by nlinarith)

/-- No four natural numbers' squares form a non-constant arithmetic progression. -/
lemma no_four_nat_sq_ap (a b c e D : ℕ) (hD : 0 < D)
    (h1 : a ^ 2 + D = b ^ 2) (h2 : b ^ 2 + D = c ^ 2) (h3 : c ^ 2 + D = e ^ 2) : False := by
  -- Case a = 0
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 0 < b := by nlinarith
    exact two_mul_sq_ne_sq b c hb (by nlinarith)
  -- Divide out g = gcd a b to obtain Coprime a' b'.
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgD : g ^ 2 ∣ D := by
    have : D = b ^ 2 - a ^ 2 := by omega
    rw [this]
    exact Nat.dvd_sub (pow_dvd_pow_of_dvd hgb 2) (pow_dvd_pow_of_dvd hga 2)
  have hgc : g ∣ c := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp
    (h2 ▸ dvd_add (pow_dvd_pow_of_dvd hgb 2) hgD)
  have hge : g ∣ e := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp
    (h3 ▸ dvd_add (pow_dvd_pow_of_dvd hgc 2) hgD)
  obtain ⟨a', ha_eq⟩ := hga
  obtain ⟨b', hb_eq⟩ := hgb
  obtain ⟨c', hc_eq⟩ := hgc
  obtain ⟨e', he_eq⟩ := hge
  obtain ⟨D', hD_eq⟩ := hgD
  have hcop_ab : Nat.Coprime a' b' := by
    have hge1 : g * Nat.gcd a' b' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← ha_eq, ← hb_eq, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hge1
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hD' : 0 < D' := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hD_eq; omega)
  have ha' : 0 < a' := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ha_eq; omega)
  have h1' : a' ^ 2 + D' = b' ^ 2 := Nat.eq_of_mul_eq_mul_left hg2_pos (by
    calc g ^ 2 * (a' ^ 2 + D') = (g * a') ^ 2 + g ^ 2 * D' := by ring
      _ = a ^ 2 + D := by rw [← ha_eq, ← hD_eq]
      _ = b ^ 2 := h1
      _ = (g * b') ^ 2 := by rw [hb_eq]
      _ = g ^ 2 * b' ^ 2 := by ring)
  have h2' : b' ^ 2 + D' = c' ^ 2 := Nat.eq_of_mul_eq_mul_left hg2_pos (by
    calc g ^ 2 * (b' ^ 2 + D') = (g * b') ^ 2 + g ^ 2 * D' := by ring
      _ = b ^ 2 + D := by rw [← hb_eq, ← hD_eq]
      _ = c ^ 2 := h2
      _ = (g * c') ^ 2 := by rw [hc_eq]
      _ = g ^ 2 * c' ^ 2 := by ring)
  have h3' : c' ^ 2 + D' = e' ^ 2 := Nat.eq_of_mul_eq_mul_left hg2_pos (by
    calc g ^ 2 * (c' ^ 2 + D') = (g * c') ^ 2 + g ^ 2 * D' := by ring
      _ = c ^ 2 + D := by rw [← hc_eq, ← hD_eq]
      _ = e ^ 2 := h3
      _ = (g * e') ^ 2 := by rw [he_eq]
      _ = g ^ 2 * e' ^ 2 := by ring)
  have hab_lt : a' < b' := by nlinarith only [h1', hD']
  have hbc_lt : b' < c' := by nlinarith only [h2', hD']
  have hce_lt : c' < e' := by nlinarith only [h3', hD']
  have hac_eq : a' ^ 2 + c' ^ 2 = 2 * b' ^ 2 := by omega
  have hbe_eq : b' ^ 2 + e' ^ 2 = 2 * c' ^ 2 := by omega
  -- All four of a', b', c', e' are odd.
  have ha_odd : a' % 2 = 1 := by
    by_contra h
    have ha0 : a' % 2 = 0 := by omega
    have hc0 : c' % 2 = 0 := by
      have hmod := congrArg (· % 2) hac_eq
      have ha2 := sq_mod_two a'
      have hc2 := sq_mod_two c'
      omega
    have hb0 : b' % 2 = 0 := by
      have hmod := congrArg (· % 4) hac_eq
      rw [Nat.add_mod, sq_mod_four, sq_mod_four, ha0, hc0] at hmod
      have hb2 := sq_mod_two b'
      omega
    exact Nat.prime_two.not_dvd_one
      (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0))
  have hc_odd : c' % 2 = 1 := by
    have hmod := congrArg (· % 2) hac_eq
    have ha2 := sq_mod_two a'
    have hc2 := sq_mod_two c'
    omega
  have hb_odd : b' % 2 = 1 := by
    have hmod := congrArg (· % 4) hac_eq
    rw [Nat.add_mod, sq_mod_four, sq_mod_four, ha_odd, hc_odd] at hmod
    have hb2 := sq_mod_two b'
    omega
  have he_odd : e' % 2 = 1 := by
    have hmod := congrArg (· % 2) hbe_eq
    have hb2 := sq_mod_two b'
    have he2 := sq_mod_two e'
    omega
  -- Pairwise coprimality of (a', c') and (b', e').
  have hcop_ac : Nat.Coprime a' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqa : q ∣ a' := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqc : q ∣ c' := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hq2b : q ∣ 2 * b' ^ 2 := hac_eq ▸ dvd_add (dvd_pow hqa (by norm_num)) (dvd_pow hqc (by norm_num))
    have hqne2 : q ≠ 2 := by intro h; subst h; omega
    have hqb : q ∣ b' := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq2b).resolve_left
      (fun h => hqne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)))
    exact hq.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
  have hcop_bc : Nat.Coprime b' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqb : q ∣ b' := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqc : q ∣ c' := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqa2 : q ∣ a' ^ 2 := by
      have : a' ^ 2 = 2 * b' ^ 2 - c' ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hqb (by norm_num)) 2) (dvd_pow hqc (by norm_num))
    have hqa : q ∣ a' := hq.dvd_of_dvd_pow hqa2
    exact hq.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
  have hcop_be : Nat.Coprime b' e' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqb : q ∣ b' := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqe : q ∣ e' := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hq2c : q ∣ 2 * c' ^ 2 := hbe_eq ▸ dvd_add (dvd_pow hqb (by norm_num)) (dvd_pow hqe (by norm_num))
    have hqne2 : q ≠ 2 := by intro h; subst h; omega
    have hqc : q ∣ c' := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq2c).resolve_left
      (fun h => hqne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)))
    exact hq.not_dvd_one (hcop_bc.gcd_eq_one ▸ Nat.dvd_gcd hqb hqc)
  -- Set x = (c'+a')/2, y = (c'-a')/2, z = (e'+b')/2, w = (e'-b')/2.
  set x := (c' + a') / 2
  set y := (c' - a') / 2
  set z := (e' + b') / 2
  set w := (e' - b') / 2
  have hx2 : 2 * x = c' + a' := by omega
  have hy2 : 2 * y = c' - a' := by omega
  have hz2 : 2 * z = e' + b' := by omega
  have hw2 : 2 * w = e' - b' := by omega
  have hxy_mul : x * y = z * w := by
    have hca : a' ≤ c' := hab_lt.le.trans hbc_lt.le
    have heb : b' ≤ e' := hbc_lt.le.trans hce_lt.le
    zify [hca, heb] at hx2 hy2 hz2 hw2 h1' h2' h3' ⊢
    nlinarith only [hx2, hy2, hz2, hw2, h1', h2', h3']
  have hxy_sq : x ^ 2 + y ^ 2 = b' ^ 2 := by
    have hca : a' ≤ c' := hab_lt.le.trans hbc_lt.le
    zify [hca] at hx2 hy2 hac_eq ⊢
    nlinarith only [hx2, hy2, hac_eq]
  have hzb : z - w = b' := by omega
  have hcop_xy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set t := Nat.gcd x y
    have htc : t ∣ c' := by
      have : c' = x + y := by omega
      rw [this]; exact dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have hta : t ∣ a' := by
      have : a' = x - y := by omega
      rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    exact Nat.eq_one_of_dvd_one (hcop_ac.gcd_eq_one ▸ Nat.dvd_gcd hta htc)
  have hcop_zw : Nat.Coprime z w := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set t := Nat.gcd z w
    have hte : t ∣ e' := by
      have : e' = z + w := by omega
      rw [this]; exact dvd_add (Nat.gcd_dvd_left z w) (Nat.gcd_dvd_right z w)
    have htb : t ∣ b' := by
      have : b' = z - w := by omega
      rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_left z w) (Nat.gcd_dvd_right z w)
    exact Nat.eq_one_of_dvd_one (hcop_be.gcd_eq_one ▸ Nat.dvd_gcd htb hte)
  -- Factor x = p*q, y = r*s, z = p*r, w = q*s.
  obtain ⟨hp, hq, hr, hs, hxpq, hyrs, hzpr, hwqs, hpq, hpr, hps, hqr, hqs, hrs⟩ :=
    factor_coprime_mul_eq (by omega) (by omega) (by omega) (by omega) hcop_xy hcop_zw hxy_mul
  set p := Nat.gcd x z
  set q := Nat.gcd x w
  set r := Nat.gcd y z
  set s := Nat.gcd y w
  change 0 < p at hp; change 0 < q at hq; change 0 < r at hr; change 0 < s at hs
  change x = p * q at hxpq; change y = r * s at hyrs; change z = p * r at hzpr; change w = q * s at hwqs
  change Nat.Coprime p s at hps; change Nat.Coprime q r at hqr
  have hpr_gt_qs : q * s < p * r := by omega
  have hmainZ : ((p : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((r : ℤ) ^ 2 - (q : ℤ) ^ 2) =
      2 * (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by
    have hbZ : ((p : ℤ) * (r : ℤ) - (q : ℤ) * (s : ℤ)) ^ 2 =
        ((p : ℤ) * (q : ℤ)) ^ 2 + ((r : ℤ) * (s : ℤ)) ^ 2 := by
      have h1 : (p * r - q * s) ^ 2 = (p * q) ^ 2 + (r * s) ^ 2 := by
        rw [← hzpr, ← hwqs, hzb, ← hxpq, ← hyrs, hxy_sq]
      zify [hpr_gt_qs.le] at h1
      exact h1
    linarith only [hbZ]
  have hs_lt_p : s < p := by
    by_contra h
    have hps_le : (p : ℤ) ≤ (s : ℤ) := by omega
    have h1 : (p : ℤ) ^ 2 - (s : ℤ) ^ 2 ≤ 0 := by nlinarith only [hps_le, hp, hs]
    have h2 : 0 < 2 * (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
    have h3 : (r : ℤ) ^ 2 - (q : ℤ) ^ 2 < 0 := by nlinarith only [hmainZ, h1, h2]
    have h4 : (r : ℤ) < (q : ℤ) := by nlinarith only [h3, hr, hq]
    have h5 : (p : ℤ) * (r : ℤ) < (q : ℤ) * (s : ℤ) := by nlinarith only [hps_le, h4, hp, hq, hr, hs]
    have h6 : (q : ℤ) * (s : ℤ) < (p : ℤ) * (r : ℤ) := by exact_mod_cast hpr_gt_qs
    omega
  have hq_lt_r : q < r := by
    have hps_lt : (s : ℤ) < (p : ℤ) := by exact_mod_cast hs_lt_p
    have h1 : (0 : ℤ) < (p : ℤ) ^ 2 - (s : ℤ) ^ 2 := by nlinarith only [hps_lt, hp, hs]
    have h2 : 0 < 2 * (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
    have h3 : (0 : ℤ) < (r : ℤ) ^ 2 - (q : ℤ) ^ 2 := by nlinarith only [hmainZ, h1, h2]
    have h4 : (q : ℤ) < (r : ℤ) := by nlinarith only [h3, hq, hr]
    exact_mod_cast h4
  have hmainN : (p ^ 2 - s ^ 2) * (r ^ 2 - q ^ 2) = 2 * p * q * r * s := by
    have h1 : s ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hs_lt_p.le 2
    have h2 : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hq_lt_r.le 2
    zify [h1, h2]
    linarith only [hmainZ]
  -- From (p^2 - s^2)(r^2 - q^2) = 2 * p * q * r * s and pairwise coprimality:
  -- (p * s) | (r^2 - q^2) and (q * r) | (p^2 - s^2).
  have cop_diff : ∀ {u v : ℕ}, v < u → Nat.Coprime u v → Nat.Coprime (u * v) (u ^ 2 - v ^ 2) := by
    intro u v hvu huv
    have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    refine Nat.Coprime.mul_left ?_ ?_
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hne
      have htu : t ∣ u := dvd_trans htg (Nat.gcd_dvd_left _ _)
      have htd : t ∣ u ^ 2 - v ^ 2 := dvd_trans htg (Nat.gcd_dvd_right _ _)
      have htv2 : t ∣ v ^ 2 := by
        have : v ^ 2 = u ^ 2 - (u ^ 2 - v ^ 2) := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_pow htu (by norm_num)) htd
      exact ht.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd htu (ht.dvd_of_dvd_pow htv2))
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hne
      have htv : t ∣ v := dvd_trans htg (Nat.gcd_dvd_left _ _)
      have htd : t ∣ u ^ 2 - v ^ 2 := dvd_trans htg (Nat.gcd_dvd_right _ _)
      have htu2 : t ∣ u ^ 2 := by
        have : u ^ 2 = (u ^ 2 - v ^ 2) + v ^ 2 := by omega
        rw [this]
        exact dvd_add htd (dvd_pow htv (by norm_num))
      exact ht.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd (ht.dvd_of_dvd_pow htu2) htv)
  have hps_dvd : p * s ∣ r ^ 2 - q ^ 2 :=
    (cop_diff hs_lt_p hps).dvd_of_dvd_mul_left ⟨2 * q * r, by linarith only [hmainN]⟩
  have hqr_dvd : q * r ∣ p ^ 2 - s ^ 2 := by
    rw [mul_comm q r]
    exact (cop_diff hq_lt_r hqr.symm).dvd_of_dvd_mul_right ⟨2 * p * s, by rw [hmainN]; ring⟩
  obtain ⟨k, hk⟩ := hps_dvd
  obtain ⟨l, hl⟩ := hqr_dvd
  have hkl : k * l = 2 := by
    have hprod : (k * l) * (p * q * r * s) = 2 * (p * q * r * s) := by
      calc (k * l) * (p * q * r * s)
          = (q * r * l) * (p * s * k) := by ring
        _ = (p ^ 2 - s ^ 2) * (r ^ 2 - q ^ 2) := by rw [← hl, ← hk]
        _ = 2 * (p * q * r * s) := by linarith only [hmainN]
    have hpos : 0 < p * q * r * s := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos hprod
  -- Helper: from P^2 - S^2 = Q * R and R^2 - Q^2 = 2 * P * S with 0 < S < P, 0 < Q < R, coprime pairs, get False.
  have finish : ∀ {P S R Q : ℕ}, 0 < S → S < P → 0 < Q → Q < R →
      Nat.Coprime P S → Nat.Coprime R Q →
      P ^ 2 - S ^ 2 = Q * R → R ^ 2 - Q ^ 2 = 2 * P * S → False := by
    intro P S R Q hS hSP hQ hQR hPS hRQ h1 h2
    have hlePS : S ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hSP.le 2
    have hleQR : Q ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hQR.le 2
    have hRQ_same : R % 2 = Q % 2 := by
      have heven : (R ^ 2 - Q ^ 2) % 2 = 0 := by
        rw [h2, mul_assoc]
        exact Nat.mul_mod_right 2 (P * S)
      have h3 : (R ^ 2) % 2 = (Q ^ 2) % 2 := by omega
      rw [sq_mod_two, sq_mod_two] at h3
      exact h3
    have hR_odd : R % 2 = 1 := by
      by_contra h
      have hR0 : R % 2 = 0 := by omega
      have hQ0 : Q % 2 = 0 := by omega
      exact Nat.prime_two.not_dvd_one
        (hRQ.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hR0) (Nat.dvd_of_mod_eq_zero hQ0))
    have hQ_odd : Q % 2 = 1 := by omega
    have hPS_odd : (P + S) % 2 = 1 := by
      have hQR_odd : (Q * R) % 2 = 1 := by rw [Nat.mul_mod, hQ_odd, hR_odd]
      have h3 : (P ^ 2 - S ^ 2) % 2 = 1 := h1 ▸ hQR_odd
      have h4 : (P ^ 2) % 2 ≠ (S ^ 2) % 2 := by omega
      rw [sq_mod_two, sq_mod_two] at h4
      omega
    set U := (R + Q) / 2
    set V := (R - Q) / 2
    have hU2 : 2 * U = R + Q := by omega
    have hV2 : 2 * V = R - Q := by omega
    have hUV_cop : Nat.Coprime U V := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set t := Nat.gcd U V
      have htR : t ∣ R := by
        have : R = U + V := by omega
        rw [this]; exact dvd_add (Nat.gcd_dvd_left U V) (Nat.gcd_dvd_right U V)
      have htQ : t ∣ Q := by
        have : Q = U - V := by omega
        rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_left U V) (Nat.gcd_dvd_right U V)
      exact Nat.eq_one_of_dvd_one (hRQ.gcd_eq_one ▸ Nat.dvd_gcd htR htQ)
    have hUV_odd : (U + V) % 2 = 1 := by omega
    have hsq_eq : P ^ 2 + V ^ 2 = S ^ 2 + U ^ 2 := by
      zify [hlePS, hQR.le] at h1 hU2 hV2 ⊢
      nlinarith only [h1, hU2, hV2]
    have hmul_eq : P * S = 2 * U * V := by
      zify [hleQR, hQR.le] at h2 hU2 hV2 ⊢
      nlinarith only [h2, hU2, hV2]
    exact no_descent_system (P * S) P S U V rfl hS hSP (by omega) (by omega) hPS hUV_cop
      hPS_odd hUV_odd hsq_eq hmul_eq
  have hcases : (k = 2 ∧ l = 1) ∨ (k = 1 ∧ l = 2) := by
    have hk_le : k ≤ 2 := by
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · simp at hkl
      · exact (Nat.le_mul_of_pos_right k hlpos).trans hkl.le
    interval_cases k
    · omega
    · exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inl ⟨rfl, by omega⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact finish hs hs_lt_p hq hq_lt_r hps hqr.symm (by linarith only [hl]) (by linarith only [hk])
  · exact finish hq hq_lt_r hs hs_lt_p hqr.symm hps (by linarith only [hk]) (by linarith only [hl])

end OMA.P_oeis_a221671_R1_H1

theorem OMA.solution : OMA.R_oeis_a221671_R1.H1 := by
  intro i d hd
  by_contra hgt
  push Not at hgt
  set S : Set ℕ := {t : ℕ | t < 4 ∧ IsSquare (i + (t : ℤ) * d)}
  change 3 < S.ncard at hgt
  have hsub : S ⊆ (Finset.range 4 : Set ℕ) := by
    intro t ht
    simp only [Finset.coe_range, Set.mem_Iio]
    exact ht.1
  have hall : ∀ t : ℕ, t < 4 → t ∈ S := by
    intro t ht
    by_contra hnt
    have hsub' : S ⊆ ((Finset.range 4).erase t : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
      exact ⟨fun heq => hnt (heq ▸ hx), hx.1⟩
    have hle : S.ncard ≤ (((Finset.range 4).erase t : Set ℕ)).ncard :=
      Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_range.mpr ht),
      Finset.card_range] at hle
    omega
  obtain ⟨r0, hr0⟩ := (hall 0 (by decide)).2
  obtain ⟨r1, hr1⟩ := (hall 1 (by decide)).2
  obtain ⟨r2, hr2⟩ := (hall 2 (by decide)).2
  obtain ⟨r3, hr3⟩ := (hall 3 (by decide)).2
  have hr0' : i = r0 ^ 2 := by simpa [sq] using hr0
  have hr1' : i + d = r1 ^ 2 := by simpa [sq] using hr1
  have hr2' : i + 2 * d = r2 ^ 2 := by simpa [sq] using hr2
  have hr3' : i + 3 * d = r3 ^ 2 := by simpa [sq] using hr3
  set D : ℕ := d.toNat
  have hD_cast : (D : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hD_pos : 0 < D := by omega
  have h1 : r0.natAbs ^ 2 + D = r1.natAbs ^ 2 := by
    zify
    rw [hD_cast, sq_abs, sq_abs]
    linarith only [hr0', hr1']
  have h2 : r1.natAbs ^ 2 + D = r2.natAbs ^ 2 := by
    zify
    rw [hD_cast, sq_abs, sq_abs]
    linarith only [hr1', hr2']
  have h3 : r2.natAbs ^ 2 + D = r3.natAbs ^ 2 := by
    zify
    rw [hD_cast, sq_abs, sq_abs]
    linarith only [hr2', hr3']
  exact OMA.P_oeis_a221671_R1_H1.no_four_nat_sq_ap r0.natAbs r1.natAbs r2.natAbs r3.natAbs D hD_pos h1 h2 h3
