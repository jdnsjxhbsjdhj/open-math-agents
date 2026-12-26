import OMAReductions.R_Erdos699_erdos_699_R3_H2_R2

/-
# Structural and Diophantine reduction for the cubic case (`i = 3`) of Erdős Problem 699

Reduction `Erdos699.erdos_699.R3.H2.R2.H1.R1` of `Erdos699.erdos_699.R3.H2.R2.H1`.
Credit: @para1lel

For any putative counterexample `(n, j)` to `OMA.R_Erdos699_erdos_699_R3_H2_R2.H1`
(`12 < j`, `j ≤ n / 2`, `n^2 ≤ j^3`, and no odd prime `p ≥ 3` divides
`Nat.gcd (n.choose 3) (n.choose j)`), we prove unconditionally:

1. **Adjusted odd-part and Kummer base-`p` characterization:**
   Defining `adjPart x` as the odd part of `x` with any single factor of `3` (when
   `x.factorization 3 = 1`) removed, every prime dividing `adjPart x` for
   `x ∈ {n, n - 1, n - 2}` is at least `3` and divides `n.choose 3`. Consequently,
   `adjPart n`, `adjPart (n - 1)`, and `adjPart (n - 2)` are pairwise coprime and each
   is coprime to `n.choose j`, yielding:
   * `kummer_no_carry`: `j % p ^ k ≤ n % p ^ k` for all primes `p ≥ 3` dividing `n.choose 3`,
   * `adjPart n ∣ j`, `adjPart (n - 1) ∣ j * (j - 1)`, and
     `adjPart (n - 2) ∣ j * (j - 1) * (j - 2)`.
2. **Elimination of `n ≢ 0 (mod 4)` and all divisors `j ∣ n`:**
   Every odd `n`, every `n ≡ 2 (mod 4)`, and every pair with `j ∣ n` is ruled out.
3. **Quotient-congruence divisibilities and exact sextic SOS bound:**
   Writing `n = m * q` and `j = m * r` with `m = adjPart n`, `q = cof n`, we prove
   `adjPart (n - 1) ∣ r * (q - r)` and
   `adjPart (n - 1) * adjPart (n - 2) ∣ r * (q - r) * (q - 2 * r)`.
   Via the exact sextic identity
   `(t + 2 * r)^6 - 108 * (r * (t + r) * t)^2 = (2 * r^2 + 2 * r * t - t^2)^2 * (16 * r^2 + 16 * r * t + t^2)`,
   this implies `3 * ((n - 1) * (n - 2))^2 ≤ q^6` (and `27 * ((n - 1) * (n - 2))^2 ≤ q^6`
   when `3 ∣ n`), forcing `64 ∣ n` unconditionally and `m^2 < q` whenever `m > 1`.
4. **Mersenne-prime and Thabit-prime exclusions:**
   When `n = 2^a`, neither `2^a - 1` nor `2^(a - 1) - 1` can be prime (forcing `9 ≤ a`);
   when `n = 3 * 2^a`, neither `3 * 2^a - 1` nor `3 * 2^(a - 1) - 1` can be prime
   (also forcing `9 ≤ a`).

The remaining open Diophantine core splits orthogonally into three disjoint families:
* `H1`: pure power-of-two family `n = 2^a` (`a ≥ 9`, composite Mersenne pair),
* `H2`: three-times-power-of-two family `n = 3 * 2^a` (`a ≥ 9`, composite Thabit pair),
* `H3`: nontrivial odd-part family `n = m * q` (`Odd m`, `5 ≤ m`, `64 ∣ q`, `m^2 < q`).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R2_H1_R1

/-- The odd part of `x`: `x` divided by its maximal power-of-two factor. -/
private def oddPart (x : ℕ) : ℕ := x / 2 ^ (x.factorization 2)

/-- The odd part of `x` with a simple factor of `3` (when `v_3(x) = 1`) stripped.
Every prime dividing `adjPart x` for `x ∈ {n, n - 1, n - 2}` is `≥ 3` and divides `n.choose 3`. -/
private def adjPart (x : ℕ) : ℕ :=
  if x.factorization 3 = 1 then oddPart x / 3 else oddPart x

/-- The cofactor `x / adjPart x`, equal to `2^(v_2(x))` or `3 * 2^(v_2(x))`. -/
private def cof (x : ℕ) : ℕ :=
  if x.factorization 3 = 1 then 3 * 2 ^ (x.factorization 2) else 2 ^ (x.factorization 2)

private lemma oddPart_mul_pow_two (x : ℕ) : oddPart x * 2 ^ (x.factorization 2) = x :=
  Nat.div_mul_cancel (Nat.ordProj_dvd x 2)

private lemma oddPart_pos {x : ℕ} (hx : 0 < x) : 0 < oddPart x := by
  have h := oddPart_mul_pow_two x
  by_contra! h0
  have : oddPart x = 0 := by omega
  rw [this, zero_mul] at h
  omega

private lemma oddPart_odd {x : ℕ} (hx : 0 < x) : Odd (oddPart x) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  obtain ⟨k, hk⟩ := h2
  have hdvd : 2 ^ (x.factorization 2 + 1) ∣ x := by
    refine ⟨k, ?_⟩
    calc x = oddPart x * 2 ^ (x.factorization 2) := (oddPart_mul_pow_two x).symm
      _ = (2 * k) * 2 ^ (x.factorization 2) := by rw [hk]
      _ = 2 ^ (x.factorization 2 + 1) * k := by rw [pow_succ]; ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne').mp hdvd
  omega

private lemma oddPart_factorization_three {x : ℕ} (hx : 0 < x) :
    (oddPart x).factorization 3 = x.factorization 3 := by
  have h := oddPart_mul_pow_two x
  have hne1 : oddPart x ≠ 0 := (oddPart_pos hx).ne'
  have hne2 : 2 ^ (x.factorization 2) ≠ 0 := by positivity
  have hf : x.factorization 3 = (oddPart x).factorization 3 + (2 ^ (x.factorization 2)).factorization 3 := by
    conv_lhs => rw [← h]
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
  have hf2 : (2 ^ (x.factorization 2)).factorization 3 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2)]
  omega

private lemma three_dvd_oddPart_of_fac_eq_one {x : ℕ} (h3 : x.factorization 3 = 1) :
    3 ∣ oddPart x := by
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, Nat.factorization_zero, Finsupp.zero_apply] at h3
    omega
  have hd3 : 3 ∣ x := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hx).mpr (by omega)
  rw [← oddPart_mul_pow_two x] at hd3
  have hcop : Nat.Coprime 3 (2 ^ (x.factorization 2)) :=
    Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
  exact hcop.dvd_of_dvd_mul_right hd3

private lemma adjPart_mul_cof (x : ℕ) : adjPart x * cof x = x := by
  unfold adjPart cof
  split_ifs with h3
  · have hd := three_dvd_oddPart_of_fac_eq_one h3
    calc (oddPart x / 3) * (3 * 2 ^ (x.factorization 2))
        = ((oddPart x / 3) * 3) * 2 ^ (x.factorization 2) := by ring
      _ = oddPart x * 2 ^ (x.factorization 2) := by rw [Nat.div_mul_cancel hd]
      _ = x := oddPart_mul_pow_two x
  · exact oddPart_mul_pow_two x

private lemma adjPart_dvd (x : ℕ) : adjPart x ∣ x :=
  ⟨cof x, (adjPart_mul_cof x).symm⟩

private lemma adjPart_dvd_oddPart (x : ℕ) : adjPart x ∣ oddPart x := by
  unfold adjPart
  split_ifs with h3
  · exact Nat.div_dvd_of_dvd (three_dvd_oddPart_of_fac_eq_one h3)
  · exact dvd_rfl

private lemma adjPart_pos {x : ℕ} (hx : 0 < x) : 0 < adjPart x := by
  have h := adjPart_mul_cof x
  by_contra! h0
  have : adjPart x = 0 := by omega
  rw [this, zero_mul] at h
  omega

private lemma adjPart_odd {x : ℕ} (hx : 0 < x) : Odd (adjPart x) := by
  have hodd := oddPart_odd hx
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hodd ⊢
  exact fun h2 => hodd (dvd_trans h2 (adjPart_dvd_oddPart x))

private lemma not_three_dvd_adjPart_of_fac_eq_one {x : ℕ} (hx : 0 < x) (h3 : x.factorization 3 = 1) :
    ¬ 3 ∣ adjPart x := by
  unfold adjPart
  rw [if_pos h3]
  intro hd
  have h3d : 3 ∣ oddPart x := three_dvd_oddPart_of_fac_eq_one h3
  have h9 : 3 ^ 2 ∣ oddPart x := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, ?_⟩
    calc oddPart x = (oddPart x / 3) * 3 := (Nat.div_mul_cancel h3d).symm
      _ = (3 * k) * 3 := by rw [hk]
      _ = 3 ^ 2 * k := by ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (oddPart_pos hx).ne').mp h9
  rw [oddPart_factorization_three hx] at hle
  omega

private lemma adjPart_fac_three_ne_one {x : ℕ} (hx : 0 < x) : (adjPart x).factorization 3 ≠ 1 := by
  by_cases h3 : x.factorization 3 = 1
  · have hnd := not_three_dvd_adjPart_of_fac_eq_one hx h3
    intro h1
    have hd := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (adjPart_pos hx).ne').mpr (by omega)
    exact hnd hd
  · unfold adjPart
    rw [if_neg h3, oddPart_factorization_three hx]
    exact h3

private lemma prime_dvd_adjPart_ge_three {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ adjPart x) :
    3 ≤ p := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := by
    intro hpeq
    subst hpeq
    have hodd := adjPart_odd hx
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hodd
    exact hodd hd
  omega

private lemma nine_dvd_of_three_dvd_adjPart {x : ℕ} (hx : 0 < x) (h3 : 3 ∣ adjPart x) : 9 ∣ x := by
  have h1 : 1 ≤ (adjPart x).factorization 3 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (adjPart_pos hx).ne').mp h3
  have hne : (adjPart x).factorization 3 ≠ 1 := adjPart_fac_three_ne_one hx
  have h2 : 2 ≤ (adjPart x).factorization 3 := by omega
  have hd9 : 3 ^ 2 ∣ adjPart x :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (adjPart_pos hx).ne').mpr h2
  exact dvd_trans (by simpa using hd9) (adjPart_dvd x)

lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
      show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  rw [hdesc, show Nat.factorial 3 = 6 by decide] at h
  exact h.symm

private lemma prime_dvd_choose_three_of_dvd_adjPart {n x p : ℕ} (_hn : 3 ≤ n) (hx : 0 < x)
    (hxn : x = n ∨ x = n - 1 ∨ x = n - 2) (hp : p.Prime) (hd : p ∣ adjPart x) :
    p ∣ n.choose 3 := by
  have hxn_dvd : x ∣ n * (n - 1) * (n - 2) := by
    rcases hxn with hx_eq | hx_eq | hx_eq
    · rw [hx_eq]; exact dvd_trans (dvd_mul_right n (n - 1)) (dvd_mul_right _ (n - 2))
    · rw [hx_eq]; exact dvd_trans (dvd_mul_left (n - 1) n) (dvd_mul_right _ (n - 2))
    · rw [hx_eq]; exact dvd_mul_left (n - 2) _
  have h6 := six_mul_choose_three n
  by_cases hp3 : p = 3
  · subst hp3
    have h9 : 9 ∣ x := nine_dvd_of_three_dvd_adjPart hx hd
    have h9c : 9 ∣ 6 * n.choose 3 := by
      rw [h6]
      exact dvd_trans h9 hxn_dvd
    obtain ⟨k, hk⟩ := h9c
    have h3m : 3 ∣ 2 * n.choose 3 := ⟨k, by omega⟩
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3m
  · have hge : 3 ≤ p := prime_dvd_adjPart_ge_three hx hp hd
    have hp6 : Nat.Coprime p 6 := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd6
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd6
      have : p = 5 := by
        have := hp.ne_one
        have hnot4 : p ≠ 4 := by intro e; subst e; exact absurd hp (by decide)
        have hnot6 : p ≠ 6 := by intro e; subst e; exact absurd hp (by decide)
        omega
      subst this
      exact absurd hd6 (by decide)
    have hpc : p ∣ 6 * n.choose 3 := by
      rw [h6]
      exact dvd_trans (dvd_trans hd (adjPart_dvd x)) hxn_dvd
    exact hp6.dvd_of_dvd_mul_left hpc

private lemma adjPart_coprime_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (adjPart n) (adjPart (n - 1)) := by
  have hcop : Nat.Coprime n (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (n - 1))
  exact (hcop.coprime_dvd_left (adjPart_dvd n)).coprime_dvd_right (adjPart_dvd (n - 1))

private lemma adjPart_coprime_sub_two {n : ℕ} (hn : 3 ≤ n) :
    Nat.Coprime (adjPart n) (adjPart (n - 2)) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpn : p ∣ n := dvd_trans (dvd_trans hpd (Nat.gcd_dvd_left _ _)) (adjPart_dvd n)
  have hpn2 : p ∣ n - 2 := dvd_trans (dvd_trans hpd (Nat.gcd_dvd_right _ _)) (adjPart_dvd (n - 2))
  have hp2 : p ∣ 2 := by
    have hsub : n - (n - 2) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hpn hpn2
  have hge := prime_dvd_adjPart_ge_three (by omega : 0 < n) hp
    (dvd_trans hpd (Nat.gcd_dvd_left _ _))
  have hle := Nat.le_of_dvd (by decide) hp2
  omega

lemma fac_two_eq_zero_of_odd {x : ℕ} (hodd : Odd x) : x.factorization 2 = 0 := by
  by_contra hne
  have hx : x ≠ 0 := by
    intro h0; subst h0; exact absurd hodd (by decide)
  have hd2 : 2 ∣ x := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hx).mpr (by omega)
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hodd
  exact hodd hd2

lemma fac_two_eq_one_of_mod_four_eq_two {x : ℕ} (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx0 : x ≠ 0 := by omega
  have hd2 : 2 ∣ x := ⟨x / 2, by omega⟩
  have hnd4 : ¬ 2 ^ 2 ∣ x := by
    intro ⟨k, hk⟩
    omega
  have h1 : 1 ≤ x.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hx0).mp hd2
  have h2 : ¬ 2 ≤ x.factorization 2 := fun hle =>
    hnd4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx0).mpr hle)
  omega

private lemma le_three_mul_adjPart_of_odd {x : ℕ} (hodd : Odd x) : x ≤ 3 * adjPart x := by
  have hmul := adjPart_mul_cof x
  have h2 : x.factorization 2 = 0 := fac_two_eq_zero_of_odd hodd
  have hc : cof x ≤ 3 := by
    unfold cof
    rw [h2, pow_zero]
    split_ifs <;> omega
  calc x = adjPart x * cof x := hmul.symm
    _ ≤ adjPart x * 3 := Nat.mul_le_mul_left _ hc
    _ = 3 * adjPart x := mul_comm _ _

private lemma adjPart_eq_self_of_odd_not_three {x : ℕ} (hodd : Odd x) (h3 : ¬ 3 ∣ x) :
    adjPart x = x := by
  have hmul := adjPart_mul_cof x
  have h2 : x.factorization 2 = 0 := fac_two_eq_zero_of_odd hodd
  have hf3 : x.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
  have hc : cof x = 1 := by
    unfold cof
    rw [h2, hf3]
    decide
  rw [hc, mul_one] at hmul
  exact hmul

private lemma adjPart_sub_one_mul_sub_two_bound {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    (n - 1) * (n - 2) ≤ 6 * (adjPart (n - 1) * adjPart (n - 2)) := by
  have hodd1 : Odd (n - 1) := by
    obtain ⟨k, rfl⟩ := h4
    exact ⟨2 * k - 1, by omega⟩
  have hmod2 : (n - 2) % 4 = 2 := by
    obtain ⟨k, rfl⟩ := h4
    omega
  have hf1 : (n - 1).factorization 2 = 0 := fac_two_eq_zero_of_odd hodd1
  have hf2 : (n - 2).factorization 2 = 1 := fac_two_eq_one_of_mod_four_eq_two hmod2
  have hnotboth : ¬ ((n - 1).factorization 3 = 1 ∧ (n - 2).factorization 3 = 1) := by
    rintro ⟨ha, hb⟩
    have hd1 : 3 ∣ n - 1 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mpr (by omega)
    have hd2 : 3 ∣ n - 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mpr (by omega)
    have hdsub : 3 ∣ (n - 1) - (n - 2) := Nat.dvd_sub hd1 hd2
    rw [show (n - 1) - (n - 2) = 1 by omega] at hdsub
    exact absurd hdsub (by decide)
  have hcprod : cof (n - 1) * cof (n - 2) ≤ 6 := by
    unfold cof
    rw [hf1, hf2]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnotboth
    · norm_num
    · norm_num
    · norm_num
  calc (n - 1) * (n - 2)
      = (adjPart (n - 1) * cof (n - 1)) * (adjPart (n - 2) * cof (n - 2)) := by
        rw [adjPart_mul_cof, adjPart_mul_cof]
    _ = (adjPart (n - 1) * adjPart (n - 2)) * (cof (n - 1) * cof (n - 2)) := by ring
    _ ≤ (adjPart (n - 1) * adjPart (n - 2)) * 6 := Nat.mul_le_mul_left _ hcprod
    _ = 6 * (adjPart (n - 1) * adjPart (n - 2)) := mul_comm _ _

private lemma adjPart_sub_one_mul_sub_two_eq_of_dvd_three {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h3 : 3 ∣ n) :
    (n - 1) * (n - 2) = 2 * (adjPart (n - 1) * adjPart (n - 2)) := by
  have hodd1 : Odd (n - 1) := by
    obtain ⟨k, rfl⟩ := h4
    exact ⟨2 * k - 1, by omega⟩
  have hmod2 : (n - 2) % 4 = 2 := by
    obtain ⟨k, rfl⟩ := h4
    omega
  have hnd1 : ¬ 3 ∣ n - 1 := by
    obtain ⟨k, rfl⟩ := h3
    omega
  have hnd2 : ¬ 3 ∣ n - 2 := by
    obtain ⟨k, rfl⟩ := h3
    omega
  have hc1 : cof (n - 1) = 1 := by
    unfold cof
    rw [fac_two_eq_zero_of_odd hodd1, Nat.factorization_eq_zero_of_not_dvd hnd1]
    decide
  have hc2 : cof (n - 2) = 2 := by
    unfold cof
    rw [fac_two_eq_one_of_mod_four_eq_two hmod2, Nat.factorization_eq_zero_of_not_dvd hnd2]
    decide
  calc (n - 1) * (n - 2)
      = (adjPart (n - 1) * cof (n - 1)) * (adjPart (n - 2) * cof (n - 2)) := by
        rw [adjPart_mul_cof, adjPart_mul_cof]
    _ = 2 * (adjPart (n - 1) * adjPart (n - 2)) := by rw [hc1, hc2]; ring

/-- Kummer base-`p` digit-domination: if no odd prime `p ≥ 3` divides
`Nat.gcd (n.choose 3) (n.choose j)`, then for every prime `p ≥ 3` dividing `n.choose 3`
and every `k`, `j % p ^ k ≤ n % p ^ k`. Exported for downstream use. -/
theorem kummer_no_carry {n j p : ℕ} (hj : j ≤ n) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hp_c3 : p ∣ n.choose 3)
    (hno : ∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ Nat.gcd (n.choose 3) (n.choose j)) (k : ℕ) :
    j % p ^ k ≤ n % p ^ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [pow_zero, Nat.mod_one]
  by_cases hlt : n < p ^ k
  · rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hj hlt), Nat.mod_eq_of_lt hlt]
    exact hj
  push Not at hlt
  have hnd_cj : ¬ p ∣ n.choose j := fun h => hno p hp hp3 (Nat.dvd_gcd hp_c3 h)
  have hfac0 : (n.choose j).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_cj
  have hlog : k < Nat.log p n + 1 := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hlt)
  rw [Nat.factorization_choose hp hj (Nat.lt_succ_self _), Finset.card_eq_zero] at hfac0
  have hnotmem : k ∉ (Finset.Ico 1 (Nat.log p n + 1)).filter
      (fun d => p ^ d ≤ j % p ^ d + (n - j) % p ^ d) := by
    rw [hfac0]
    exact Finset.notMem_empty k
  rw [Finset.mem_filter, Finset.mem_Ico] at hnotmem
  have hlt_sum : j % p ^ k + (n - j) % p ^ k < p ^ k := by
    by_contra! hge
    exact hnotmem ⟨⟨by omega, hlog⟩, hge⟩
  have hmod : n % p ^ k = j % p ^ k + (n - j) % p ^ k := by
    calc n % p ^ k = (j + (n - j)) % p ^ k := by rw [Nat.add_sub_of_le hj]
      _ = (j % p ^ k + (n - j) % p ^ k) % p ^ k := Nat.add_mod j (n - j) (p ^ k)
      _ = j % p ^ k + (n - j) % p ^ k := Nat.mod_eq_of_lt hlt_sum
  rw [hmod]
  exact Nat.le_add_right _ _

private lemma coprime_choose_of_no_odd_prime {n j x : ℕ} (hn : 3 ≤ n) (hx : 0 < x)
    (hxn : x = n ∨ x = n - 1 ∨ x = n - 2)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    Nat.Coprime (adjPart x) (n.choose j) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpx : p ∣ adjPart x := dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hpj : p ∣ n.choose j := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have hge := prime_dvd_adjPart_ge_three hx hp hpx
  have hpc3 := prime_dvd_choose_three_of_dvd_adjPart hn hx hxn hp hpx
  exact hno p hp hge (Nat.dvd_gcd hpc3 hpj)

lemma choose_mul_step {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    j * n.choose j = n * (n - 1).choose (j - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq n' j').symm

private lemma adjPart_divisibilities {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    adjPart n ∣ j ∧ adjPart (n - 1) ∣ j * (j - 1) ∧
      adjPart (n - 2) ∣ j * (j - 1) * (j - 2) := by
  have hn3 : 3 ≤ n := by omega
  have hcop0 := coprime_choose_of_no_odd_prime hn3 (by omega) (Or.inl rfl) hno
  have hcop1 := coprime_choose_of_no_odd_prime hn3 (by omega) (Or.inr (Or.inl rfl)) hno
  have hcop2 := coprime_choose_of_no_odd_prime hn3 (by omega) (Or.inr (Or.inr rfl)) hno
  have hstep1 : j * n.choose j = n * (n - 1).choose (j - 1) :=
    choose_mul_step (by omega) (by omega)
  have hstep2 : (j - 1) * (n - 1).choose (j - 1) = (n - 1) * (n - 2).choose (j - 2) :=
    choose_mul_step (by omega) (by omega)
  have hstep3 : (j - 2) * (n - 2).choose (j - 2) = (n - 2) * (n - 3).choose (j - 3) :=
    choose_mul_step (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hd : adjPart n ∣ j * n.choose j := by
      rw [hstep1]
      exact dvd_trans (adjPart_dvd n) (dvd_mul_right n _)
    exact hcop0.dvd_of_dvd_mul_right hd
  · have hd : adjPart (n - 1) ∣ (j * (j - 1)) * n.choose j := by
      have heq : (j * (j - 1)) * n.choose j = n * (n - 1) * (n - 2).choose (j - 2) := by
        calc (j * (j - 1)) * n.choose j = (j - 1) * (j * n.choose j) := by ring
          _ = (j - 1) * (n * (n - 1).choose (j - 1)) := by rw [hstep1]
          _ = n * ((j - 1) * (n - 1).choose (j - 1)) := by ring
          _ = n * ((n - 1) * (n - 2).choose (j - 2)) := by rw [hstep2]
          _ = n * (n - 1) * (n - 2).choose (j - 2) := by ring
      rw [heq]
      exact dvd_trans (adjPart_dvd (n - 1))
        (dvd_trans (dvd_mul_left (n - 1) n) (dvd_mul_right _ _))
    exact hcop1.dvd_of_dvd_mul_right hd
  · have hd : adjPart (n - 2) ∣ (j * (j - 1) * (j - 2)) * n.choose j := by
      have heq : (j * (j - 1) * (j - 2)) * n.choose j =
          n * (n - 1) * (n - 2) * (n - 3).choose (j - 3) := by
        calc (j * (j - 1) * (j - 2)) * n.choose j
            = (j - 2) * ((j - 1) * (j * n.choose j)) := by ring
          _ = (j - 2) * ((j - 1) * (n * (n - 1).choose (j - 1))) := by rw [hstep1]
          _ = (j - 2) * (n * ((j - 1) * (n - 1).choose (j - 1))) := by ring
          _ = (j - 2) * (n * ((n - 1) * (n - 2).choose (j - 2))) := by rw [hstep2]
          _ = n * (n - 1) * ((j - 2) * (n - 2).choose (j - 2)) := by ring
          _ = n * (n - 1) * ((n - 2) * (n - 3).choose (j - 3)) := by rw [hstep3]
          _ = n * (n - 1) * (n - 2) * (n - 3).choose (j - 3) := by ring
      rw [heq]
      exact dvd_trans (adjPart_dvd (n - 2))
        (dvd_trans (dvd_mul_left (n - 2) (n * (n - 1))) (dvd_mul_right _ _))
    exact hcop2.dvd_of_dvd_mul_right hd

/-- No even counterexample can have `j ∣ n`. -/
private lemma not_dvd_of_even {n j : ℕ} (hj : 12 < j) (hjn : j ≤ n / 2) (heven : Even n)
    (hd1 : adjPart (n - 1) ∣ j * (j - 1)) : ¬ j ∣ n := by
  rintro ⟨k, rfl⟩
  have h2j : 2 * j ≤ j * k := by omega
  have hk2 : 2 ≤ k := by nlinarith
  have hjk_ge : 26 ≤ j * k := by nlinarith
  have hodd : Odd (j * k - 1) := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  have hcop_j : Nat.Coprime (adjPart (j * k - 1)) j := by
    have h1 : Nat.Coprime (j * k - 1) j := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpjk : p ∣ j * k := dvd_mul_of_dvd_left hp2 k
      have hp_one : p ∣ j * k - (j * k - 1) := Nat.dvd_sub hpjk hp1
      rw [show j * k - (j * k - 1) = 1 by omega] at hp_one
      exact hp.not_dvd_one hp_one
    exact h1.coprime_dvd_left (adjPart_dvd (j * k - 1))
  have hd_j1 : adjPart (j * k - 1) ∣ j - 1 := hcop_j.dvd_of_dvd_mul_left hd1
  have hd_k1 : adjPart (j * k - 1) ∣ k - 1 := by
    have hsub : (j * k - 1) - k * (j - 1) = k - 1 := by
      have : k * (j - 1) + k = j * k := by
        calc k * (j - 1) + k = k * ((j - 1) + 1) := by ring
          _ = k * j := by rw [Nat.sub_add_cancel (by omega)]
          _ = j * k := mul_comm k j
      omega
    rw [← hsub]
    exact Nat.dvd_sub (adjPart_dvd (j * k - 1)) (dvd_mul_of_dvd_right hd_j1 k)
  have hle_k1 : adjPart (j * k - 1) ≤ k - 1 := Nat.le_of_dvd (by omega) hd_k1
  have hbound : j * k - 1 ≤ 3 * adjPart (j * k - 1) := le_three_mul_adjPart_of_odd hodd
  have hjk_le : j * k ≤ 3 * k := by omega
  nlinarith

/-- Every counterexample has `Even n`. -/
private lemma even_of_divisibilities {n j : ℕ} (hj : 12 < j) (hjn : j ≤ n / 2)
    (hd0 : adjPart n ∣ j) (hd2 : adjPart (n - 2) ∣ j * (j - 1) * (j - 2)) : Even n := by
  by_contra hnot
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot
  have hfac2 : n.factorization 2 = 0 := fac_two_eq_zero_of_odd hodd
  have hmul := adjPart_mul_cof n
  by_cases h3 : n.factorization 3 = 1
  · have hcof : cof n = 3 := by
      unfold cof
      rw [if_pos h3, hfac2]
      decide
    rw [hcof] at hmul
    obtain ⟨r, hr⟩ := hd0
    have h2j : 2 * j ≤ n := by omega
    have hm_pos : 0 < adjPart n := adjPart_pos (by omega)
    have hr1 : r = 1 := by nlinarith
    rw [hr1, mul_one] at hr
    have hn3j : n = 3 * j := by omega
    have hodd2 : Odd (n - 2) := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t - 1, by omega⟩
    have hnd3 : ¬ 3 ∣ n - 2 := by omega
    have hadj2 : adjPart (n - 2) = 3 * j - 2 := by
      rw [adjPart_eq_self_of_odd_not_three hodd2 hnd3, hn3j]
    rw [hadj2] at hd2
    have hodd3j : Odd (3 * j - 2) := by rwa [← hn3j]
    have hcop_j : Nat.Coprime (3 * j - 2) j := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have h2 : p ∣ 3 * j - (3 * j - 2) := Nat.dvd_sub (dvd_mul_of_dvd_right hp2 3) hp1
      rw [show 3 * j - (3 * j - 2) = 2 by omega] at h2
      have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp_eq2
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hodd3j
      exact hodd3j hp1
    have hcop_j1 : Nat.Coprime (3 * j - 2) (j - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have h1 : p ∣ (3 * j - 2) - 3 * (j - 1) := Nat.dvd_sub hp1 (dvd_mul_of_dvd_right hp2 3)
      rw [show (3 * j - 2) - 3 * (j - 1) = 1 by omega] at h1
      exact hp.not_dvd_one h1
    have hcop_j2 : Nat.Coprime (3 * j - 2) (j - 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have h4 : p ∣ (3 * j - 2) - 3 * (j - 2) := Nat.dvd_sub hp1 (dvd_mul_of_dvd_right hp2 3)
      rw [show (3 * j - 2) - 3 * (j - 2) = 4 by omega] at h4
      have hp_eq2 : p = 2 := by
        have hle := Nat.le_of_dvd (by decide) h4
        have := hp.two_le
        have hnot3 : p ≠ 3 := by intro e; subst e; exact absurd h4 (by decide)
        have hnot4 : p ≠ 4 := by intro e; subst e; exact absurd hp (by decide)
        omega
      subst hp_eq2
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hodd3j
      exact hodd3j hp1
    have hcop_all : Nat.Coprime (3 * j - 2) (j * (j - 1) * (j - 2)) :=
      (hcop_j.mul_right hcop_j1).mul_right hcop_j2
    have hd_one : 3 * j - 2 ∣ 1 := by
      simpa using hcop_all.dvd_of_dvd_mul_right (by simpa using hd2 : 3 * j - 2 ∣ 1 * (j * (j - 1) * (j - 2)))
    have hle := Nat.le_of_dvd (by decide) hd_one
    omega
  · have hcof : cof n = 1 := by
      unfold cof
      rw [if_neg h3, hfac2]
      decide
    rw [hcof, mul_one] at hmul
    rw [hmul] at hd0
    have hle := Nat.le_of_dvd (by omega) hd0
    omega

/-- Every counterexample satisfies `4 ∣ n`. -/
private lemma four_dvd_of_divisibilities {n j : ℕ} (hj : 12 < j) (hjn : j ≤ n / 2)
    (hd0 : adjPart n ∣ j) (hd1 : adjPart (n - 1) ∣ j * (j - 1))
    (hd2 : adjPart (n - 2) ∣ j * (j - 1) * (j - 2)) : 4 ∣ n := by
  have heven := even_of_divisibilities hj hjn hd0 hd2
  have hndvd := not_dvd_of_even hj hjn heven hd1
  by_contra hnot4
  have hmod4 : n % 4 = 2 := by
    obtain ⟨k, rfl⟩ := heven
    omega
  have hfac2 : n.factorization 2 = 1 := fac_two_eq_one_of_mod_four_eq_two hmod4
  have hmul := adjPart_mul_cof n
  obtain ⟨r, hr⟩ := hd0
  by_cases h3 : n.factorization 3 = 1
  · have hcof : cof n = 6 := by
      unfold cof
      rw [if_pos h3, hfac2]
      decide
    rw [hcof] at hmul
    have h2j : 2 * j ≤ n := by omega
    have hm_pos : 0 < adjPart n := adjPart_pos (by omega)
    have hr_pos : 1 ≤ r := by nlinarith
    have hr_le : r ≤ 3 := by nlinarith
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact hndvd ⟨6, by omega⟩
    · exact hndvd ⟨3, by omega⟩
    · exact hndvd ⟨2, by omega⟩
  · have hcof : cof n = 2 := by
      unfold cof
      rw [if_neg h3, hfac2]
      decide
    rw [hcof] at hmul
    have h2j : 2 * j ≤ n := by omega
    have hm_pos : 0 < adjPart n := adjPart_pos (by omega)
    have hr1 : r = 1 := by nlinarith
    subst hr1
    exact hndvd ⟨2, by omega⟩

/-- Quotient-congruence divisibility for `n - 1`: with `n = m * q` and `j = m * r`,
`adjPart (n - 1)` divides `r * (q - r)`. -/
private lemma adjPart_sub_one_dvd_quot {n j m q r : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hnq : n = m * q) (hjr : j = m * r) (hrq : r ≤ q)
    (hd1 : adjPart (n - 1) ∣ j * (j - 1)) :
    adjPart (n - 1) ∣ r * (q - r) := by
  have hqj : (q : ℤ) * (j : ℤ) = (r : ℤ) * (n : ℤ) := by
    exact_mod_cast (show q * j = r * n by rw [hnq, hjr]; ring)
  set d : ℕ := adjPart (n - 1)
  have hd_n1 : (d : ℤ) ∣ (n : ℤ) - 1 := by
    have h1 : d ∣ n - 1 := adjPart_dvd (n - 1)
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← h2]
    exact Int.natCast_dvd_natCast.mpr h1
  have hd_j : (d : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) := by
    have h2 : ((j * (j - 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one]
    rw [← h2]
    exact Int.natCast_dvd_natCast.mpr hd1
  have hid : (q : ℤ) ^ 2 * ((j : ℤ) * ((j : ℤ) - 1)) + (r : ℤ) * ((q : ℤ) - (r : ℤ)) =
      ((n : ℤ) - 1) * ((r : ℤ) ^ 2 * ((n : ℤ) + 1) - (r : ℤ) * (q : ℤ)) := by
    calc (q : ℤ) ^ 2 * ((j : ℤ) * ((j : ℤ) - 1)) + (r : ℤ) * ((q : ℤ) - (r : ℤ))
        = ((q : ℤ) * (j : ℤ)) ^ 2 - (q : ℤ) * ((q : ℤ) * (j : ℤ)) + (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by ring
      _ = ((r : ℤ) * (n : ℤ)) ^ 2 - (q : ℤ) * ((r : ℤ) * (n : ℤ)) + (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by rw [hqj]
      _ = ((n : ℤ) - 1) * ((r : ℤ) ^ 2 * ((n : ℤ) + 1) - (r : ℤ) * (q : ℤ)) := by ring
  have hd_rhs : (d : ℤ) ∣ (q : ℤ) ^ 2 * ((j : ℤ) * ((j : ℤ) - 1)) + (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by
    rw [hid]
    exact dvd_mul_of_dvd_left hd_n1 _
  have hd_rq : (d : ℤ) ∣ (r : ℤ) * ((q : ℤ) - (r : ℤ)) :=
    (dvd_add_right (dvd_mul_of_dvd_right hd_j _)).mp hd_rhs
  have hcast : ((r * (q - r) : ℕ) : ℤ) = (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hrq]
  rw [← hcast] at hd_rq
  exact Int.natCast_dvd_natCast.mp hd_rq

/-- Quotient-congruence divisibility for `n - 2`: with `n = m * q` and `j = m * r`,
`adjPart (n - 2)` divides `r * (q - r) * (q - 2 * r)`. -/
private lemma adjPart_sub_two_dvd_quot {n j m q r : ℕ} (hn : 3 ≤ n) (hj : 2 ≤ j)
    (hnq : n = m * q) (hjr : j = m * r) (hrq : 2 * r ≤ q)
    (hd2 : adjPart (n - 2) ∣ j * (j - 1) * (j - 2)) :
    adjPart (n - 2) ∣ r * (q - r) * (q - 2 * r) := by
  have hqj : (q : ℤ) * (j : ℤ) = (r : ℤ) * (n : ℤ) := by
    exact_mod_cast (show q * j = r * n by rw [hnq, hjr]; ring)
  set d : ℕ := adjPart (n - 2)
  have hd_n2 : (d : ℤ) ∣ (n : ℤ) - 2 := by
    have h1 : d ∣ n - 2 := adjPart_dvd (n - 2)
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [← h2]
    exact Int.natCast_dvd_natCast.mpr h1
  have hd_j : (d : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
    have h2 : ((j * (j - 1) * (j - 2) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hj]
      norm_num
    rw [← h2]
    exact Int.natCast_dvd_natCast.mpr hd2
  have hid : (q : ℤ) ^ 3 * ((j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2)) -
      4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) =
      ((n : ℤ) - 2) * ((r : ℤ) ^ 3 * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 4) -
        3 * (r : ℤ) ^ 2 * (q : ℤ) * ((n : ℤ) + 2) + 2 * (r : ℤ) * (q : ℤ) ^ 2) := by
    calc (q : ℤ) ^ 3 * ((j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2)) -
          4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ)))
        = ((q : ℤ) * (j : ℤ)) ^ 3 - 3 * (q : ℤ) * ((q : ℤ) * (j : ℤ)) ^ 2 +
          2 * (q : ℤ) ^ 2 * ((q : ℤ) * (j : ℤ)) -
          4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) := by ring
      _ = ((r : ℤ) * (n : ℤ)) ^ 3 - 3 * (q : ℤ) * ((r : ℤ) * (n : ℤ)) ^ 2 +
          2 * (q : ℤ) ^ 2 * ((r : ℤ) * (n : ℤ)) -
          4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) := by rw [hqj]
      _ = ((n : ℤ) - 2) * ((r : ℤ) ^ 3 * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 4) -
          3 * (r : ℤ) ^ 2 * (q : ℤ) * ((n : ℤ) + 2) + 2 * (r : ℤ) * (q : ℤ) ^ 2) := by ring
  have hd_diff : (d : ℤ) ∣ (q : ℤ) ^ 3 * ((j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2)) -
      4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) := by
    rw [hid]
    exact dvd_mul_of_dvd_left hd_n2 _
  have hd_4 : (d : ℤ) ∣ 4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) :=
    (dvd_sub_right (dvd_mul_of_dvd_right hd_j _)).mp hd_diff
  have hcast : ((4 * (r * (q - r) * (q - 2 * r)) : ℕ) : ℤ) =
      4 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)) * ((q : ℤ) - 2 * (r : ℤ))) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hrq,
      Nat.cast_mul]
    norm_num
  rw [← hcast] at hd_4
  have hd_4n : d ∣ 4 * (r * (q - r) * (q - 2 * r)) := Int.natCast_dvd_natCast.mp hd_4
  have hcop4 : Nat.Coprime d 4 := by
    have hodd : Odd d := adjPart_odd (by omega)
    have hcop2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
    exact hcop2.symm.pow_right 2
  exact hcop4.dvd_of_dvd_mul_left hd_4n

/-- Exact sextic sum-of-squares upper bound on `r * (q - r) * (q - 2 * r)`. -/
lemma sextic_bound {r q : ℕ} (hrq : 2 * r ≤ q) :
    108 * (r * (q - r) * (q - 2 * r)) ^ 2 ≤ q ^ 6 := by
  zify [hrq, show r ≤ q by omega]
  set t : ℤ := (q : ℤ) - 2 * (r : ℤ)
  have ht : 0 ≤ t := by omega
  have hr : 0 ≤ (r : ℤ) := Nat.cast_nonneg r
  have hq : (q : ℤ) = t + 2 * (r : ℤ) := by omega
  have hqr : (q : ℤ) - (r : ℤ) = t + (r : ℤ) := by omega
  rw [hqr, hq]
  have hid : (t + 2 * (r : ℤ)) ^ 6 - 108 * ((r : ℤ) * (t + (r : ℤ)) * t) ^ 2 =
      (2 * (r : ℤ) ^ 2 + 2 * (r : ℤ) * t - t ^ 2) ^ 2 *
        (16 * (r : ℤ) ^ 2 + 16 * (r : ℤ) * t + t ^ 2) := by ring
  have hpos : 0 ≤ (2 * (r : ℤ) ^ 2 + 2 * (r : ℤ) * t - t ^ 2) ^ 2 *
      (16 * (r : ℤ) ^ 2 + 16 * (r : ℤ) * t + t ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  linarith

/-- Global sextic inequality `3 * ((n - 1) * (n - 2)) ^ 2 ≤ (cof n) ^ 6`, and the stronger
factor `27` when `3 ∣ n`. -/
private lemma global_sextic_bounds {n j : ℕ} (hj : 12 < j) (hjn : j ≤ n / 2) (h4 : 4 ∣ n)
    (hndvd : ¬ j ∣ n) (hd0 : adjPart n ∣ j) (hd1 : adjPart (n - 1) ∣ j * (j - 1))
    (hd2 : adjPart (n - 2) ∣ j * (j - 1) * (j - 2)) :
    let m := adjPart n
    let q := cof n
    let r := j / m
    1 ≤ r ∧ 2 * r < q ∧ ¬ r ∣ q ∧ n = m * q ∧ j = m * r ∧
    adjPart (n - 1) ∣ r * (q - r) ∧
    adjPart (n - 1) * adjPart (n - 2) ∣ r * (q - r) * (q - 2 * r) ∧
    3 * ((n - 1) * (n - 2)) ^ 2 ≤ q ^ 6 ∧
    (3 ∣ n → 27 * ((n - 1) * (n - 2)) ^ 2 ≤ q ^ 6) := by
  dsimp only
  set m := adjPart n
  set q := cof n
  set r := j / m
  have hm_pos : 0 < m := adjPart_pos (by omega)
  have hnq : n = m * q := (adjPart_mul_cof n).symm
  have hjr : j = m * r := (Nat.mul_div_cancel' hd0).symm
  have hr1 : 1 ≤ r := by
    by_contra! h0
    have hr0 : r = 0 := Nat.lt_one_iff.mp h0
    rw [hr0, mul_zero] at hjr
    omega
  have hnot_rq : ¬ r ∣ q := by
    rintro ⟨k, hk⟩
    exact hndvd ⟨k, by rw [hnq, hjr, hk]; ring⟩
  have h2rq : 2 * r < q := by
    have h2j : 2 * j ≤ n := by omega
    have hle : 2 * r ≤ q := by nlinarith
    by_contra! hge
    have heq : q = 2 * r := by omega
    exact hnot_rq ⟨2, by omega⟩
  have hq1 : adjPart (n - 1) ∣ r * (q - r) :=
    adjPart_sub_one_dvd_quot (by omega) (by omega) hnq hjr (by omega) hd1
  have hq2 : adjPart (n - 2) ∣ r * (q - r) * (q - 2 * r) :=
    adjPart_sub_two_dvd_quot (by omega) (by omega) hnq hjr (by omega) hd2
  have hcop12 : Nat.Coprime (adjPart (n - 1)) (adjPart (n - 2)) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using adjPart_coprime_pred (n := n - 1) (by omega)
  have hqprod : adjPart (n - 1) * adjPart (n - 2) ∣ r * (q - r) * (q - 2 * r) :=
    hcop12.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hq1 _) hq2
  have hpos_rhs : 0 < r * (q - r) * (q - 2 * r) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hle_prod : adjPart (n - 1) * adjPart (n - 2) ≤ r * (q - r) * (q - 2 * r) :=
    Nat.le_of_dvd hpos_rhs hqprod
  have hsex := sextic_bound (show 2 * r ≤ q by omega)
  have hb1 : (n - 1) * (n - 2) ≤ 6 * (adjPart (n - 1) * adjPart (n - 2)) :=
    adjPart_sub_one_mul_sub_two_bound (by omega) h4
  have hglob : 3 * ((n - 1) * (n - 2)) ^ 2 ≤ q ^ 6 := by
    have hsq1 : ((n - 1) * (n - 2)) ^ 2 ≤ 36 * (adjPart (n - 1) * adjPart (n - 2)) ^ 2 := by
      have h := Nat.pow_le_pow_left hb1 2
      simpa [mul_pow] using h
    have hsq2 : (adjPart (n - 1) * adjPart (n - 2)) ^ 2 ≤ (r * (q - r) * (q - 2 * r)) ^ 2 :=
      Nat.pow_le_pow_left hle_prod 2
    nlinarith
  refine ⟨hr1, h2rq, hnot_rq, hnq, hjr, hq1, hqprod, hglob, ?_⟩
  intro h3
  have heq2 := adjPart_sub_one_mul_sub_two_eq_of_dvd_three (by omega) h4 h3
  have hsq2 : (adjPart (n - 1) * adjPart (n - 2)) ^ 2 ≤ (r * (q - r) * (q - 2 * r)) ^ 2 :=
    Nat.pow_le_pow_left hle_prod 2
  have hsq1 : ((n - 1) * (n - 2)) ^ 2 = 4 * (adjPart (n - 1) * adjPart (n - 2)) ^ 2 := by
    rw [heq2]; ring
  nlinarith

private lemma nat_le_of_mul_sub_sq {n c K B : ℕ} (h : c * ((n - 1) * (n - 2)) ^ 2 ≤ B)
    (hK : B < c * (K * (K - 1)) ^ 2) : n ≤ K := by
  by_contra! hgt
  have h1 : K ≤ n - 1 := by omega
  have h2 : K - 1 ≤ n - 2 := by omega
  have h3 : K * (K - 1) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul h1 h2
  have h4 : (K * (K - 1)) ^ 2 ≤ ((n - 1) * (n - 2)) ^ 2 := Nat.pow_le_pow_left h3 2
  have h5 : c * (K * (K - 1)) ^ 2 ≤ c * ((n - 1) * (n - 2)) ^ 2 := Nat.mul_le_mul_left c h4
  omega

/-- Every counterexample satisfies `64 ∣ n` (i.e., `6 ≤ n.factorization 2`). -/
private lemma six_le_fac_two_of_counterexample {n j : ℕ} (hj : 12 < j) (hjn : j ≤ n / 2)
    (hd0 : adjPart n ∣ j) (hd1 : adjPart (n - 1) ∣ j * (j - 1))
    (hd2 : adjPart (n - 2) ∣ j * (j - 1) * (j - 2)) :
    6 ≤ n.factorization 2 := by
  have h4 := four_dvd_of_divisibilities hj hjn hd0 hd1 hd2
  have heven := even_of_divisibilities hj hjn hd0 hd2
  have hndvd := not_dvd_of_even hj hjn heven hd1
  obtain ⟨_, h2rq, _, hnq, hjr, _, _, hglob, hglob3⟩ :=
    global_sextic_bounds hj hjn h4 hndvd hd0 hd1 hd2
  have h2j_lt : 2 * j < n := by
    rw [hnq, hjr]
    have hm_pos : 0 < adjPart n := adjPart_pos (by omega)
    nlinarith
  have hm_odd : Odd (adjPart n) := adjPart_odd (by omega)
  have h2le : 2 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using h4)
  by_contra! hlt6
  by_cases h3 : n.factorization 3 = 1
  · have hd3 : 3 ∣ n :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mpr (by omega)
    have hnd3m : ¬ 3 ∣ adjPart n := not_three_dvd_adjPart_of_fac_eq_one (by omega) h3
    have h27 := hglob3 hd3
    have hq_eq : cof n = 3 * 2 ^ (n.factorization 2) := by unfold cof; rw [if_pos h3]
    rw [hq_eq] at h27 hnq
    have hcases : n.factorization 2 = 2 ∨ n.factorization 2 = 3 ∨
        n.factorization 2 = 4 ∨ n.factorization 2 = 5 := by omega
    rcases hcases with hv | hv | hv | hv
    · rw [hv] at h27
      have hn_le : n ≤ 25 := nat_le_of_mul_sub_sq h27 (by norm_num)
      omega
    · rw [hv] at h27 hnq
      have hn_le : n ≤ 53 := nat_le_of_mul_sub_sq h27 (by norm_num)
      have hm_cases : adjPart n = 1 ∨ adjPart n = 3 ∨ 5 ≤ adjPart n := by
        obtain ⟨t, ht⟩ := hm_odd; omega
      rcases hm_cases with hm1 | hm3 | hm5
      · omega
      · rw [hm3] at hnd3m; exact hnd3m dvd_rfl
      · omega
    · rw [hv] at h27 hnq
      have hn_le : n ≤ 148 := nat_le_of_mul_sub_sq h27 (by norm_num)
      have hm_cases : adjPart n = 1 ∨ adjPart n = 3 ∨ 5 ≤ adjPart n := by
        obtain ⟨t, ht⟩ := hm_odd; omega
      rcases hm_cases with hm1 | hm3 | hm5
      · have hn48 : n = 48 := by omega
        subst hn48
        have h47 : adjPart 47 = 47 := adjPart_eq_self_of_odd_not_three (by decide) (by decide)
        rw [h47] at hd1
        have hp47 : Nat.Prime 47 := by norm_num
        rcases hp47.dvd_mul.mp hd1 with hdj | hdj1
        · have := Nat.le_of_dvd (by omega) hdj; omega
        · have := Nat.le_of_dvd (by omega) hdj1; omega
      · rw [hm3] at hnd3m; exact hnd3m dvd_rfl
      · omega
    · rw [hv] at h27 hnq
      have hn_le : n ≤ 414 := nat_le_of_mul_sub_sq h27 (by norm_num)
      have hm_cases : adjPart n = 1 ∨ adjPart n = 3 ∨ 5 ≤ adjPart n := by
        obtain ⟨t, ht⟩ := hm_odd; omega
      rcases hm_cases with hm1 | hm3 | hm5
      · have hn96 : n = 96 := by omega
        subst hn96
        have h95 : adjPart 95 = 95 := adjPart_eq_self_of_odd_not_three (by decide) (by decide)
        have h94 : adjPart 94 = 47 := by
          have hm94 := adjPart_mul_cof 94
          have hc94 : cof 94 = 2 := by
            unfold cof
            rw [fac_two_eq_one_of_mod_four_eq_two (by decide : 94 % 4 = 2),
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 94)]
            decide
          rw [hc94] at hm94
          omega
        rw [h95] at hd1
        rw [h94] at hd2
        have hp47 : Nat.Prime 47 := by norm_num
        have hj47 : j = 47 := by
          rcases hp47.dvd_mul.mp hd2 with hdjj | hdj2
          · rcases hp47.dvd_mul.mp hdjj with hdj | hdj1
            · have := Nat.le_of_dvd (by omega) hdj; omega
            · have := Nat.le_of_dvd (by omega) hdj1; omega
          · have := Nat.le_of_dvd (by omega) hdj2; omega
        subst hj47
        exact absurd hd1 (by decide)
      · rw [hm3] at hnd3m; exact hnd3m dvd_rfl
      · omega
  · have hq_eq : cof n = 2 ^ (n.factorization 2) := by unfold cof; rw [if_neg h3]
    rw [hq_eq] at hglob hnq
    have hm_ne3 : adjPart n ≠ 3 := by
      intro hm3
      rw [hm3] at hnq
      have hf3 : n.factorization 3 = 1 := by
        rw [hnq, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero]
      exact h3 hf3
    have hcases : n.factorization 2 = 2 ∨ n.factorization 2 = 3 ∨
        n.factorization 2 = 4 ∨ n.factorization 2 = 5 := by omega
    rcases hcases with hv | hv | hv | hv
    · rw [hv] at hglob
      have hn_le : n ≤ 25 := nat_le_of_mul_sub_sq hglob (by norm_num)
      omega
    · rw [hv] at hglob
      have hn_le : n ≤ 25 := nat_le_of_mul_sub_sq hglob (by norm_num)
      omega
    · rw [hv] at hglob hnq
      have hn_le : n ≤ 50 := nat_le_of_mul_sub_sq hglob (by norm_num)
      have hm_cases : adjPart n = 1 ∨ adjPart n = 3 ∨ 5 ≤ adjPart n := by
        obtain ⟨t, ht⟩ := hm_odd; omega
      rcases hm_cases with hm1 | hm3 | hm5
      · omega
      · exact hm_ne3 hm3
      · omega
    · rw [hv] at hglob hnq
      have hn_le : n ≤ 139 := nat_le_of_mul_sub_sq hglob (by norm_num)
      have hm_cases : adjPart n = 1 ∨ adjPart n = 3 ∨ 5 ≤ adjPart n := by
        obtain ⟨t, ht⟩ := hm_odd; omega
      rcases hm_cases with hm1 | hm3 | hm5
      · have hn32 : n = 32 := by omega
        subst hn32
        have h31 : adjPart 31 = 31 := adjPart_eq_self_of_odd_not_three (by decide) (by decide)
        rw [h31] at hd1
        have hp31 : Nat.Prime 31 := by norm_num
        rcases hp31.dvd_mul.mp hd1 with hdj | hdj1
        · have := Nat.le_of_dvd (by omega) hdj; omega
        · have := Nat.le_of_dvd (by omega) hdj1; omega
      · exact hm_ne3 hm3
      · omega

/-- Unconditional Mersenne-prime exclusion for `n = 2 ^ a` (`6 ≤ a`):
neither `2 ^ a - 1` nor `2 ^ (a - 1) - 1` can be prime, which in particular forces `9 ≤ a`. -/
private lemma mersenne_composite_and_ge_nine {a j : ℕ} (ha : 6 ≤ a) (hj : 12 < j) (h2j : 2 * j < 2 ^ a)
    (hd1 : adjPart (2 ^ a - 1) ∣ j * (j - 1))
    (hd2 : adjPart (2 ^ a - 2) ∣ j * (j - 1) * (j - 2)) :
    9 ≤ a ∧ ¬ (2 ^ a - 1).Prime ∧ ¬ (2 ^ (a - 1) - 1).Prime := by
  have h2a_ge : 64 ≤ 2 ^ a := calc
    64 = 2 ^ 6 := by decide
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h2a1_ge : 32 ≤ 2 ^ (a - 1) := calc
    32 = 2 ^ 5 := by decide
    _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2a_eq : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  have hnp1 : ¬ (2 ^ a - 1).Prime := by
    intro hp
    have hodd : Odd (2 ^ a - 1) := ⟨2 ^ (a - 1) - 1, by omega⟩
    have hnd3 : ¬ 3 ∣ 2 ^ a - 1 := by
      intro hd3
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3
      omega
    rw [adjPart_eq_self_of_odd_not_three hodd hnd3] at hd1
    rcases hp.dvd_mul.mp hd1 with hdj | hdj1
    · have := Nat.le_of_dvd (by omega) hdj; omega
    · have := Nat.le_of_dvd (by omega) hdj1; omega
  have hnp2 : ¬ (2 ^ (a - 1) - 1).Prime := by
    intro hp
    set p := 2 ^ (a - 1) - 1
    have h2a2 : 2 ^ a - 2 = 2 * p := by omega
    have hmod4 : (2 ^ a - 2) % 4 = 2 := by
      have h4 : 4 ∣ 2 ^ a := by
        rw [show a = (a - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
      obtain ⟨k, hk⟩ := h4
      omega
    have hnd3 : ¬ 3 ∣ 2 ^ a - 2 := by
      intro hd3
      rw [h2a2] at hd3
      have h3p : 3 ∣ p := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hd3
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
      omega
    have hadj2 : adjPart (2 ^ a - 2) = p := by
      have hm := adjPart_mul_cof (2 ^ a - 2)
      have hc : cof (2 ^ a - 2) = 2 := by
        unfold cof
        rw [fac_two_eq_one_of_mod_four_eq_two hmod4, Nat.factorization_eq_zero_of_not_dvd hnd3]
        decide
      rw [hc] at hm
      omega
    rw [hadj2] at hd2
    have hjp : j = p := by
      have hjle : j ≤ p := by omega
      rcases hp.dvd_mul.mp hd2 with hdjj | hdj2
      · rcases hp.dvd_mul.mp hdjj with hdj | hdj1
        · have := Nat.le_of_dvd (by omega) hdj; omega
        · have := Nat.le_of_dvd (by omega) hdj1; omega
      · have := Nat.le_of_dvd (by omega) hdj2; omega
    rw [hjp] at hd1
    have h2p1 : 2 ^ a - 1 = 2 * p + 1 := by omega
    have hcop_p : Nat.Coprime (adjPart (2 ^ a - 1)) p := by
      have h1 : Nat.Coprime (2 * p + 1) p := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hq1 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hq2 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
        have hq_one : q ∣ (2 * p + 1) - 2 * p := Nat.dvd_sub hq1 (dvd_mul_of_dvd_right hq2 2)
        rw [show (2 * p + 1) - 2 * p = 1 by omega] at hq_one
        exact hq.not_dvd_one hq_one
      rw [← h2p1] at h1
      exact h1.coprime_dvd_left (adjPart_dvd (2 ^ a - 1))
    have hdp1 : adjPart (2 ^ a - 1) ∣ p - 1 := hcop_p.dvd_of_dvd_mul_left hd1
    have hd3 : adjPart (2 ^ a - 1) ∣ 3 := by
      have hsub : (2 ^ a - 1) - 2 * (p - 1) = 3 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (adjPart_dvd (2 ^ a - 1)) (dvd_mul_of_dvd_right hdp1 2)
    have hadj_le3 : adjPart (2 ^ a - 1) ≤ 3 := Nat.le_of_dvd (by decide) hd3
    have hadj_ne3 : adjPart (2 ^ a - 1) ≠ 3 := by
      intro heq
      have h1 := adjPart_fac_three_ne_one (by omega : 0 < 2 ^ a - 1)
      rw [heq, Nat.Prime.factorization_self Nat.prime_three] at h1
      exact h1 rfl
    have hadj_ne2 : adjPart (2 ^ a - 1) ≠ 2 := by
      intro heq
      have hodd := adjPart_odd (by omega : 0 < 2 ^ a - 1)
      rw [heq] at hodd
      exact absurd hodd (by decide)
    have hadj1 : adjPart (2 ^ a - 1) = 1 := by
      have := adjPart_pos (by omega : 0 < 2 ^ a - 1)
      omega
    have hodd_m : Odd (2 ^ a - 1) := ⟨p, by omega⟩
    have hle3 := le_three_mul_adjPart_of_odd hodd_m
    rw [hadj1] at hle3
    omega
  refine ⟨?_, hnp1, hnp2⟩
  by_contra! hlt9
  have hcases : a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnp2 (by norm_num : Nat.Prime (2 ^ (6 - 1) - 1))
  · exact hnp1 (by norm_num : Nat.Prime (2 ^ 7 - 1))
  · exact hnp2 (by norm_num : Nat.Prime (2 ^ (8 - 1) - 1))

/-- Unconditional Thabit-prime exclusion for `n = 3 * 2 ^ a` (`6 ≤ a`):
neither `3 * 2 ^ a - 1` nor `3 * 2 ^ (a - 1) - 1` can be prime, which also forces `9 ≤ a`. -/
lemma thabit_composite_and_ge_nine {a j : ℕ} (ha : 6 ≤ a) (hj : 12 < j) (h2j : 2 * j < 3 * 2 ^ a)
    (hd1 : 3 * 2 ^ a - 1 ∣ j * (j - 1))
    (hd2 : 3 * 2 ^ (a - 1) - 1 ∣ j * (j - 1) * (j - 2)) :
    9 ≤ a ∧ ¬ (3 * 2 ^ a - 1).Prime ∧ ¬ (3 * 2 ^ (a - 1) - 1).Prime := by
  have h2a1_ge : 32 ≤ 2 ^ (a - 1) := calc
    32 = 2 ^ 5 := by decide
    _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2a_eq : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  have hnp1 : ¬ (3 * 2 ^ a - 1).Prime := by
    intro hp
    rcases hp.dvd_mul.mp hd1 with hdj | hdj1
    · have := Nat.le_of_dvd (by omega) hdj; omega
    · have := Nat.le_of_dvd (by omega) hdj1; omega
  have hnp2 : ¬ (3 * 2 ^ (a - 1) - 1).Prime := by
    intro hp
    set p := 3 * 2 ^ (a - 1) - 1
    have hjp : j = p := by
      have hjle : j ≤ p := by omega
      rcases hp.dvd_mul.mp hd2 with hdjj | hdj2
      · rcases hp.dvd_mul.mp hdjj with hdj | hdj1
        · have := Nat.le_of_dvd (by omega) hdj; omega
        · have := Nat.le_of_dvd (by omega) hdj1; omega
      · have := Nat.le_of_dvd (by omega) hdj2; omega
    rw [hjp] at hd1
    have h2p1 : 3 * 2 ^ a - 1 = 2 * p + 1 := by omega
    rw [h2p1] at hd1
    have hcop_p : Nat.Coprime (2 * p + 1) p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hq1 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hq2 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
      have hq_one : q ∣ (2 * p + 1) - 2 * p := Nat.dvd_sub hq1 (dvd_mul_of_dvd_right hq2 2)
      rw [show (2 * p + 1) - 2 * p = 1 by omega] at hq_one
      exact hq.not_dvd_one hq_one
    have hdp1 : 2 * p + 1 ∣ p - 1 := hcop_p.dvd_of_dvd_mul_left hd1
    have hle := Nat.le_of_dvd (by omega) hdp1
    omega
  refine ⟨?_, hnp1, hnp2⟩
  by_contra! hlt9
  have hcases : a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnp1 (by norm_num : Nat.Prime (3 * 2 ^ 6 - 1))
  · exact hnp2 (by norm_num : Nat.Prime (3 * 2 ^ (7 - 1) - 1))
  · exact hnp2 (by norm_num : Nat.Prime (3 * 2 ^ (8 - 1) - 1))

private lemma sq_lt_of_sextic {m q : ℕ} (hm5 : 5 ≤ m) (hq64 : 64 ≤ q)
    (hglob : 3 * ((m * q - 1) * (m * q - 2)) ^ 2 ≤ q ^ 6) : m ^ 2 < q := by
  have hmq320 : 320 ≤ m * q := by nlinarith
  have h1 : 9 * (m * q) ≤ 10 * (m * q - 2) := by omega
  have h9 : (9 * (m * q)) ^ 4 ≤ (10 * (m * q - 2)) ^ 4 := Nat.pow_le_pow_left h1 4
  have h9e : (9 * (m * q)) ^ 4 = 6561 * (m * q) ^ 4 := by ring
  have h5 : (10 * (m * q - 2)) ^ 4 = 10000 * (m * q - 2) ^ 4 := by ring
  have hpos : 0 < (m * q) ^ 4 := by positivity
  have h3' : 10000 * (m * q) ^ 4 < 3 * (10 * (m * q - 2)) ^ 4 := by nlinarith
  have hstep : (m * q - 2) ^ 2 ≤ (m * q - 1) * (m * q - 2) := by
    rw [sq]
    exact Nat.mul_le_mul_right (m * q - 2) (by omega)
  have h4' : (m * q - 2) ^ 4 ≤ ((m * q - 1) * (m * q - 2)) ^ 2 := by
    have hsq := Nat.pow_le_pow_left hstep 2
    rwa [← pow_mul] at hsq
  have hlt4 : (m * q) ^ 4 < q ^ 6 := by nlinarith
  have hm4 : m ^ 4 * q ^ 4 < q ^ 2 * q ^ 4 := by
    calc m ^ 4 * q ^ 4 = (m * q) ^ 4 := by ring
      _ < q ^ 6 := hlt4
      _ = q ^ 2 * q ^ 4 := by ring
  have hm4q2 : m ^ 4 < q ^ 2 := lt_of_mul_lt_mul_right hm4 (Nat.zero_le _)
  nlinarith

/-- Hypothesis 1 (pure power-of-two / composite Mersenne pair): `n = 2 ^ a` with `a ≥ 9`,
both `2 ^ a - 1` and `2 ^ (a - 1) - 1` composite, and all adjusted odd-part divisibilities. -/
def H1 : Prop :=
  let adj : ℕ → ℕ := fun x =>
    if x.factorization 3 = 1 then x / 2 ^ (x.factorization 2) / 3 else x / 2 ^ (x.factorization 2)
  ∀ a j : ℕ, 9 ≤ a → 12 < j → 2 * j < 2 ^ a → (2 ^ a) ^ 2 ≤ j ^ 3 →
    ¬ (2 ^ a - 1).Prime → ¬ (2 ^ (a - 1) - 1).Prime →
    adj (2 ^ a - 1) ∣ j * (j - 1) →
    adj (2 ^ a - 2) ∣ j * (j - 1) * (j - 2) →
    adj (2 ^ a - 1) * adj (2 ^ a - 2) ∣ j * (2 ^ a - j) * (2 ^ a - 2 * j) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd ((2 ^ a).choose 3) ((2 ^ a).choose j)

/-- Hypothesis 2 (three-times-power-of-two / composite Thabit pair): `n = 3 * 2 ^ a` with
`a ≥ 9`, both `3 * 2 ^ a - 1` and `3 * 2 ^ (a - 1) - 1` composite, and all exact
odd-part divisibilities. -/
def H2 : Prop :=
  ∀ a j : ℕ, 9 ≤ a → 12 < j → 2 * j < 3 * 2 ^ a → (3 * 2 ^ a) ^ 2 ≤ j ^ 3 →
    ¬ (3 * 2 ^ a - 1).Prime → ¬ (3 * 2 ^ (a - 1) - 1).Prime →
    3 * 2 ^ a - 1 ∣ j * (j - 1) →
    3 * 2 ^ (a - 1) - 1 ∣ j * (j - 1) * (j - 2) →
    (3 * 2 ^ a - 1) * (3 * 2 ^ (a - 1) - 1) ∣ j * (3 * 2 ^ a - j) * (3 * 2 ^ a - 2 * j) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd ((3 * 2 ^ a).choose 3) ((3 * 2 ^ a).choose j)

/-- Hypothesis 3 (nontrivial odd-part family): `n = m * q` and `j = m * r` with `Odd m`,
`5 ≤ m`, `64 ∣ q`, `m ^ 2 < q`, the sextic bound `3 * ((m * q - 1) * (m * q - 2)) ^ 2 ≤ q ^ 6`,
and both `j`-level and quotient-level adjusted odd-part divisibilities. -/
def H3 : Prop :=
  let adj : ℕ → ℕ := fun x =>
    if x.factorization 3 = 1 then x / 2 ^ (x.factorization 2) / 3 else x / 2 ^ (x.factorization 2)
  ∀ m q r : ℕ, Odd m → 5 ≤ m → 64 ∣ q →
    ((∃ a : ℕ, 6 ≤ a ∧ q = 2 ^ a) ∨ (∃ a : ℕ, 6 ≤ a ∧ q = 3 * 2 ^ a ∧ ¬ 3 ∣ m)) →
    1 ≤ r → 2 * r < q → ¬ r ∣ q → 12 < m * r → (m * q) ^ 2 ≤ (m * r) ^ 3 →
    m ^ 2 < q → 3 * ((m * q - 1) * (m * q - 2)) ^ 2 ≤ q ^ 6 →
    adj (m * q - 1) ∣ r * (q - r) →
    adj (m * q - 1) * adj (m * q - 2) ∣ r * (q - r) * (q - 2 * r) →
    adj (m * q - 1) ∣ (m * r) * (m * r - 1) →
    adj (m * q - 2) ∣ (m * r) * (m * r - 1) * (m * r - 2) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd ((m * q).choose 3) ((m * q).choose (m * r))

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R3_H2_R2.H1 := by
  intro h1 h2 h3 n j hj hjn hcub
  by_contra hbad
  have hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
    fun p hp h3 hd => hbad ⟨p, hp, h3, hd⟩
  obtain ⟨hd0, hd1, hd2⟩ := adjPart_divisibilities (by omega) (by omega) hno
  have h4 := four_dvd_of_divisibilities hj hjn hd0 hd1 hd2
  have heven := even_of_divisibilities hj hjn hd0 hd2
  have hndvd := not_dvd_of_even hj hjn heven hd1
  have h6 : 6 ≤ n.factorization 2 := six_le_fac_two_of_counterexample hj hjn hd0 hd1 hd2
  obtain ⟨hr1, h2rq, hnot_rq, hnq, hjr, hq1, hqprod, hglob, _⟩ :=
    global_sextic_bounds hj hjn h4 hndvd hd0 hd1 hd2
  set m := adjPart n
  set q := cof n
  set r := j / m
  set a := n.factorization 2
  have hm_odd : Odd m := adjPart_odd (by omega)
  have h64_pow : 64 ∣ 2 ^ a := by
    rw [show a = (a - 6) + 6 by omega, pow_add]
    exact dvd_mul_left 64 _
  by_cases hf3 : n.factorization 3 = 1
  · have hq_eq : q = 3 * 2 ^ a := by unfold q cof; rw [if_pos hf3]
    have hnd3m : ¬ 3 ∣ m := not_three_dvd_adjPart_of_fac_eq_one (by omega) hf3
    have hm_cases : m = 1 ∨ 5 ≤ m := by
      obtain ⟨t, ht⟩ := hm_odd
      by_cases hm3 : m = 3
      · exfalso; rw [hm3] at hnd3m; exact hnd3m dvd_rfl
      · omega
    rcases hm_cases with hm1 | hm5
    · have hn_eq : n = 3 * 2 ^ a := by rw [hnq, hm1, one_mul, hq_eq]
      have hr_eq : r = j := by rw [hjr, hm1, one_mul]
      have h2j_lt : 2 * j < 3 * 2 ^ a := by rw [← hq_eq, ← hr_eq]; exact h2rq
      have h2a_eq : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
      have hodd1 : Odd (3 * 2 ^ a - 1) := ⟨3 * 2 ^ (a - 1) - 1, by
        have : 64 ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h64_pow; omega⟩
      have hnd3_1 : ¬ 3 ∣ 3 * 2 ^ a - 1 := by
        have : 64 ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h64_pow; omega
      have hadj1 : adjPart (3 * 2 ^ a - 1) = 3 * 2 ^ a - 1 :=
        adjPart_eq_self_of_odd_not_three hodd1 hnd3_1
      have hadj2 : adjPart (3 * 2 ^ a - 2) = 3 * 2 ^ (a - 1) - 1 := by
        have hm2 := adjPart_mul_cof (3 * 2 ^ a - 2)
        have h4_3 : 4 ∣ 3 * 2 ^ a := dvd_mul_of_dvd_right (dvd_trans (by decide : 4 ∣ 64) h64_pow) 3
        have hmod4 : (3 * 2 ^ a - 2) % 4 = 2 := by
          obtain ⟨k, hk⟩ := h4_3
          have : 64 ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h64_pow
          omega
        have hnd3_2 : ¬ 3 ∣ 3 * 2 ^ a - 2 := by
          have : 64 ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h64_pow; omega
        have hc2 : cof (3 * 2 ^ a - 2) = 2 := by
          unfold cof
          rw [fac_two_eq_one_of_mod_four_eq_two hmod4, Nat.factorization_eq_zero_of_not_dvd hnd3_2]
          decide
        rw [hc2] at hm2
        have : 64 ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h64_pow
        omega
      rw [hn_eq, hadj1] at hd1
      rw [hn_eq, hadj2] at hd2
      rw [hn_eq, hadj1, hadj2, hr_eq, hq_eq] at hqprod
      obtain ⟨ha9, hnp1, hnp2⟩ := thabit_composite_and_ge_nine h6 hj h2j_lt hd1 hd2
      rw [hn_eq] at hcub hbad
      exact hbad (h2 a j ha9 hj h2j_lt hcub hnp1 hnp2 hd1 hd2 hqprod)
    · have h64q : 64 ∣ q := by rw [hq_eq]; exact dvd_mul_of_dvd_right h64_pow 3
      have hq64 : 64 ≤ q := Nat.le_of_dvd (by rw [hq_eq]; positivity) h64q
      have hglob' : 3 * ((m * q - 1) * (m * q - 2)) ^ 2 ≤ q ^ 6 := by rwa [← hnq]
      have hmq2 : m ^ 2 < q := sq_lt_of_sextic hm5 hq64 hglob'
      rw [hnq] at hcub hd1 hd2 hq1 hqprod hbad
      rw [hjr] at hcub hd1 hd2 hbad hj
      dsimp only [adjPart, oddPart] at hq1 hqprod hd1 hd2
      exact hbad (h3 m q r hm_odd hm5 h64q (Or.inr ⟨a, h6, hq_eq, hnd3m⟩) hr1 h2rq hnot_rq hj
        hcub hmq2 hglob' hq1 hqprod hd1 hd2)
  · have hq_eq : q = 2 ^ a := by unfold q cof; rw [if_neg hf3]
    have hm_ne3 : m ≠ 3 := by
      intro hm3
      have hfac3 : n.factorization 3 = 1 := by
        rw [hnq, hm3, hq_eq, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero]
      exact hf3 hfac3
    have hm_cases : m = 1 ∨ 5 ≤ m := by
      obtain ⟨t, ht⟩ := hm_odd
      omega
    rcases hm_cases with hm1 | hm5
    · have hn_eq : n = 2 ^ a := by rw [hnq, hm1, one_mul, hq_eq]
      have hr_eq : r = j := by rw [hjr, hm1, one_mul]
      have h2j_lt : 2 * j < 2 ^ a := by rw [← hq_eq, ← hr_eq]; exact h2rq
      rw [hn_eq] at hd1 hd2 hcub hbad
      rw [hn_eq, hr_eq, hq_eq] at hqprod
      obtain ⟨ha9, hnp1, hnp2⟩ := mersenne_composite_and_ge_nine h6 hj h2j_lt hd1 hd2
      dsimp only [adjPart, oddPart] at hd1 hd2 hqprod
      exact hbad (h1 a j ha9 hj h2j_lt hcub hnp1 hnp2 hd1 hd2 hqprod)
    · have h64q : 64 ∣ q := by rw [hq_eq]; exact h64_pow
      have hq64 : 64 ≤ q := Nat.le_of_dvd (by rw [hq_eq]; positivity) h64q
      have hglob' : 3 * ((m * q - 1) * (m * q - 2)) ^ 2 ≤ q ^ 6 := by rwa [← hnq]
      have hmq2 : m ^ 2 < q := sq_lt_of_sextic hm5 hq64 hglob'
      rw [hnq] at hcub hd1 hd2 hq1 hqprod hbad
      rw [hjr] at hcub hd1 hd2 hbad hj
      dsimp only [adjPart, oddPart] at hq1 hqprod hd1 hd2
      exact hbad (h3 m q r hm_odd hm5 h64q (Or.inl ⟨a, h6, hq_eq⟩) hr1 h2rq hnot_rq hj
        hcub hmq2 hglob' hq1 hqprod hd1 hd2)

end OMA.R_Erdos699_erdos_699_R3_H2_R2_H1_R1
