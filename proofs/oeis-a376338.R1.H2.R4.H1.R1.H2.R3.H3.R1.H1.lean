import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1

-- Step oeis-a376338.R1.H2.R4.H1.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction oeis-a376338.R1.H2.R4.H1.R1.H2.R3.H3.R1
-- Credit: @huurou
-- H1 := ∀ p a : ℕ, p ≤ 300 → p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

open OMA.S_oeis_a376338 Finset

private theorem two_distinct_factors {n : ℕ} (hn : 1 < n)
    (hs : Squarefree n) (hp : ¬ n.Prime) :
    ∃ q r, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ n ∧ r ∣ n := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hcard : 1 < n.primeFactors.card := by
    by_contra! h
    rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      rw [hq, Finset.prod_singleton] at hprod
      exact hp (hprod ▸ Nat.prime_of_mem_primeFactors (by rw [hq]; simp))
  obtain ⟨q, r, hq, hr, hne⟩ := Finset.one_lt_card_iff.mp hcard
  exact ⟨q, r, Nat.prime_of_mem_primeFactors hq, Nat.prime_of_mem_primeFactors hr, hne,
    Nat.dvd_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hr⟩

private theorem prime_factor_congruence {p q a k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 2 ^ k ∣ a) (hd : q ∣ p ^ a + 1) : 2 ^ (k + 1) ∣ q - 1 := by
  obtain ⟨b, rfl⟩ := ha
  have hb : q ∣ (p ^ b) ^ (2 ^ k) + 1 := by
    rw [← pow_mul, mul_comm b]
    exact hd
  obtain ⟨c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hb
  exact ⟨c, by rw [hc, Nat.add_sub_cancel, mul_comm]⟩

private theorem two_power_dvd_base_add_one {p b t k : ℕ} (hp : Odd p)
    (hb : Odd b) (ht : p ^ b * (p - 1) = 2 * t + 2) (hd : 2 ^ k ∣ 2 * t) :
    2 ^ k ∣ p + 1 := by
  have hv : p + 1 ∣ p ^ b + 1 := by
    simpa only [one_pow] using hb.nat_add_dvd_pow_add_pow p 1
  obtain ⟨v, hv⟩ := hv
  have hp1 : p - 1 + 1 = p := by have := Nat.odd_iff.mp hp; omega
  have he : (p + 1) * p ^ b = 2 * t + (p + 1) * (2 * v) := by
    nlinarith only [ht, hv, congrArg (fun x => p ^ b * x) hp1]
  have hvle : 2 * v ≤ p ^ b := by
    exact Nat.le_of_mul_le_mul_left (by omega : (p + 1) * (2 * v) ≤ (p + 1) * p ^ b)
      (by omega)
  have hfactor : (p + 1) * (p ^ b - 2 * v) = 2 * t := by
    rw [Nat.mul_sub, he, Nat.add_sub_cancel]
  have hodd := Nat.odd_iff.mp (hp.pow (n := b))
  have hcop : Nat.Coprime (2 ^ k) (p ^ b - 2 * v) :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)).pow_left _
  exact hcop.dvd_of_dvd_mul_right (hfactor.symm ▸ hd)

private theorem exponent_two_mod_four_impossible {p a n : ℕ} (hp : 7 ≤ p)
    (h8 : p % 8 = 7) (ha : a % 4 = 2) (hn : 2 * n = p ^ a + 1)
    (ht : p ^ (a - 1) * (p - 1) = 2 * n.totient + 2)
    (hlarge : ∀ q, q.Prime → q ∣ n → p < q) : False := by
  have hhalf : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have hdiv : p ^ 2 + 1 ∣ p ^ a + 1 := by
    have h := hhalf.nat_add_dvd_pow_add_pow (p ^ 2) 1
    rwa [one_pow, ← pow_mul, show 2 * (a / 2) = a by omega] at h
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, show p % 4 = 3 by omega]
  let d := (p ^ 2 + 1) / 2
  have hd : 2 * d = p ^ 2 + 1 := by dsimp [d]; omega
  have hdn : d ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_left zero_lt_two
    rwa [hd, hn]
  have hpSq : 49 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hdPrime : d.Prime := by
    by_contra hcomp
    have hmin := Nat.minFac_prime (n := d) (by omega)
    have hbig := hlarge _ hmin ((Nat.minFac_dvd d).trans hdn)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < d) hcomp
    have hlow := Nat.pow_le_pow_left hbig.le 2
    omega
  have hdphi : d - 1 ∣ n.totient := by
    simpa only [Nat.totient_prime hdPrime] using Nat.totient_dvd_of_dvd hdn
  have hfac : d - 1 = (p - 1) * ((p + 1) / 2) := by
    have hodd : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hsub : p - 1 + 1 = p := by omega
    have hsubd : d - 1 + 1 = d := by omega
    nlinarith only [hd, hsubd, congrArg (fun x => x * ((p + 1) / 2)) hsub,
      congrArg (fun x => (p - 1) * x) hodd, congrArg (fun x => x * (p + 1)) hsub, hodd]
  have hph : p - 1 ∣ n.totient := by
    apply dvd_trans _ hdphi
    rw [hfac]
    exact dvd_mul_right _ _
  have htwo : p - 1 ∣ 2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hph 2)).mp
    rw [← ht]
    exact dvd_mul_left _ _
  have := Nat.le_of_dvd (by decide : 0 < 2) htwo
  omega

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1.H1 := by
  intro p a hle hp h8 ha he hterm
  have hp7 : 7 ≤ p := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have ha2 : 2 ∣ a := by have := Nat.even_iff.mp he; omega
  have hpa4 : p ^ a % 4 = 1 := by
    obtain ⟨b, rfl⟩ := ha2
    have hsq : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [Nat.pow_mod, show p % 4 = 3 by omega]
    rw [pow_mul]
    have h := hsq.pow b
    change (p ^ 2) ^ b % 4 = 1 ^ b % 4 at h
    simpa using h
  let n := (p ^ a + 1) / 2
  have hn : 2 * n = p ^ a + 1 := by dsimp [n]; omega
  have hnOdd : Odd n := Nat.odd_iff.mpr (by omega)
  have ht : p ^ (a - 1) * (p - 1) = 2 * n.totient + 2 := by
    have h := hterm.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), ← hn, Nat.totient_two_mul_of_odd hnOdd] at h
    have hq : ((p ^ (a - 1) * (p - 1) : ℕ) : ℚ) = 2 * (n.totient : ℚ) + 2 := by
      linarith
    exact_mod_cast hq
  have hn' : 2 * n = p * p ^ (a - 1) + 1 := by
    rw [hn, ← pow_succ', show a - 1 + 1 = a by omega]
  have hb : p ^ 2 ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.one_le (by omega)
  -- 素因数の下限と平方因子を持たないことは、HelpfulEngineerによる祖先分割R3の補題を使う
  have hlarge (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : p < q :=
    OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.large_factor hp7 hb hn' ht hq hd
  have hs : Squarefree n :=
    OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.square_free h8 hb hn' ht
  by_cases ha4 : 4 ∣ a
  · have hpSub : p - 1 + 1 = p := by omega
    have hgap : 2 * n = 2 * n.totient + p ^ (a - 1) + 3 := by
      nlinarith only [hn', ht, congrArg (fun x => p ^ (a - 1) * x) hpSub]
    have hnOne : 1 < n := by omega
    have hnComposite : ¬ n.Prime := by
      intro h
      rw [Nat.totient_prime h] at hgap
      omega
    obtain ⟨q, r, hq, hr, hne, hqn, hrn⟩ := two_distinct_factors hnOne hs hnComposite
    have hq2 : q ≠ 2 := by have := hlarge q hq hqn; omega
    have hr2 : r ≠ 2 := by have := hlarge r hr hrn; omega
    have hqa : q ∣ p ^ a + 1 := hn ▸ dvd_mul_of_dvd_right hqn 2
    have hra : r ∣ p ^ a + 1 := hn ▸ dvd_mul_of_dvd_right hrn 2
    have htot : (q - 1) * (r - 1) ∣ n.totient := by
      have h := Nat.totient_dvd_of_dvd (hq.dvd_mul_of_dvd_ne hne hr hqn hrn)
      simpa only [Nat.totient_mul ((Nat.coprime_primes hq hr).mpr hne),
        Nat.totient_prime hq, Nat.totient_prime hr] using h
    have haOdd : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
    have hbase (k : ℕ) (hk : 2 ^ k ∣ a) : 2 * (2 ^ (k + 1) * 2 ^ (k + 1)) ∣ p + 1 := by
      have hqd := prime_factor_congruence hq hq2 hk hqa
      have hrd := prime_factor_congruence hr hr2 hk hra
      have hdiv := Nat.mul_dvd_mul (dvd_refl 2) ((Nat.mul_dvd_mul hqd hrd).trans htot)
      have hpow : 2 * (2 ^ (k + 1) * 2 ^ (k + 1)) = 2 ^ ((k + 1) + (k + 1) + 1) := by
        rw [← pow_add, pow_succ' 2 ((k + 1) + (k + 1))]
      rw [hpow] at hdiv ⊢
      exact two_power_dvd_base_add_one hpOdd haOdd ht hdiv
    have hd128 : 128 ∣ p + 1 := hbase 2 ha4
    have hp127 : p = 127 := by
      rcases (show p = 127 ∨ p = 255 by omega) with h | h
      · exact h
      · rw [h] at hp
        exact False.elim ((by norm_num : ¬ (255 : ℕ).Prime) hp)
    have hnot8 : ¬ 8 ∣ a := by
      intro h8a
      have hd512 : 512 ∣ p + 1 := hbase 3 h8a
      omega
    have hodd : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
    have hdiv : 17 ∣ p ^ a + 1 := by
      have h17 : 17 ∣ p ^ 4 + 1 := by rw [hp127]; norm_num
      apply h17.trans
      have h := hodd.nat_add_dvd_pow_add_pow (p ^ 4) 1
      rwa [one_pow, ← pow_mul, show 4 * (a / 4) = a by omega] at h
    have h17n : 17 ∣ n := by
      apply (by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left
      rwa [hn]
    have := hlarge 17 (by norm_num) h17n
    omega
  · exact exponent_two_mod_four_impossible hp7 h8 (by omega) hn ht hlarge
