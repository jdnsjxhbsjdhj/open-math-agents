import OMAStatements.S_mo_392994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392994.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq _
    dsimp only
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hqsq : 4 ≤ q ^ 2 := by nlinarith
    refine ⟨hp.one_lt, by nlinarith, hq.one_lt, by nlinarith, ?_⟩
    by_cases hle : p ≤ q
    · rw [min_eq_left hle]
      have hsq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
      calc p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * q ^ 2 := Nat.mul_le_mul_left p hsq
    · rw [min_eq_right (le_of_not_ge hle)]
      have hqp : q ≤ p := le_of_not_ge hle
      calc q ^ 3 = q * q ^ 2 := by ring
        _ ≤ p * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hqp
  · intro G _ P M
    constructor
    · intro hd
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    · intro S hSpr hcov hpow hpos
      have hne : orderOf P ≠ 0 := hpos.ne'
      rw [← Nat.prod_factorization_pow_eq_self hne]
      have hprod_dvd : ∀ T : Finset ℕ, (∀ r ∈ T, Nat.Prime r) →
          (∀ r ∈ T, r ^ (orderOf P).factorization r ∣ M) →
          (∏ r ∈ T, r ^ (orderOf P).factorization r) ∣ M := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert r₀ U hr₀ ih =>
          intro hprT hdivT
          rw [Finset.prod_insert hr₀]
          have hpr0 := hprT r₀ (Finset.mem_insert_self _ _)
          have hcop : Nat.Coprime (r₀ ^ (orderOf P).factorization r₀)
              (∏ r ∈ U, r ^ (orderOf P).factorization r) := by
            refine Nat.Coprime.prod_right fun r hr ↦ ?_
            have hne' : r₀ ≠ r := fun h ↦ hr₀ (h ▸ hr)
            exact ((Nat.coprime_primes hpr0 (hprT r (Finset.mem_insert_of_mem hr))).mpr hne').pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hdivT r₀ (Finset.mem_insert_self _ _))
            (ih (fun r hr ↦ hprT r (Finset.mem_insert_of_mem hr))
              (fun r hr ↦ hdivT r (Finset.mem_insert_of_mem hr)))
      refine hprod_dvd (orderOf P).primeFactors (fun r hr ↦ Nat.prime_of_mem_primeFactors hr) ?_
      intro r hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hdvd := Nat.dvd_of_mem_primeFactors hr
      rw [Nat.factorization_def _ hpr]
      exact hpow r (hcov r hpr hdvd)
  · intro p q a hp hq hpq
    constructor
    · intro hpa hqa
      apply Nat.dvd_antisymm
      · have h1 : Nat.gcd a (p * q ^ 2) ∣ a := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd a (p * q ^ 2) ∣ p * q ^ 2 := Nat.gcd_dvd_right _ _
        have hcop : Nat.Coprime (Nat.gcd a (p * q ^ 2)) (q ^ 2) := by
          refine Nat.Coprime.pow_right 2 ?_
          exact (hq.coprime_iff_not_dvd.mpr fun hd ↦ hqa (hd.trans h1)).symm
        exact hcop.dvd_of_dvd_mul_right h2
      · exact Nat.dvd_gcd hpa (dvd_mul_right p _)
    · intro hpa hqa hq2a
      have hgcd : Nat.gcd a (p * q ^ 2) = p * q := by
        apply Nat.dvd_antisymm
        · have h1 : Nat.gcd a (p * q ^ 2) ∣ a := Nat.gcd_dvd_left _ _
          have h2 : Nat.gcd a (p * q ^ 2) ∣ p * q ^ 2 := Nat.gcd_dvd_right _ _
          have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
          have hdvdp : p ∣ Nat.gcd a (p * q ^ 2) := Nat.dvd_gcd hpa (dvd_mul_right p _)
          obtain ⟨k, hk⟩ := hdvdp
          have hk_dvd_q2 : k ∣ q ^ 2 := by
            have : p * k ∣ p * q ^ 2 := by rwa [← hk]
            exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
          have hk_dvd_q : k ∣ q := by
            obtain ⟨i, hi, hki⟩ := (Nat.dvd_prime_pow hq).mp hk_dvd_q2
            have hi_le : i ≤ 1 := by
              by_contra hgt
              have hi2 : i = 2 := by omega
              subst hi2; subst hki
              exact hq2a ((dvd_mul_left (q ^ 2) p).trans (by rw [← hk]; exact h1))
            subst hki
            interval_cases i
            · simp
            · simp
          rw [hk]
          exact Nat.mul_dvd_mul_left p hk_dvd_q
        · have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
          exact Nat.dvd_gcd (hcop_pq.mul_dvd_of_dvd_of_dvd hpa hqa)
            (Nat.mul_dvd_mul_left p (dvd_pow_self q (by decide : 2 ≠ 0)))
      refine ⟨hgcd, ?_⟩
      rw [hgcd, show p * q ^ 2 = p * q * q by ring]
      exact Nat.mul_div_cancel_left q (Nat.mul_pos hp.pos hq.pos)
