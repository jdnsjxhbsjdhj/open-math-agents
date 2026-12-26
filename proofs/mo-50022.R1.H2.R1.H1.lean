import OMAReductions.R_mo_50022_R1_H2_R1

-- Step mo-50022.R1.H2.R1.H1: cyclotomic period bound for divisors of 1 - X^n
-- Credit: @leonardofz

namespace Mo50022H2R1H1

open Polynomial

private lemma pow_dvd_mul_factorial (p e : ℕ) (hp : 1 ≤ p) :
    p ^ e ∣ (e * p).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : 0 < (e + 1) * p := Nat.mul_pos (Nat.succ_pos e) hp
    have hfac : ((e + 1) * p).factorial = ((e + 1) * p) * ((e + 1) * p - 1).factorial := by
      cases h : (e + 1) * p with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac, pow_succ]
    have hle : e * p ≤ (e + 1) * p - 1 := by
      have : (e + 1) * p = e * p + p := by ring
      omega
    have h1 : (e * p).factorial ∣ ((e + 1) * p - 1).factorial := Nat.factorial_dvd_factorial hle
    have h2 : p ∣ (e + 1) * p := dvd_mul_left p (e + 1)
    rw [mul_comm ((e + 1) * p)]
    exact mul_dvd_mul (ih.trans h1) h2

private lemma mul_le_two_totient_add_one (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    e * p ≤ 2 * (p ^ (e - 1) * (p - 1)) + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  cases e with
  | zero => omega
  | succ e =>
    simp only [Nat.add_sub_cancel]
    induction e with
    | zero =>
      simp only [zero_add, one_mul, pow_zero]
      omega
    | succ e ih =>
      have hih := ih (by omega)
      have hpow : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hge : 1 ≤ p ^ e * (p - 1) := Nat.mul_pos hpow (by omega)
      have hstep : p ^ (e + 1) * (p - 1) = p * (p ^ e * (p - 1)) := by rw [pow_succ]; ring
      rw [hstep]
      nlinarith

private lemma dvd_factorial_of_totient_le {k d : ℕ} (hk : 0 < k) (hφ : Nat.totient k ≤ d) :
    k ∣ (2 * d + 1).factorial := by
  rw [← Nat.factorization_le_iff_dvd hk.ne' (Nat.factorial_ne_zero _)]
  intro p
  set e := k.factorization p
  by_cases he : e = 0
  · rw [he]; exact Nat.zero_le _
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he)
    have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
    have hφ_dvd : Nat.totient (p ^ e) ∣ Nat.totient k := Nat.totient_dvd_of_dvd hpe_dvd
    have hφ_le : Nat.totient (p ^ e) ≤ d :=
      (Nat.le_of_dvd (Nat.totient_pos.mpr hk) hφ_dvd).trans hφ
    rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero he)] at hφ_le
    have hep : e * p ≤ 2 * d + 1 := by
      have := mul_le_two_totient_add_one p e hp (Nat.pos_of_ne_zero he)
      omega
    have hdvd : p ^ e ∣ (2 * d + 1).factorial :=
      (pow_dvd_mul_factorial p e hp.one_le).trans (Nat.factorial_dvd_factorial hep)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.factorial_ne_zero _)).mp hdvd
    exact hle

private lemma dvd_of_squarefree_of_prime_dvd {p g : Polynomial ℚ} (hsq : Squarefree p)
    (hprime : ∀ q : Polynomial ℚ, Prime q → q ∣ p → q ∣ g) : p ∣ g := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing g with
  | h₁ => exact (hsq.ne_zero rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a b ha hb ih =>
    have hb_dvd_g : b ∣ g := hprime b hb (dvd_mul_right b a)
    rcases hb_dvd_g with ⟨g', rfl⟩
    have hsq_a : Squarefree a := hsq.squarefree_of_dvd (dvd_mul_left a b)
    have hb_not_a : ¬ b ∣ a := by
      intro hba
      rcases hba with ⟨c, rfl⟩
      have hsq_b : IsUnit b := hsq b ⟨c, by ring⟩
      exact hb.not_isUnit hsq_b
    have ha_dvd_g' : a ∣ g' := by
      apply ih hsq_a
      intro q hq hqa
      have hqg : q ∣ b * g' := hprime q hq (dvd_mul_of_dvd_right hqa b)
      rcases hq.dvd_or_dvd hqg with hqb | hqg'
      · exfalso
        have hassoc : Associated q b := hq.associated_of_dvd hb hqb
        exact hb_not_a (hassoc.symm.dvd.trans hqa)
      · exact hqg'
    exact mul_dvd_mul_left b ha_dvd_g'

end Mo50022H2R1H1

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1.H1 := by
  open Polynomial in
  intro p n d hn hdeg hdvd
  set M := (2 * d + 1).factorial
  have hM_pos : 0 < M := Nat.factorial_pos _
  have hdvd' : p ∣ (X : Polynomial ℤ) ^ n - 1 := by
    have : (X : Polynomial ℤ) ^ n - 1 = -(1 - (X : Polynomial ℤ) ^ n) := by ring
    rw [this]
    exact dvd_neg.mpr hdvd
  have hprim : p.IsPrimitive := by
    have hmon : ((X : Polynomial ℤ) ^ n - 1).Monic := monic_X_pow_sub_C 1 hn.ne'
    have hprim_xn : ((X : Polynomial ℤ) ^ n - 1).IsPrimitive := hmon.isPrimitive
    rcases hdvd' with ⟨r, hr⟩
    rw [isPrimitive_iff_content_eq_one] at hprim_xn ⊢
    have hcmul : p.content * r.content = 1 := by
      rw [← content_mul, ← hr, hprim_xn]
    have hu : IsUnit p.content := isUnit_iff_exists_inv.mpr ⟨r.content, hcmul⟩
    rw [← Polynomial.normalize_content (p := p), normalize_eq_one.mpr hu]
  have hrat_dvd : p.map (algebraMap ℤ ℚ) ∣ (X : Polynomial ℚ) ^ M - 1 := by
    have hp_dvd_xn : p.map (algebraMap ℤ ℚ) ∣ (X : Polynomial ℚ) ^ n - 1 := by
      have h := Polynomial.map_dvd (algebraMap ℤ ℚ) hdvd'
      simpa using h
    have hsep : Separable ((X : Polynomial ℚ) ^ n - 1) := by
      refine separable_X_pow_sub_C 1 ?_ one_ne_zero
      exact Nat.cast_ne_zero.mpr hn.ne'
    have hsq_p : Squarefree (p.map (algebraMap ℤ ℚ)) :=
      hsep.squarefree.squarefree_of_dvd hp_dvd_xn
    apply Mo50022H2R1H1.dvd_of_squarefree_of_prime_dvd hsq_p
    intro q hq hqp
    have hq_dvd_xn : q ∣ (X : Polynomial ℚ) ^ n - 1 := hqp.trans hp_dvd_xn
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn ℚ] at hq_dvd_xn
    obtain ⟨k, hk_mem, hqk⟩ := (hq.dvd_finsetProd_iff _).mp hq_dvd_xn
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_mem
    have hirr_k : Irreducible (cyclotomic k ℚ) := cyclotomic.irreducible_rat hk_pos
    have hassoc : Associated q (cyclotomic k ℚ) :=
      hq.irreducible.associated_of_dvd hirr_k hqk
    have hdeg_eq : q.natDegree = (cyclotomic k ℚ).natDegree :=
      le_antisymm (natDegree_le_of_dvd hassoc.dvd hirr_k.ne_zero)
        (natDegree_le_of_dvd hassoc.symm.dvd hq.ne_zero)
    have hp_ne : p.map (algebraMap ℤ ℚ) ≠ 0 := hsq_p.ne_zero
    have hφ_le : Nat.totient k ≤ d := by
      calc Nat.totient k = (cyclotomic k ℚ).natDegree := (natDegree_cyclotomic k ℚ).symm
        _ = q.natDegree := hdeg_eq.symm
        _ ≤ (p.map (algebraMap ℤ ℚ)).natDegree := natDegree_le_of_dvd hqp hp_ne
        _ ≤ p.natDegree := natDegree_map_le
        _ ≤ d := hdeg
    have hk_dvd_M : k ∣ M := Mo50022H2R1H1.dvd_factorial_of_totient_le hk_pos hφ_le
    have hcyc_dvd : cyclotomic k ℚ ∣ (X : Polynomial ℚ) ^ M - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hM_pos ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hk_dvd_M, hM_pos.ne'⟩)
    exact hqk.trans hcyc_dvd
  have hint_dvd : p ∣ (X : Polynomial ℤ) ^ M - 1 := by
    rw [hprim.dvd_iff_fraction_map_dvd_fraction_map ℚ]
    simpa using hrat_dvd
  change p ∣ (1 : Polynomial ℤ) - (X : Polynomial ℤ) ^ M
  have : (1 : Polynomial ℤ) - (X : Polynomial ℤ) ^ M = -((X : Polynomial ℤ) ^ M - 1) := by ring
  rw [this]
  exact dvd_neg.mpr hint_dvd
