import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open ArithmeticFunction Finset
open scoped sigma

namespace OMA_IntAbundH1

private lemma sigma_one_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hstep : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sigma_one_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    σ 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hp]
  have hpm : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (k + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hpm, one_pow]; rfl
    omega

private lemma sigma_one_prime_pow_mod_four_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (e : ℕ) :
    σ 1 (p ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (k + 1) % 4 = if (k + 1) % 2 = 0 then 1 else 3 := by
      rw [Nat.pow_mod, h3]
      induction (k + 1) with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.mul_mod, ihm]
        split_ifs <;> omega
    rw [Nat.add_mod, ih, hpow]
    split_ifs <;> omega

private lemma sigma_one_prime_pow_mod_three_two {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (e : ℕ) :
    σ 1 (p ^ e) % 3 = if e % 2 = 0 then 1 else 0 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (k + 1) % 3 = if (k + 1) % 2 = 0 then 1 else 2 := by
      rw [Nat.pow_mod, h2]
      induction (k + 1) with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.mul_mod, ihm]
        split_ifs <;> omega
    rw [Nat.add_mod, ih, hpow]
    split_ifs <;> omega

private lemma sigma_one_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      σ 1 (∏ p ∈ s, p ^ n.factorization p) = ∏ p ∈ s, σ 1 (p ^ n.factorization p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [sigma_one_apply]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_pr := hs a (by simp)
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) := by
        rw [Nat.coprime_prod_right_iff]
        intro p hp_s
        have hp_pr := hs p (by simp [hp_s])
        have hne : a ≠ p := fun h => ha (h ▸ hp_s)
        exact ((Nat.coprime_primes ha_pr hp_pr).mpr hne).pow _ _
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih (fun p hp' => hs p (by simp [hp']))]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  exact hprod n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma odd_pow_mod_four {p e : ℕ} (hp : p % 2 = 1) (he : e % 2 = 0) :
    p ^ e % 4 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
  rw [pow_mul, Nat.pow_mod]
  have hp2 : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h]
  rw [hp2, one_pow]; rfl

private lemma not_dvd_three_pow_mod_three {p e : ℕ} (hp : p % 3 ≠ 0) (he : e % 2 = 0) :
    p ^ e % 3 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
  rw [pow_mul, Nat.pow_mod]
  have hp2 : p ^ 2 % 3 = 1 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h]
  rw [hp2, one_pow]; rfl

private lemma three_div_sigma_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors)
    (h3 : 3 ∣ σ 1 (p ^ n.factorization p)) : 3 ∣ σ 1 n := by
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  rw [sigma_one_eq_prod_primeFactors hn]
  exact dvd_trans h3 (Finset.dvd_prod_of_mem _ hp)

private lemma even_perfect_mod {n : ℕ} (hn : 2 ≤ n) (he : Even n) (hp : σ 1 n = 2 * n) :
    n = 6 ∨ (n % 4 = 0 ∧ n % 3 = 1) := by
  obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha_pos : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hm_odd) he
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hdvd
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hdvd))).pow_left a
  have hmul : σ 1 (2 ^ a * m) = σ 1 (2 ^ a) * σ 1 m :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul, sigma_one_two_pow] at hp
  have hpow_ge : 4 ≤ 2 ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcop2 : Nat.Coprime (2 ^ (a + 1) - 1) (2 ^ (a + 1)) := by
    have : 2 ^ (a + 1) = (2 ^ (a + 1) - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (by simp)
  have hdiv : (2 ^ (a + 1) - 1) ∣ m := by
    apply hcop2.dvd_of_dvd_mul_left
    exact ⟨σ 1 m, by
      calc 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ]; ring
        _ = (2 ^ (a + 1) - 1) * σ 1 m := hp.symm⟩
  obtain ⟨k, hk⟩ := hdiv
  have hsm : σ 1 m = 2 ^ (a + 1) * k := by
    apply Nat.mul_left_cancel (show 0 < 2 ^ (a + 1) - 1 by omega)
    rw [hp, hk]
    rw [pow_succ]
    ring
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · omega
    · exact h
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; omega
    · exact h
  have hk1 : k = 1 := by
    by_contra hne
    have hk_ge : 2 ≤ k := by omega
    have hlt1 : 1 < k := by omega
    have hlt2 : k < m := by
      have hge3 : 3 ≤ 2 ^ (a + 1) - 1 := by omega
      rw [hk]
      nlinarith
    have hsub : ({1, k, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
      rcases hx with rfl | rfl | rfl
      · exact one_dvd m
      · exact ⟨2 ^ (a + 1) - 1, by rw [hk]; ring⟩
      · exact dvd_rfl
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
      (fun _ _ _ => Nat.zero_le _)
    have h1 : (1 : ℕ) ∉ ({k, m} : Finset ℕ) := by simp; omega
    have h2 : k ∉ ({m} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← sigma_one_apply] at hsum
    have : m + k = 2 ^ (a + 1) * k := by
      calc m + k = (2 ^ (a + 1) - 1) * k + 1 * k := by rw [hk, one_mul]
        _ = ((2 ^ (a + 1) - 1) + 1) * k := (add_mul _ _ _).symm
        _ = 2 ^ (a + 1) * k := by rw [Nat.sub_add_cancel (by omega)]
    omega
  subst hk1
  simp only [mul_one] at hk hsm
  have hm_prime : m.Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hd_lt hd_dvd => ?_⟩
    by_contra hd_ne
    have hd_gt : 1 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at hd_dvd; omega
      · omega
    have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
      rcases hx with rfl | rfl | rfl
      · exact one_dvd m
      · exact hd_dvd
      · exact dvd_rfl
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
      (fun _ _ _ => Nat.zero_le _)
    have h1 : (1 : ℕ) ∉ ({d, m} : Finset ℕ) := by simp; omega
    have h2 : d ∉ ({m} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← sigma_one_apply] at hsum
    omega
  by_cases ha1 : a = 1
  · left
    subst ha1
    rw [hk]
    norm_num
  · right
    have ha_ge : 2 ≤ a := by omega
    have ha_even : Even a := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨b, hb⟩ := hodd
      have hb_ge : 2 ≤ b + 1 := by omega
      have hexp : a + 1 = 2 * (b + 1) := by omega
      have hfac : m = (2 ^ (b + 1) - 1) * (2 ^ (b + 1) + 1) := by
        have hle1 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
        have hle2 : 1 ≤ 2 ^ (2 * (b + 1)) := Nat.one_le_pow _ _ (by omega)
        rw [hk, hexp]
        zify [hle1, hle2]
        rw [show 2 * (b + 1) = (b + 1) * 2 by ring, pow_mul]
        ring
      have h1 : 1 < 2 ^ (b + 1) - 1 := by
        have : 4 ≤ 2 ^ (b + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) hb_ge
        omega
      have h2 : 1 < 2 ^ (b + 1) + 1 := by
        have : 4 ≤ 2 ^ (b + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) hb_ge
        omega
      have hnd := hm_prime.eq_one_or_self_of_dvd (2 ^ (b + 1) - 1) ⟨2 ^ (b + 1) + 1, hfac⟩
      rcases hnd with h | h <;> nlinarith
    constructor
    · have : 4 ∣ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha_ge
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this m)
    · obtain ⟨t, ht⟩ := ha_even
      have h2a : 2 ^ a % 3 = 1 := by
        rw [ht, ← two_mul, pow_mul, Nat.pow_mod]
        norm_num
      have h2a1 : 2 ^ (a + 1) % 3 = 2 := by
        rw [pow_succ, Nat.mul_mod, h2a]
      rw [Nat.mul_mod, h2a, hk]
      omega

private lemma odd_perfect_mod {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (hp : σ 1 n = 2 * n) :
    n % 4 = 1 ∧ n % 3 ≠ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hprod : ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, hp]
  have h2n_mod4 : (2 * n) % 4 = 2 := by
    rw [Nat.odd_iff] at ho
    omega
  have h2_div : ∃ q ∈ n.primeFactors, 2 ∣ σ 1 (q ^ n.factorization q) := by
    by_contra h
    push Not at h
    have hodd_prod : (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) % 2 = 1 := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, σ 1 (p ^ n.factorization p) % 2 = 1) →
          (∏ p ∈ s, σ 1 (p ^ n.factorization p)) % 2 = 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Nat.mul_mod, hs a (by simp),
              ih (fun p hp' => hs p (by simp [hp']))]
      exact this _ fun p hp' => by
        have := h p hp'
        omega
    omega
  obtain ⟨q, hq_mem, hq_even⟩ := h2_div
  have hother_odd : ∀ p ∈ n.primeFactors, p ≠ q → σ 1 (p ^ n.factorization p) % 2 = 1 := by
    intro p hp_mem hp_ne
    by_contra hodd
    have hp_even : 2 ∣ σ 1 (p ^ n.factorization p) := by omega
    have h4 : 4 ∣ σ 1 n := by
      rw [sigma_one_eq_prod_primeFactors hn0,
          ← Finset.mul_prod_erase n.primeFactors _ hq_mem,
          ← Finset.mul_prod_erase (n.primeFactors.erase q) _ (Finset.mem_erase.mpr ⟨hp_ne, hp_mem⟩)]
      calc 4 = 2 * 2 := by norm_num
        _ ∣ σ 1 (q ^ n.factorization q) * σ 1 (p ^ n.factorization p) :=
          Nat.mul_dvd_mul hq_even hp_even
        _ ∣ σ 1 (q ^ n.factorization q) * (σ 1 (p ^ n.factorization p) *
            ∏ x ∈ (n.primeFactors.erase q).erase p, σ 1 (x ^ n.factorization x)) := by
          rw [← mul_assoc]
          exact dvd_mul_right _ _
    rw [hp] at h4
    omega
  have hprime_odd : ∀ p ∈ n.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp_mem
    have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
    refine ⟨hp_pr, ?_⟩
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hp_mem
    rw [Nat.odd_iff] at ho
    omega
  have hother_exp_even : ∀ p ∈ n.primeFactors, p ≠ q → n.factorization p % 2 = 0 := by
    intro p hp_mem hp_ne
    obtain ⟨hp_pr, hp2⟩ := hprime_odd p hp_mem
    have h1 := sigma_one_prime_pow_mod_two hp_pr hp2 (n.factorization p)
    have h2 := hother_odd p hp_mem hp_ne
    omega
  have hq_mod4 : σ 1 (q ^ n.factorization q) % 4 = 2 := by
    have hq_ne0 : σ 1 (q ^ n.factorization q) % 4 ≠ 0 := by
      intro h0
      have h4 : 4 ∣ σ 1 n := by
        rw [sigma_one_eq_prod_primeFactors hn0]
        exact dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Finset.dvd_prod_of_mem _ hq_mem)
      rw [hp] at h4
      omega
    omega
  have hq_p_mod4 : q % 4 = 1 := by
    obtain ⟨hq_pr, hq2⟩ := hprime_odd q hq_mem
    have hq_cases : q % 4 = 1 ∨ q % 4 = 3 := by
      have : q % 2 = 1 := by
        rcases hq_pr.eq_two_or_odd with rfl | h
        · exact absurd rfl hq2
        · exact h
      omega
    rcases hq_cases with h1 | h3
    · exact h1
    · have := sigma_one_prime_pow_mod_four_three hq_pr h3 (n.factorization q)
      split_ifs at this <;> omega
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn0
  constructor
  · have hmod4_one : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p % 4 = 1) →
        (∏ p ∈ s, p ^ n.factorization p) % 4 = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (by simp),
            ih (fun p hp' => hs p (by simp [hp']))]
    rw [← hprod_n]
    refine hmod4_one _ fun p hp_mem => ?_
    by_cases h : p = q
    · subst h
      rw [Nat.pow_mod, hq_p_mod4, one_pow]; rfl
    · obtain ⟨hp_pr, hp2⟩ := hprime_odd p hp_mem
      have hp_odd : p % 2 = 1 := by
        rcases hp_pr.eq_two_or_odd with rfl | h'
        · exact absurd rfl hp2
        · exact h'
      exact odd_pow_mod_four hp_odd (hother_exp_even p hp_mem h)
  · intro hn3
    have hnot3 : ∀ p ∈ n.primeFactors, p % 3 ≠ 0 := by
      intro p hp_mem h3
      have h3_dvd_n : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mem_primeFactors hp_mem)
      omega
    have hq_exp_odd : n.factorization q % 2 = 1 := by
      obtain ⟨hq_pr, hq2⟩ := hprime_odd q hq_mem
      have h1 := sigma_one_prime_pow_mod_two hq_pr hq2 (n.factorization q)
      omega
    have hq_p_mod3 : q % 3 = 1 := by
      have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by
        have := hnot3 q hq_mem
        omega
      rcases hq_cases with h1 | h2
      · exact h1
      · have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
        have h3_sigma_q : 3 ∣ σ 1 (q ^ n.factorization q) := by
          have := sigma_one_prime_pow_mod_three_two hq_pr h2 (n.factorization q)
          rw [if_neg (by omega)] at this
          exact Nat.dvd_of_mod_eq_zero this
        have h3_sigma_n : 3 ∣ 2 * n := hp ▸ three_div_sigma_of_mem hq_mem h3_sigma_q
        omega
    have hmod3_one : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p % 3 = 1) →
        (∏ p ∈ s, p ^ n.factorization p) % 3 = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (by simp),
            ih (fun p hp' => hs p (by simp [hp']))]
    have hn_mod3 : n % 3 = 1 := by
      rw [← hprod_n]
      refine hmod3_one _ fun p hp_mem => ?_
      by_cases h : p = q
      · subst h
        rw [Nat.pow_mod, hq_p_mod3, one_pow]; rfl
      · exact not_dvd_three_pow_mod_three (hnot3 p hp_mem) (hother_exp_even p hp_mem h)
    omega

end OMA_IntAbundH1

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1.H1 := by
  intro v hv h1 h2
  rcases Nat.even_or_odd v with hv_even | hv_odd
  · have hv1_odd : Odd (v + 1) := by
      rw [Nat.odd_iff]
      rw [even_iff_two_dvd] at hv_even
      omega
    rcases OMA_IntAbundH1.even_perfect_mod hv hv_even h1 with rfl | ⟨_, hmod3⟩
    · exact absurd h2 (by decide +kernel)
    · have := (OMA_IntAbundH1.odd_perfect_mod (by omega) hv1_odd h2).2
      omega
  · have hv1_even : Even (v + 1) := by
      rw [even_iff_two_dvd]
      rw [Nat.odd_iff] at hv_odd
      omega
    rcases OMA_IntAbundH1.even_perfect_mod (by omega) hv1_even h2 with h6 | ⟨hmod4, _⟩
    · have hv5 : v = 5 := by omega
      subst hv5
      exact absurd h1 (by decide +kernel)
    · have := (OMA_IntAbundH1.odd_perfect_mod hv hv_odd h1).1
      omega
