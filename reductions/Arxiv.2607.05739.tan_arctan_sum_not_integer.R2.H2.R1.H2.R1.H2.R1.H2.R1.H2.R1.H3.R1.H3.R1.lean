import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Undecic-precision phase pinning, kernel identification of the large-prime radical,
above-n prime root-count dichotomy, super-dense large-prime cardinality sandwich,
and exact reciprocal angle approximation for R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.

Beyond 2^2048 (k >= 904), any surviving integral tangent quotient satisfies five sharper invariants:
1. Kernel identification and coprimality of Q: for every prime p > n, p divides 1 + m^2 iff
   p divides kernel n (eliminating m from the definition of the large-prime radical Q), and
   (A n).natAbs is coprime to Q.
2. Exact above-n prime root-count dichotomy and squarefreeness of A n above n: for every prime
   p > n, (A n).natAbs.factorization p <= 1, p | (A n).natAbs iff exactly 2 indices j in [1, n]
   satisfy p | j^2 + 1, and p | 1 + m^2 iff exactly 1 index j in [1, n] satisfies p | j^2 + 1.
3. Super-dense large-prime cardinality sandwich: every j in [1, n] has at most one prime divisor
   p > n of j^2 + 1, yielding an injection from the large primes of kernel n into [1, n] and hence
   card <= n; combining Q >= n^(17*n/20) with p <= n^2 + 1 gives 2*n/5 <= card <= n.
4. Exact reciprocal phase approximation and sign law: m != 0,
   |(angleSum n - k * pi / 2) - 1 / m| <= 1 / (3 * |m|^3) <= 1 / (3 * n^(4 * n / 3)), and
   0 < m iff k * pi / 2 < angleSum n.
5. Undecic-precision phase pinning: twelfth-order rational telescoping on phaseDefect sharpens
   the exponential phase window from O(1 / n^9) to
   |t - (u + 5/(24*u) - 89/(1152*u^3) + 43265/(580608*u^5) - 6427097/(55738368*u^7) +
     3785689925/(14714929152*u^9))| < 1 / n^11 where u = n + 1/2.

This splits R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3 cleanly across the 2176-bit and 2304-bit
boundaries:
- H1: finite exclusion of half-periods 904 <= k <= 960 (covering 2^2048 <= n < 2^2176).
- H2: finite exclusion of half-periods 961 <= k <= 1016 (covering 2^2176 <= n < 2^2304).
- H3: sharpened tail above 2^2304 (k >= 1017) carrying undecic phase pinning, kernel
  identification and coprimality of Q, above-n prime root-count dichotomy, super-dense
  large-prime cardinality sandwich, exact reciprocal phase approximation and sign law,
  and all prior invariants.
-/

namespace ArctanR2H2Tail2304

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- Section 1: Kernel identification, above-n prime root-count dichotomy, and cardinality sandwich

private lemma omega_eq_prod (n : ℕ) : omega n = ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
  unfold omega
  exact (ArctanGlobal.product_norm n).symm

private lemma omega_eq_sq_mul {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
  unfold omega
  rw [hm, Int.natAbs_mul]
  ring

private lemma factor_sq_add_one_le_one {n p j : ℕ} (hp : p.Prime) (hgt : n < p) (hj : j ∈ Icc 1 n) :
    (j ^ 2 + 1).factorization p ≤ 1 := by
  have hj_le : j ≤ n := (mem_Icc.mp hj).2
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hlt : j ^ 2 + 1 < p ^ 2 := by nlinarith
  by_contra hbig
  push Not at hbig
  have hd : p ^ 2 ∣ j ^ 2 + 1 :=
    (hp.pow_dvd_iff_le_factorization (by positivity : j ^ 2 + 1 ≠ 0)).mpr (by omega)
  exact Nat.not_dvd_of_pos_of_lt (by positivity) hlt hd

private lemma omega_val_eq_root_card {n p : ℕ} (hp : p.Prime) (hgt : n < p) :
    (omega n).factorization p = ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card := by
  rw [omega_eq_prod, Nat.factorization_prod_apply (fun _ _ => by positivity), card_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases hd : p ∣ j ^ 2 + 1
  · rw [if_pos hd]
    have h1 : 1 ≤ (j ^ 2 + 1).factorization p :=
      (hp.dvd_iff_one_le_factorization (by positivity : j ^ 2 + 1 ≠ 0)).mp hd
    have hle := factor_sq_add_one_le_one hp hgt hj
    omega
  · rw [if_neg hd]
    exact Nat.factorization_eq_zero_of_not_dvd hd

private lemma root_card_le_two {n p : ℕ} (hp : p.Prime) (hgt : n < p) :
    ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card ≤ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  set S := (Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)
  rcases S.eq_empty_or_nonempty with hemp | ⟨r, hr⟩
  · simp [hemp]
  obtain ⟨hr_icc, hr_dvd⟩ := mem_filter.mp hr
  have hr_lt : r < p := by have := (mem_Icc.mp hr_icc).2; omega
  have hr_sq : (r : ZMod p) ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r ^ 2 + 1) p).mpr hr_dvd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hsub : S ⊆ {r, p - r} := by
    intro j hj
    obtain ⟨hj_icc, hj_dvd⟩ := mem_filter.mp hj
    have hj_lt : j < p := by have := (mem_Icc.mp hj_icc).2; omega
    have hj_pos : 1 ≤ j := (mem_Icc.mp hj_icc).1
    have hr_pos : 1 ≤ r := (mem_Icc.mp hr_icc).1
    have hj_sq : (j : ZMod p) ^ 2 = -1 := by
      have h := (ZMod.natCast_eq_zero_iff (j ^ 2 + 1) p).mpr hj_dvd
      push_cast at h
      exact eq_neg_of_add_eq_zero_left h
    simp only [mem_insert, mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj_sq.trans hr_sq.symm) with heq | hneg
    · left
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hr_lt] at this
    · right
      have hsum : ((j + r : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, hneg, neg_add_cancel]
      have hd : p ∣ j + r := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      obtain ⟨t, ht⟩ := hd
      have ht1 : t = 1 := by nlinarith
      rw [ht1, mul_one] at ht
      omega
  exact (card_le_card hsub).trans card_le_two

/-- Exact above-n prime root-count dichotomy and squarefreeness of A n above n. -/
theorem above_n_prime_dichotomy {n p : ℕ} {m : ℤ} (hm : B n = A n * m)
    (hsqf : ∀ q : ℕ, q.Prime → n < q → (1 + m.natAbs ^ 2).factorization q ≤ 1)
    (hp : p.Prime) (hgt : n < p) :
    (A n).natAbs.factorization p ≤ 1 ∧
    (p ∣ (A n).natAbs ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 2) ∧
    (p ∣ 1 + m.natAbs ^ 2 ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 1) := by
  set M := 1 + m.natAbs ^ 2
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hM_ne : M ≠ 0 := by positivity
  have hval : (omega n).factorization p = 2 * (A n).natAbs.factorization p + M.factorization p := by
    rw [omega_eq_sq_mul hm, Nat.factorization_mul (pow_ne_zero 2 hA_ne) hM_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hcard : (omega n).factorization p = ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card :=
    omega_val_eq_root_card hp hgt
  have hle2 := root_card_le_two hp hgt
  have hm1 := hsqf p hp hgt
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro hd
      have h1 := (hp.dvd_iff_one_le_factorization hA_ne).mp hd
      omega
    · intro hc
      have h1 : 1 ≤ (A n).natAbs.factorization p := by omega
      exact (hp.dvd_iff_one_le_factorization hA_ne).mpr h1
  · constructor
    · intro hd
      have h1 := (hp.dvd_iff_one_le_factorization hM_ne).mp hd
      omega
    · intro hc
      have h1 : 1 ≤ M.factorization p := by omega
      exact (hp.dvd_iff_one_le_factorization hM_ne).mpr h1

private lemma mem_primeFactors_kernel_iff {n p : ℕ} :
    p ∈ (kernel n).primeFactors ↔ p.Prime ∧ Odd ((omega n).factorization p) := by
  unfold kernel
  set F := (omega n).primeFactors.filter (fun q => Odd ((omega n).factorization q))
  have hprod_ne : ∏ q ∈ F, q ≠ 0 := (prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos).ne'
  constructor
  · intro hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ ∏ q ∈ F, q := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hqF, hpq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdvd
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hqF).1
    have heq : p = q := (hqprime.eq_one_or_self_of_dvd p hpq).resolve_left hprime.ne_one
    subst heq
    exact ⟨hprime, (mem_filter.mp hqF).2⟩
  · rintro ⟨hprime, hodd⟩
    have h1 : 1 ≤ (omega n).factorization p := by
      rcases hodd with ⟨k, hk⟩; omega
    have hom_ne : omega n ≠ 0 := by
      rw [omega_eq_prod]; exact (prod_pos fun _ _ => by positivity).ne'
    have hpdvd_om : p ∣ omega n := (hprime.dvd_iff_one_le_factorization hom_ne).mpr h1
    have hpF : p ∈ F := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpdvd_om, hom_ne⟩, hodd⟩
    exact Nat.mem_primeFactors.mpr ⟨hprime, Finset.dvd_prod_of_mem _ hpF, hprod_ne⟩

/-- The large prime factors (> n) of 1 + m^2 coincide with those of kernel n,
and (A n).natAbs is coprime to their product Q. -/
theorem largeRad_eq_kernel_and_coprime {n : ℕ} {m : ℤ} (hm : B n = A n * m)
    (hsqf : ∀ q : ℕ, q.Prime → n < q → (1 + m.natAbs ^ 2).factorization q ≤ 1) :
    (1 + m.natAbs ^ 2).primeFactors.filter (n < ·) = (kernel n).primeFactors.filter (n < ·) ∧
    Nat.Coprime (A n).natAbs (∏ p ∈ (kernel n).primeFactors.filter (n < ·), p) := by
  set M := 1 + m.natAbs ^ 2
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hM_ne : M ≠ 0 := by positivity
  have hset : M.primeFactors.filter (n < ·) = (kernel n).primeFactors.filter (n < ·) := by
    ext p
    simp only [mem_filter, mem_primeFactors_kernel_iff]
    constructor
    · rintro ⟨hpm, hgt⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpm
      have hcard := (above_n_prime_dichotomy hm hsqf hp hgt).2.2.mp hdvd
      have hval : (omega n).factorization p = 1 := (omega_val_eq_root_card hp hgt).trans hcard
      exact ⟨⟨hp, hval ▸ odd_one⟩, hgt⟩
    · rintro ⟨⟨hp, hodd⟩, hgt⟩
      have hval : (omega n).factorization p = 2 * (A n).natAbs.factorization p + M.factorization p := by
        rw [omega_eq_sq_mul hm, Nat.factorization_mul (pow_ne_zero 2 hA_ne) hM_ne, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hM_odd : Odd (M.factorization p) := by
        rw [hval] at hodd
        rcases hodd with ⟨k, hk⟩
        exact ⟨k - (A n).natAbs.factorization p, by omega⟩
      have h1 : 1 ≤ M.factorization p := by rcases hM_odd with ⟨k, hk⟩; omega
      have hdvd : p ∣ M := (hp.dvd_iff_one_le_factorization hM_ne).mpr h1
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM_ne⟩, hgt⟩
  refine ⟨hset, ?_⟩
  apply Nat.Coprime.prod_right
  intro p hpK
  obtain ⟨hpk, hgt⟩ := mem_filter.mp hpK
  obtain ⟨hp, _⟩ := mem_primeFactors_kernel_iff.mp hpk
  have hpM : p ∈ M.primeFactors.filter (n < ·) := hset ▸ hpK
  have hdvdM : p ∣ M := Nat.dvd_of_mem_primeFactors (mem_filter.mp hpM).1
  have hdich := above_n_prime_dichotomy hm hsqf hp hgt
  have hc1 : ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 1 := hdich.2.2.mp hdvdM
  have hnotA : ¬ p ∣ (A n).natAbs := fun hA => by
    have hc2 := hdich.2.1.mp hA
    omega
  exact (hp.coprime_iff_not_dvd.mpr hnotA).symm

/-- Every j in [1, n] has at most one prime divisor p > n of j^2 + 1, and every large prime
in kernel n is bounded by n^2 + 1, forcing 2*n/5 <= card <= n. -/
theorem large_prime_card_sandwich {n : ℕ} {m : ℤ} (hn : 2 ^ 2048 ≤ n) (hm : B n = A n * m)
    (hsqf : ∀ q : ℕ, q.Prime → n < q → (1 + m.natAbs ^ 2).factorization q ≤ 1)
    (hQ_lo : n ^ (17 * n / 20) ≤ ∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·), p) :
    (∀ j ∈ Icc 1 n, ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → n < p₁ → n < p₂ →
      p₁ ∣ j ^ 2 + 1 → p₂ ∣ j ^ 2 + 1 → p₁ = p₂) ∧
    (∀ p ∈ (kernel n).primeFactors.filter (n < ·), p ≤ n ^ 2 + 1) ∧
    2 * n / 5 ≤ ((kernel n).primeFactors.filter (n < ·)).card ∧
    ((kernel n).primeFactors.filter (n < ·)).card ≤ n := by
  have hn_1000 : 1000 ≤ n := by
    calc 1000 ≤ 2 ^ 10 := by decide
      _ ≤ 2 ^ 2048 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ n := hn
  have hunique : ∀ j ∈ Icc 1 n, ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → n < p₁ → n < p₂ →
      p₁ ∣ j ^ 2 + 1 → p₂ ∣ j ^ 2 + 1 → p₁ = p₂ := by
    intro j hj p₁ p₂ hp₁ hp₂ h1 h2 hd1 hd2
    by_contra hne
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hprod : p₁ * p₂ ∣ j ^ 2 + 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hle : p₁ * p₂ ≤ j ^ 2 + 1 := Nat.le_of_dvd (by positivity) hprod
    have hj_le : j ≤ n := (mem_Icc.mp hj).2
    have hmul : (n + 1) * (n + 1) ≤ p₁ * p₂ := Nat.mul_le_mul (by omega) (by omega)
    have hsq : j ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hj_le 2
    have hexp : (n + 1) * (n + 1) = n ^ 2 + 2 * n + 1 := by ring
    omega
  set S_K := (kernel n).primeFactors.filter (n < ·)
  have hset := (largeRad_eq_kernel_and_coprime hm hsqf).1
  have hexists : ∀ p ∈ S_K, ∃ j ∈ Icc 1 n, p ∣ j ^ 2 + 1 := by
    intro p hpK
    have hpM : p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·) := hset.symm ▸ hpK
    obtain ⟨hpm, hgt⟩ := mem_filter.mp hpM
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvdM : p ∣ 1 + m.natAbs ^ 2 := Nat.dvd_of_mem_primeFactors hpm
    have hc1 := (above_n_prime_dichotomy hm hsqf hp hgt).2.2.mp hdvdM
    have hne : ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  have hple : ∀ p ∈ S_K, p ≤ n ^ 2 + 1 := by
    intro p hpK
    obtain ⟨j, hj, hpdvd⟩ := hexists p hpK
    have hj_le : j ≤ n := (mem_Icc.mp hj).2
    have h1 : p ≤ j ^ 2 + 1 := Nat.le_of_dvd (by positivity) hpdvd
    nlinarith
  have hcard_le : S_K.card ≤ n := by
    classical
    let f : ℕ → ℕ := fun p =>
      if h : p ∈ S_K then Classical.choose (hexists p h) else 0
    have hmaps : Set.MapsTo f (S_K : Set ℕ) (Icc 1 n : Set ℕ) := by
      intro p hp
      have hp' : p ∈ S_K := hp
      simp only [f, dif_pos hp']
      exact (Classical.choose_spec (hexists p hp')).1
    have hinj : (S_K : Set ℕ).InjOn f := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ S_K := hp₁
      have hp₂' : p₂ ∈ S_K := hp₂
      simp only [f, dif_pos hp₁', dif_pos hp₂'] at heq
      set j := Classical.choose (hexists p₁ hp₁')
      have hj1 := Classical.choose_spec (hexists p₁ hp₁')
      have hj2 := Classical.choose_spec (hexists p₂ hp₂')
      have hp1_pr := (mem_primeFactors_kernel_iff.mp (mem_filter.mp hp₁').1).1
      have hp2_pr := (mem_primeFactors_kernel_iff.mp (mem_filter.mp hp₂').1).1
      have hgt1 := (mem_filter.mp hp₁').2
      have hgt2 := (mem_filter.mp hp₂').2
      exact hunique j hj1.1 p₁ p₂ hp1_pr hp2_pr hgt1 hgt2 hj1.2 (heq ▸ hj2.2)
    have hle := card_le_card_of_injOn f hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  have hcard_ge : 2 * n / 5 ≤ S_K.card := by
    rw [hset] at hQ_lo
    have hprod_le : ∏ p ∈ S_K, p ≤ (n ^ 2 + 1) ^ S_K.card := by
      calc ∏ p ∈ S_K, p ≤ ∏ _p ∈ S_K, (n ^ 2 + 1) := prod_le_prod' fun p hp => hple p hp
        _ = (n ^ 2 + 1) ^ S_K.card := prod_const _
    have hpow10 : (n ^ 2 + 1) ^ 10 < n ^ 21 := by
      have h1 : (n ^ 2 + 1) ^ 10 =
          n ^ 20 + 10 * n ^ 18 + 45 * n ^ 16 + 120 * n ^ 14 + 210 * n ^ 12 +
          252 * n ^ 10 + 210 * n ^ 8 + 120 * n ^ 6 + 45 * n ^ 4 + 10 * n ^ 2 + 1 := by ring
      have hle_step (a b : ℕ) (h : a ≤ b) : n ^ a ≤ n ^ b := Nat.pow_le_pow_right (by omega) h
      have h0 : 1 ≤ n ^ 20 := Nat.one_le_pow _ _ (by omega)
      have h2 : n ^ 2 ≤ n ^ 20 := hle_step 2 20 (by decide)
      have h4 : n ^ 4 ≤ n ^ 20 := hle_step 4 20 (by decide)
      have h6 : n ^ 6 ≤ n ^ 20 := hle_step 6 20 (by decide)
      have h8 : n ^ 8 ≤ n ^ 20 := hle_step 8 20 (by decide)
      have h10 : n ^ 10 ≤ n ^ 20 := hle_step 10 20 (by decide)
      have h12 : n ^ 12 ≤ n ^ 20 := hle_step 12 20 (by decide)
      have h14 : n ^ 14 ≤ n ^ 20 := hle_step 14 20 (by decide)
      have h16 : n ^ 16 ≤ n ^ 20 := hle_step 16 20 (by decide)
      have h18 : n ^ 18 ≤ n ^ 20 := hle_step 18 20 (by decide)
      have hsum : (n ^ 2 + 1) ^ 10 ≤ 1024 * n ^ 20 := by
        rw [h1]; omega
      have h21 : n ^ 21 = n * n ^ 20 := by ring
      have hn1024 : 1024 < n := by
        calc 1024 = 2 ^ 10 := by decide
          _ < 2 ^ 2048 := Nat.pow_lt_pow_right (by decide) (by decide)
          _ ≤ n := hn
      have h20pos : 0 < n ^ 20 := pow_pos (by omega) 20
      exact lt_of_le_of_lt hsum (h21 ▸ Nat.mul_lt_mul_of_pos_right hn1024 h20pos)
    have hchain : n ^ (10 * (17 * n / 20)) ≤ n ^ (21 * S_K.card) := by
      calc n ^ (10 * (17 * n / 20))
          = (n ^ (17 * n / 20)) ^ 10 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ (∏ p ∈ S_K, p) ^ 10 := Nat.pow_le_pow_left hQ_lo 10
        _ ≤ ((n ^ 2 + 1) ^ S_K.card) ^ 10 := Nat.pow_le_pow_left hprod_le 10
        _ = ((n ^ 2 + 1) ^ 10) ^ S_K.card := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ (n ^ 21) ^ S_K.card := Nat.pow_le_pow_left hpow10.le _
        _ = n ^ (21 * S_K.card) := by rw [← pow_mul]
    have hexp : 10 * (17 * n / 20) ≤ 21 * S_K.card :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp hchain
    omega
  exact ⟨hunique, hple, hcard_ge, hcard_le⟩

-- Section 2: Exact reciprocal phase approximation and sign law

private lemma arctan_sub_self_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have h1 : 0 ≤ x - Real.arctan x := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) x)
      (f := fun y => y - Real.arctan y)
      (fun y _ => ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).continuousAt.continuousWithinAt)
      (fun y _ => ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).hasDerivWithinAt)
      (fun y _ => by
        change 0 ≤ 1 - 1 / (1 + y ^ 2)
        have hle : 1 / (1 + y ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg y]) (by positivity)
        linarith)
    have h0 : (0 : ℝ) - Real.arctan 0 = 0 := by simp
    simpa only [h0] using hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have h2 : 0 ≤ x ^ 3 / 3 - (x - Real.arctan x) := by
    have hderiv : ∀ y : ℝ, HasDerivAt (fun z => z ^ 3 / 3 - (z - Real.arctan z))
        (y ^ 2 - (1 - 1 / (1 + y ^ 2))) y := by
      intro y
      have hp : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y :=
        ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by ring)
      exact hp.sub ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y))
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) x)
      (f := fun y => y ^ 3 / 3 - (y - Real.arctan y))
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).hasDerivWithinAt)
      (fun y _ => by
        have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
        have h1s : 1 + y ^ 2 ≠ 0 := hpos.ne'
        have heq : y ^ 2 - (1 - 1 / (1 + y ^ 2)) = y ^ 4 / (1 + y ^ 2) := by
          field_simp [h1s]; ring
        rw [heq]; positivity)
    have h0 : (0 : ℝ) ^ 3 / 3 - (0 - Real.arctan 0) = 0 := by simp
    simpa only [h0] using hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  exact ⟨h1, by linarith⟩

private lemma abs_arctan_sub_self_le (x : ℝ) : |Real.arctan x - x| ≤ |x| ^ 3 / 3 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := arctan_sub_self_le_nonneg hx
    rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg h1]
    exact h2
  · have hnx : 0 ≤ -x := by linarith
    obtain ⟨h1, h2⟩ := arctan_sub_self_le_nonneg hnx
    have heq : Real.arctan x - x = -x - Real.arctan (-x) := by rw [Real.arctan_neg]; ring
    rw [heq, abs_of_nonneg h1, abs_of_nonpos hx]
    exact h2

/-- Exact reciprocal phase approximation and sign characterization for m. -/
theorem angle_reciprocal_approx_and_sign {k n : ℕ} {m : ℤ} (hn : 2 ^ 2048 ≤ n)
    (hm_lo : n ^ (9 * n / 20) ≤ m.natAbs)
    (hang_eq : angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ))) :
    m ≠ 0 ∧
    |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤ 1 / (3 * |(m : ℝ)| ^ 3) ∧
    |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤ 1 / (3 * (n : ℝ) ^ (4 * n / 3)) ∧
    (0 < m ↔ (k : ℝ) * (Real.pi / 2) < angleSum n) := by
  have hn_1000 : 1000 ≤ n := by
    calc 1000 ≤ 2 ^ 10 := by decide
      _ ≤ 2 ^ 2048 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ n := hn
  have hn_pos : 0 < n := by omega
  have hm_abs_pos : 0 < m.natAbs := lt_of_lt_of_le (pow_pos hn_pos _) hm_lo
  have hm_ne : m ≠ 0 := Int.natAbs_pos.mp hm_abs_pos
  have hmR_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
  have hmR_ge : (n : ℝ) ^ (9 * n / 20) ≤ |(m : ℝ)| := by
    have h1 : ((n : ℤ) ^ (9 * n / 20)) ≤ |m| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm_lo
    exact_mod_cast h1
  have happrox1 : |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤
      1 / (3 * |(m : ℝ)| ^ 3) := by
    rw [hang_eq]
    have h1 := abs_arctan_sub_self_le (1 / (m : ℝ))
    have h2 : |1 / (m : ℝ)| ^ 3 / 3 = 1 / (3 * |(m : ℝ)| ^ 3) := by
      rw [abs_div, abs_one, div_pow, one_pow, div_div, mul_comm]
    linarith only [h1, h2]
  have happrox2 : |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤
      1 / (3 * (n : ℝ) ^ (4 * n / 3)) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hexp : 4 * n / 3 ≤ 3 * (9 * n / 20) := by omega
    have hcube : (n : ℝ) ^ (4 * n / 3) ≤ |(m : ℝ)| ^ 3 := by
      calc (n : ℝ) ^ (4 * n / 3)
          ≤ (n : ℝ) ^ (3 * (9 * n / 20)) := pow_le_pow_right₀ hn_ge1 hexp
        _ = ((n : ℝ) ^ (9 * n / 20)) ^ 3 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ |(m : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) hmR_ge 3
    have hden : 3 * (n : ℝ) ^ (4 * n / 3) ≤ 3 * |(m : ℝ)| ^ 3 := by linarith
    exact happrox1.trans (one_div_le_one_div_of_le (by positivity) hden)
  have hsign : 0 < m ↔ (k : ℝ) * (Real.pi / 2) < angleSum n := by
    have hdiff : (k : ℝ) * (Real.pi / 2) < angleSum n ↔ 0 < Real.arctan (1 / (m : ℝ)) := by
      rw [← hang_eq]; exact sub_pos.symm
    rw [hdiff]
    constructor
    · intro hm_pos
      have hR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hdiv : (0 : ℝ) < 1 / (m : ℝ) := div_pos one_pos hR
      simpa only [Real.arctan_zero] using Real.arctan_strictMono hdiv
    · intro hat
      by_contra hle
      have hm_neg : m < 0 := by omega
      have hR : (m : ℝ) < 0 := by exact_mod_cast hm_neg
      have hdiv : 1 / (m : ℝ) < 0 := div_neg_of_pos_of_neg one_pos hR
      have hlt : Real.arctan (1 / (m : ℝ)) < 0 := by
        simpa only [Real.arctan_zero] using Real.arctan_strictMono hdiv
      linarith
  exact ⟨hm_ne, happrox1, happrox2, hsign⟩

-- Section 3: Twelfth-order rational telescoping and undecic-precision phase pinning (O(1 / n^11))

private lemma nonneg_on_hundredth {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), 0 ≤ g x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 100))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 100) from ⟨le_rfl, by norm_num⟩)
    ⟨hx0, hx1⟩ hx0

private lemma nonneg_on_half {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) from ⟨le_rfl, by norm_num⟩)
    ⟨hx0, hx1⟩ hx0

private lemma rational_pow_hasDerivAt (k : ℕ) {x : ℝ} (h2m : 2 - x ≠ 0) (h2p : 2 + x ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 * y / (2 - y)) ^ k - (2 * y / (2 + y)) ^ k)
      ((k : ℝ) * (2 * x / (2 - x)) ^ (k - 1) * (4 / (2 - x) ^ 2) -
       (k : ℝ) * (2 * x / (2 + x)) ^ (k - 1) * (4 / (2 + x) ^ 2)) x := by
  have hqm : HasDerivAt (fun y : ℝ => 2 * y / (2 - y)) (4 / (2 - x) ^ 2) x := by
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div ((hasDerivAt_id x).const_sub (2 : ℝ)) h2m
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2m]; ring)
  have hqp : HasDerivAt (fun y : ℝ => 2 * y / (2 + y)) (4 / (2 + x) ^ 2) x := by
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div ((hasDerivAt_id x).const_add (2 : ℝ)) h2p
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2p]; ring)
  exact (hqm.pow k).sub (hqp.pow k)

private lemma twelfth_order_diff_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 100) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let g := fun y : ℝ =>
      (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
      (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
      (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) -
      (2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8) +
      (6585 : ℝ) / 22528 * ((2 * y / (2 - y)) ^ 10 - (2 * y / (2 + y)) ^ 10)
    0 ≤ g x - d x ∧ g x - d x ≤ (21 / 2 : ℝ) * x ^ 13 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g : ℝ → ℝ := fun y =>
    (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
    (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
    (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) -
    (2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8) +
    (6585 : ℝ) / 22528 * ((2 * y / (2 - y)) ^ 10 - (2 * y / (2 + y)) ^ 10)
  let N : ℝ → ℝ := fun y =>
    7598963 * y ^ 10 + 1733236756 * y ^ 8 + 44787025888 * y ^ 6 +
    294846282368 * y ^ 4 + 611544358656 * y ^ 2 + 393597355008
  let dg : ℝ → ℝ := fun y => y ^ 12 * N y / (693 * (4 - y ^ 2) ^ 11 * (1 + y ^ 2))
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 100), HasDerivAt (fun z => g z - d z) (dg y) y := by
    intro y ⟨hy0, hy1⟩
    have h2m : 2 - y ≠ 0 := by linarith
    have h2p : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := ArctanR2H2Phase.phaseDefect_hasDerivAt hy0 (by linarith)
    have h2 := (rational_pow_hasDerivAt 2 h2m h2p).const_mul ((5 : ℝ) / 24)
    have h4' := (rational_pow_hasDerivAt 4 h2m h2p).const_mul ((19 : ℝ) / 192)
    have h6 := (rational_pow_hasDerivAt 6 h2m h2p).const_mul ((755 : ℝ) / 8064)
    have h8 := (rational_pow_hasDerivAt 8 h2m h2p).const_mul ((2537 : ℝ) / 18432)
    have h10 := (rational_pow_hasDerivAt 10 h2m h2p).const_mul ((6585 : ℝ) / 22528)
    refine (((((h2.sub h4').add h6).sub h8).add h10).sub hd).congr_deriv ?_
    dsimp only [dg, N]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    set a : ℝ := 2 - y
    set b : ℝ := 2 + y
    have hm1 : (2 : ℝ) * (2 * y / a) ^ 1 * (4 / a ^ 2) = 16 * y * a ^ 8 / a ^ 11 := by field_simp [h2m]; ring
    have hp1 : (2 : ℝ) * (2 * y / b) ^ 1 * (4 / b ^ 2) = 16 * y * b ^ 8 / b ^ 11 := by field_simp [h2p]; ring
    have hm3 : (4 : ℝ) * (2 * y / a) ^ 3 * (4 / a ^ 2) = 128 * y ^ 3 * a ^ 6 / a ^ 11 := by field_simp [h2m]; ring
    have hp3 : (4 : ℝ) * (2 * y / b) ^ 3 * (4 / b ^ 2) = 128 * y ^ 3 * b ^ 6 / b ^ 11 := by field_simp [h2p]; ring
    have hm5 : (6 : ℝ) * (2 * y / a) ^ 5 * (4 / a ^ 2) = 768 * y ^ 5 * a ^ 4 / a ^ 11 := by field_simp [h2m]; ring
    have hp5 : (6 : ℝ) * (2 * y / b) ^ 5 * (4 / b ^ 2) = 768 * y ^ 5 * b ^ 4 / b ^ 11 := by field_simp [h2p]; ring
    have hm7 : (8 : ℝ) * (2 * y / a) ^ 7 * (4 / a ^ 2) = 4096 * y ^ 7 * a ^ 2 / a ^ 11 := by field_simp [h2m]; ring
    have hp7 : (8 : ℝ) * (2 * y / b) ^ 7 * (4 / b ^ 2) = 4096 * y ^ 7 * b ^ 2 / b ^ 11 := by field_simp [h2p]; ring
    have hm9 : (10 : ℝ) * (2 * y / a) ^ 9 * (4 / a ^ 2) = 20480 * y ^ 9 / a ^ 11 := by field_simp [h2m]; ring
    have hp9 : (10 : ℝ) * (2 * y / b) ^ 9 * (4 / b ^ 2) = 20480 * y ^ 9 / b ^ 11 := by field_simp [h2p]; ring
    rw [hm1, hp1, hm3, hp3, hm5, hp5, hm7, hp7, hm9, hp9]
    set PA : ℝ := (5 : ℝ) / 24 * (16 * y * a ^ 8) - (19 : ℝ) / 192 * (128 * y ^ 3 * a ^ 6) +
      (755 : ℝ) / 8064 * (768 * y ^ 5 * a ^ 4) - (2537 : ℝ) / 18432 * (4096 * y ^ 7 * a ^ 2) +
      (6585 : ℝ) / 22528 * (20480 * y ^ 9)
    set PB : ℝ := (5 : ℝ) / 24 * (16 * y * b ^ 8) - (19 : ℝ) / 192 * (128 * y ^ 3 * b ^ 6) +
      (755 : ℝ) / 8064 * (768 * y ^ 5 * b ^ 4) - (2537 : ℝ) / 18432 * (4096 * y ^ 7 * b ^ 2) +
      (6585 : ℝ) / 22528 * (20480 * y ^ 9)
    have hcomb :
        (5 : ℝ) / 24 * (16 * y * a ^ 8 / a ^ 11 - 16 * y * b ^ 8 / b ^ 11) -
        (19 : ℝ) / 192 * (128 * y ^ 3 * a ^ 6 / a ^ 11 - 128 * y ^ 3 * b ^ 6 / b ^ 11) +
        (755 : ℝ) / 8064 * (768 * y ^ 5 * a ^ 4 / a ^ 11 - 768 * y ^ 5 * b ^ 4 / b ^ 11) -
        (2537 : ℝ) / 18432 * (4096 * y ^ 7 * a ^ 2 / a ^ 11 - 4096 * y ^ 7 * b ^ 2 / b ^ 11) +
        (6585 : ℝ) / 22528 * (20480 * y ^ 9 / a ^ 11 - 20480 * y ^ 9 / b ^ 11) =
        PA / a ^ 11 - PB / b ^ 11 := by
      dsimp only [PA, PB]; ring
    rw [hcomb]
    have h4f : 4 - y ^ 2 = a * b := by dsimp only [a, b]; ring
    rw [h4f]
    field_simp [h2m, h2p, h1s]
    dsimp only [PA, PB, a, b]
    ring
  have hdg_bounds : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 100), 0 ≤ dg y ∧ dg y ≤ (273 / 2 : ℝ) * y ^ 12 := by
    intro y ⟨hy0, hy1⟩
    have hy2 : y ^ 2 ≤ 1 / 10000 := by nlinarith
    have hy4 : y ^ 4 ≤ 1 / 100000000 := by
      have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
      nlinarith [sq_nonneg y]
    have hy6 : y ^ 6 ≤ 1 / 1000000000000 := by
      have : y ^ 6 = y ^ 2 * y ^ 4 := by ring
      nlinarith [sq_nonneg y]
    have hy8 : y ^ 8 ≤ 1 / 10000000000000000 := by
      have : y ^ 8 = y ^ 4 * y ^ 4 := by ring
      nlinarith [sq_nonneg (y ^ 2)]
    have hy10 : y ^ 10 ≤ 1 / 100000000000000000000 := by
      have : y ^ 10 = y ^ 2 * y ^ 8 := by ring
      nlinarith [sq_nonneg y]
    have hN_nn : 0 ≤ N y := by dsimp only [N]; positivity
    have hN_hi : N y ≤ 393700000000 := by
      dsimp only [N]
      linarith only [hy2, hy4, hy6, hy8, hy10]
    have h4lo : (39999 / 10000 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have h4pow : (39999 / 10000 : ℝ) ^ 11 ≤ (4 - y ^ 2) ^ 11 :=
      pow_le_pow_left₀ (by norm_num) h4lo 11
    have hden_lo : 693 * (39999 / 10000 : ℝ) ^ 11 ≤ 693 * (4 - y ^ 2) ^ 11 * (1 + y ^ 2) := by
      have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
      have hpos : (0 : ℝ) < 693 * (39999 / 10000 : ℝ) ^ 11 := by positivity
      have hmul : 693 * (39999 / 10000 : ℝ) ^ 11 ≤ 693 * (4 - y ^ 2) ^ 11 := by linarith
      nlinarith only [hmul, h1le, hpos]
    have hden_pos : 0 < 693 * (4 - y ^ 2) ^ 11 * (1 + y ^ 2) :=
      lt_of_lt_of_le (by positivity) hden_lo
    constructor
    · dsimp only [dg]; exact div_nonneg (mul_nonneg (pow_nonneg hy0 12) hN_nn) hden_pos.le
    · dsimp only [dg]
      rw [div_le_iff₀ hden_pos]
      have hconst : (393700000000 : ℝ) ≤ (273 / 2 : ℝ) * (693 * (39999 / 10000 : ℝ) ^ 11) := by norm_num
      have hstep : N y ≤ (273 / 2 : ℝ) * (693 * (4 - y ^ 2) ^ 11 * (1 + y ^ 2)) := by
        linarith only [hN_hi, hconst, hden_lo]
      have hy12 : 0 ≤ y ^ 12 := pow_nonneg hy0 12
      nlinarith only [hstep, hy12]
  have hz : g 0 - d 0 = 0 := by norm_num [d, g]
  constructor
  · exact nonneg_on_hundredth hz hderiv (fun y hy => (hdg_bounds y hy).1) h0 h1
  · apply sub_nonneg.mp
    refine nonneg_on_hundredth (f := fun y => (21 / 2 : ℝ) * y ^ 13 - (g y - d y))
      (g := fun y => (273 / 2 : ℝ) * y ^ 12 - dg y) (by rw [hz]; norm_num) (fun y hy => ?_)
      (fun y hy => sub_nonneg.mpr (hdg_bounds y hy).2) h0 h1
    have hp : HasDerivAt (fun z : ℝ => (21 / 2 : ℝ) * z ^ 13) ((273 / 2 : ℝ) * y ^ 12) y :=
      ((hasDerivAt_pow 13 y).const_mul ((21 / 2 : ℝ))).congr_deriv (by ring)
    exact hp.sub (hderiv y hy)

private lemma inv_pow_13_le_diff {u : ℝ} (hu : 0 < u) :
    (21 / 2 : ℝ) * (1 / (u + 1)) ^ 13 ≤ 7 / (8 * u ^ 12) - 7 / (8 * (u + 1) ^ 12) := by
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hden : (0 : ℝ) < 8 * u ^ 12 * (u + 1) ^ 13 := by positivity
  have hbin : 84 * u ^ 12 ≤ 7 * ((u + 1) ^ 12 - u ^ 12) * (u + 1) := by
    have hdiff : 7 * ((u + 1) ^ 12 - u ^ 12) * (u + 1) - 84 * u ^ 12 =
        7 * (78 * u ^ 11 + 286 * u ^ 10 + 715 * u ^ 9 + 1287 * u ^ 8 + 1716 * u ^ 7 +
          1716 * u ^ 6 + 1287 * u ^ 5 + 715 * u ^ 4 + 286 * u ^ 3 + 78 * u ^ 2 + 13 * u + 1) := by ring
    have hpos : (0 : ℝ) ≤ 7 * (78 * u ^ 11 + 286 * u ^ 10 + 715 * u ^ 9 + 1287 * u ^ 8 +
        1716 * u ^ 7 + 1716 * u ^ 6 + 1287 * u ^ 5 + 715 * u ^ 4 + 286 * u ^ 3 + 78 * u ^ 2 +
        13 * u + 1) := by positivity
    linarith only [hdiff, hpos]
  have hmul : (21 / 2 : ℝ) * (1 / (u + 1)) ^ 13 * (8 * u ^ 12 * (u + 1) ^ 13) = 84 * u ^ 12 := by
    have h1 : (1 / (u + 1)) ^ 13 * (u + 1) ^ 13 = 1 := by
      rw [← mul_pow, one_div_mul_cancel hu1.ne', one_pow]
    calc (21 / 2 : ℝ) * (1 / (u + 1)) ^ 13 * (8 * u ^ 12 * (u + 1) ^ 13)
        = 84 * u ^ 12 * ((1 / (u + 1)) ^ 13 * (u + 1) ^ 13) := by ring
      _ = 84 * u ^ 12 := by rw [h1, mul_one]
  have hrhs : (7 / (8 * u ^ 12) - 7 / (8 * (u + 1) ^ 12)) * (8 * u ^ 12 * (u + 1) ^ 13) =
      7 * ((u + 1) ^ 12 - u ^ 12) * (u + 1) := by
    have h1 : (u + 1) ^ 13 = (u + 1) ^ 12 * (u + 1) := by ring
    rw [sub_mul, h1]
    have ha : 7 / (8 * u ^ 12) * (8 * u ^ 12 * ((u + 1) ^ 12 * (u + 1))) = 7 * (u + 1) ^ 12 * (u + 1) := by
      have hne : (8 : ℝ) * u ^ 12 ≠ 0 := by positivity
      calc 7 / (8 * u ^ 12) * (8 * u ^ 12 * ((u + 1) ^ 12 * (u + 1)))
          = (7 / (8 * u ^ 12) * (8 * u ^ 12)) * ((u + 1) ^ 12 * (u + 1)) := by ring
        _ = 7 * (u + 1) ^ 12 * (u + 1) := by rw [div_mul_cancel₀ _ hne]; ring
    have hb : 7 / (8 * (u + 1) ^ 12) * (8 * u ^ 12 * ((u + 1) ^ 12 * (u + 1))) = 7 * u ^ 12 * (u + 1) := by
      have hne : (8 : ℝ) * (u + 1) ^ 12 ≠ 0 := by positivity
      calc 7 / (8 * (u + 1) ^ 12) * (8 * u ^ 12 * ((u + 1) ^ 12 * (u + 1)))
          = (7 / (8 * (u + 1) ^ 12) * (8 * (u + 1) ^ 12)) * (u ^ 12 * (u + 1)) := by ring
        _ = 7 * u ^ 12 * (u + 1) := by rw [div_mul_cancel₀ _ hne]; ring
    rw [ha, hb]; ring
  exact le_of_mul_le_mul_right (by linarith only [hbin, hmul, hrhs]) hden

private lemma tendsto_div_const_mul_pow (a b c : ℝ) {m : ℕ} (hm : m ≠ 0) (hb : 0 < b) :
    Tendsto (fun N : ℕ => a / (b * ((N : ℝ) + c) ^ m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + c) ^ m) atTop atTop :=
    (tendsto_pow_atTop hm).comp h1
  have h3 : Tendsto (fun N : ℕ => b * ((N : ℝ) + c) ^ m) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hb h2
  exact tendsto_const_nhds.div_atTop h3

private lemma tele5_diff_eq (a b : ℝ) :
    (5 : ℝ) / 24 * ((1 / a) ^ 2 - (1 / b) ^ 2) -
    (19 : ℝ) / 192 * ((1 / a) ^ 4 - (1 / b) ^ 4) +
    (755 : ℝ) / 8064 * ((1 / a) ^ 6 - (1 / b) ^ 6) -
    (2537 : ℝ) / 18432 * ((1 / a) ^ 8 - (1 / b) ^ 8) +
    (6585 : ℝ) / 22528 * ((1 / a) ^ 10 - (1 / b) ^ 10) =
    (5 / (24 * a ^ 2) - 19 / (192 * a ^ 4) + 755 / (8064 * a ^ 6) -
      2537 / (18432 * a ^ 8) + 6585 / (22528 * a ^ 10)) -
    (5 / (24 * b ^ 2) - 19 / (192 * b ^ 4) + 755 / (8064 * b ^ 6) -
      2537 / (18432 * b ^ 8) + 6585 / (22528 * b ^ 10)) := by
  have hdiv (c d x : ℝ) (m : ℕ) : (c / d) * (1 / x) ^ m = c / (d * x ^ m) := by
    rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  simp only [mul_sub, hdiv]
  ring

private lemma tele5_tendsto_zero (n : ℕ) :
    Tendsto (fun N : ℕ =>
      5 / (24 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 2) -
      19 / (192 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 4) +
      755 / (8064 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 6) -
      2537 / (18432 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 8) +
      6585 / (22528 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 10)) atTop (𝓝 0) := by
  have heq (a b : ℝ) (m : ℕ) :
      (fun N : ℕ => a / (b * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ m)) =
      (fun N : ℕ => a / (b * ((N : ℝ) + ((n : ℝ) + 1 / 2)) ^ m)) := by
    ext N; rw [show (n : ℝ) + (N : ℝ) + 1 / 2 = (N : ℝ) + ((n : ℝ) + 1 / 2) by ring]
  have h2 : Tendsto (fun N : ℕ => 5 / (24 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
    rw [heq]; exact tendsto_div_const_mul_pow 5 24 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
  have h4 : Tendsto (fun N : ℕ => 19 / (192 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 4)) atTop (𝓝 0) := by
    rw [heq]; exact tendsto_div_const_mul_pow 19 192 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
  have h6 : Tendsto (fun N : ℕ => 755 / (8064 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 6)) atTop (𝓝 0) := by
    rw [heq]; exact tendsto_div_const_mul_pow 755 8064 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
  have h8 : Tendsto (fun N : ℕ => 2537 / (18432 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 8)) atTop (𝓝 0) := by
    rw [heq]; exact tendsto_div_const_mul_pow 2537 18432 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
  have h10 : Tendsto (fun N : ℕ => 6585 / (22528 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 10)) atTop (𝓝 0) := by
    rw [heq]; exact tendsto_div_const_mul_pow 6585 22528 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
  simpa only [sub_zero, add_zero] using (((h2.sub h4).add h6).sub h8).add h10

private lemma phaseConst_twelfth_order_bounds (n : ℕ) (hn : 100 ≤ n) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let u : ℝ := (n : ℝ) + 1 / 2
    let P5 : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) -
      2537 / (18432 * u ^ 8) + 6585 / (22528 * u ^ 10)
    P5 - 7 / (8 * (n : ℝ) ^ 12) ≤ angleSum n - Real.log u - c ∧
    angleSum n - Real.log u - c ≤ P5 := by
  let d : ℝ → ℝ := fun x => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let T : ℝ → ℝ := fun x =>
    5 / (24 * (x + 1 / 2) ^ 2) - 19 / (192 * (x + 1 / 2) ^ 4) +
    755 / (8064 * (x + 1 / 2) ^ 6) - 2537 / (18432 * (x + 1 / 2) ^ 8) +
    6585 / (22528 * (x + 1 / 2) ^ 10)
  have hsum : Summable (fun k : ℕ => d (1 / (((n + k : ℕ) : ℝ) + 1))) := by
    simpa only [Function.comp_def, add_comm] using
      ArctanR2H2Phase.phaseDefect_summable.comp_injective (add_left_injective n)
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum n
  dsimp only at hsplit ⊢
  have htail : angleSum n - Real.log ((n : ℝ) + 1 / 2) - (-Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))) =
      ∑' k : ℕ, d (1 / (((n + k : ℕ) : ℝ) + 1)) := by
    linarith only [hsplit]
  rw [htail]
  have hstep (k : ℕ) :
      T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) -
        (21 / 2 : ℝ) * (1 / ((n : ℝ) + (k : ℝ) + 1)) ^ 13 ≤ d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤ T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
    have hu : (100 : ℝ) ≤ (n : ℝ) + (k : ℝ) + 1 := by
      have : (100 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx0 : 0 ≤ 1 / ((n : ℝ) + (k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((n : ℝ) + (k : ℝ) + 1) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) hu
    have hloc := twelfth_order_diff_bounds hx0 hx1
    dsimp only at hloc
    have h1 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 / 2) := by
      have h2m : 2 - 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by linarith
      rw [div_eq_div_iff h2m (by positivity)]
      field_simp [show (n : ℝ) + (k : ℝ) + 1 ≠ 0 by linarith]
      ring
    have h2 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 + 1 / 2) := by
      have h2p : 2 + 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h2p (by positivity)]
      field_simp [show (n : ℝ) + (k : ℝ) + 1 ≠ 0 by linarith]
    have hg_eq : (5 : ℝ) / 24 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2) -
        (19 : ℝ) / 192 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4) +
        (755 : ℝ) / 8064 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6) -
        (2537 : ℝ) / 18432 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 8 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 8) +
        (6585 : ℝ) / 22528 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 10 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 10) =
        T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [h1, h2]
      dsimp only [T]
      push_cast
      rw [← add_assoc (n : ℝ) (k : ℝ) 1]
      exact tele5_diff_eq ((n : ℝ) + (k : ℝ) + 1 / 2) ((n : ℝ) + (k : ℝ) + 1 + 1 / 2)
    have harg : (((n + k : ℕ) : ℝ) + 1) = (n : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [harg]
    rw [hg_eq] at hloc
    exact ⟨by linarith only [hloc.2], by linarith only [hloc.1]⟩
  have hfin (N : ℕ) :
      T (n : ℝ) - T ((n : ℝ) + N) - 7 / (8 * (n : ℝ) ^ 12) + 7 / (8 * ((n : ℝ) + N) ^ 12) ≤
        ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤ T (n : ℝ) - T ((n : ℝ) + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hu : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by
        have : (100 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have hpow13 := inv_pow_13_le_diff hu
      have hcast : (n : ℝ) + ((N + 1 : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hpow13]
  have hT0 : Tendsto (fun N : ℕ => T ((n : ℝ) + N)) atTop (𝓝 0) := tele5_tendsto_zero n
  have herr0 : Tendsto (fun N : ℕ => 7 / (8 * ((n : ℝ) + (N : ℝ)) ^ 12)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => 7 / (8 * ((n : ℝ) + (N : ℝ)) ^ 12)) =
        (fun N : ℕ => 7 / (8 * ((N : ℝ) + (n : ℝ)) ^ 12)) := by
      ext N; rw [add_comm]
    rw [heq]; exact tendsto_div_const_mul_pow 7 8 (n : ℝ) (by decide) (by norm_num)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N) - 7 / (8 * (n : ℝ) ^ 12) +
      7 / (8 * ((n : ℝ) + (N : ℝ)) ^ 12)) atTop (𝓝 (T (n : ℝ) - 7 / (8 * (n : ℝ) ^ 12))) := by
    have h := (((tendsto_const_nhds (x := T (n : ℝ))).sub hT0).sub
      (tendsto_const_nhds (x := 7 / (8 * (n : ℝ) ^ 12)))).add herr0
    simpa only [sub_zero, add_zero] using h
  have hhi_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N)) atTop (𝓝 (T (n : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT0
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private lemma exp_sextic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 ≤ Real.exp δ ∧
    Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 + δ ^ 6 := by
  have hquad : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    intro x ⟨_, hx1⟩
    have h1m : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have h1m_pos : (0 : ℝ) < 1 - x := by linarith
    rw [Real.exp_neg] at h1m
    have hinv : Real.exp x ≤ 1 / (1 - x) := by
      have h := (one_div_le_one_div (inv_pos.mpr (Real.exp_pos x)) h1m_pos).mpr h1m
      simpa only [one_div, inv_inv] using h
    have halg : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1m_pos]
      have hmul : (1 + x + 2 * x ^ 2) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      rw [hmul]; nlinarith only [sq_nonneg x, hx1]
    exact hinv.trans halg
  have hlo2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2))
      (g := fun z => Real.exp z - (1 + z)) (by norm_num) (fun z _ => ?_) (fun z _ => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2) (1 + z) z :=
        (((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [Real.add_one_le_exp z]
  have hlo3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
      (g := fun z => Real.exp z - (1 + z + z ^ 2 / 2)) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6) (1 + z + z ^ 2 / 2) z :=
        ((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [hlo2 z hz]
  have hlo4 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      (g := fun z => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24)
          (1 + z + z ^ 2 / 2 + z ^ 3 / 6) z :=
        (((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).add ((hasDerivAt_pow 4 z).div_const 24)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [hlo3 z hz]
  have hhi3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 - Real.exp z)
      (g := fun z => 1 + z + 3 * z ^ 2 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3) (1 + z + 3 * z ^ 2) z :=
        ((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          (hasDerivAt_pow 3 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · linarith only [hquad z hz, sq_nonneg z]
  have hhi4 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 - Real.exp z)
      (g := fun z => 1 + z + z ^ 2 / 2 + 4 * z ^ 3 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4)
          (1 + z + z ^ 2 / 2 + 4 * z ^ 3) z :=
        (((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).add (hasDerivAt_pow 4 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · have h3 : 0 ≤ z ^ 3 := pow_nonneg hz.1 3
      linarith only [hhi3 z hz, h3]
  have hhi5 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 - Real.exp z)
      (g := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + 5 * z ^ 4 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5)
          (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + 5 * z ^ 4) z :=
        ((((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).add ((hasDerivAt_pow 4 z).div_const 24)).add
          (hasDerivAt_pow 5 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · have h4 : 0 ≤ z ^ 4 := pow_nonneg hz.1 4
      linarith only [hhi4 z hz, h4]
  constructor
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120))
      (g := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24))
      (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) x :=
        ((((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).add
          ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp x).sub hpoly
    · linarith only [hlo4 x hx]
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 - Real.exp x)
      (g := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + 6 * x ^ 5 - Real.exp x)
      (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + 6 * x ^ 5) x :=
        (((((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).add
          ((hasDerivAt_pow 5 x).div_const 120)).add (hasDerivAt_pow 6 x)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp x)
    · have h5 : 0 ≤ x ^ 5 := pow_nonneg hx.1 5
      linarith only [hhi5 x hx, h5]

private lemma undecic_rem_bounds {v : ℝ} (hv_pos : 0 < v) (hv_le : v ≤ 1 / 1000) :
    let δ₀ : ℝ := (5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 -
      (2537 / 18432 : ℝ) * v ^ 8 + (6585 / 22528 : ℝ) * v ^ 10
    let q2 : ℝ := (25 / 576 : ℝ) * v ^ 4 - (95 / 2304 : ℝ) * v ^ 6 +
      (37781 / 774144 : ℝ) * v ^ 8 - (117485 / 1548288 : ℝ) * v ^ 10
    let q3 : ℝ := (125 / 13824 : ℝ) * v ^ 6 - (475 / 36864 : ℝ) * v ^ 8 +
      (113405 / 6193152 : ℝ) * v ^ 10
    let q4 : ℝ := (625 / 331776 : ℝ) * v ^ 8 - (2375 / 663552 : ℝ) * v ^ 10
    let q5 : ℝ := (3125 / 7962624 : ℝ) * v ^ 10
    ((3 / 20 : ℝ) * v ^ 12 ≤ δ₀ ^ 2 - q2 ∧ δ₀ ^ 2 - q2 ≤ (1 / 6 : ℝ) * v ^ 12) ∧
    (-(1 / 25 : ℝ) * v ^ 12 ≤ δ₀ * q2 - q3 ∧ δ₀ * q2 - q3 ≤ (1 / 25 : ℝ) * v ^ 12) ∧
    (-(1 / 100 : ℝ) * v ^ 12 ≤ q2 ^ 2 - q4 ∧ q2 ^ 2 - q4 ≤ (1 / 100 : ℝ) * v ^ 12) ∧
    (-(1 / 100 : ℝ) * v ^ 12 ≤ δ₀ * q4 - q5 ∧ δ₀ * q4 - q5 ≤ (1 / 100 : ℝ) * v ^ 12) ∧
    (0 ≤ δ₀ ∧ δ₀ ≤ 1 / 1000) ∧
    (0 ≤ q2 ∧ q2 ≤ 1 / 1000) := by
  intro δ₀ q2 q3 q4 q5
  have hv2_le : v ^ 2 ≤ 1 / 1000000 := by nlinarith only [hv_pos, hv_le]
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have hv4_nn : 0 ≤ v ^ 4 := pow_nonneg hv_pos.le 4
  have hv6_nn : 0 ≤ v ^ 6 := pow_nonneg hv_pos.le 6
  have hv8_nn : 0 ≤ v ^ 8 := pow_nonneg hv_pos.le 8
  have hv10_nn : 0 ≤ v ^ 10 := pow_nonneg hv_pos.le 10
  have hv12_nn : 0 ≤ v ^ 12 := pow_nonneg hv_pos.le 12
  have hv4_le : v ^ 4 ≤ 1 / 1000000 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    nlinarith only [hv2_nn, hv2_le, this]
  have hv6_le : v ^ 6 ≤ 1 / 1000000 := by
    have : v ^ 6 = v ^ 2 * v ^ 4 := by ring
    nlinarith only [hv2_nn, hv2_le, hv4_le, this]
  have hv8_le : v ^ 8 ≤ 1 / 1000000 := by
    have : v ^ 8 = v ^ 4 * v ^ 4 := by ring
    nlinarith only [hv4_nn, hv4_le, this]
  have hv10_le : v ^ 10 ≤ 1 / 1000000 := by
    have : v ^ 10 = v ^ 2 * v ^ 8 := by ring
    nlinarith only [hv2_nn, hv2_le, hv8_le, this]
  have hr2_eq : δ₀ ^ 2 - q2 = v ^ 12 * ((451503551 / 2861236224 : ℝ) - (68363255 / 817496064 : ℝ) * v ^ 2 +
      (1927442813 / 26159874048 : ℝ) * v ^ 4 - (5568715 / 69206016 : ℝ) * v ^ 6 +
      (43362225 / 507510784 : ℝ) * v ^ 8) := by
    dsimp only [δ₀, q2]; ring
  have hr3_eq : δ₀ * q2 - q3 = v ^ 12 * (-(1509763 / 49545216 : ℝ) + (2090329625 / 68669669376 : ℝ) * v ^ 2 -
      (9476118523 / 366238236672 : ℝ) * v ^ 4 + (7756835825 / 313918488576 : ℝ) * v ^ 6 -
      (257879575 / 11626610688 : ℝ) * v ^ 8) := by
    dsimp only [δ₀, q2, q3]; ring
  have hr4_eq : q2 ^ 2 - q4 = v ^ 12 * ((1323575 / 222953472 : ℝ) - (9463445 / 891813888 : ℝ) * v ^ 2 +
      (5177525161 / 599298932736 : ℝ) * v ^ 4 - (4438700785 / 599298932736 : ℝ) * v ^ 6 +
      (13802725225 / 2397195730944 : ℝ) * v ^ 8) := by
    dsimp only [q2, q4]; ring
  have hr5_eq : δ₀ * q4 - q5 = v ^ 12 * (-(59375 / 63700992 : ℝ) + (354875 / 668860416 : ℝ) * v ^ 2 -
      (25444375 / 42807066624 : ℝ) * v ^ 4 + (140360375 / 134536495104 : ℝ) * v ^ 6 -
      (5213125 / 4982833152 : ℝ) * v ^ 8) := by
    dsimp only [δ₀, q4, q5]; ring
  have hr2_bounds : (3 / 20 : ℝ) * v ^ 12 ≤ δ₀ ^ 2 - q2 ∧ δ₀ ^ 2 - q2 ≤ (1 / 6 : ℝ) * v ^ 12 := by
    rw [hr2_eq]
    have hlo : (3 / 20 : ℝ) ≤ (451503551 / 2861236224 : ℝ) - (68363255 / 817496064 : ℝ) * v ^ 2 +
        (1927442813 / 26159874048 : ℝ) * v ^ 4 - (5568715 / 69206016 : ℝ) * v ^ 6 +
        (43362225 / 507510784 : ℝ) * v ^ 8 := by
      linarith only [hv2_le, hv4_nn, hv6_le, hv8_nn]
    have hhi : (451503551 / 2861236224 : ℝ) - (68363255 / 817496064 : ℝ) * v ^ 2 +
        (1927442813 / 26159874048 : ℝ) * v ^ 4 - (5568715 / 69206016 : ℝ) * v ^ 6 +
        (43362225 / 507510784 : ℝ) * v ^ 8 ≤ (1 / 6 : ℝ) := by
      linarith only [hv2_nn, hv4_le, hv6_nn, hv8_le]
    exact ⟨by nlinarith only [hlo, hv12_nn], by nlinarith only [hhi, hv12_nn]⟩
  have hr3_bounds : -(1 / 25 : ℝ) * v ^ 12 ≤ δ₀ * q2 - q3 ∧ δ₀ * q2 - q3 ≤ (1 / 25 : ℝ) * v ^ 12 := by
    rw [hr3_eq]
    have hlo : -(1 / 25 : ℝ) ≤ -(1509763 / 49545216 : ℝ) + (2090329625 / 68669669376 : ℝ) * v ^ 2 -
        (9476118523 / 366238236672 : ℝ) * v ^ 4 + (7756835825 / 313918488576 : ℝ) * v ^ 6 -
        (257879575 / 11626610688 : ℝ) * v ^ 8 := by
      linarith only [hv2_nn, hv4_le, hv6_nn, hv8_le]
    have hhi : -(1509763 / 49545216 : ℝ) + (2090329625 / 68669669376 : ℝ) * v ^ 2 -
        (9476118523 / 366238236672 : ℝ) * v ^ 4 + (7756835825 / 313918488576 : ℝ) * v ^ 6 -
        (257879575 / 11626610688 : ℝ) * v ^ 8 ≤ (1 / 25 : ℝ) := by
      linarith only [hv2_le, hv4_nn, hv6_le, hv8_nn]
    exact ⟨by nlinarith only [hlo, hv12_nn], by nlinarith only [hhi, hv12_nn]⟩
  have hr4_bounds : -(1 / 100 : ℝ) * v ^ 12 ≤ q2 ^ 2 - q4 ∧ q2 ^ 2 - q4 ≤ (1 / 100 : ℝ) * v ^ 12 := by
    rw [hr4_eq]
    have hlo : -(1 / 100 : ℝ) ≤ (1323575 / 222953472 : ℝ) - (9463445 / 891813888 : ℝ) * v ^ 2 +
        (5177525161 / 599298932736 : ℝ) * v ^ 4 - (4438700785 / 599298932736 : ℝ) * v ^ 6 +
        (13802725225 / 2397195730944 : ℝ) * v ^ 8 := by
      linarith only [hv2_le, hv4_nn, hv6_le, hv8_nn]
    have hhi : (1323575 / 222953472 : ℝ) - (9463445 / 891813888 : ℝ) * v ^ 2 +
        (5177525161 / 599298932736 : ℝ) * v ^ 4 - (4438700785 / 599298932736 : ℝ) * v ^ 6 +
        (13802725225 / 2397195730944 : ℝ) * v ^ 8 ≤ (1 / 100 : ℝ) := by
      linarith only [hv2_nn, hv4_le, hv6_nn, hv8_le]
    exact ⟨by nlinarith only [hlo, hv12_nn], by nlinarith only [hhi, hv12_nn]⟩
  have hr5_bounds : -(1 / 100 : ℝ) * v ^ 12 ≤ δ₀ * q4 - q5 ∧ δ₀ * q4 - q5 ≤ (1 / 100 : ℝ) * v ^ 12 := by
    rw [hr5_eq]
    have hlo : -(1 / 100 : ℝ) ≤ -(59375 / 63700992 : ℝ) + (354875 / 668860416 : ℝ) * v ^ 2 -
        (25444375 / 42807066624 : ℝ) * v ^ 4 + (140360375 / 134536495104 : ℝ) * v ^ 6 -
        (5213125 / 4982833152 : ℝ) * v ^ 8 := by
      linarith only [hv2_nn, hv4_le, hv6_nn, hv8_le]
    have hhi : -(59375 / 63700992 : ℝ) + (354875 / 668860416 : ℝ) * v ^ 2 -
        (25444375 / 42807066624 : ℝ) * v ^ 4 + (140360375 / 134536495104 : ℝ) * v ^ 6 -
        (5213125 / 4982833152 : ℝ) * v ^ 8 ≤ (1 / 100 : ℝ) := by
      linarith only [hv2_le, hv4_nn, hv6_le, hv8_nn]
    exact ⟨by nlinarith only [hlo, hv12_nn], by nlinarith only [hhi, hv12_nn]⟩
  have hδ_b : 0 ≤ δ₀ ∧ δ₀ ≤ 1 / 1000 := by
    dsimp only [δ₀]
    have h1 : (19 / 192 : ℝ) * v ^ 4 ≤ (5 / 24 : ℝ) * v ^ 2 := by
      have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
      nlinarith only [hv2_nn, hv2_le, this]
    have h2 : (2537 / 18432 : ℝ) * v ^ 8 ≤ (755 / 8064 : ℝ) * v ^ 6 := by
      have : v ^ 8 = v ^ 6 * v ^ 2 := by ring
      nlinarith only [hv6_nn, hv2_le, this]
    exact ⟨by linarith only [h1, h2, hv10_nn], by linarith only [hv2_le, hv4_nn, hv6_le, hv8_nn, hv10_le]⟩
  have hq2_b : 0 ≤ q2 ∧ q2 ≤ 1 / 1000 := by
    dsimp only [q2]
    have h1 : (95 / 2304 : ℝ) * v ^ 6 ≤ (25 / 576 : ℝ) * v ^ 4 := by
      have : v ^ 6 = v ^ 4 * v ^ 2 := by ring
      nlinarith only [hv4_nn, hv2_le, this]
    have h2 : (117485 / 1548288 : ℝ) * v ^ 10 ≤ (37781 / 774144 : ℝ) * v ^ 8 := by
      have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
      nlinarith only [hv8_nn, hv2_le, this]
    exact ⟨by linarith only [h1, h2], by linarith only [hv4_le, hv6_nn, hv8_le, hv10_nn]⟩
  exact ⟨hr2_bounds, hr3_bounds, hr4_bounds, hr5_bounds, hδ_b, hq2_b⟩

private lemma undecic_rem_combine {v δ₀ q2 q3 q4 q5 : ℝ}
    (hv_pos : 0 < v) (hv_le : v ≤ 1 / 1000)
    (hr2 : (3 / 20 : ℝ) * v ^ 12 ≤ δ₀ ^ 2 - q2 ∧ δ₀ ^ 2 - q2 ≤ (1 / 6 : ℝ) * v ^ 12)
    (hr3 : -(1 / 25 : ℝ) * v ^ 12 ≤ δ₀ * q2 - q3 ∧ δ₀ * q2 - q3 ≤ (1 / 25 : ℝ) * v ^ 12)
    (hr4 : -(1 / 100 : ℝ) * v ^ 12 ≤ q2 ^ 2 - q4 ∧ q2 ^ 2 - q4 ≤ (1 / 100 : ℝ) * v ^ 12)
    (hr5 : -(1 / 100 : ℝ) * v ^ 12 ≤ δ₀ * q4 - q5 ∧ δ₀ * q4 - q5 ≤ (1 / 100 : ℝ) * v ^ 12)
    (hδ_b : 0 ≤ δ₀ ∧ δ₀ ≤ 1 / 1000)
    (hq2_b : 0 ≤ q2 ∧ q2 ≤ 1 / 1000) :
    let r2 := δ₀ ^ 2 - q2
    0 ≤ r2 / 2 + (δ₀ ^ 3 - q3) / 6 + (δ₀ ^ 4 - q4) / 24 + (δ₀ ^ 5 - q5) / 120 ∧
    r2 / 2 + (δ₀ ^ 3 - q3) / 6 + (δ₀ ^ 4 - q4) / 24 + (δ₀ ^ 5 - q5) / 120 ≤ (1 / 10 : ℝ) * v ^ 12 := by
  intro r2
  have hv12_nn : 0 ≤ v ^ 12 := pow_nonneg hv_pos.le 12
  have hv12_le : v ^ 12 ≤ 1 / 1000000 := by
    have h1 : v ^ 12 ≤ (1 / 1000 : ℝ) ^ 12 := pow_le_pow_left₀ hv_pos.le hv_le 12
    have h2 : (1 / 1000 : ℝ) ^ 12 ≤ 1 / 1000000 := by norm_num
    linarith only [h1, h2]
  have hd3_eq : δ₀ ^ 3 - q3 = (δ₀ * q2 - q3) + δ₀ * r2 := by dsimp only [r2]; ring
  have hd4_eq : δ₀ ^ 4 - q4 = (q2 ^ 2 - q4) + 2 * q2 * r2 + r2 ^ 2 := by dsimp only [r2]; ring
  have hd5_eq : δ₀ ^ 5 - q5 = (δ₀ * q4 - q5) + δ₀ * (δ₀ ^ 4 - q4) := by ring
  have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; nlinarith only [hr2.1, hv12_nn]
  have hr2_le1 : r2 ≤ 1 / 1000 := by dsimp only [r2]; linarith only [hr2.2, hv12_le]
  have hd3_b : -(1 / 20 : ℝ) * v ^ 12 ≤ δ₀ ^ 3 - q3 ∧ δ₀ ^ 3 - q3 ≤ (1 / 20 : ℝ) * v ^ 12 := by
    rw [hd3_eq]
    have hmul : 0 ≤ δ₀ * r2 ∧ δ₀ * r2 ≤ (1 / 1000 : ℝ) * v ^ 12 := by
      constructor
      · exact mul_nonneg hδ_b.1 hr2_nn
      · have h1 := mul_le_mul hδ_b.2 hr2.2 hr2_nn (by norm_num)
        nlinarith only [h1, hv12_nn]
    exact ⟨by linarith only [hr3.1, hmul.1, hv12_nn], by linarith only [hr3.2, hmul.2, hv12_nn]⟩
  have hd4_b : -(1 / 50 : ℝ) * v ^ 12 ≤ δ₀ ^ 4 - q4 ∧ δ₀ ^ 4 - q4 ≤ (1 / 50 : ℝ) * v ^ 12 := by
    rw [hd4_eq]
    have hq2r2 : 0 ≤ 2 * q2 * r2 ∧ 2 * q2 * r2 ≤ (1 / 1000 : ℝ) * v ^ 12 := by
      constructor
      · exact mul_nonneg (mul_nonneg (by norm_num) hq2_b.1) hr2_nn
      · have h1 := mul_le_mul hq2_b.2 hr2.2 hr2_nn (by norm_num)
        nlinarith only [h1, hv12_nn]
    have hr2sq : 0 ≤ r2 ^ 2 ∧ r2 ^ 2 ≤ (1 / 1000 : ℝ) * v ^ 12 := by
      constructor
      · exact sq_nonneg r2
      · have h1 : r2 * r2 ≤ (1 / 1000 : ℝ) * ((1 / 6 : ℝ) * v ^ 12) :=
          mul_le_mul hr2_le1 hr2.2 hr2_nn (by norm_num)
        have hsq : r2 ^ 2 = r2 * r2 := sq r2
        nlinarith only [h1, hsq, hv12_nn]
    exact ⟨by linarith only [hr4.1, hq2r2.1, hr2sq.1, hv12_nn],
      by linarith only [hr4.2, hq2r2.2, hr2sq.2, hv12_nn]⟩
  have hd5_b : -(1 / 50 : ℝ) * v ^ 12 ≤ δ₀ ^ 5 - q5 ∧ δ₀ ^ 5 - q5 ≤ (1 / 50 : ℝ) * v ^ 12 := by
    rw [hd5_eq]
    have hmul1 : -(1 / 1000 : ℝ) * v ^ 12 ≤ δ₀ * (δ₀ ^ 4 - q4) := by
      have h1 : -((1 / 50 : ℝ) * v ^ 12) ≤ δ₀ ^ 4 - q4 := by linarith only [hd4_b.1]
      have h2 := mul_le_mul_of_nonneg_left h1 hδ_b.1
      have h3 : δ₀ * ((1 / 50 : ℝ) * v ^ 12) ≤ (1 / 1000 : ℝ) * ((1 / 50 : ℝ) * v ^ 12) :=
        mul_le_mul_of_nonneg_right hδ_b.2 (by linarith only [hv12_nn])
      linarith only [h2, h3, hv12_nn]
    have hmul2 : δ₀ * (δ₀ ^ 4 - q4) ≤ (1 / 1000 : ℝ) * v ^ 12 := by
      have h2 := mul_le_mul_of_nonneg_left hd4_b.2 hδ_b.1
      have h3 : δ₀ * ((1 / 50 : ℝ) * v ^ 12) ≤ (1 / 1000 : ℝ) * ((1 / 50 : ℝ) * v ^ 12) :=
        mul_le_mul_of_nonneg_right hδ_b.2 (by linarith only [hv12_nn])
      linarith only [h2, h3, hv12_nn]
    exact ⟨by linarith only [hr5.1, hmul1, hv12_nn], by linarith only [hr5.2, hmul2, hv12_nn]⟩
  exact ⟨by linarith only [hr2.1, hd3_b.1, hd4_b.1, hd5_b.1, hv12_nn],
    by linarith only [hr2.2, hd3_b.2, hd4_b.2, hd5_b.2, hv12_nn]⟩

private lemma undecic_poly_bounds {u : ℝ} (hu_big : 1000 ≤ u) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) -
      2537 / (18432 * u ^ 8) + 6585 / (22528 * u ^ 10)
    let M : ℝ := u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7) + 3785689925 / (14714929152 * u ^ 9)
    M ≤ u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) ∧
    u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) ≤ M + 1 / (10 * u ^ 11) := by
  intro δ₀ M
  have hu_pos : 0 < u := by linarith
  set v : ℝ := u⁻¹
  have hv_pos : 0 < v := inv_pos.mpr hu_pos
  have hv_le : v ≤ 1 / 1000 := by
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hu_big
  have hvu : u * v = 1 := mul_inv_cancel₀ hu_pos.ne'
  have hdivc (a b : ℝ) (m : ℕ) : a / (b * u ^ m) = (a / b) * v ^ m := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  have hdiv1 (a b : ℝ) : a / (b * u) = (a / b) * v := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hδv : δ₀ = (5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 -
      (2537 / 18432 : ℝ) * v ^ 8 + (6585 / 22528 : ℝ) * v ^ 10 := by
    dsimp only [δ₀]; rw [hdivc, hdivc, hdivc, hdivc, hdivc]
  obtain ⟨hr2, hr3, hr4, hr5, hδ_b, hq2_b⟩ := undecic_rem_bounds hv_pos hv_le
  set q2 : ℝ := (25 / 576 : ℝ) * v ^ 4 - (95 / 2304 : ℝ) * v ^ 6 +
    (37781 / 774144 : ℝ) * v ^ 8 - (117485 / 1548288 : ℝ) * v ^ 10
  set q3 : ℝ := (125 / 13824 : ℝ) * v ^ 6 - (475 / 36864 : ℝ) * v ^ 8 +
    (113405 / 6193152 : ℝ) * v ^ 10
  set q4 : ℝ := (625 / 331776 : ℝ) * v ^ 8 - (2375 / 663552 : ℝ) * v ^ 10
  set q5 : ℝ := (3125 / 7962624 : ℝ) * v ^ 10
  rw [← hδv] at hr2 hr3 hr5 hδ_b
  obtain ⟨hcomb_lo, hcomb_hi⟩ := undecic_rem_combine hv_pos hv_le hr2 hr3 hr4 hr5 hδ_b hq2_b
  set Pmain : ℝ := 1 + (5 / 24 : ℝ) * v ^ 2 - (89 / 1152 : ℝ) * v ^ 4 + (43265 / 580608 : ℝ) * v ^ 6 -
    (6427097 / 55738368 : ℝ) * v ^ 8 + (3785689925 / 14714929152 : ℝ) * v ^ 10
  have hmain_eq : 1 + δ₀ + q2 / 2 + q3 / 6 + q4 / 24 + q5 / 120 = Pmain := by
    dsimp only [q2, q3, q4, q5, Pmain]; rw [hδv]; ring
  have hR_eq : (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) - Pmain =
      (δ₀ ^ 2 - q2) / 2 + (δ₀ ^ 3 - q3) / 6 + (δ₀ ^ 4 - q4) / 24 + (δ₀ ^ 5 - q5) / 120 := by
    rw [← hmain_eq]; ring
  have hR_lo : 0 ≤ (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) - Pmain := by
    rw [hR_eq]; exact hcomb_lo
  have hR_hi : (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) - Pmain ≤ (1 / 10 : ℝ) * v ^ 12 := by
    rw [hR_eq]; exact hcomb_hi
  have huM : u * Pmain = M := by
    dsimp only [Pmain, M]
    rw [hdiv1, hdivc, hdivc, hdivc, hdivc]
    linear_combination
      ((5 / 24 : ℝ) * v - (89 / 1152 : ℝ) * v ^ 3 + (43265 / 580608 : ℝ) * v ^ 5 -
        (6427097 / 55738368 : ℝ) * v ^ 7 + (3785689925 / 14714929152 : ℝ) * v ^ 9) * hvu
  have huv12 : u * ((1 / 10 : ℝ) * v ^ 12) = 1 / (10 * u ^ 11) := by
    rw [hdivc]
    linear_combination ((1 / 10 : ℝ) * v ^ 11) * hvu
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hR_lo hu_pos.le
    rw [mul_sub, huM] at h1
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_left hR_hi hu_pos.le
    rw [mul_sub, huM, huv12] at h1
    linarith only [h1]

private lemma undecic_exp_combine {n u t δ δ₀ M : ℝ}
    (hn_pos : 0 < n) (hu_pos : 0 < u) (hu_ge : n ≤ u) (hu_lt : u < 1001 / 1000 * n)
    (hδ_pos : 0 ≤ δ) (hδ0_nn : 0 ≤ δ₀) (hδ_le_q : δ ≤ 1 / (4 * n ^ 2))
    (hδ_le_small : δ ≤ 1 / 1000000) (hδ0_le_small : δ₀ ≤ 1 / 1000000)
    (hδ_lo : δ₀ - 57 / (64 * n ^ 12) ≤ δ) (hδ_hi : δ ≤ δ₀ + 1 / (64 * n ^ 12))
    (hexp_lo : 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 ≤ Real.exp δ)
    (hexp_hi : Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 + δ ^ 6)
    (hM_lo : M ≤ u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120))
    (hM_hi : u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) ≤ M + 1 / (10 * u ^ 11))
    (ht_eq : t = u * Real.exp δ) :
    |t - M| < 1 / n ^ 11 := by
  have hdiff_abs : |δ - δ₀| ≤ 1 / n ^ 12 := by
    rw [abs_le]
    have hpos12 : (0 : ℝ) < 1 / n ^ 12 := by positivity
    have h1 : 57 / (64 * n ^ 12) = (57 / 64 : ℝ) * (1 / n ^ 12) := by ring
    have h2 : 1 / (64 * n ^ 12) = (1 / 64 : ℝ) * (1 / n ^ 12) := by ring
    constructor <;> nlinarith only [hδ_lo, hδ_hi, hpos12, h1, h2]
  have hsum_le : δ + δ₀ ≤ 1 / 500000 := by linarith only [hδ_le_small, hδ0_le_small]
  have h2_diff : |δ ^ 2 / 2 - δ₀ ^ 2 / 2| ≤ 1 / (1000 * n ^ 12) := by
    have hfac : δ ^ 2 / 2 - δ₀ ^ 2 / 2 = (δ - δ₀) * ((δ + δ₀) / 2) := by ring
    have hnn : 0 ≤ (δ + δ₀) / 2 := by linarith only [hδ_pos, hδ0_nn]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul := mul_le_mul hdiff_abs (show (δ + δ₀) / 2 ≤ 1 / 1000 by linarith only [hsum_le])
      hnn (by positivity)
    linarith only [hmul, show (1 / n ^ 12) * (1 / 1000) = 1 / (1000 * n ^ 12) by ring]
  have h3_diff : |δ ^ 3 / 6 - δ₀ ^ 3 / 6| ≤ 1 / (1000 * n ^ 12) := by
    have hfac : δ ^ 3 / 6 - δ₀ ^ 3 / 6 = (δ - δ₀) * ((δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) := by ring
    have hnn : 0 ≤ (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 := by nlinarith only [hδ_pos, hδ0_nn]
    have hle : (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 ≤ 1 / 1000 := by
      nlinarith only [hδ_pos, hδ0_nn, hδ_le_small, hδ0_le_small]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul := mul_le_mul hdiff_abs hle hnn (by positivity)
    linarith only [hmul, show (1 / n ^ 12) * (1 / 1000) = 1 / (1000 * n ^ 12) by ring]
  have h4_diff : |δ ^ 4 / 24 - δ₀ ^ 4 / 24| ≤ 1 / (1000 * n ^ 12) := by
    have hfac : δ ^ 4 / 24 - δ₀ ^ 4 / 24 = (δ - δ₀) * ((δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24) := by ring
    have hsq_nn : 0 ≤ δ ^ 2 + δ₀ ^ 2 := by nlinarith only [sq_nonneg δ, sq_nonneg δ₀]
    have hnn : 0 ≤ (δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24 :=
      div_nonneg (mul_nonneg (by linarith only [hδ_pos, hδ0_nn]) hsq_nn) (by norm_num)
    have hle : (δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24 ≤ 1 / 1000 := by
      have hsq : δ ^ 2 + δ₀ ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ0_nn, hδ_le_small, hδ0_le_small]
      have hmul := mul_le_mul hsum_le hsq hsq_nn (by norm_num)
      linarith only [hmul]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul := mul_le_mul hdiff_abs hle hnn (by positivity)
    linarith only [hmul, show (1 / n ^ 12) * (1 / 1000) = 1 / (1000 * n ^ 12) by ring]
  have h5_diff : |δ ^ 5 / 120 - δ₀ ^ 5 / 120| ≤ 1 / (1000 * n ^ 12) := by
    have hfac : δ ^ 5 / 120 - δ₀ ^ 5 / 120 =
        (δ - δ₀) * ((δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4) / 120) := by ring
    have hnn : 0 ≤ (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4) / 120 := by
      have h1 : 0 ≤ δ ^ 4 := pow_nonneg hδ_pos 4
      have h2 : 0 ≤ δ ^ 3 * δ₀ := mul_nonneg (pow_nonneg hδ_pos 3) hδ0_nn
      have h3 : 0 ≤ δ ^ 2 * δ₀ ^ 2 := mul_nonneg (sq_nonneg δ) (sq_nonneg δ₀)
      have h4 : 0 ≤ δ * δ₀ ^ 3 := mul_nonneg hδ_pos (pow_nonneg hδ0_nn 3)
      have h5 : 0 ≤ δ₀ ^ 4 := pow_nonneg hδ0_nn 4
      linarith only [h1, h2, h3, h4, h5]
    have hle : (δ ^ 4 + δ ^ 3 * δ₀ + δ ^ 2 * δ₀ ^ 2 + δ * δ₀ ^ 3 + δ₀ ^ 4) / 120 ≤ 1 / 1000 := by
      have hd2 : δ ^ 2 ≤ 1 / 1000 := by nlinarith only [hδ_pos, hδ_le_small]
      have h02 : δ₀ ^ 2 ≤ 1 / 1000 := by nlinarith only [hδ0_nn, hδ0_le_small]
      have hdd : δ * δ₀ ≤ 1 / 1000 := by nlinarith only [hδ_pos, hδ0_nn, hδ_le_small, hδ0_le_small]
      have h1 : δ ^ 4 ≤ 1 / 1000 := by
        have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
        nlinarith only [hd2, this, sq_nonneg δ]
      have h2 : δ ^ 3 * δ₀ ≤ 1 / 1000 := by
        have : δ ^ 3 * δ₀ = δ ^ 2 * (δ * δ₀) := by ring
        nlinarith only [hd2, hdd, this, sq_nonneg δ, mul_nonneg hδ_pos hδ0_nn]
      have h3 : δ ^ 2 * δ₀ ^ 2 ≤ 1 / 1000 := by nlinarith only [hd2, h02, sq_nonneg δ, sq_nonneg δ₀]
      have h4 : δ * δ₀ ^ 3 ≤ 1 / 1000 := by
        have : δ * δ₀ ^ 3 = (δ * δ₀) * δ₀ ^ 2 := by ring
        nlinarith only [hdd, h02, this, sq_nonneg δ₀, mul_nonneg hδ_pos hδ0_nn]
      have h5 : δ₀ ^ 4 ≤ 1 / 1000 := by
        have : δ₀ ^ 4 = δ₀ ^ 2 * δ₀ ^ 2 := by ring
        nlinarith only [h02, this, sq_nonneg δ₀]
      linarith only [h1, h2, h3, h4, h5]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul := mul_le_mul hdiff_abs hle hnn (by positivity)
    linarith only [hmul, show (1 / n ^ 12) * (1 / 1000) = 1 / (1000 * n ^ 12) by ring]
  have h6_le : δ ^ 6 ≤ 1 / (4096 * n ^ 12) := by
    have h := pow_le_pow_left₀ hδ_pos hδ_le_q 6
    have heq : (1 / (4 * n ^ 2)) ^ 6 = 1 / (4096 * n ^ 12) := by ring
    linarith only [h, heq]
  obtain ⟨h2_lo, h2_hi⟩ := abs_le.mp h2_diff
  obtain ⟨h3_lo, h3_hi⟩ := abs_le.mp h3_diff
  obtain ⟨h4_lo, h4_hi⟩ := abs_le.mp h4_diff
  obtain ⟨h5_lo, h5_hi⟩ := abs_le.mp h5_diff
  set Δ : ℝ := (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) +
    (δ ^ 4 / 24 - δ₀ ^ 4 / 24) + (δ ^ 5 / 120 - δ₀ ^ 5 / 120)
  have hΔ_lo : -(9 / (10 * n ^ 12)) ≤ Δ := by
    have hinv : (0 : ℝ) < 1 / n ^ 12 := by positivity
    have hcomb : 57 / (64 * n ^ 12) + 4 * (1 / (1000 * n ^ 12)) ≤ 9 / (10 * n ^ 12) := by
      have hl : 57 / (64 * n ^ 12) + 4 * (1 / (1000 * n ^ 12)) =
          (57 / 64 + 4 / 1000 : ℝ) * (1 / n ^ 12) := by ring
      have hr : 9 / (10 * n ^ 12) = (9 / 10 : ℝ) * (1 / n ^ 12) := by ring
      rw [hl, hr]; nlinarith only [hinv]
    dsimp only [Δ]; linarith only [hδ_lo, h2_lo, h3_lo, h4_lo, h5_lo, hcomb]
  have hΔ_hi : Δ + δ ^ 6 ≤ 1 / (40 * n ^ 12) := by
    have hinv : (0 : ℝ) < 1 / n ^ 12 := by positivity
    have hcomb : 1 / (64 * n ^ 12) + 4 * (1 / (1000 * n ^ 12)) + 1 / (4096 * n ^ 12) ≤
        1 / (40 * n ^ 12) := by
      have hl : 1 / (64 * n ^ 12) + 4 * (1 / (1000 * n ^ 12)) + 1 / (4096 * n ^ 12) =
          (1 / 64 + 4 / 1000 + 1 / 4096 : ℝ) * (1 / n ^ 12) := by ring
      have hr : 1 / (40 * n ^ 12) = (1 / 40 : ℝ) * (1 / n ^ 12) := by ring
      rw [hl, hr]; nlinarith only [hinv]
    dsimp only [Δ]; linarith only [hδ_hi, h2_hi, h3_hi, h4_hi, h5_hi, h6_le, hcomb]
  have hu_lo : -(1 / n ^ 11) < u * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_lo hu_pos.le
    have h2 : u * (9 / (10 * n ^ 12)) < 1 / n ^ 11 := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 9 / (10 * n ^ 12) by positivity)
      have heq : (1001 / 1000 : ℝ) * n * (9 / (10 * n ^ 12)) =
          (9009 / 10000 : ℝ) * (1 / n ^ 11) := by
        field_simp [hn_pos.ne']; ring
      have hinv : (0 : ℝ) < 1 / n ^ 11 := by positivity
      linarith only [hmul, heq, hinv]
    linarith only [h1, h2]
  have hu_hi : u * (Δ + δ ^ 6) < 1 / (20 * n ^ 11) := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_hi hu_pos.le
    have h2 : u * (1 / (40 * n ^ 12)) < 1 / (20 * n ^ 11) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 1 / (40 * n ^ 12) by positivity)
      have heq : (1001 / 1000 : ℝ) * n * (1 / (40 * n ^ 12)) =
          (1001 / 40000 : ℝ) * (1 / n ^ 11) := by
        field_simp [hn_pos.ne']; ring
      have hinv : (0 : ℝ) < 1 / n ^ 11 := by positivity
      have hr : 1 / (20 * n ^ 11) = (2000 / 40000 : ℝ) * (1 / n ^ 11) := by ring
      linarith only [hmul, heq, hr, hinv]
    linarith only [h1, h2]
  have hu11 : 1 / (10 * u ^ 11) ≤ 1 / (10 * n ^ 11) := by gcongr
  rw [abs_lt]
  constructor
  · have h1 : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) + u * Δ := by
      dsimp only [Δ]; ring
    linarith only [h1, hsplit, hM_lo, hu_lo]
  · have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 + δ ^ 6) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 / 120 + δ ^ 6) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24 + δ₀ ^ 5 / 120) + u * (Δ + δ ^ 6) := by
      dsimp only [Δ]; ring
    have hsum : 1 / (10 * n ^ 11) + 1 / (20 * n ^ 11) < 1 / n ^ 11 := by
      have hinv : (0 : ℝ) < 1 / n ^ 11 := by positivity
      have hl : 1 / (10 * n ^ 11) + 1 / (20 * n ^ 11) = (3 / 20 : ℝ) * (1 / n ^ 11) := by ring
      linarith only [hinv, hl]
    linarith only [h1, hsplit, hM_hi, hu11, hu_hi, hsum]

/-- Undecic-precision phase pinning above 2^2048. -/
theorem phase_undecic_pin {k n : ℕ}
    (hn2048 : 2 ^ 2048 ≤ n)
    (hprox : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / ((n : ℝ) ^ (9 * n / 20))) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let u : ℝ := (n : ℝ) + 1 / 2
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7) + 3785689925 / (14714929152 * u ^ 9))| < 1 / (n : ℝ) ^ 11 := by
  let d : ℝ → ℝ := fun x => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let t : ℝ := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let u : ℝ := (n : ℝ) + 1 / 2
  have hn_big_nat : 1000 ≤ n := by
    calc 1000 ≤ 2 ^ 10 := by decide
      _ ≤ 2 ^ 2048 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ n := hn2048
  have hn_1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_1000 : (1000 : ℝ) ≤ u := by linarith
  have hu_lt : u < (1001 / 1000 : ℝ) * (n : ℝ) := by dsimp only [u]; linarith
  have h64n12 : 64 * (n : ℝ) ^ 12 ≤ (n : ℝ) ^ (9 * n / 20) := by
    have hexp : 13 ≤ 9 * n / 20 := by omega
    have hpow : (n : ℝ) ^ 13 ≤ (n : ℝ) ^ (9 * n / 20) := pow_le_pow_right₀ (by linarith) hexp
    have h13 : (n : ℝ) ^ 13 = (n : ℝ) * (n : ℝ) ^ 12 := by ring
    have h64 : 64 * (n : ℝ) ^ 12 ≤ (n : ℝ) * (n : ℝ) ^ 12 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [h64, h13, hpow]
  have hdist : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / (64 * (n : ℝ) ^ 12) :=
    hprox.trans (one_div_le_one_div_of_le (by positivity) h64n12)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_twelfth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) -
    2537 / (18432 * u ^ 8) + 6585 / (22528 * u ^ 10)
  let δ : ℝ := (k : ℝ) * (Real.pi / 2) - c - Real.log u
  have hδ_lo : δ₀ - 57 / (64 * (n : ℝ) ^ 12) ≤ δ := by
    dsimp only [δ, δ₀, u]
    have hcomb : 7 / (8 * (n : ℝ) ^ 12) + 1 / (64 * (n : ℝ) ^ 12) = 57 / (64 * (n : ℝ) ^ 12) := by ring
    linarith only [hT_lo, hd_hi, hcomb]
  have hδ_hi : δ ≤ δ₀ + 1 / (64 * (n : ℝ) ^ 12) := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_hi, hd_lo]
  have hu2_big : (1000000 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_1000]
  have hn2_big : (1000000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_1000]
  have hn10_big : (1000 : ℝ) ≤ (n : ℝ) ^ 10 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_1000]
    calc (1000 : ℝ) ≤ (n : ℝ) ^ 1 := by rw [pow_one]; exact hn_1000
      _ ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ h1 (by decide)
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    have h10nn : (0 : ℝ) ≤ 6585 / (22528 * u ^ 10) := by positivity
    have hsub8 : 2537 / (18432 * u ^ 8) ≤ 755 / (8064 * u ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : u ^ 8 = u ^ 6 * u ^ 2 := by ring
      nlinarith only [hu2_big, h8, pow_pos hu_pos 6]
    have h1 : 1 / (5 * u ^ 2) ≤ 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have he : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [he]
      have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_big]
      linarith only [h2]
    linarith only [h1, hsub8, h10nn]
  have hδ0_le_u : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have hsub10 : 6585 / (22528 * u ^ 10) ≤ 2537 / (18432 * u ^ 8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : u ^ 10 = u ^ 8 * u ^ 2 := by ring
      nlinarith only [hu2_big, h10, pow_pos hu_pos 8]
    have hsub6 : 755 / (8064 * u ^ 6) ≤ 19 / (192 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith only [hu2_big, h6, pow_pos hu_pos 4]
    linarith only [hsub6, hsub10]
  have hδ0_le : δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 5 / (24 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hn2_big]
    linarith only [hδ0_le_u, h1, h2]
  have hδ0_nn : 0 ≤ δ₀ := le_trans (by positivity) hδ0_pos
  have hδ_pos : 0 ≤ δ := by
    have h1 : 57 / (64 * (n : ℝ) ^ 12) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos, hn_pos]
      have h12 : (n : ℝ) ^ 12 = (n : ℝ) ^ 2 * (n : ℝ) ^ 10 := by ring
      nlinarith only [hu2, hn10_big, h12, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 1 / (64 * (n : ℝ) ^ 12) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 : (n : ℝ) ^ 12 = (n : ℝ) ^ 2 * (n : ℝ) ^ 10 := by ring
      nlinarith only [hn10_big, h12, sq_nonneg (n : ℝ)]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, hδ0_le_u, h1, h2, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have hδ_le_small : δ ≤ 1 / 1000000 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have hδ0_le_small : δ₀ ≤ 1 / 1000000 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
    linarith only [hδ0_le, h1]
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_sextic_bounds hδ_pos hδ_le_half
  obtain ⟨hM_lo, hM_hi⟩ := undecic_poly_bounds hu_1000
  have ht_eq : t = u * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * (Real.pi / 2) - c), Real.exp_log hu_pos,
      mul_div_cancel₀ _ hu_pos.ne']
  exact undecic_exp_combine hn_pos hu_pos hu_ge hu_lt hδ_pos hδ0_nn hδ_le_q
    hδ_le_small hδ0_le_small hδ_lo hδ_hi hexp_lo hexp_hi hM_lo hM_hi ht_eq

-- Section 4: Sharp phase-constant bound and 2^2176 / 2^2304 thresholds

private lemma arctan_half_lt : Real.arctan (1 / 2) ≤ 465 / 1000 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  apply sub_nonneg.mp
  have hpoly : 0 ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 3 + (1 / 2 : ℝ) ^ 5 / 5 - Real.arctan (1 / 2) := by
    refine nonneg_on_half
      (f := fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x)
      (g := fun x => x ^ 6 / (1 + x ^ 2)) (by norm_num) (fun x _ => ?_) (fun x _ => by positivity) h0 h1
    have h1s : 1 + x ^ 2 ≠ 0 := by positivity
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 3 + z ^ 5 / 5) (1 - x ^ 2 + x ^ 4) x :=
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv (by ring)
    refine (hp.sub (Real.hasDerivAt_arctan x)).congr_deriv ?_
    field_simp [h1s]; ring
  linarith only [hpoly]

private lemma phaseConst_lt_sharp :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    c < (0.35 : ℝ) := by
  obtain ⟨_, hhi⟩ := ArctanR2H2Phase.phaseConst_midpoint_bounds 2 (by decide)
  dsimp only at hhi ⊢
  have ha2 : angleSum 2 = Real.pi / 4 + Real.arctan (1 / 2) := by
    unfold angleSum
    rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by decide)]
    norm_num [Real.arctan_one]
  have hlog52 : (0.903 : ℝ) ≤ Real.log ((2 : ℝ) + 1 / 2) := by
    have hsplit : (2 : ℝ) + 1 / 2 = 2 * (5 / 4 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
    have hlog2 := Real.log_two_gt_d9
    have h54 : (0.21 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h109 : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
        have h' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)
        have hi : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
          rw [show (10 / 9 : ℝ) = (9 / 10 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
        linarith
      have h98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8 : ℝ) := by
        have h' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
        have hi : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8 : ℝ) := by
          rw [show (9 / 8 : ℝ) = (8 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
        linarith
      have hprod : (5 / 4 : ℝ) = (10 / 9 : ℝ) * (9 / 8 : ℝ) := by norm_num
      rw [hprod, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith only [hlog2, h54]
  have hpi := Real.pi_lt_d4
  have hat := arctan_half_lt
  linarith only [hhi, ha2, hlog52, hpi, hat]

/-- Beyond k = 961, the floor of exp(k * pi / 2 - c) exceeds 2^2176. -/
theorem n_ge_two_pow_2176 {k : ℕ} (hk : 961 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 2176 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (961 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d6
  have hc : c < (0.35 : ℝ) := phaseConst_lt_sharp
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 2176 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 2176 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 2176 = Real.exp (2176 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 2176 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 2176 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

/-- Beyond k = 1017, the floor of exp(k * pi / 2 - c) exceeds 2^2304. -/
theorem n_ge_two_pow_2304 {k : ℕ} (hk : 1017 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 2304 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (1017 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d6
  have hc : c < (0.35 : ℝ) := phaseConst_lt_sharp
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 2304 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 2304 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 2304 = Real.exp (2304 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 2304 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 2304 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

end ArctanR2H2Tail2304

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 904 <= k <= 960 (covering 2^2048 <= n < 2^2176). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 904 ≤ k → k ≤ 960 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    let u : ℝ := (n : ℝ) + 1 / 2
    2 ^ 2048 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7))| < 1 / (n : ℝ) ^ 9 →
    False

/-- Finite exclusion of all half-periods 961 <= k <= 1016 (covering 2^2176 <= n < 2^2304). -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 961 ≤ k → k ≤ 1016 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    let u : ℝ := (n : ℝ) + 1 / 2
    2 ^ 2176 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7))| < 1 / (n : ℝ) ^ 9 →
    False

/-- Sharpened tail above 2^2304 (k >= 1017), carrying undecic-precision phase pinning (O(1 / n^11)),
kernel identification and coprimality of the large-prime radical Q, exact above-n prime root-count
dichotomy and squarefreeness of A n above n, super-dense large-prime cardinality sandwich
(2*n/5 <= card <= n), exact reciprocal phase approximation and sign law, and all prior invariants. -/
def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 1017 ≤ k →
  let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let n := ⌊t⌋₊
  let u : ℝ := (n : ℝ) + 1 / 2
  2 ^ 2304 ≤ n → Odd ((n : ℤ) - (k : ℤ)) →
  |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
    6427097 / (55738368 * u ^ 7) + 3785689925 / (14714929152 * u ^ 9))| < 1 / (n : ℝ) ^ 11 →
  (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
  (A n).natAbs.factorization 2 = (n + 1) / 4 →
  (∀ p : ℕ, p.Prime → p % 4 = 1 → n.factorial.factorization p ≤ (A n).natAbs.factorization p) →
  n ^ (9 * n / 20) ≤ (A n).natAbs ∧ (A n).natAbs ≤ n ^ (3 * n / 5) →
  ∀ m : ℤ, n ^ (9 * n / 20) ≤ m.natAbs ∧ m.natAbs ≤ n ^ (3 * n / 5) →
  let M := 1 + m.natAbs ^ 2
  let K := (kernel n).primeFactors.filter (n < ·)
  let S := ∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)
  let Q := ∏ p ∈ K, p
  M.primeFactors.filter (n < ·) = K → Nat.Coprime (A n).natAbs Q →
  (∀ p : ℕ, p.Prime → n < p → (A n).natAbs.factorization p ≤ 1 ∧
    (p ∣ (A n).natAbs ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 2) ∧
    (p ∣ M ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 1)) →
  (∀ p ∈ K, p ≤ n ^ 2 + 1) → 2 * n / 5 ≤ K.card ∧ K.card ≤ n →
  M = S * Q → S ≤ 2 ^ (49 * n / 4) → n ^ (17 * n / 20) ≤ Q ∧ n ^ (n / 5) * m.natAbs < Q →
  (∀ m' : ℤ, 2 * m'.natAbs < Q →
    (∀ p ∈ K, ∀ j ∈ Icc 1 n, p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m' - (j : ℤ)) → m' = m) →
  |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤ 1 / (3 * (n : ℝ) ^ (4 * n / 3)) →
  (0 < m ↔ (k : ℝ) * (Real.pi / 2) < angleSum n) →
  angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
  (∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ)) →
  B n ≠ A n * m

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 k hk904
  dsimp only
  intro hn2048 hodd hnonic hinert hval2A _hsmooth hsplit hA_sand m hm_sand
    hfac hsp hrad hcrt hang_eq hprox _hker _hval2m hsqf _hdich hlarge hm
  by_cases hle1 : k ≤ 960
  · exact h1 k hk904 hle1 hn2048 hodd hnonic
  · by_cases hle2 : k ≤ 1016
    · have hk961 : 961 ≤ k := by omega
      have hn2176 := ArctanR2H2Tail2304.n_ge_two_pow_2176 hk961
      exact h2 k hk961 hle2 hn2176 hodd hnonic
    · have hk1017 : 1017 ≤ k := by omega
      have hn2304 := ArctanR2H2Tail2304.n_ge_two_pow_2304 hk1017
      have hundecic := ArctanR2H2Tail2304.phase_undecic_pin hn2048 hprox
      obtain ⟨hset, hcop⟩ := ArctanR2H2Tail2304.largeRad_eq_kernel_and_coprime hm hsqf
      obtain ⟨_huniq, hple, hcard_lo, hcard_hi⟩ :=
        ArctanR2H2Tail2304.large_prime_card_sandwich hn2048 hm hsqf hrad.1
      obtain ⟨_hm_ne, _happ1, happ2, hsign⟩ :=
        ArctanR2H2Tail2304.angle_reciprocal_approx_and_sign hn2048 hm_sand.1 hang_eq
      rw [hset] at hfac hrad hcrt
      exact h3 k hk1017 hn2304 hodd hundecic hinert hval2A hsplit hA_sand m hm_sand
        hset hcop (fun _ hp hgt => ArctanR2H2Tail2304.above_n_prime_dichotomy hm hsqf hp hgt)
        hple ⟨hcard_lo, hcard_hi⟩ hfac hsp hrad hcrt
        happ2 hsign hang_eq hlarge hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
