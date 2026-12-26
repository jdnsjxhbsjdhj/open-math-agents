import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- A character and its primitive character agree on n coprime to q (Mathlib
-- primitiveCharacter_apply_of_isCoprime); the other prime powers weigh at most omega(q) log x.

open Filter Real

namespace OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

/-- The prime powers of a fixed prime up to `x` have total weight at most `log x`. -/
lemma sum_prime_dvd_le (p x : ℕ) (hp : p.Prime) :
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
      ArithmeticFunction.vonMangoldt n ≤ log (x : ℝ) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hsub : (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      (p ^ Nat.log p x).divisors := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn1 := hmem.1
    have hpn := hmem.2.1
    have hne := hmem.2.2
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
    subst hpr
    have hle : p ^ k ≤ x := (Finset.mem_Icc.mp hn1).2
    have hkl : k ≤ Nat.log p x := Nat.le_log_of_pow_le hp.one_lt hle
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p hkl, pow_ne_zero _ hp.ne_zero⟩
  calc _ ≤ ∑ n ∈ (p ^ Nat.log p x).divisors, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = log ((p ^ Nat.log p x : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ log (x : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast pow_pos hp.pos _
        · exact_mod_cast Nat.pow_log_le_self p hx.ne'

/-- The terms with `gcd(n, q) > 1` weigh at most `ω(q) log x`. -/
lemma sum_not_coprime_le (q x : ℕ) (hq : 0 < q) :
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n ≤ (q.primeFactors.card : ℝ) * log (x : ℝ) := by
  set F := (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q) with hF
  set g : ℕ → ℕ → ℝ := fun p n =>
    if p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0 then ArithmeticFunction.vonMangoldt n else 0
    with hg
  have hg0 : ∀ p n, 0 ≤ g p n := fun p n => by
    simp only [hg]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_refl 0
  calc _ ≤ ∑ n ∈ F, ∑ p ∈ q.primeFactors, g p n := by
        refine Finset.sum_le_sum fun n hn => ?_
        by_cases h0 : ArithmeticFunction.vonMangoldt n = 0
        · rw [h0]
          exact Finset.sum_nonneg fun p _ => hg0 p n
        · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp (Finset.mem_filter.mp hn).2
          have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
          have h1 : g p n = ArithmeticFunction.vonMangoldt n := by
            simp only [hg]
            rw [if_pos ⟨hpn, h0⟩]
          rw [← h1]
          exact Finset.single_le_sum (fun p _ => hg0 p n) hpm
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ F, g p n := Finset.sum_comm
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ Finset.Icc 1 x, g p n :=
        Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hg0 p n)
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 x).filter
          (fun n => p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ q.primeFactors, log (x : ℝ) :=
        Finset.sum_le_sum fun p hp => sum_prime_dvd_le p x (Nat.prime_of_mem_primeFactors hp)
    _ = (q.primeFactors.card : ℝ) * log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- One term: the two characters agree on `n` coprime to `q`, and `χ n = 0` otherwise. -/
lemma term_le (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      if ¬ Nat.Coprime n q then ArithmeticFunction.vonMangoldt n else 0 := by
  have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h : Nat.Coprime n q
  · rw [if_neg (not_not.mpr h)]
    have hc : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have e := χ.primitiveCharacter_apply_of_isCoprime hc
    simp only [Int.cast_natCast] at e
    rw [e, sub_self, norm_zero]
  · rw [if_pos h]
    have h0 : χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
    rw [h0, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΛ]
    have h1 := DirichletCharacter.norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)
    nlinarith

end OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q hq χ x
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n _ => term_le q χ n) ?_
  rw [← Finset.sum_filter]
  exact sum_not_coprime_le q x hq
