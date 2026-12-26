import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Orthogonality of Dirichlet characters (Mathlib DirichletCharacter.sum_char_inv_mul_char_eq)
-- plus the bound q log x for the prime powers that divide q.

open Filter Real

namespace OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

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

/-- The terms that the principal character omits weigh at most `q log x`. -/
lemma sum_not_coprime_le (q x : ℕ) (hq : 0 < q) :
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n ≤ (q : ℝ) * log (x : ℝ) := by
  have hlog : 0 ≤ log (x : ℝ) := Real.log_natCast_nonneg x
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
    _ ≤ (q : ℝ) * log (x : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have : q.primeFactors.card ≤ q := by
          calc q.primeFactors.card ≤ q.divisors.card :=
                Finset.card_le_card fun p hp =>
                  Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hq.ne'⟩
            _ ≤ q := Nat.card_divisors_le_self q
        exact_mod_cast this

end OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q hq a ha x
  have : NeZero q := ⟨hq.ne'⟩
  set L : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n with hL
  set u : ZMod q := (a : ZMod q) with hu
  have hunit : IsUnit u := (ZMod.isUnit_iff_coprime a q).mpr ha
  set ψχ : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * ((L n : ℝ) : ℂ) with hψχ
  set T : ℝ := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), L n with hT
  set P : ℝ := ∑ n ∈ Finset.Icc 1 x, L n with hP
  set P0 : ℝ := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q), L n with hP0
  set A : ℝ := ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1), ‖ψχ χ‖
    with hA
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  -- orthogonality
  have horth : ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * ψχ χ = ((q.totient : ℝ) * T : ℝ) := by
    simp only [hψχ, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ n ∈ Finset.Icc 1 x, ∑ χ : DirichletCharacter ℂ q,
        χ u⁻¹ * (χ (n : ZMod q) * ((L n : ℝ) : ℂ)) =
        if n % q = a % q then (q.totient : ℂ) * ((L n : ℝ) : ℂ) else 0 := by
      intro n _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
      have hiff : u = (n : ZMod q) ↔ n % q = a % q := by
        rw [hu, ZMod.natCast_eq_natCast_iff']
        exact eq_comm
      by_cases h : n % q = a % q
      · simp [hiff.mpr h, h]
      · simp [mt hiff.mp h, h]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, hT]
    push_cast
    rw [Finset.mul_sum]
  -- the principal character
  have hprin : ψχ 1 = ((P0 : ℝ) : ℂ) := by
    simp only [hψχ, hP0]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : Nat.Coprime n q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h), one_mul, if_pos h]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h), zero_mul, if_neg h]
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * ψχ χ =
      ψχ 1 + ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ u⁻¹ * ψχ χ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ q => χ ≠ 1)]
    have h1 : (Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ χ ≠ 1) = {1} := by
      ext χ
      simp
    have hinv : IsUnit u⁻¹ := by
      obtain ⟨v, hv⟩ := hunit
      rw [← hv, ZMod.inv_coe_unit]
      exact (v⁻¹).isUnit
    rw [h1, Finset.sum_singleton, MulChar.one_apply hinv, one_mul, add_comm]
  have hnorm : ‖((q.totient : ℝ) * T - P0 : ℝ)‖ ≤ A := by
    have h1 : (((q.totient : ℝ) * T - P0 : ℝ) : ℂ) =
        ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1), χ u⁻¹ * ψχ χ := by
      rw [Complex.ofReal_sub, ← horth, hsplit, hprin]
      ring
    rw [← Complex.norm_real, h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    have := DirichletCharacter.norm_le_one χ u⁻¹
    have h0 := norm_nonneg (ψχ χ)
    nlinarith
  have hP0P : P - P0 = ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q), L n := by
    rw [hP, hP0, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x)
      (fun n => Nat.Coprime n q)]
    ring
  have hdiff : |P - P0| ≤ (q : ℝ) * log (x : ℝ) := by
    have h0 : 0 ≤ P - P0 := by
      rw [hP0P]
      exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_of_nonneg h0, hP0P]
    exact OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2.sum_not_coprime_le q x hq
  have key : |T - P / (q.totient : ℝ)| = |(q.totient : ℝ) * T - P| / (q.totient : ℝ) := by
    rw [show T - P / (q.totient : ℝ) = ((q.totient : ℝ) * T - P) / (q.totient : ℝ) by
      field_simp, abs_div, abs_of_pos hφ]
  rw [Real.norm_eq_abs] at hnorm
  have fin : |(q.totient : ℝ) * T - P| ≤ A + (q : ℝ) * log (x : ℝ) := calc
    |(q.totient : ℝ) * T - P| = |((q.totient : ℝ) * T - P0) - (P - P0)| := by ring_nf
    _ ≤ |(q.totient : ℝ) * T - P0| + |P - P0| := abs_sub _ _
    _ ≤ A + (q : ℝ) * log (x : ℝ) := add_le_add hnorm hdiff
  rw [key]
  convert div_le_div_of_nonneg_right fin hφ.le using 3
  all_goals first
    | rfl
    | (rw [hA, hψχ, hL]; exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl))
