import OMAReductions.R_Erdos312_erdos_312_R1_H1_R2
import Mathlib.NumberTheory.Chebyshev

namespace OMA.R_Erdos312_erdos_312_R1_H1_R2_H1_aux

open scoped BigOperators
open Finset Real

private lemma pow_div_dvd_factorial {n p : ℕ} (hp : p.Prime) : p ^ (n / p) ∣ n.factorial := by
  let s : Finset ℕ := (Icc 1 (n / p)).image (fun k => p * k)
  have hsub : s ⊆ Icc 1 n := by
    intro x hx
    rcases mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [mem_Icc] at hk ⊢
    constructor
    · exact Nat.mul_pos hp.pos hk.1
    · calc p * k ≤ p * (n / p) := Nat.mul_le_mul_left p hk.2
        _ ≤ n := Nat.mul_div_le n p
  have hprod_eq : ∏ x ∈ s, x = p ^ (n / p) * ∏ k ∈ Icc 1 (n / p), k := by
    rw [prod_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hdvd_fact : ∏ x ∈ s, x ∣ n.factorial := by
    have hfact_eq : n.factorial = ∏ x ∈ Icc 1 n, x := by
      have h := Finset.prod_Ico_id_eq_factorial n
      rw [← h]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hfact_eq]
    exact prod_dvd_prod_of_subset _ _ _ hsub
  exact (dvd_mul_right _ _).trans (hprod_eq ▸ hdvd_fact)

private lemma mertens_first_upper {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) ≤ Real.log n + Real.log 4 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdvd : ∏ p ∈ Nat.primesLE n, p ^ (n / p) ∣ n.factorial := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∏ p ∈ s, p ^ (n / p) ∣ n.factorial := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hs
        rw [Finset.prod_insert hp]
        have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime (p ^ (n / p)) (∏ q ∈ s, q ^ (n / q)) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_prime : q.Prime := hs q (Finset.mem_insert_of_mem hq)
          have hne : p ≠ q := fun h => hp (h ▸ hq)
          exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial hp_prime)
          (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
    exact haux (Nat.primesLE n) fun p hp => (Nat.mem_primesLE.mp hp).2
  have hle_fact : (∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) ≤ n.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos n) hdvd
  have hfact_le : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hlog_le : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ (n : ℝ) * Real.log n := by
    calc ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p
        = ∑ p ∈ Nat.primesLE n, Real.log ((p : ℝ) ^ (n / p)) := by
            refine sum_congr rfl fun p _ => (Real.log_pow _ _).symm
      _ = Real.log (∏ p ∈ Nat.primesLE n, (p : ℝ) ^ (n / p)) := by
            rw [Real.log_prod]
            intro p hp
            exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)
      _ ≤ Real.log (n ^ n : ℝ) := by
            apply Real.log_le_log
            · exact prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos) _
            · exact_mod_cast hle_fact.trans hfact_le
      _ = (n : ℝ) * Real.log n := Real.log_pow _ _
  have hstep : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) -
      ∑ p ∈ Nat.primesLE n, Real.log p ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_ge : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hnat : n < p * (n / p) + p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp_prime.pos
        omega
      have hreal : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hnat
      have : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hp_pos]
        linarith
      linarith
    have : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hdiv_ge hlog_nonneg
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hmul : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hmul hn_pos

end OMA.R_Erdos312_erdos_312_R1_H1_R2_H1_aux

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R2.H1 := by
  refine ⟨4, by norm_num, fun t ht A hA => ?_⟩
  have hsum_eq : (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      ∑ p ∈ A.toFinset, (A.count p : ℝ) / (p : ℝ) := by
    simpa [nsmul_eq_mul, div_eq_mul_inv] using
      (Finset.sum_multiset_map_count A (fun n : ℕ => (n : ℝ)⁻¹))
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not A.toFinset (fun p : ℕ => (p : ℝ) ≤ t)]
  let S₁ := A.toFinset.filter (fun p : ℕ => (p : ℝ) ≤ t)
  let S₂ := A.toFinset.filter (fun p : ℕ => ¬ (p : ℝ) ≤ t)
  have hS1 : ∑ p ∈ S₁, (A.count p : ℝ) / (p : ℝ) ≤ t := by
    calc ∑ p ∈ S₁, (A.count p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S₁, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpA : p ∈ A := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
            have hspec := hA p hpA
            exact div_le_one_of_le₀ (by exact_mod_cast hspec.2.2.1.le) (by positivity)
      _ = (S₁.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊t⌋₊).card : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
            have hp_mem := Finset.mem_filter.mp hp
            have hpA : p ∈ A := Multiset.mem_toFinset.mp hp_mem.1
            rw [Finset.mem_Icc]
            exact ⟨(hA p hpA).1.one_le, Nat.le_floor hp_mem.2⟩
      _ = (⌊t⌋₊ : ℝ) := by simp
      _ ≤ t := Nat.floor_le (by linarith)
  let n : ℕ := ⌊Real.exp t⌋₊
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp t := by
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have hn_pos : 1 ≤ n := by
    exact Nat.le_floor (by norm_num; linarith)
  have hS2 : ∑ p ∈ S₂, (A.count p : ℝ) / (p : ℝ) ≤ t + Real.log 4 := by
    calc ∑ p ∈ S₂, (A.count p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ S₂, Real.log p / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_mem := Finset.mem_filter.mp hp
            have hpA : p ∈ A := Multiset.mem_toFinset.mp hp_mem.1
            have hlog : (A.count p : ℝ) ≤ Real.log p := (hA p hpA).2.2.2.resolve_left hp_mem.2
            exact div_le_div_of_nonneg_right hlog (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro p hp
              have hp_mem := Finset.mem_filter.mp hp
              have hpA : p ∈ A := Multiset.mem_toFinset.mp hp_mem.1
              have hspec := hA p hpA
              exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hspec.2.1.le, hspec.1⟩
            · intro p hp _
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)) (by positivity)
      _ ≤ Real.log n + Real.log 4 :=
            OMA.R_Erdos312_erdos_312_R1_H1_R2_H1_aux.mertens_first_upper hn_pos
      _ ≤ t + Real.log 4 := by
            gcongr
            calc Real.log n ≤ Real.log (Real.exp t) :=
                  Real.log_le_log (by positivity) (Nat.floor_le (Real.exp_pos t).le)
              _ = t := Real.log_exp t
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  linarith
