import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Proof of Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @bigdegenenergy
-- Elementary Mertens first theorem lemmas adapted from @senamakel.

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

open Finset Real
open scoped BigOperators Classical

-- ============================================================================
-- Section 1: Elementary Mertens first theorem
-- ============================================================================

private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
    simp only [Finset.mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

private lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

private noncomputable def M (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)

private lemma sum_log_div_le_nat (N : ℕ) :
    M N ≤ Real.log N + Real.log 4 := by
  dsimp only [M]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private noncomputable def primePowerConst : ℝ :=
  ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

private lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

private lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ M N := by
  dsimp only [M]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := primePowerConst_nonneg
    simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private noncomputable def mertensC : ℝ := Real.log 4 + 1 + primePowerConst

private lemma mertensC_nonneg : 0 ≤ mertensC := by
  unfold mertensC
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith [primePowerConst_nonneg]

private lemma M_sub_log_le (N : ℕ) : M N ≤ Real.log N + mertensC := by
  unfold mertensC
  linarith [sum_log_div_le_nat N, primePowerConst_nonneg]

private lemma log_sub_M_le (N : ℕ) : Real.log N - mertensC ≤ M N := by
  unfold mertensC
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith [sum_log_div_ge_nat N]

-- ============================================================================
-- Section 2: Elementary Abel summation for Mertens second theorem upper bound
-- ============================================================================

private lemma abel_sum_Ioc (g w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, (g k - g (k - 1)) * w k =
      g B * w B - g A * w A + ∑ k ∈ Finset.Ico A B, g k * (w k - w (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, Finset.sum_Ico_succ_top hm, ih]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma sum_Ico_sub (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (f (k + 1) - f k) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_Ico_sub_rev (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (f k - f (k + 1)) = f A - f B := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_Ioc_sub_pred (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, (f (k - 1) - f k) = f A - f B := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma M_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    M k - M (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
  dsimp only [M]
  by_cases hp : k.Prime
  · have heq : Nat.primesLE k = insert k (Nat.primesLE (k - 1)) := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_insert]
      constructor
      · rintro ⟨hle, hpp⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hle, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    have hnot : k ∉ Nat.primesLE (k - 1) := by
      intro hmem
      have := (Nat.mem_primesLE.mp hmem).1
      omega
    rw [heq, Finset.sum_insert hnot, if_pos hp]
    ring
  · have heq : Nat.primesLE k = Nat.primesLE (k - 1) := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpp⟩
        refine ⟨?_, hpp⟩
        have hne : p ≠ k := fun h => hp (h ▸ hpp)
        omega
      · rintro ⟨hle, hpp⟩
        exact ⟨by omega, hpp⟩
    rw [heq, if_neg hp, sub_self]

private lemma sub_div_le_log_sub_log {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (z - y) / z ≤ Real.log z - Real.log y := by
  have h1 : Real.log (y / z) ≤ y / z - 1 := Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div hy.ne' hz.ne'] at h1
  have h2 : (z - y) / z = -(y / z - 1) := by field_simp [hz.ne']; ring
  linarith

private lemma sum_one_div_primes_Ioc_le {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 2 * mertensC / Real.log (A : ℝ) := by
  let w : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hrewrite :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc A B, (M k - M (k - 1)) * w k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ge : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    rw [M_sub_pred hk_ge]
    dsimp only [w]
    by_cases hp : k.Prime
    · rw [if_pos hp, if_pos hp]
      have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp [hlogk_ne]
    · simp [hp]
  rw [hrewrite, abel_sum_Ioc M w hAB]
  have hterm_B : M B * w B ≤ 1 + mertensC / Real.log (B : ℝ) := by
    dsimp only [w]
    have h1 := M_sub_log_le B
    calc M B * (1 / Real.log (B : ℝ))
        ≤ (Real.log (B : ℝ) + mertensC) * (1 / Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 + mertensC / Real.log (B : ℝ) := by field_simp [hlogB_pos.ne']
  have hterm_A : -(M A * w A) ≤ -1 + mertensC / Real.log (A : ℝ) := by
    dsimp only [w]
    have h1 := log_sub_M_le A
    have h2 : (Real.log (A : ℝ) - mertensC) * (1 / Real.log (A : ℝ)) ≤ M A * (1 / Real.log (A : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (Real.log (A : ℝ) - mertensC) * (1 / Real.log (A : ℝ)) =
        1 - mertensC / Real.log (A : ℝ) := by field_simp [hlogA_pos.ne']
    linarith
  have hsum_step :
      ∑ k ∈ Finset.Ico A B, M k * (w k - w (k + 1)) ≤
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) +
          mertensC * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by
    have hstep1 :
        ∑ k ∈ Finset.Ico A B, M k * (w k - w (k + 1)) ≤
          ∑ k ∈ Finset.Ico A B,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              mertensC * (w k - w (k + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkA : A ≤ k := (Finset.mem_Ico.mp hk).1
      have hlogk_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
          (by exact_mod_cast (show k ≤ k + 1 by omega))
      have hw_diff_nn : 0 ≤ w k - w (k + 1) := by
        dsimp only [w]
        have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
          one_div_le_one_div_of_le hlogk_pos hlog_le
        linarith
      have hMk : M k * (w k - w (k + 1)) ≤ (Real.log (k : ℝ) + mertensC) * (w k - w (k + 1)) :=
        mul_le_mul_of_nonneg_right (M_sub_log_le k) hw_diff_nn
      have hmain : Real.log (k : ℝ) * (w k - w (k + 1)) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        have heq : Real.log (k : ℝ) * (w k - w (k + 1)) =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
          dsimp only [w]
          field_simp [hlogk_pos.ne', hlogk1_pos.ne']
        rw [heq]
        exact sub_div_le_log_sub_log hlogk_pos hlogk1_pos
      linarith
    have hstep2 :
        ∑ k ∈ Finset.Ico A B,
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            mertensC * (w k - w (k + 1))) =
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) +
          mertensC * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_Ico_sub (fun n => Real.log (Real.log (n : ℝ))) hAB]
      rw [sum_Ico_sub_rev w hAB]
    exact hstep1.trans_eq hstep2
  have hlog_div : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) =
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) :=
    Real.log_div hlogB_pos.ne' hlogA_pos.ne'
  rw [hlog_div]
  have halg : (1 + mertensC / Real.log (B : ℝ)) + (-1 + mertensC / Real.log (A : ℝ)) +
      mertensC * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) =
      2 * mertensC / Real.log (A : ℝ) := by ring
  linarith

private lemma sum_shifted_sub_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / (A : ℝ) := by
  have h1 :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) ≤
      ∑ k ∈ Finset.Ioc A B,
        ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro k hk _
    have hkA : A < k := (Finset.mem_Ioc.mp hk).1
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 ≤ k by omega)
    have := one_div_le_one_div_of_le hk1_pos hk_le
    linarith
  have h2 :
      ∑ k ∈ Finset.Ioc A B, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
        (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B : ℝ) :=
    sum_Ioc_sub_pred (fun k => (1 : ℝ) / (k : ℝ)) hAB
  have hB_nn : (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) := by positivity
  linarith

private lemma log_3263_div_2000_le : Real.log (3263 / 2000 : ℝ) ≤ 49 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) 5
  have hval : (3263 / 2000 : ℝ) ≤ ∑ i ∈ Finset.range 5, (49 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hval.trans hexp

theorem main_proof :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  refine ⟨max 10 ⌈Real.exp (1000 * (mertensC + 1))⌉₊, fun u hu => ?_⟩
  have hu10 : 10 ≤ u := le_trans (le_max_left _ _) hu
  have hu_exp : Real.exp (1000 * (mertensC + 1)) ≤ (u : ℝ) := by
    have hceil : ⌈Real.exp (1000 * (mertensC + 1))⌉₊ ≤ u := le_trans (le_max_right _ _) hu
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlogu_ge : 1000 * (mertensC + 1) ≤ Real.log (u : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hu_exp
    rwa [Real.log_exp] at h1
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  set x : ℕ := u ^ 13
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set A : ℕ := u ^ 4
  set B : ℕ := ⌊(u : ℝ) ^ (3263 / 500 : ℝ)⌋₊
  have hA3 : 3 ≤ A := by
    dsimp only [A]
    have : 10 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu10 4
    omega
  have hA_le_B : A ≤ B := by
    dsimp only [A, B]
    refine Nat.le_floor ?_
    have h1 : ((u ^ 4 : ℕ) : ℝ) = (u : ℝ) ^ (4 : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ u by omega)) (by norm_num)
  have hQ_sub : Q ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro q hq
    obtain ⟨hqIoc, hqp, hqpow⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hqIoc).1, ?_⟩, hqp⟩
    dsimp only [B]
    refine Nat.le_floor ?_
    have hpow_r : (q : ℝ) ^ 500 ≤ ((u : ℝ) ^ (3263 / 500 : ℝ)) ^ 500 := by
      have h1 : (q : ℝ) ^ 500 ≤ (x : ℝ) ^ 251 := by exact_mod_cast hqpow.le
      have h2 : (x : ℝ) ^ 251 = ((u : ℝ) ^ (3263 / 500 : ℝ)) ^ 500 := by
        dsimp only [x]
        push_cast
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_r
  have hsum_sub :
      ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => by positivity)
  have hsplit :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) =
        (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hmert := sum_one_div_primes_Ioc_le hA3 hA_le_B
  have htail := sum_shifted_sub_le (by omega : 2 ≤ A) hA_le_B
  -- Bound log(log B / log A) ≤ 49/100
  have hlogA_eq : Real.log (A : ℝ) = 4 * Real.log (u : ℝ) := by
    dsimp only [A]
    push_cast
    rw [Real.log_pow]
    norm_num
  have hlogB_le : Real.log (B : ℝ) ≤ (3263 / 500 : ℝ) * Real.log (u : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_le : (B : ℝ) ≤ (u : ℝ) ^ (3263 / 500 : ℝ) := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ)
        ≤ Real.log ((u : ℝ) ^ (3263 / 500 : ℝ)) := Real.log_le_log hB_pos hB_le
      _ = (3263 / 500 : ℝ) * Real.log (u : ℝ) := Real.log_rpow hu_pos _
  have hlogA_pos : 0 < Real.log (A : ℝ) := by rw [hlogA_eq]; positivity
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hratio_le : Real.log (B : ℝ) / Real.log (A : ℝ) ≤ 3263 / 2000 := by
    rw [hlogA_eq, div_le_iff₀ (by positivity)]
    linarith
  have hloglog_le : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤ 49 / 100 :=
    (Real.log_le_log (div_pos hlogB_pos hlogA_pos) hratio_le).trans log_3263_div_2000_le
  -- Bound 2 * mertensC / log A ≤ 1 / 2000
  have herr1 : 2 * mertensC / Real.log (A : ℝ) ≤ 1 / 2000 := by
    rw [hlogA_eq, div_le_iff₀ (by positivity)]
    have hCnn := mertensC_nonneg
    nlinarith
  -- Bound 1 / A ≤ 1 / 2000
  have herr2 : (1 : ℝ) / (A : ℝ) ≤ 1 / 2000 := by
    have hA_ge : (2000 : ℝ) ≤ (A : ℝ) := by
      dsimp only [A]
      have : 10 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu10 4
      exact_mod_cast (show 2000 ≤ u ^ 4 by omega)
    exact one_div_le_one_div_of_le (by norm_num) hA_ge
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2.main_proof
