import OMAReductions.R_mo_291908_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_291908_R1_H3_R1_H2

private lemma eventually_log_le_mul (c : ℝ) (hc : 0 < c) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → Real.log x ≤ c * x := by
  have h := Real.isLittleO_log_id_atTop.bound hc
  rw [Filter.eventually_atTop] at h
  obtain ⟨X₁, hX₁⟩ := h
  refine ⟨max X₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hbound := hX₁ x (le_trans (le_max_left _ _) hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), id_eq,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hbound
  exact hbound

private lemma nth_prime_le_nine_mul_log :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (Nat.nth Nat.Prime n : ℝ) ≤ 9 * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨X₀, _, hX₀⟩ := eventually_log_le_mul (1 / 16) (by norm_num)
  refine ⟨max 100 (Nat.ceil X₀), le_max_left _ _, fun n hn => ?_⟩
  have hn100_nat : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100_nat
  have hnX₀ : X₀ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil X₀) (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have hexp2 : Real.exp 2 < (100 : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) (le_of_lt (lt_of_lt_of_le hexp2 hn100))
    rwa [Real.log_exp] at h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_le : Real.log (n : ℝ) ≤ (1 / 16) * (n : ℝ) := hX₀ (n : ℝ) hnX₀
  let N : ℕ := Nat.ceil (8 * (n : ℝ) * Real.log (n : ℝ))
  have hN_ge : 8 * (n : ℝ) * Real.log (n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < 8 * (n : ℝ) * Real.log (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN_le9 : (N : ℝ) ≤ 9 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := by nlinarith
  have hN_ge100 : (100 : ℝ) ≤ (N : ℝ) := le_trans hn100 hN_ge_n
  have hN_le_sq : (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) hN_le_sq
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogN1_le : Real.log ((N : ℝ) + 1) ≤ (1 / 16) * ((N : ℝ) + 1) :=
    hX₀ ((N : ℝ) + 1) (by linarith)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hnum_ge : (1 / 2) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) := by
    nlinarith
  have hpi : ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / Real.log (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.pi_ge N
  have hpi_ge_2n : 2 * (n : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    have h1 : 2 * (n : ℝ) ≤ ((1 / 2) * (N : ℝ)) / (2 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : ((1 / 2) * (N : ℝ)) / (2 * Real.log (n : ℝ)) ≤
        ((1 / 2) * (N : ℝ)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogN_pos hlogN_le
    have h3 : ((1 / 2) * (N : ℝ)) / Real.log (N : ℝ) ≤
        ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hnum_ge (le_of_lt hlogN_pos)
    linarith
  have hn_lt_pi : n < Nat.primeCounting N := by
    have : (n : ℝ) < (Nat.primeCounting N : ℝ) := by linarith
    exact_mod_cast this
  have hnth_le_N : Nat.nth Nat.Prime n ≤ N := by
    by_contra hgt
    push Not at hgt
    have hmono : Nat.primeCounting' (N + 1) ≤ Nat.primeCounting' (Nat.nth Nat.Prime n) :=
      Nat.monotone_primeCounting' hgt
    rw [Nat.primeCounting'_nth_eq, ← Nat.primeCounting_eq_primeCounting'_succ] at hmono
    omega
  exact le_trans (by exact_mod_cast hnth_le_N) hN_le9

private lemma factorial_rpow_ge {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : 0 < α) :
    Real.exp (α * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ))) ≤ (Nat.factorial s : ℝ) ^ α := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hpow : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ Real.exp (s : ℝ) :=
    Real.pow_div_factorial_le_exp (s : ℝ) (le_of_lt hs_pos) s
  have hdiv : (s : ℝ) ^ s / Real.exp (s : ℝ) ≤ (Nat.factorial s : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hfact_pos] at hpow
    linarith
  have hlog : (s : ℝ) * Real.log (s : ℝ) - (s : ℝ) ≤ Real.log (Nat.factorial s : ℝ) := by
    have h1 := Real.log_le_log (div_pos (pow_pos hs_pos s) (Real.exp_pos _)) hdiv
    rw [Real.log_div (ne_of_gt (pow_pos hs_pos s)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at h1
    exact h1
  rw [Real.rpow_def_of_pos hfact_pos]
  exact Real.exp_le_exp.mpr (by nlinarith)

end OMA.P_mo_291908_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1.H2 := by
  intro δ hδ w M₀ _
  obtain ⟨N₀, _, hnth⟩ := OMA.P_mo_291908_R1_H3_R1_H2.nth_prime_le_nine_mul_log
  obtain ⟨X₁, _, hX₁⟩ :=
    OMA.P_mo_291908_R1_H3_R1_H2.eventually_log_le_mul (δ / 160) (by positivity)
  set Q : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    have hnat : 0 < Q := Finset.prod_pos fun p hp =>
      pow_pos (Finset.mem_filter.mp hp).2.pos 2
    exact_mod_cast hnat
  set C : ℝ := max (max (20 / δ) (X₁ / 18))
    (max (Real.log (2 * (M₀ : ℝ) + 2)) ((Real.log (Q : ℝ) + Real.log 2) / (δ / 10) + 1))
  set S₀ : ℕ := max (max N₀ (max (Nat.primeCounting w) 2)) (Nat.ceil (Real.exp (max C 1)))
  refine ⟨S₀, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _), ?_⟩
  intro s hs
  have hsN₀ : N₀ ≤ s :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hspi : Nat.primeCounting w ≤ s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hs
  have hs2 : 2 ≤ s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hs
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hs_exp : Real.exp (max C 1) ≤ (s : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hs))
  have hlogs_ge_C1 : max C 1 ≤ Real.log (s : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hs_exp
    rwa [Real.log_exp] at h
  have hlogs_ge1 : 1 ≤ Real.log (s : ℝ) := le_trans (le_max_right _ _) hlogs_ge_C1
  have hlogs_geC : C ≤ Real.log (s : ℝ) := le_trans (le_max_left _ _) hlogs_ge_C1
  have hlogs_20 : 20 / δ ≤ Real.log (s : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogs_geC
  have hlogs_X₁ : X₁ / 18 ≤ Real.log (s : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogs_geC
  have hlogs_M₀ : Real.log (2 * (M₀ : ℝ) + 2) ≤ Real.log (s : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogs_geC
  have hlogs_Q : (Real.log (Q : ℝ) + Real.log 2) / (δ / 10) + 1 ≤ Real.log (s : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogs_geC
  set m : ℕ := Nat.primeCounting w + s
  have hm_ge : N₀ ≤ m := le_trans hsN₀ (Nat.le_add_left s _)
  have hm_le : m ≤ 2 * s := by omega
  have hm_real_le : (m : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hm_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hpm_le : (Nat.nth Nat.Prime m : ℝ) ≤ 18 * (s : ℝ) * Real.log (2 * (s : ℝ)) := by
    have h1 := hnth m hm_ge
    have hlogm : Real.log (m : ℝ) ≤ Real.log (2 * (s : ℝ)) :=
      Real.log_le_log hm_pos hm_real_le
    have hlog2s_nn : 0 ≤ Real.log (2 * (s : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 9 * (m : ℝ) * Real.log (m : ℝ) ≤ 9 * (2 * (s : ℝ)) * Real.log (2 * (s : ℝ)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hm_pos
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      nlinarith only [hm_real_le, hlogm, hm_nn, hlogm_nn, hlog2s_nn]
    linarith
  set B : ℝ := 18 * (s : ℝ) * Real.log (2 * (s : ℝ))
  have hlog2s_ge : Real.log (s : ℝ) ≤ Real.log (2 * (s : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2s_le : Real.log (2 * (s : ℝ)) ≤ 2 * Real.log (s : ℝ) := by
    have h1 : 2 * (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs_real]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hB_pos : 0 < B := by
    have h1 : 0 < Real.log (2 * (s : ℝ)) := by linarith
    have h2 : (0 : ℝ) < (s : ℝ) := by linarith
    positivity
  have hprod_le : (∏ i ∈ Finset.range s, ((Nat.nth Nat.Prime (Nat.primeCounting w + i) : ℝ) ^ 2)) ≤
      (B ^ 2) ^ s := by
    calc ∏ i ∈ Finset.range s, ((Nat.nth Nat.Prime (Nat.primeCounting w + i) : ℝ) ^ 2)
        ≤ ∏ _i ∈ Finset.range s, (B ^ 2) := by
          refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
          have hi_lt : i < s := Finset.mem_range.mp hi
          have hle_idx : Nat.primeCounting w + i ≤ m := by omega
          have hle_p : Nat.nth Nat.Prime (Nat.primeCounting w + i) ≤ Nat.nth Nat.Prime m :=
            (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle_idx
          have hle_r : (Nat.nth Nat.Prime (Nat.primeCounting w + i) : ℝ) ≤ B :=
            le_trans (by exact_mod_cast hle_p) hpm_le
          have hnn : (0 : ℝ) ≤ (Nat.nth Nat.Prime (Nat.primeCounting w + i) : ℝ) :=
            Nat.cast_nonneg _
          nlinarith only [hle_r, hnn]
      _ = (B ^ 2) ^ s := by simp
  have hB_exp : (B ^ 2) ^ s = Real.exp (2 * (s : ℝ) * Real.log B) := by
    calc (B ^ 2) ^ s = ((Real.exp (Real.log B)) ^ 2) ^ s := by rw [Real.exp_log hB_pos]
      _ = Real.exp (2 * (s : ℝ) * Real.log B) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        push_cast
        ring_nf
  have hprod_le_nat :
      ((∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) ≤
      (B ^ 2) ^ s := by
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_pow]
    exact hprod_le
  have hQprod_le :
      ((Q * ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) ≤
      Real.exp (Real.log (Q : ℝ) + 2 * (s : ℝ) * Real.log B) := by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_log hQ_pos, ← hB_exp]
    exact mul_le_mul_of_nonneg_left hprod_le_nat (le_of_lt hQ_pos)
  set η : ℝ := min (δ / 4) (1 / 2)
  have hη_le_d : η ≤ δ / 4 := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mη_le1 : 1 - η ≤ 1 := by linarith
  have hfact_ge : Real.exp ((1 - η) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ))) ≤
      (Nat.factorial s : ℝ) ^ (1 - η) :=
    OMA.P_mo_291908_R1_H3_R1_H2.factorial_rpow_ge hs2 h1mη_pos
  have hdiv_le :
      ((Q * ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
      ((Nat.factorial s : ℝ) ^ (1 - η)) ≤
      Real.exp (Real.log (Q : ℝ) + 2 * (s : ℝ) * Real.log B -
        (1 - η) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ))) := by
    rw [Real.exp_sub]
    exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hQprod_le (Real.exp_pos _) hfact_ge
  have hlogB : Real.log B = Real.log (s : ℝ) + Real.log (18 * Real.log (2 * (s : ℝ))) := by
    have hBeq : B = (s : ℝ) * (18 * Real.log (2 * (s : ℝ))) := by ring
    rw [hBeq, Real.log_mul (by linarith) (by linarith)]
  have h18_ge : X₁ ≤ 18 * Real.log (2 * (s : ℝ)) := by linarith
  have hlog18_le : Real.log (18 * Real.log (2 * (s : ℝ))) ≤
      (9 / 40) * δ * Real.log (s : ℝ) := by
    have h1 := hX₁ _ h18_ge
    nlinarith only [h1, hlog2s_le, hδ]
  have hterm1 : 2 * (s : ℝ) * Real.log (18 * Real.log (2 * (s : ℝ))) ≤
      (9 / 20) * δ * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [hlog18_le, hs_real]
  have hterm2 : (1 - η) * (s : ℝ) ≤ (1 / 20) * δ * (s : ℝ) * Real.log (s : ℝ) := by
    have h1 : (20 : ℝ) ≤ Real.log (s : ℝ) * δ := (div_le_iff₀ hδ).mp hlogs_20
    have h2 : (s : ℝ) ≤ (1 / 20) * δ * (s : ℝ) * Real.log (s : ℝ) := by
      nlinarith only [h1, hs_real]
    have h3 : (1 - η) * (s : ℝ) ≤ (s : ℝ) := by nlinarith only [h1mη_le1, hs_real]
    linarith
  have hterm3 : Real.log (Q : ℝ) + Real.log 2 ≤ (2 / 20) * δ * (s : ℝ) * Real.log (s : ℝ) := by
    have h1 : (Real.log (Q : ℝ) + Real.log 2) / (δ / 10) ≤ Real.log (s : ℝ) := by linarith
    have h2 : Real.log (Q : ℝ) + Real.log 2 ≤ Real.log (s : ℝ) * (δ / 10) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 10)).mp h1
    have h3 : Real.log (s : ℝ) * (δ / 10) ≤ (2 / 20) * δ * (s : ℝ) * Real.log (s : ℝ) := by
      have hdlog : 0 ≤ δ * Real.log (s : ℝ) := by nlinarith only [hδ, hlogs_ge1]
      nlinarith only [hs_real, hdlog]
    linarith
  have hexp_bound :
      Real.log (Q : ℝ) + 2 * (s : ℝ) * Real.log B -
        (1 - η) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤
      (1 + δ) * (s : ℝ) * Real.log (s : ℝ) - Real.log 2 := by
    rw [hlogB]
    have hslog_nn : 0 ≤ (s : ℝ) * Real.log (s : ℝ) := by nlinarith only [hs_real, hlogs_ge1]
    have hηs : η * ((s : ℝ) * Real.log (s : ℝ)) ≤ (δ / 4) * ((s : ℝ) * Real.log (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hη_le_d hslog_nn
    have hd_slog : 0 ≤ δ * (s : ℝ) * Real.log (s : ℝ) := by nlinarith only [hδ, hslog_nn]
    linarith only [hterm1, hterm2, hterm3, hηs, hd_slog]
  have hhalf2 :
      ((Q * ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
      ((Nat.factorial s : ℝ) ^ (1 - η)) ≤
      (1 / 2) * Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) := by
    have h1 := le_trans hdiv_le (Real.exp_le_exp.mpr hexp_bound)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hhalf1 : (M₀ : ℝ) ≤ (1 / 2) * Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) := by
    have h1 : Real.log (2 * (M₀ : ℝ) + 2) ≤ (1 + δ) * (s : ℝ) * Real.log (s : ℝ) := by
      have h2 : Real.log (s : ℝ) ≤ (1 + δ) * (s : ℝ) * Real.log (s : ℝ) := by
        have : (1 : ℝ) ≤ (1 + δ) * (s : ℝ) := by nlinarith only [hδ, hs_real]
        nlinarith only [this, hlogs_ge1]
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    linarith
  linarith
