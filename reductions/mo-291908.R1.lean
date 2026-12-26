import OMAStatements.S_mo_291908
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Reduction of `mo-291908` (large gaps between consecutive squarefree numbers)

Decomposes `OMA.S_mo_291908.main` into three clean components:
- `H1`: Small-prime sieve upper bound showing the set of integers in `[1, k]`
  not divisible by `p ^ 2` for any prime `p ≤ w` has density approaching `6 / π ^ 2`.
- `H2`: Real-analytic asymptotic transfer converting `s ≤ (1 + δ) * (6 / π ^ 2) * k` and
  `n ≤ exp ((1 + δ) * s * log s)` into `(1 - ε) * (π ^ 2 / 6) * (log n / log (log n)) ≤ k`.
- `H3`: Core existence of a multiple `n` of `∏ p ≤ w, p ^ 2` covering the remaining integers
  in `[1, k]` by non-squarefree translates within `n ≤ exp ((1 + δ) * s * log s)`.
-/

namespace OMA.R_mo_291908_R1

private lemma exp_one_lt_log_sixteen : Real.exp 1 < Real.log (16 : ℝ) := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  push_cast
  linarith

private lemma log_div_log_log_mono {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hu_gt : Real.exp 1 < Real.log x :=
    lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx)
  have hu_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hu_gt
  have huv : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hv_pos : 0 < Real.log y := lt_of_lt_of_le hu_pos huv
  have hlu_gt1 : 1 < Real.log (Real.log x) := by
    have := Real.log_lt_log (Real.exp_pos 1) hu_gt
    rwa [Real.log_exp] at this
  have hlu_pos : 0 < Real.log (Real.log x) := by linarith
  have hlv_pos : 0 < Real.log (Real.log y) :=
    lt_of_lt_of_le hlu_pos (Real.log_le_log hu_pos huv)
  rw [div_le_div_iff₀ hlu_pos hlv_pos]
  have hsub : Real.log (Real.log y) - Real.log (Real.log x) ≤
      (Real.log y - Real.log x) / Real.log x := by
    rw [← Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
      field_simp
    linarith
  have hmul : Real.log x * (Real.log (Real.log y) - Real.log (Real.log x)) ≤
      Real.log y - Real.log x := by
    have := mul_le_mul_of_nonneg_left hsub (le_of_lt hu_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hu_pos)] at this
  have hdiff_nn : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr huv
  have hscale : Real.log y - Real.log x ≤ (Real.log y - Real.log x) * Real.log (Real.log x) := by
    nlinarith
  nlinarith

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ w K₀ : ℕ, 2 ≤ w ∧
    ∀ k : ℕ, K₀ ≤ k →
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      (U.card : ℝ) ≤ (1 + δ) * (6 / Real.pi ^ 2) * (k : ℝ) ∧ 2 ≤ U.card

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k s n : ℕ,
    K₀ ≤ k → 2 ≤ s → 16 ≤ n →
    (s : ℝ) ≤ (1 + δ) * (6 / Real.pi ^ 2) * (k : ℝ) →
    (n : ℝ) ≤ Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) →
    (1 - ε) * (Real.pi ^ 2 / 6) *
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (k : ℝ)

def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ w M₀ K₀ : ℕ, 2 ≤ w →
    ∃ k n : ℕ, K₀ ≤ k ∧ M₀ ≤ n ∧
      (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) ∣ n ∧
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      (∀ m ∈ U, ¬ Squarefree (n + m)) ∧
      (n : ℝ) ≤ Real.exp ((1 + δ) * (U.card : ℝ) * Real.log (U.card : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_291908.main := by
  intro h1 h2 h3 ε hε N
  obtain ⟨δ, hδ, K₂, hK₂⟩ := h2 ε hε
  obtain ⟨w, K₁, hw, hK₁⟩ := h1 δ hδ
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 16)
  have hp_sqf : Squarefree p := hp_prime.squarefree
  obtain ⟨k, n, hk_ge, hn_ge, hQ_dvd, hunc_nsqf, hn_le⟩ :=
    h3 δ hδ w p (max (max K₁ K₂) 3) hw
  have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge
  have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk_ge
  have ⟨hs_le, hs_ge2⟩ := hK₁ k hk1
  have h16_p : 16 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hN_p : N ≤ p := le_trans (le_max_left _ _) hp_ge
  have h16_n : 16 ≤ n := le_trans h16_p hn_ge
  have hall_nsqf : ∀ m : ℕ, 1 ≤ m → m ≤ k → ¬ Squarefree (n + m) := by
    intro m hm1 hmk
    by_cases hmem : m ∈ (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
    · exact hunc_nsqf m hmem
    · simp only [Finset.mem_filter, Finset.mem_Icc, hm1, hmk, and_self, true_and,
        not_forall, Classical.not_not] at hmem
      obtain ⟨q, hqw, hq_prime, hq2_dvd_m⟩ := hmem
      have hq_mem : q ∈ (Finset.range (w + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqw), hq_prime⟩
      have hq2_dvd_Q : q ^ 2 ∣ ∏ r ∈ (Finset.range (w + 1)).filter Nat.Prime, r ^ 2 :=
        Finset.dvd_prod_of_mem _ hq_mem
      have hq2_dvd_n : q ^ 2 ∣ n := dvd_trans hq2_dvd_Q hQ_dvd
      have hq2_dvd_nm : q ^ 2 ∣ n + m := dvd_add hq2_dvd_n hq2_dvd_m
      intro hsqf
      have hmul_dvd : q * q ∣ n + m := by simpa [sq] using hq2_dvd_nm
      exact hq_prime.ne_one (Nat.isUnit_iff.mp (hsqf q hmul_dvd))
  let S : Finset ℕ := (Finset.range (n + 1)).filter Squarefree
  have hS_ne : S.Nonempty := by
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_ge), hp_sqf⟩⟩
  let a : ℕ := S.max' hS_ne
  have ha_mem : a ∈ S := Finset.max'_mem S hS_ne
  have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1)
  have ha_sqf : Squarefree a := (Finset.mem_filter.mp ha_mem).2
  have hp_le_a : p ≤ a :=
    Finset.le_max' S p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_ge), hp_sqf⟩)
  have h16_a : 16 ≤ a := le_trans h16_p hp_le_a
  have h3_a : 3 ≤ a := by omega
  have hN_a : N ≤ a := le_trans hN_p hp_le_a
  have hex_b : ∃ x : ℕ, n + k < x ∧ Squarefree x := by
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (n + k + 1)
    exact ⟨q, by omega, hq_prime.squarefree⟩
  let b : ℕ := Nat.find hex_b
  have hb_spec : n + k < b ∧ Squarefree b := Nat.find_spec hex_b
  have hb_gt : n + k < b := hb_spec.1
  have hb_sqf : Squarefree b := hb_spec.2
  have ha_lt_b : a < b := by omega
  have hbetween : ∀ m : ℕ, a < m → m < b → ¬ Squarefree m := by
    intro m ham hmb hmsqf
    by_cases hmn : m ≤ n
    · have hm_mem : m ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), hmsqf⟩
      have hm_le_a : m ≤ a := Finset.le_max' S m hm_mem
      omega
    · by_cases hmnk : m ≤ n + k
      · have hm_eq : n + (m - n) = m := by omega
        have hns := hall_nsqf (m - n) (by omega) (by omega)
        rw [hm_eq] at hns
        exact hns hmsqf
      · have hm_lt := Nat.find_min hex_b hmb
        exact hm_lt ⟨by omega, hmsqf⟩
  refine ⟨a, b, h3_a, hN_a, ha_lt_b, ha_sqf, hb_sqf, hbetween, ?_⟩
  have hgap_gt : (k : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : a + k < b := by omega
    have hcast : (a : ℝ) + (k : ℝ) < (b : ℝ) := by exact_mod_cast this
    linarith
  have hbound_n := hK₂ k _ n hk2 hs_ge2 h16_n hs_le hn_le
  by_cases h1e : 0 ≤ 1 - ε
  · have hmono : Real.log (a : ℝ) / Real.log (Real.log (a : ℝ)) ≤
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      log_div_log_log_mono (by exact_mod_cast h16_a) (by exact_mod_cast ha_le_n)
    have hcoeff_nn : 0 ≤ (1 - ε) * (Real.pi ^ 2 / 6) := by positivity
    have hstep1 : (1 - ε) * (Real.pi ^ 2 / 6) *
        (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ≤
        (1 - ε) * (Real.pi ^ 2 / 6) *
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hmono hcoeff_nn
    linarith
  · push Not at h1e
    have ha_gt : Real.exp 1 < Real.log (a : ℝ) :=
      lt_of_lt_of_le exp_one_lt_log_sixteen
        (Real.log_le_log (by norm_num) (by exact_mod_cast h16_a))
    have hlog_pos : 0 < Real.log (a : ℝ) := lt_trans (Real.exp_pos 1) ha_gt
    have hll_pos : 0 < Real.log (Real.log (a : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 1) ha_gt
      rw [Real.log_exp] at this
      linarith
    have hratio_pos : 0 < Real.log (a : ℝ) / Real.log (Real.log (a : ℝ)) :=
      div_pos hlog_pos hll_pos
    have hpi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
    have hlhs_neg : (1 - ε) * (Real.pi ^ 2 / 6) *
        (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) < 0 := by
      have h1 : (1 - ε) * (Real.pi ^ 2 / 6) < 0 := mul_neg_of_neg_of_pos h1e hpi_pos
      exact mul_neg_of_neg_of_pos h1 hratio_pos
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

end OMA.R_mo_291908_R1
