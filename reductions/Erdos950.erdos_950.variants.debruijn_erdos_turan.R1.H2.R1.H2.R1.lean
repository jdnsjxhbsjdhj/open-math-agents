import OMAReductions.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R1
import Mathlib

-- Reduction Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H2.R1
-- Pairs of primes below N at distance at least 2^(log2 N) are sparse enough that
-- Chebyshev's bound makes their harmonic sum o(N). The square-root scale (k = 2)
-- and every coarser scale (k ≥ 3) stay open.

namespace OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R1_H2_R1

open Finset Filter Real
open scoped Nat.Prime

def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let P := (range N).filter Nat.Prime
    ∑ p ∈ P, ∑ q ∈ (P.erase p).filter (fun q => Nat.log 2 N / 2 ≤ Nat.log 2 (Nat.dist p q)),
      (1 + log (Nat.dist p q)) / Nat.dist p q ≤ (1+ε)*N

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let P := (range N).filter Nat.Prime
    ∑ p ∈ P, ∑ q ∈ (P.erase p).filter (fun q => Nat.log 2 N / k ≤ Nat.log 2 (Nat.dist p q)),
      (1 + log (Nat.dist p q)) / Nat.dist p q ≤ (1+ε)*N

lemma one_add_log_div_le {m x : ℝ} (hm : 1 ≤ m) (hx : m ≤ x) :
    (1 + log x) / x ≤ (1 + log m) / m := by
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  rw [div_le_div_iff₀ hx0 hm0]
  have hdiv : 0 < x / m := by positivity
  have hlog : log (x / m) ≤ x / m - 1 := Real.log_le_sub_one_of_pos hdiv
  rw [log_div hx0.ne' hm0.ne'] at hlog
  have hmul : m * (log x - log m) ≤ x - m := by
    have := mul_le_mul_of_nonneg_left hlog hm0.le
    simpa [mul_sub, mul_div_cancel₀ _ hm0.ne'] using this
  have hlogm : 0 ≤ log m := log_nonneg hm
  have hgap : x - m ≤ (x - m) * (1 + log m) := by
    have hone : (1 : ℝ) ≤ 1 + log m := by linarith
    nlinarith
  have hrec :
      x * (1 + log m) - m * (1 + log x) =
        (x - m) * (1 + log m) - m * (log x - log m) := by ring
  linarith

lemma k_one (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    let P := (range N).filter Nat.Prime
    ∑ p ∈ P, ∑ q ∈ (P.erase p).filter (fun q => Nat.log 2 N / 1 ≤ Nat.log 2 (Nat.dist p q)),
      (1 + log (Nat.dist p q)) / Nat.dist p q ≤ (1+ε)*N := by
  let C : ℝ := log 4 + 1
  have hC : 0 < C := by unfold C; positivity
  have hp := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hcoeff : ∀ᶠ N : ℕ in atTop,
      2 * C ^ 2 * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2 ≤ 1 + ε := by
    have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ => (log (N : ℝ))⁻¹) atTop (nhds 0) := hlog.inv_tendsto_atTop
    have hshape : Tendsto (fun N : ℕ => (log (N : ℝ))⁻¹ ^ 2 + (log (N : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using (hinv.pow 2).add hinv
    have hlim : Tendsto (fun N : ℕ => 2 * C ^ 2 * ((log (N : ℝ))⁻¹ ^ 2 + (log (N : ℝ))⁻¹)) atTop (nhds 0) := by
      simpa using hshape.const_mul (2 * C ^ 2)
    have hrewrite : Tendsto (fun N : ℕ => 2 * C ^ 2 * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2) atTop (nhds 0) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with N hN
      have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
      field_simp
    refine (hrewrite.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 + ε))).mono ?_
    intro _ hlt
    exact hlt.le
  filter_upwards [hp, hcoeff, eventually_gt_atTop 2] with N hπ hcoef hN
  let P := (range N).filter Nat.Prime
  let M : ℕ := 2 ^ Nat.log 2 N
  let B : ℝ := 2 * (1 + log (N : ℝ)) / N
  change ∑ p ∈ P, ∑ q ∈ (P.erase p).filter (fun q => Nat.log 2 N / 1 ≤ Nat.log 2 (Nat.dist p q)),
    (1 + log (Nat.dist p q)) / Nat.dist p q ≤ (1+ε)*N
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.pow_pos (by decide)
  have hMleN : M ≤ N := by
    dsimp [M]
    exact Nat.pow_log_le_self 2 (by omega)
  have hNle : N ≤ 2 * M := by
    dsimp [M]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) N
    have hpow : 2 ^ (Nat.log 2 N).succ = 2 * 2 ^ Nat.log 2 N := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hlt
    exact hlt.le
  have hterm : ∀ p ∈ P, ∀ q ∈ (P.erase p).filter (fun q => Nat.log 2 N / 1 ≤ Nat.log 2 (Nat.dist p q)),
      (1 + log (Nat.dist p q : ℝ)) / (Nat.dist p q : ℝ) ≤ B := by
    intro p _ q hq
    obtain ⟨hqe, hlogq⟩ := mem_filter.mp hq
    have hne : q ≠ p := (mem_erase.mp hqe).1
    have hdist0 : Nat.dist p q ≠ 0 := by
      intro hzero
      exact hne (Nat.eq_of_dist_eq_zero hzero).symm
    have hMdist : M ≤ Nat.dist p q := by
      dsimp [M]
      exact Nat.pow_le_of_le_log hdist0 (by simpa [Nat.div_one] using hlogq)
    have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hMpos)
    have hmx : (M : ℝ) ≤ Nat.dist p q := by exact_mod_cast hMdist
    have hlogMN : log (M : ℝ) ≤ log (N : ℝ) := by
      apply log_le_log (by exact_mod_cast hMpos)
      exact_mod_cast hMleN
    have hNreal : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hNle
    have hfrac : (1 : ℝ) / M ≤ 2 / N := by
      rw [div_le_div_iff₀ (by exact_mod_cast hMpos) (by exact_mod_cast (show 0 < N by omega))]
      linarith
    calc
      (1 + log (Nat.dist p q : ℝ)) / (Nat.dist p q : ℝ)
          ≤ (1 + log (M : ℝ)) / M := one_add_log_div_le hm1 hmx
      _ ≤ (1 + log (N : ℝ)) / M := by
            apply div_le_div_of_nonneg_right _ (by exact_mod_cast hMpos.le)
            linarith
      _ = (1 + log (N : ℝ)) * (1 / M) := by ring
      _ ≤ (1 + log (N : ℝ)) * (2 / N) := by
            apply mul_le_mul_of_nonneg_left hfrac
            have : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
            linarith
      _ = B := by dsimp [B]; ring
  have hB : 0 ≤ B := by
    dsimp [B]
    have : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    positivity
  let T : ℕ → Finset ℕ := fun p =>
    (P.erase p).filter (fun q => Nat.log 2 N / 1 ≤ Nat.log 2 (Nat.dist p q))
  have hsum : (∑ p ∈ P, ∑ q ∈ T p, (1 + log (Nat.dist p q : ℝ)) / (Nat.dist p q : ℝ))
      ≤ (P.card : ℝ) * (P.card : ℝ) * B := by
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ T p, B := by
          apply sum_le_sum
          intro p hp
          apply sum_le_sum
          intro q hq
          exact hterm p hp q hq
      _ = ∑ p ∈ P, ((T p).card : ℝ) * B := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, (P.card : ℝ) * B := by
          apply sum_le_sum
          intro p _
          have hcard : (T p).card ≤ P.card :=
            card_le_card ((filter_subset _ _).trans (erase_subset _ _))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
      _ = (P.card : ℝ) * (P.card : ℝ) * B := by
          simp [sum_const, nsmul_eq_mul, mul_assoc]
  have hcard : (P.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) := by
    have hcount : P.card ≤ π N := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro r hr
      obtain ⟨hm, hrp⟩ := mem_filter.mp hr
      exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hm).le, hrp⟩
    have hπb : (π N : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) := by
      simpa [C] using hπ
    exact (Nat.cast_le.mpr hcount).trans hπb
  have hprod : (P.card : ℝ) * P.card ≤ (C * N / log (N : ℝ)) * (C * N / log (N : ℝ)) :=
    mul_le_mul hcard hcard (by positivity) (by positivity)
  have hsq : (P.card : ℝ) * P.card * B ≤
      (C * (N : ℝ) / log (N : ℝ)) * (C * (N : ℝ) / log (N : ℝ)) * B :=
    mul_le_mul_of_nonneg_right hprod hB
  have hform :
      (C * (N : ℝ) / log (N : ℝ)) * (C * (N : ℝ) / log (N : ℝ)) * B =
        2 * C ^ 2 * (N : ℝ) * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2 := by
    dsimp [B]
    have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have hscaled : 2 * C ^ 2 * (N : ℝ) * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2 ≤ (1 + ε) * N := by
    have hassoc :
        2 * C ^ 2 * (N : ℝ) * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2 =
          (2 * C ^ 2 * (1 + log (N : ℝ)) / (log (N : ℝ)) ^ 2) * N := by
      have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
      field_simp
    rw [hassoc]
    exact mul_le_mul_of_nonneg_right hcoef (by exact_mod_cast (Nat.zero_le N))
  exact le_trans hsum (le_trans hsq (le_trans (le_of_eq hform) hscaled))

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R1.H2 := by
  intro hSquare hCoarse k hk ε hε
  by_cases hk1 : k = 1
  · subst hk1
    exact k_one ε hε
  · by_cases hk2 : k = 2
    · subst hk2
      exact hSquare ε hε
    · exact hCoarse k (by omega) ε hε

end OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R1_H2_R1
