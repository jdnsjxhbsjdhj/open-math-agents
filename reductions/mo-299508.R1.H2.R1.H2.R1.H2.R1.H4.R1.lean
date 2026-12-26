import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2.R1.H4 (k = 5, window m^(3/10) (log m)^15 < p <= m^(37/100)).
-- main proves the dyadic reduction: every counted n = q p^2 in [m, m + floor(m^(1/5))] maps
-- injectively (n -> p, since p^2 > floor(m^(1/5))) into the union over about 4 log m dyadic blocks
-- [D, 2D] of the sets D(m, D) = {d in [D, 2D] : some multiple q d^2 lies in [m, m + floor(m^(1/5))]}.
-- So a per-block bound #D(m, D) <= 20 m^(1/5) / (log m)^2 gives a total of 80 m^(1/5) / log m = o(m^(1/5)).
-- The per-block bound (Pandey 2024, Section 5.1 approximate parametrization regime) is split by block size:
--   H1: blocks with (1/2) m^(3/10) (log m)^15 <= D <= m^(1/3),
--   H2: blocks with m^(1/3) < D <= m^(37/100).

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Filter Real Finset
open scoped Topology

/-- Per-block bound for dyadic blocks `(1/2) m^(3/10) (log m)^15 ≤ D ≤ m^(1/3)`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ) →
    (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) →
    (Set.ncard {d : ℕ | D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊} : ℝ) ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2

/-- Per-block bound for dyadic blocks `m^(1/3) < D ≤ m^(37/100)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (m : ℝ) ^ ((1 : ℝ) / 3) < (D : ℝ) →
    (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100) →
    (Set.ncard {d : ℕ | D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊} : ℝ) ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2

lemma eventually_log_gt (C : ℝ) : ∀ᶠ m : ℕ in atTop, C < Real.log (m : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro hH1 hH2
  classical
  have hDb : ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
      (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ) →
      (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100) →
      (((Finset.Icc D (2 * D)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧
          q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)).card : ℝ) ≤
        20 * (m : ℝ) ^ ((1 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2 := by
    filter_upwards [hH1, hH2] with m h1 h2
    intro D hlo hhi
    have hset : {d : ℕ | D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊} =
        ↑((Finset.Icc D (2 * D)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧
          q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊)) := by
      ext d
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      simp only [Set.mem_setOf_eq, and_assoc]
    rw [← Set.ncard_coe_finset, ← hset]
    by_cases hD3 : (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3)
    · exact h1 D hlo hD3
    · exact h2 D (lt_of_not_ge hD3) hhi
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H4
  have hlim : Tendsto (fun m : ℕ => 80 / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (32 : ℕ), hDb, eventually_log_gt 10] with
      m hm32 hDbound hlog10
    classical
    set X : ℝ := (m : ℝ)
    set H : ℝ := X ^ ((1 : ℝ) / 5)
    set h : ℕ := ⌊H⌋₊
    set Llog : ℝ := Real.log X
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        X ^ ((3 : ℝ) / 10) * Llog ^ (15 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ X ^ ((37 : ℝ) / 100)}
    have hm_pos : 0 < X := by positivity
    have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ m)
    have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
    have hLlog_pos : 0 < Llog := by linarith
    set J := Nat.log 2 (2 * m) + 1
    set Didx : Finset ℕ := (Finset.range J).filter (fun j =>
      (1 / 2 : ℝ) * X ^ ((3 : ℝ) / 10) * Llog ^ (15 : ℕ) ≤ ((2 ^ j : ℕ) : ℝ) ∧
      ((2 ^ j : ℕ) : ℝ) ≤ X ^ ((37 : ℝ) / 100))
    set Dunion : Finset ℕ := Didx.biUnion (fun j => ((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h)))
    -- Inject S into Dunion via n |-> p
    have hS_le : S.ncard ≤ Dunion.card := by
      let f : ℕ → ℕ := fun n => if hn : n ∈ S then Classical.choose hn.2.2 else 0
      have hmaps : Set.MapsTo f S (Dunion : Set ℕ) := by
        intro n hn
        have hf : f n = Classical.choose hn.2.2 := dif_pos hn
        set p := Classical.choose hn.2.2
        have hspec := Classical.choose_spec hn.2.2
        rw [hf, Finset.mem_coe]
        have hp_pos : 1 ≤ p := hspec.1.one_lt.le
        have hp_le_2m : p ≤ 2 * m := by
          have h1 : (p : ℝ) ≤ X ^ ((37 : ℝ) / 100) := hspec.2.2.2
          have h2 : X ^ ((37 : ℝ) / 100) ≤ X := by
            calc X ^ ((37 : ℝ) / 100) ≤ X ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
              _ = X := Real.rpow_one X
          have h12 : (p : ℝ) ≤ (m : ℝ) := h1.trans h2
          have hp_le_m : p ≤ m := by exact_mod_cast h12
          omega
        set j := Nat.log 2 p
        refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
          · have := Nat.log_mono_right (b := 2) hp_le_2m; omega
          · have hlt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
            have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
            have hlt_r : (p : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) := by
              have : p < 2 * 2 ^ j := by omega
              exact_mod_cast this
            linarith [hspec.2.2.1]
          · have hle : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
            have hle_r : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
            exact hle_r.trans hspec.2.2.2
        · have hp_ne : p ≠ 0 := by omega
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.pow_log_le_self 2 hp_ne, ?_⟩, ?_⟩
          · have hlt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
            have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
            omega
          · refine ⟨n / p ^ 2, ?_, ?_⟩
            · have hmul : n / p ^ 2 * p ^ 2 = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hspec.2.1
              rw [hmul]; exact hn.1
            · have hmul : n / p ^ 2 * p ^ 2 = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hspec.2.1
              rw [hmul]; exact hn.2.1
      have hinj : Set.InjOn f S := by
        intro n₁ hn₁ n₂ hn₂ heq
        have hf₁ : f n₁ = Classical.choose hn₁.2.2 := dif_pos hn₁
        have hf₂ : f n₂ = Classical.choose hn₂.2.2 := dif_pos hn₂
        set p := Classical.choose hn₁.2.2
        have hp₁ := Classical.choose_spec hn₁.2.2
        have hp₂ := Classical.choose_spec hn₂.2.2
        have hp_eq : Classical.choose hn₂.2.2 = p := by rw [← hf₂, ← heq, hf₁]
        have hdvd₁ : p ^ 2 ∣ n₁ := hp₁.2.1
        have hdvd₂ : p ^ 2 ∣ n₂ := hp_eq ▸ hp₂.2.1
        have hgt_h : h < p ^ 2 := by
          have h1 : (h : ℝ) ≤ H := Nat.floor_le hH_pos.le
          have h2 : H < (p : ℝ) ^ 2 := by
            have hL15 : (1 : ℝ) ≤ Llog ^ (15 : ℕ) := by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ Llog) 15
              simpa using this
            have hp_gt : X ^ ((3 : ℝ) / 10) < (p : ℝ) := by
              have hpos : 0 < X ^ ((3 : ℝ) / 10) := Real.rpow_pos_of_pos hm_pos _
              nlinarith [hp₁.2.2.1]
            have hsq : X ^ ((3 : ℝ) / 5) < (p : ℝ) ^ 2 := by
              have := pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num : 2 ≠ 0)
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le] at this
              norm_num at this; exact this
            have hH_le : H ≤ X ^ ((3 : ℝ) / 5) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
            linarith
          exact_mod_cast lt_of_le_of_lt h1 h2
        rcases le_total n₁ n₂ with hle | hle
        · have hsub_dvd : p ^ 2 ∣ n₂ - n₁ := Nat.dvd_sub hdvd₂ hdvd₁
          have hsub_lt : n₂ - n₁ < p ^ 2 := by have := hn₁.1; have := hn₂.2.1; omega
          have hzero : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
        · have hsub_dvd : p ^ 2 ∣ n₁ - n₂ := Nat.dvd_sub hdvd₁ hdvd₂
          have hsub_lt : n₁ - n₂ < p ^ 2 := by have := hn₂.1; have := hn₁.2.1; omega
          have hzero : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
      have hcard := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet Dunion)
      simpa only [Set.ncard_coe_finset] using hcard
    have hDunion_le : (Dunion.card : ℝ) ≤ ∑ j ∈ Didx, ((((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hJ_le : (J : ℝ) ≤ 4 * Llog := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 (2 * m)) ≤ 2 * X := by
        dsimp only [X]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * m ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
      have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hnat_mul : (Nat.log 2 (2 * m) : ℝ) * (1 / 2) ≤ (Nat.log 2 (2 * m) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg _)
      have hJ_cast : (J : ℝ) = (Nat.log 2 (2 * m) : ℝ) + 1 := by push_cast [J]; ring
      linarith
    have hDidx_le : (Didx.card : ℝ) ≤ 4 * Llog := by
      have h1 : Didx.card ≤ J := by
        have hsub : Didx ⊆ Finset.range J := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        rwa [Finset.card_range] at this
      exact (Nat.cast_le.mpr h1).trans hJ_le
    have hsum_D : ∑ j ∈ Didx, ((((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h))).card : ℝ) ≤ 80 * H / Llog := by
      have hpt : ∀ j ∈ Didx, ((((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h))).card : ℝ) ≤ 20 * H / Llog ^ 2 := by
        intro j hj
        have hjP := (Finset.mem_filter.mp hj).2
        exact hDbound (2 ^ j) hjP.1 hjP.2
      calc
        ∑ j ∈ Didx, ((((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h))).card : ℝ)
            ≤ ∑ _j ∈ Didx, (20 * H / Llog ^ 2) := Finset.sum_le_sum hpt
        _ = (Didx.card : ℝ) * (20 * H / Llog ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * Llog) * (20 * H / Llog ^ 2) := mul_le_mul_of_nonneg_right hDidx_le (by positivity)
        _ = 80 * H / Llog := by field_simp [hLlog_pos.ne']; ring
    have hS_r : (S.ncard : ℝ) ≤ 80 * H / Llog :=
      (Nat.cast_le.mpr hS_le).trans (hDunion_le.trans hsum_D)
    have hdiv := div_le_div_of_nonneg_right hS_r hH_pos.le
    have hrew : (80 * H / Llog) / H = 80 / Llog := by field_simp [hH_pos.ne', hLlog_pos.ne']
    linarith

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1
