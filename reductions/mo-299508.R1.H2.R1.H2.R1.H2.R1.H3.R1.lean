import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3 (critical window near m^(3/10) for k = 5)
-- via dyadic covering and consecutive-gap decomposition (Pandey 2024 / 2026):
--   H1: Non-critical small gaps 1 <= a <= floor(Delta / U) contribute <= 2 * m^(1/5 - 1/100000).
--   H2: Critical gaps floor(Delta / U) < a <= floor(Delta * U) contribute <= m^(1/5 - 1/100000).
-- main proves dyadic covering of (m^(3/10)/(log m)^130, m^(3/10)*(log m)^15] and eliminates
-- all large gaps a > floor(Delta * U) via telescoping sum <= H / U.

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Filter Real Finset
open scoped Topology

/-- Non-critical small gaps `1 ≤ a ≤ ⌊Δ / U⌋₊` in a dyadic block `[D, 2D]` near `m ^ (3 / 10)`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∑ a ∈ Finset.Icc 1 ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊,
        (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) ≤
        2 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)

/-- Critical gaps `⌊Δ / U⌋₊ < a ≤ ⌊Δ * U⌋₊` in a dyadic block `[D, 2D]` near `m ^ (3 / 10)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∑ a ∈ Finset.Icc
        (⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1)
        ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊,
        (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) ≤
        (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)

lemma rpow_pow_nat {x p : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ p) ^ n = x ^ (p * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

lemma eventually_rpow_le_mul_rpow {p q c : ℝ} (hpq : p < q) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ p ≤ c * (m : ℝ) ^ q := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (q - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), h1.eventually (eventually_ge_atTop (1 / c))] with m hm hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul : (m : ℝ) ^ p * (m : ℝ) ^ (q - p) = (m : ℝ) ^ q := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel]
  have h2 : (m : ℝ) ^ p * (1 / c) ≤ (m : ℝ) ^ p * (m : ℝ) ^ (q - p) :=
    mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hm_pos.le _)
  rw [hmul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hlhs : c * ((m : ℝ) ^ p * (1 / c)) = (m : ℝ) ^ p := by field_simp [hc.ne']
  linarith

lemma eventually_log_pow_le_rpow (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, (Real.log (m : ℝ)) ^ k ≤ (m : ℝ) ^ p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hq : 0 < p / ((k : ℝ) + 1) := div_pos hp hk_pos
  have ho := (isLittleO_log_rpow_atTop hq).bound (show (0 : ℝ) < 1 by norm_num)
  have hev : ∀ᶠ m : ℕ in atTop, ‖Real.log (m : ℝ)‖ ≤ 1 * ‖(m : ℝ) ^ (p / ((k : ℝ) + 1))‖ :=
    tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [eventually_ge_atTop (3 : ℕ), hev] with m hm hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have h1 : Real.log (m : ℝ) ≤ (m : ℝ) ^ (p / ((k : ℝ) + 1)) := by
    simp only [Real.norm_eq_abs, one_mul] at hle
    rwa [abs_of_nonneg hlog_nn, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at hle
  calc (Real.log (m : ℝ)) ^ k ≤ ((m : ℝ) ^ (p / ((k : ℝ) + 1))) ^ k :=
        pow_le_pow_left₀ hlog_nn h1 k
    _ = (m : ℝ) ^ (p / ((k : ℝ) + 1) * (k : ℝ)) := rpow_pow_nat hm_pos.le k
    _ ≤ (m : ℝ) ^ p := by
        refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
        nlinarith

lemma unique_multiple_in_short_interval {m h d n1 n2 : ℕ} (hd : h < d ^ 2)
    (h1 : m ≤ n1 ∧ n1 ≤ m + h) (h2 : m ≤ n2 ∧ n2 ≤ m + h)
    (hdvd1 : d ^ 2 ∣ n1) (hdvd2 : d ^ 2 ∣ n2) : n1 = n2 := by
  rcases le_total n1 n2 with hle | hle
  · have hsub : d ^ 2 ∣ n2 - n1 := Nat.dvd_sub hdvd2 hdvd1
    have hlt : n2 - n1 < d ^ 2 := by omega
    have hz : n2 - n1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
    omega
  · have hsub : d ^ 2 ∣ n1 - n2 := Nat.dvd_sub hdvd1 hdvd2
    have hlt : n1 - n2 < d ^ 2 := by omega
    have hz : n1 - n2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
    omega

lemma dyadicD_gap_decomp (m : ℕ) {D H U : ℝ} (hD : 0 < D) (hH : 0 < H) (hU : 0 < U) :
    letI := Classical.decPred (fun d : ℕ =>
      ∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n)
    (((Finset.Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter
      (fun d => ∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n)).card : ℝ) ≤
      1 + H / U + ∑ a ∈ Finset.Icc 1 ⌊D / H * U⌋₊,
        (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) := by
  classical
  set 𝒟 := (Finset.Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter
    (fun d => ∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n)
  let gapFin : ℕ → Finset ℕ := fun a => 𝒟.filter (fun d => d + a ∈ 𝒟)
  have hgap_eq : ∀ a : ℕ, (gapFin a).card =
      Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} := by
    intro a
    rw [← Set.ncard_coe_finset (gapFin a)]
    congr 1; ext d
    simp only [Finset.mem_coe, gapFin, 𝒟, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨_, h4⟩, h5⟩⟩
      exact ⟨h1, h2, h4, h3, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨h1, h2⟩, h4⟩, ⟨⟨by omega, h3⟩, h5⟩⟩
  simp_rw [← hgap_eq]
  set A3 : ℕ := ⌊D / H * U⌋₊
  by_cases hcard1 : 𝒟.card ≤ 1
  · have h1 : (𝒟.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have h2 : 0 ≤ H / U := by positivity
    have h3 : 0 ≤ ∑ a ∈ Finset.Icc 1 A3, ((gapFin a).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have h𝒟_range : ∀ d ∈ 𝒟, D ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * D := by
      intro d hd
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      exact ⟨(Nat.le_ceil D).trans (by exact_mod_cast hI.1),
        (by exact_mod_cast hI.2 : (d : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))⟩
    set e := 𝒟.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin 𝒟.card, e i ∈ 𝒟 := fun i => Finset.orderEmbOfFin_mem 𝒟 rfl i
    set idx := Finset.range (𝒟.card - 1)
    let gap : ℕ → ℕ := fun i =>
      if hi : i + 1 < 𝒟.card then e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ else 0
    set idx_big := idx.filter (fun i => A3 < gap i)
    set idx_sm := idx.filter (fun i => ¬ A3 < gap i)
    have hsplit : idx.card = idx_big.card + idx_sm.card :=
      (Finset.card_filter_add_card_filter_not (s := idx) (p := fun i => A3 < gap i)).symm
    have hbig_bound : (idx_big.card : ℝ) ≤ H / U := by
      have htele : ∀ k (hk : k < 𝒟.card),
          ∑ i ∈ Finset.range k, gap i = e ⟨k, hk⟩ - e ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
            e.strictMono (show (⟨k, by omega⟩ : Fin 𝒟.card) < ⟨k + 1, hk⟩ by simp)
          have h0le : e ⟨0, by omega⟩ ≤ e ⟨k, by omega⟩ :=
            e.monotone (show (⟨0, by omega⟩ : Fin 𝒟.card) ≤ ⟨k, by omega⟩ by simp)
          have hg : gap k = e ⟨k + 1, hk⟩ - e ⟨k, by omega⟩ := dif_pos hk
          rw [hg]; omega
      have hsum_big : idx_big.card * (A3 + 1) ≤ ∑ i ∈ idx, gap i := by
        calc idx_big.card * (A3 + 1) = ∑ _i ∈ idx_big, (A3 + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ idx_big, gap i := Finset.sum_le_sum fun i hi => by
              have := (Finset.mem_filter.mp hi).2; omega
          _ ≤ ∑ i ∈ idx, gap i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hsum_le_D : ((∑ i ∈ idx, gap i : ℕ) : ℝ) ≤ D := by
        have hnat := htele (𝒟.card - 1) (by omega)
        have hcast : ((∑ i ∈ idx, gap i : ℕ) : ℝ) =
            ((e ⟨𝒟.card - 1, by omega⟩ - e ⟨0, by omega⟩ : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [hcast]
        have h0le : e ⟨0, by omega⟩ ≤ e ⟨𝒟.card - 1, by omega⟩ :=
          e.monotone (show (⟨0, by omega⟩ : Fin 𝒟.card) ≤ ⟨𝒟.card - 1, by omega⟩ by simp)
        rw [Nat.cast_sub h0le]
        have hb0 := h𝒟_range _ (he_mem ⟨0, by omega⟩)
        have hblast := h𝒟_range _ (he_mem ⟨𝒟.card - 1, by omega⟩)
        linarith
      have hA3_gt : D / H * U < ((A3 + 1 : ℕ) : ℝ) := by
        push_cast [A3]; exact Nat.lt_floor_add_one (D / H * U)
      have hmul : (idx_big.card : ℝ) * (D / H * U) ≤ D := by
        have h1 : (idx_big.card : ℝ) * ((A3 + 1 : ℕ) : ℝ) ≤ ((∑ i ∈ idx, gap i : ℕ) : ℝ) := by
          exact_mod_cast hsum_big
        have h2 : (idx_big.card : ℝ) * (D / H * U) ≤ (idx_big.card : ℝ) * ((A3 + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hA3_gt.le (Nat.cast_nonneg _)
        linarith
      have hDU : D / (D / H * U) = H / U := by
        field_simp [hH.ne', hU.ne', hD.ne']
      rw [← hDU, le_div_iff₀ (by positivity : 0 < D / H * U)]
      exact hmul
    have hsm_bound : idx_sm.card ≤ ∑ a ∈ Finset.Icc 1 A3, (gapFin a).card := by
      rw [← Finset.card_sigma]
      let f : ℕ → Σ _ : ℕ, ℕ := fun i =>
        if hi : i < 𝒟.card then ⟨gap i, e ⟨i, hi⟩⟩ else ⟨0, 0⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi
        have hi_idx := (Finset.mem_filter.mp hi).1
        have hi_lt : i + 1 < 𝒟.card := by
          have := Finset.mem_range.mp hi_idx; omega
        have hnotbig := (Finset.mem_filter.mp hi).2
        have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi_lt⟩ :=
          e.strictMono (show (⟨i, by omega⟩ : Fin 𝒟.card) < ⟨i + 1, hi_lt⟩ by simp)
        have hgap_eq : gap i = e ⟨i + 1, hi_lt⟩ - e ⟨i, by omega⟩ := dif_pos hi_lt
        have hf_eq : f i = ⟨gap i, e ⟨i, by omega⟩⟩ := dif_pos (by omega)
        rw [Finset.mem_coe, hf_eq]
        simp only [Finset.mem_sigma, Finset.mem_Icc, gapFin, Finset.mem_filter]
        refine ⟨⟨by omega, by omega⟩, he_mem ⟨i, by omega⟩, ?_⟩
        rw [hgap_eq, show e ⟨i, by omega⟩ + (e ⟨i + 1, hi_lt⟩ - e ⟨i, by omega⟩) =
          e ⟨i + 1, hi_lt⟩ by omega]
        exact he_mem ⟨i + 1, hi_lt⟩
      · intro i1 hi1 i2 hi2 heq
        have h1_lt : i1 < 𝒟.card := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1; omega
        have h2_lt : i2 < 𝒟.card := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1; omega
        have hf1 : f i1 = ⟨gap i1, e ⟨i1, h1_lt⟩⟩ := dif_pos h1_lt
        have hf2 : f i2 = ⟨gap i2, e ⟨i2, h2_lt⟩⟩ := dif_pos h2_lt
        rw [hf1, hf2] at heq
        have hsnd : e ⟨i1, h1_lt⟩ = e ⟨i2, h2_lt⟩ := congrArg Sigma.snd heq
        have hfin : (⟨i1, h1_lt⟩ : Fin 𝒟.card) = ⟨i2, h2_lt⟩ := e.injective hsnd
        exact congrArg Fin.val hfin
    have hidx_card : idx.card = 𝒟.card - 1 := by simp [idx]
    have hsm_r : (idx_sm.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 A3, ((gapFin a).card : ℝ) := by
      exact_mod_cast hsm_bound
    have hcast : (𝒟.card : ℝ) = 1 + (idx_big.card : ℝ) + (idx_sm.card : ℝ) := by
      have hnat : 𝒟.card = 1 + idx_big.card + idx_sm.card := by omega
      exact_mod_cast hnat
    linarith

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H3
  have hlim : Tendsto (fun m : ℕ => 10 * (m : ℝ) ^ (-((1 : ℝ) / 200000))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ) ^ (-((1 : ℝ) / 200000))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 : ℝ) / 200000 by norm_num)).comp
        tendsto_natCast_atTop_atTop
    simpa using h0.const_mul 10
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · have elog130 := eventually_log_pow_le_rpow 130 (p := (1 : ℝ) / 1000000) (by norm_num)
    have elog15 := eventually_log_pow_le_rpow 15 (p := (1 : ℝ) / 1000000) (by norm_num)
    have ek_le := eventually_rpow_le_mul_rpow (p := (2 : ℝ) / 1000000) (q := (1 : ℝ) / 200000)
      (c := 1 / 2) (by norm_num) (by norm_num)
    have e2pow := eventually_rpow_le_mul_rpow (p := 0) (q := (1 : ℝ) / 1000000)
      (c := 1 / 4) (by norm_num) (by norm_num)
    have eD2_h := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 5)
      (q := (3 : ℝ) / 5 - 4 / 1000000) (c := 1 / 2) (by norm_num) (by norm_num)
    filter_upwards [eventually_ge_atTop (10 : ℕ), elog130, elog15, h1, h2, ek_le, e2pow, eD2_h] with
      m hm hlog130 hlog15 hsmall_ev hcrit_ev hk_le he2pow heD2h
    classical
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    set U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
    set h : ℕ := ⌊H⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ)}
    set D0 : ℝ := (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000)
    set K : ℕ := Nat.log 2 ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ + 1
    let blk : ℕ → Finset ℕ := fun k =>
      (Finset.Icc ⌈D0 * (2 : ℝ) ^ k⌉₊ ⌊2 * (D0 * (2 : ℝ) ^ k)⌋₊).filter
        (fun d => ∃ n : ℕ, m ≤ n ∧ n ≤ m + h ∧ d ^ 2 ∣ n)
    have hS_fin : S.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    set Sfin : Finset ℕ := hS_fin.toFinset
    have hS_ncard : S.ncard = Sfin.card := by
      rw [← Set.ncard_coe_finset Sfin]
      congr 1; ext n; simp [Sfin]
    have hmap : ∀ n ∈ Sfin, ∃ k ∈ Finset.range K, ∃ p ∈ blk k, p ^ 2 ∣ n := by
      intro n hn
      have hnS : n ∈ S := hS_fin.mem_toFinset.mp hn
      rcases hnS with ⟨hn1, hn2, p, hp, hdvd, hp_lo, hp_hi⟩
      have hp_ge_D0 : D0 ≤ (p : ℝ) := by
        dsimp only [D0]
        have h1 : (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) ≤
            (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]
          calc (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) * (Real.log (m : ℝ)) ^ (130 : ℕ)
              ≤ (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) * (m : ℝ) ^ ((1 : ℝ) / 1000000) :=
                mul_le_mul_of_nonneg_left hlog130 (by positivity)
            _ = (m : ℝ) ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hm_pos]; congr 1; norm_num
        linarith
      have hp_le_top : (p : ℝ) ≤ D0 * (m : ℝ) ^ ((2 : ℝ) / 1000000) := by
        dsimp only [D0]
        calc (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) := hp_hi
          _ ≤ (m : ℝ) ^ ((3 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 1000000) :=
              mul_le_mul_of_nonneg_left hlog15 (by positivity)
          _ = (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) * (m : ℝ) ^ ((2 : ℝ) / 1000000) := by
              rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
      set ratio : ℕ := ⌊(p : ℝ) / D0⌋₊
      have hratio_pos : 1 ≤ ratio := Nat.le_floor (by simpa using (one_le_div (by positivity)).mpr hp_ge_D0)
      have hratio_le : ratio ≤ ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ := by
        refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_)
        rw [div_le_iff₀ (by positivity : 0 < D0)]
        linarith
      set k : ℕ := Nat.log 2 ratio
      have hk_lt : k < K := by
        have : Nat.log 2 ratio ≤ Nat.log 2 ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ :=
          Nat.log_mono_right hratio_le
        omega
      refine ⟨k, Finset.mem_range.mpr hk_lt, p, ?_, hdvd⟩
      have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) / D0 := by
        have h1 : (2 ^ k : ℕ) ≤ ratio := Nat.pow_log_le_self 2 (by omega)
        have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (ratio : ℝ) := by exact_mod_cast h1
        have h3 : (ratio : ℝ) ≤ (p : ℝ) / D0 := Nat.floor_le (by positivity)
        push_cast at h2; linarith
      have h2k_gt : (p : ℝ) / D0 < 2 * (2 : ℝ) ^ k := by
        have h1 : ratio < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) ratio
        have h2 : (ratio : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ratio + 1 ≤ 2 ^ (k + 1))
        have h3 : (p : ℝ) / D0 < (ratio : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast [pow_succ] at h2; linarith
      have hp_lo_k : D0 * (2 : ℝ) ^ k ≤ (p : ℝ) := by
        have := (le_div_iff₀ (by positivity : 0 < D0)).mp h2k_le
        linarith
      have hp_hi_k : (p : ℝ) ≤ 2 * (D0 * (2 : ℝ) ^ k) := by
        have := (div_lt_iff₀ (by positivity : 0 < D0)).mp h2k_gt
        linarith
      dsimp only [blk]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hp_lo_k, Nat.le_floor hp_hi_k⟩,
        ⟨n, hn1, hn2, hdvd⟩⟩
    have hSfin_le : Sfin.card ≤ ∑ k ∈ Finset.range K, (blk k).card := by
      have h1 : Sfin.card ≤ ((Finset.range K).biUnion blk).card := by
        let wit : ℕ → ℕ := fun n =>
          if hn : n ∈ Sfin then Classical.choose (Classical.choose_spec (hmap n hn)).2 else 0
        refine Finset.card_le_card_of_injOn wit ?_ ?_
        · intro n hn
          have hw : wit n = Classical.choose (Classical.choose_spec (hmap n hn)).2 := dif_pos hn
          set k := Classical.choose (hmap n hn)
          have hk := Classical.choose_spec (hmap n hn)
          have hp := Classical.choose_spec hk.2
          rw [Finset.mem_coe, hw]
          exact Finset.mem_biUnion.mpr ⟨k, hk.1, hp.1⟩
        · intro n1 hn1 n2 hn2 heq
          have hw1 : wit n1 = Classical.choose (Classical.choose_spec (hmap n1 hn1)).2 := dif_pos hn1
          have hw2 : wit n2 = Classical.choose (Classical.choose_spec (hmap n2 hn2)).2 := dif_pos hn2
          set p := wit n1
          have hp1_spec := Classical.choose_spec (Classical.choose_spec (hmap n1 hn1)).2
          have hp2_spec := Classical.choose_spec (Classical.choose_spec (hmap n2 hn2)).2
          have hdvd1 : p ^ 2 ∣ n1 := by rw [hw1]; exact hp1_spec.2
          have hdvd2 : p ^ 2 ∣ n2 := by rw [heq, hw2]; exact hp2_spec.2
          have hp_mem := hp1_spec.1
          have hp_ge_D0 : D0 ≤ (p : ℝ) := by
            dsimp only [blk] at hp_mem
            have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1
            have h1 : D0 * (2 : ℝ) ^ Classical.choose (hmap n1 hn1) ≤ (p : ℝ) := by
              rw [hw1]
              exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hI.1)
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Classical.choose (hmap n1 hn1) := one_le_pow₀ (by norm_num)
            nlinarith [show 0 < D0 by positivity]
          have hp2_gt_h : h < p ^ 2 := by
            have hD0_ge : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D0 :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
            have hD02 : (m : ℝ) ^ ((3 : ℝ) / 5 - 4 / 1000000) ≤ (p : ℝ) ^ 2 := by
              have hsq := pow_le_pow_left₀ (by positivity) (hD0_ge.trans hp_ge_D0) 2
              rw [rpow_pow_nat hm_pos.le 2] at hsq
              have hexp : ((3 : ℝ) / 10 - 2 / 1000000) * (2 : ℕ) = (3 : ℝ) / 5 - 4 / 1000000 := by
                push_cast; norm_num
              rwa [hexp] at hsq
            have hh_le : (h : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
            have hpos_rhs : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 5 - 4 / 1000000) := by positivity
            have : (h : ℝ) < (p : ℝ) ^ 2 := by linarith
            exact_mod_cast this
          have hn1S := hS_fin.mem_toFinset.mp hn1
          have hn2S := hS_fin.mem_toFinset.mp hn2
          exact unique_multiple_in_short_interval hp2_gt_h ⟨hn1S.1, hn1S.2.1⟩ ⟨hn2S.1, hn2S.2.1⟩
            hdvd1 hdvd2
      exact h1.trans Finset.card_biUnion_le
    have hHU_eq : H / U = (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000) := by
      dsimp only [H, U]
      rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
      ring_nf
    have hHU_ge1 : (1 : ℝ) ≤ H / U := by
      rw [hHU_eq]; exact Real.one_le_rpow hm1 (by norm_num)
    have hblk_le : ∀ k ∈ Finset.range K,
        ((blk k).card : ℝ) ≤ 5 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      set Dk : ℝ := D0 * (2 : ℝ) ^ k
      have hDk_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ Dk := by
        have h1 : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D0 :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        dsimp only [Dk]
        nlinarith [show 0 < D0 by positivity]
      have hDk_hi : Dk ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) := by
        have h2k : (2 : ℝ) ^ k ≤ (⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ : ℝ) := by
          have hk_le' : k ≤ Nat.log 2 ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ := by omega
          have hceil_pos : 0 < ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ :=
            Nat.ceil_pos.mpr (by positivity)
          have h1 : 2 ^ k ≤ ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ :=
            (Nat.pow_le_pow_right (by omega) hk_le').trans (Nat.pow_log_le_self 2 hceil_pos.ne')
          exact_mod_cast h1
        have hceil_le : (⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ : ℝ) ≤ 2 * (m : ℝ) ^ ((2 : ℝ) / 1000000) := by
          have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 1000000))
          have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000000) := Real.one_le_rpow hm1 (by norm_num)
          linarith
        have h2le : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) := by
          rw [Real.rpow_zero] at he2pow; linarith
        dsimp only [Dk, D0]
        calc (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) * (2 : ℝ) ^ k
            ≤ (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) * (2 * (m : ℝ) ^ ((2 : ℝ) / 1000000)) :=
              mul_le_mul_of_nonneg_left (h2k.trans hceil_le) (by positivity)
          _ ≤ (m : ℝ) ^ ((3 : ℝ) / 10 - 1 / 1000000) *
                ((m : ℝ) ^ ((1 : ℝ) / 1000000) * (m : ℝ) ^ ((2 : ℝ) / 1000000)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
          _ = (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) := by
              rw [← mul_assoc, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
              congr 1; norm_num
      have hdecomp := dyadicD_gap_decomp m (D := Dk) (H := H) (U := U)
        (by positivity) (by positivity) (by positivity)
      set A2 : ℕ := ⌊Dk / (H * U)⌋₊
      set A3 : ℕ := ⌊Dk / H * U⌋₊
      let term : ℕ → ℝ := fun a =>
        (Set.ncard {d : ℕ | ⌈Dk⌉₊ ≤ d ∧ d ≤ ⌊2 * Dk⌋₊ ∧ d + a ≤ ⌊2 * Dk⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ)
      have hsum_split : ∑ a ∈ Finset.Icc 1 A3, term a ≤
          ∑ a ∈ Finset.Icc 1 A2, term a + ∑ a ∈ Finset.Icc (A2 + 1) A3, term a := by
        have hsub : Finset.Icc 1 A3 ⊆ Finset.Icc 1 A2 ∪ Finset.Icc (A2 + 1) A3 := by
          intro a ha
          have hI := Finset.mem_Icc.mp ha
          by_cases hle : a ≤ A2
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hI.1, hle⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hI.2⟩)
        have hdisj : Disjoint (Finset.Icc 1 A2) (Finset.Icc (A2 + 1) A3) := by
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy
          have hxI := Finset.mem_Icc.mp hx
          have hyI := Finset.mem_Icc.mp hy
          omega
        calc ∑ a ∈ Finset.Icc 1 A3, term a
            ≤ ∑ a ∈ Finset.Icc 1 A2 ∪ Finset.Icc (A2 + 1) A3, term a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
          _ = _ := Finset.sum_union hdisj
      have hs1 : ∑ a ∈ Finset.Icc 1 A2, term a ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000) :=
        hsmall_ev Dk hDk_lo hDk_hi
      have hs2 : ∑ a ∈ Finset.Icc (A2 + 1) A3, term a ≤ (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000) :=
        hcrit_ev Dk hDk_lo hDk_hi
      have hblk_eq : ((blk k).card : ℝ) ≤ 1 + H / U + ∑ a ∈ Finset.Icc 1 A3, term a := by
        simpa only [blk, Dk, h, H, A3, term] using hdecomp
      rw [hHU_eq] at hblk_eq hHU_ge1
      linarith
    have hK_le : (K : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 200000) := by
      have hlog_le : Nat.log 2 ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ ≤ ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ :=
        Nat.log_le_self 2 _
      have hK_le_nat : K ≤ ⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ + 1 := by omega
      have hK_r : (K : ℝ) ≤ (⌈(m : ℝ) ^ ((2 : ℝ) / 1000000)⌉₊ : ℝ) + 1 := by exact_mod_cast hK_le_nat
      have hceil_lt := Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le ((2 : ℝ) / 1000000))
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000000) := Real.one_le_rpow hm1 (by norm_num)
      linarith
    have hS_r : (S.ncard : ℝ) ≤ 10 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 200000) := by
      rw [hS_ncard]
      calc (Sfin.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((blk k).card : ℝ) := by exact_mod_cast hSfin_le
        _ ≤ ∑ _k ∈ Finset.range K, (5 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)) :=
            Finset.sum_le_sum hblk_le
        _ = (K : ℝ) * (5 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (m : ℝ) ^ ((1 : ℝ) / 200000)) * (5 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 10 * ((m : ℝ) ^ ((1 : ℝ) / 200000) * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)) := by ring
        _ = 10 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 200000) := by
            rw [← Real.rpow_add hm_pos]; congr 2; norm_num
    have hdiv := div_le_div_of_nonneg_right hS_r (by positivity : 0 ≤ H)
    have hrhs : 10 * (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 200000) / H =
        10 * (m : ℝ) ^ (-((1 : ℝ) / 200000)) := by
      dsimp only [H]
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
      congr 2; norm_num
    linarith

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1
